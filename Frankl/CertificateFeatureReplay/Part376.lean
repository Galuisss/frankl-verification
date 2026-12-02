import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part376
import Frankl.CertificateFeatureReplay.Part374
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12032_0_0j0 : SpanFeatureComponent (atomOwner ⟨12032,by decide⟩) 140 (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) (⟨235924471,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12032_0_0v (by simp) n12032_0_0t0
private theorem n12032_0_0j1 : SpanFeatureComponent (atomOwner ⟨12032,by decide⟩) 140 (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) (⟨235924471,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12032_0_0v (by simp) n12032_0_0t1
private theorem n12032_0_0j2 : SpanFeatureComponent (atomOwner ⟨12032,by decide⟩) 140 (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) (⟨235924471,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12032_0_0v (by simp) n12032_0_0t2
private theorem n12032_0_0j3 : SpanFeatureComponent (atomOwner ⟨12032,by decide⟩) 140 (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) (⟨235924471,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12032_0_0v (by simp) n12032_0_0t3
private theorem n12032_0_0j5 : SpanFeatureComponent (atomOwner ⟨12032,by decide⟩) 140 (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) (⟨235924471,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12032_0_0v (by simp) n12032_0_0t5
private theorem n12032_0_0j6 : SpanFeatureComponent (atomOwner ⟨12032,by decide⟩) 140 (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) (⟨235924471,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12032_0_0v (fun _ => activeSpan140) n12032_0_0t6
private theorem n12032_0_0j7 : SpanFeatureComponent (atomOwner ⟨12032,by decide⟩) 140 (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) (⟨235924471,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12032_0_0v (by simp) n12032_0_0t7
private theorem n12032_0_0j8 : SpanFeatureComponent (atomOwner ⟨12032,by decide⟩) 140 (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) (⟨235924471,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12032_0_0v (by simp) n12032_0_0t8
private theorem n12032_0_0j9 : SpanFeatureComponent (atomOwner ⟨12032,by decide⟩) 140 (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) (⟨235924471,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12032_0_0v (by simp) n12032_0_0t9
private theorem n12032_0_0j4 : SpanFeatureComponent (atomOwner ⟨12032,by decide⟩) 140 (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) (⟨235924471,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12032_valid endpointValue12033_valid endpointPass12032_4
private theorem n12032_0_0j10 : SpanFeatureComponent (atomOwner ⟨12032,by decide⟩) 140 (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) (⟨235924471,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12032_valid endpointValue12033_valid endpointPass12032_10
theorem atomReplay12032 : Numerics.SpanFeatureBounds (atomOwner ⟨12032,by decide⟩) (atomSpan ⟨12032,by decide⟩) (atomLeft ⟨12032,by decide⟩) (atomRight ⟨12032,by decide⟩) := by
  have hs : atomSpan ⟨12032,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12032,by decide⟩ = (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12032,by decide⟩ = (⟨235924471,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12032_0_0j0
  · exact n12032_0_0j1
  · exact n12032_0_0j2
  · exact n12032_0_0j3
  · exact n12032_0_0j4
  · exact n12032_0_0j5
  · exact n12032_0_0j6
  · exact n12032_0_0j7
  · exact n12032_0_0j8
  · exact n12032_0_0j9
  · exact n12032_0_0j10
private theorem n12033_0_0j0 : SpanFeatureComponent (atomOwner ⟨12033,by decide⟩) 140 (⟨235924471,335544320,by decide,by decide⟩ : ℚ) (⟨121499,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12033_0_0v (by simp) n12033_0_0t0
private theorem n12033_0_0j1 : SpanFeatureComponent (atomOwner ⟨12033,by decide⟩) 140 (⟨235924471,335544320,by decide,by decide⟩ : ℚ) (⟨121499,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12033_0_0v (by simp) n12033_0_0t1
private theorem n12033_0_0j2 : SpanFeatureComponent (atomOwner ⟨12033,by decide⟩) 140 (⟨235924471,335544320,by decide,by decide⟩ : ℚ) (⟨121499,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12033_0_0v (by simp) n12033_0_0t2
private theorem n12033_0_0j3 : SpanFeatureComponent (atomOwner ⟨12033,by decide⟩) 140 (⟨235924471,335544320,by decide,by decide⟩ : ℚ) (⟨121499,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12033_0_0v (by simp) n12033_0_0t3
private theorem n12033_0_0j5 : SpanFeatureComponent (atomOwner ⟨12033,by decide⟩) 140 (⟨235924471,335544320,by decide,by decide⟩ : ℚ) (⟨121499,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12033_0_0v (by simp) n12033_0_0t5
private theorem n12033_0_0j6 : SpanFeatureComponent (atomOwner ⟨12033,by decide⟩) 140 (⟨235924471,335544320,by decide,by decide⟩ : ℚ) (⟨121499,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12033_0_0v (fun _ => activeSpan140) n12033_0_0t6
private theorem n12033_0_0j7 : SpanFeatureComponent (atomOwner ⟨12033,by decide⟩) 140 (⟨235924471,335544320,by decide,by decide⟩ : ℚ) (⟨121499,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12033_0_0v (by simp) n12033_0_0t7
private theorem n12033_0_0j8 : SpanFeatureComponent (atomOwner ⟨12033,by decide⟩) 140 (⟨235924471,335544320,by decide,by decide⟩ : ℚ) (⟨121499,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12033_0_0v (by simp) n12033_0_0t8
private theorem n12033_0_0j9 : SpanFeatureComponent (atomOwner ⟨12033,by decide⟩) 140 (⟨235924471,335544320,by decide,by decide⟩ : ℚ) (⟨121499,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12033_0_0v (by simp) n12033_0_0t9
private theorem n12033_0_0j4 : SpanFeatureComponent (atomOwner ⟨12033,by decide⟩) 140 (⟨235924471,335544320,by decide,by decide⟩ : ℚ) (⟨121499,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12033_valid endpointValue12034_valid endpointPass12033_4
private theorem n12033_0_0j10 : SpanFeatureComponent (atomOwner ⟨12033,by decide⟩) 140 (⟨235924471,335544320,by decide,by decide⟩ : ℚ) (⟨121499,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12033_valid endpointValue12034_valid endpointPass12033_10
theorem atomReplay12033 : Numerics.SpanFeatureBounds (atomOwner ⟨12033,by decide⟩) (atomSpan ⟨12033,by decide⟩) (atomLeft ⟨12033,by decide⟩) (atomRight ⟨12033,by decide⟩) := by
  have hs : atomSpan ⟨12033,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12033,by decide⟩ = (⟨235924471,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12033,by decide⟩ = (⟨121499,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12033_0_0j0
  · exact n12033_0_0j1
  · exact n12033_0_0j2
  · exact n12033_0_0j3
  · exact n12033_0_0j4
  · exact n12033_0_0j5
  · exact n12033_0_0j6
  · exact n12033_0_0j7
  · exact n12033_0_0j8
  · exact n12033_0_0j9
  · exact n12033_0_0j10
private theorem n12034_0_0j0 : SpanFeatureComponent (atomOwner ⟨12034,by decide⟩) 140 (⟨121499,172800,by decide,by decide⟩ : ℚ) (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12034_0_0v (by simp) n12034_0_0t0
private theorem n12034_0_0j1 : SpanFeatureComponent (atomOwner ⟨12034,by decide⟩) 140 (⟨121499,172800,by decide,by decide⟩ : ℚ) (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12034_0_0v (by simp) n12034_0_0t1
private theorem n12034_0_0j2 : SpanFeatureComponent (atomOwner ⟨12034,by decide⟩) 140 (⟨121499,172800,by decide,by decide⟩ : ℚ) (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12034_0_0v (by simp) n12034_0_0t2
private theorem n12034_0_0j3 : SpanFeatureComponent (atomOwner ⟨12034,by decide⟩) 140 (⟨121499,172800,by decide,by decide⟩ : ℚ) (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12034_0_0v (by simp) n12034_0_0t3
private theorem n12034_0_0j5 : SpanFeatureComponent (atomOwner ⟨12034,by decide⟩) 140 (⟨121499,172800,by decide,by decide⟩ : ℚ) (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12034_0_0v (by simp) n12034_0_0t5
private theorem n12034_0_0j6 : SpanFeatureComponent (atomOwner ⟨12034,by decide⟩) 140 (⟨121499,172800,by decide,by decide⟩ : ℚ) (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12034_0_0v (fun _ => activeSpan140) n12034_0_0t6
private theorem n12034_0_0j7 : SpanFeatureComponent (atomOwner ⟨12034,by decide⟩) 140 (⟨121499,172800,by decide,by decide⟩ : ℚ) (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12034_0_0v (by simp) n12034_0_0t7
private theorem n12034_0_0j8 : SpanFeatureComponent (atomOwner ⟨12034,by decide⟩) 140 (⟨121499,172800,by decide,by decide⟩ : ℚ) (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12034_0_0v (by simp) n12034_0_0t8
private theorem n12034_0_0j9 : SpanFeatureComponent (atomOwner ⟨12034,by decide⟩) 140 (⟨121499,172800,by decide,by decide⟩ : ℚ) (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12034_0_0v (by simp) n12034_0_0t9
private theorem n12034_0_0j4 : SpanFeatureComponent (atomOwner ⟨12034,by decide⟩) 140 (⟨121499,172800,by decide,by decide⟩ : ℚ) (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12034_valid endpointValue12035_valid endpointPass12034_4
private theorem n12034_0_0j10 : SpanFeatureComponent (atomOwner ⟨12034,by decide⟩) 140 (⟨121499,172800,by decide,by decide⟩ : ℚ) (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12034_valid endpointValue12035_valid endpointPass12034_10
theorem atomReplay12034 : Numerics.SpanFeatureBounds (atomOwner ⟨12034,by decide⟩) (atomSpan ⟨12034,by decide⟩) (atomLeft ⟨12034,by decide⟩) (atomRight ⟨12034,by decide⟩) := by
  have hs : atomSpan ⟨12034,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12034,by decide⟩ = (⟨121499,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12034,by decide⟩ = (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12034_0_0j0
  · exact n12034_0_0j1
  · exact n12034_0_0j2
  · exact n12034_0_0j3
  · exact n12034_0_0j4
  · exact n12034_0_0j5
  · exact n12034_0_0j6
  · exact n12034_0_0j7
  · exact n12034_0_0j8
  · exact n12034_0_0j9
  · exact n12034_0_0j10
private theorem n12035_0_0j0 : SpanFeatureComponent (atomOwner ⟨12035,by decide⟩) 140 (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) (⟨29491753,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12035_0_0v (by simp) n12035_0_0t0
private theorem n12035_0_0j1 : SpanFeatureComponent (atomOwner ⟨12035,by decide⟩) 140 (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) (⟨29491753,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12035_0_0v (by simp) n12035_0_0t1
private theorem n12035_0_0j2 : SpanFeatureComponent (atomOwner ⟨12035,by decide⟩) 140 (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) (⟨29491753,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12035_0_0v (by simp) n12035_0_0t2
private theorem n12035_0_0j3 : SpanFeatureComponent (atomOwner ⟨12035,by decide⟩) 140 (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) (⟨29491753,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12035_0_0v (by simp) n12035_0_0t3
private theorem n12035_0_0j5 : SpanFeatureComponent (atomOwner ⟨12035,by decide⟩) 140 (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) (⟨29491753,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12035_0_0v (by simp) n12035_0_0t5
private theorem n12035_0_0j6 : SpanFeatureComponent (atomOwner ⟨12035,by decide⟩) 140 (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) (⟨29491753,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12035_0_0v (fun _ => activeSpan140) n12035_0_0t6
private theorem n12035_0_0j7 : SpanFeatureComponent (atomOwner ⟨12035,by decide⟩) 140 (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) (⟨29491753,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12035_0_0v (by simp) n12035_0_0t7
private theorem n12035_0_0j8 : SpanFeatureComponent (atomOwner ⟨12035,by decide⟩) 140 (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) (⟨29491753,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12035_0_0v (by simp) n12035_0_0t8
private theorem n12035_0_0j9 : SpanFeatureComponent (atomOwner ⟨12035,by decide⟩) 140 (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) (⟨29491753,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12035_0_0v (by simp) n12035_0_0t9
private theorem n12035_0_0j4 : SpanFeatureComponent (atomOwner ⟨12035,by decide⟩) 140 (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) (⟨29491753,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12035_valid endpointValue12036_valid endpointPass12035_4
private theorem n12035_0_0j10 : SpanFeatureComponent (atomOwner ⟨12035,by decide⟩) 140 (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) (⟨29491753,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12035_valid endpointValue12036_valid endpointPass12035_10
theorem atomReplay12035 : Numerics.SpanFeatureBounds (atomOwner ⟨12035,by decide⟩) (atomSpan ⟨12035,by decide⟩) (atomLeft ⟨12035,by decide⟩) (atomRight ⟨12035,by decide⟩) := by
  have hs : atomSpan ⟨12035,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12035,by decide⟩ = (⟨31850663743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12035,by decide⟩ = (⟨29491753,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12035_0_0j0
  · exact n12035_0_0j1
  · exact n12035_0_0j2
  · exact n12035_0_0j3
  · exact n12035_0_0j4
  · exact n12035_0_0j5
  · exact n12035_0_0j6
  · exact n12035_0_0j7
  · exact n12035_0_0j8
  · exact n12035_0_0j9
  · exact n12035_0_0j10
private theorem n12036_0_0j0 : SpanFeatureComponent (atomOwner ⟨12036,by decide⟩) 140 (⟨29491753,41943040,by decide,by decide⟩ : ℚ) (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12036_0_0v (by simp) n12036_0_0t0
private theorem n12036_0_0j1 : SpanFeatureComponent (atomOwner ⟨12036,by decide⟩) 140 (⟨29491753,41943040,by decide,by decide⟩ : ℚ) (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12036_0_0v (by simp) n12036_0_0t1
private theorem n12036_0_0j2 : SpanFeatureComponent (atomOwner ⟨12036,by decide⟩) 140 (⟨29491753,41943040,by decide,by decide⟩ : ℚ) (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12036_0_0v (by simp) n12036_0_0t2
private theorem n12036_0_0j3 : SpanFeatureComponent (atomOwner ⟨12036,by decide⟩) 140 (⟨29491753,41943040,by decide,by decide⟩ : ℚ) (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12036_0_0v (by simp) n12036_0_0t3
private theorem n12036_0_0j5 : SpanFeatureComponent (atomOwner ⟨12036,by decide⟩) 140 (⟨29491753,41943040,by decide,by decide⟩ : ℚ) (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12036_0_0v (by simp) n12036_0_0t5
private theorem n12036_0_0j6 : SpanFeatureComponent (atomOwner ⟨12036,by decide⟩) 140 (⟨29491753,41943040,by decide,by decide⟩ : ℚ) (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12036_0_0v (fun _ => activeSpan140) n12036_0_0t6
private theorem n12036_0_0j7 : SpanFeatureComponent (atomOwner ⟨12036,by decide⟩) 140 (⟨29491753,41943040,by decide,by decide⟩ : ℚ) (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12036_0_0v (by simp) n12036_0_0t7
private theorem n12036_0_0j8 : SpanFeatureComponent (atomOwner ⟨12036,by decide⟩) 140 (⟨29491753,41943040,by decide,by decide⟩ : ℚ) (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12036_0_0v (by simp) n12036_0_0t8
private theorem n12036_0_0j9 : SpanFeatureComponent (atomOwner ⟨12036,by decide⟩) 140 (⟨29491753,41943040,by decide,by decide⟩ : ℚ) (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12036_0_0v (by simp) n12036_0_0t9
private theorem n12036_0_0j4 : SpanFeatureComponent (atomOwner ⟨12036,by decide⟩) 140 (⟨29491753,41943040,by decide,by decide⟩ : ℚ) (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12036_valid endpointValue12037_valid endpointPass12036_4
private theorem n12036_0_0j10 : SpanFeatureComponent (atomOwner ⟨12036,by decide⟩) 140 (⟨29491753,41943040,by decide,by decide⟩ : ℚ) (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12036_valid endpointValue12037_valid endpointPass12036_10
theorem atomReplay12036 : Numerics.SpanFeatureBounds (atomOwner ⟨12036,by decide⟩) (atomSpan ⟨12036,by decide⟩) (atomLeft ⟨12036,by decide⟩) (atomRight ⟨12036,by decide⟩) := by
  have hs : atomSpan ⟨12036,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12036,by decide⟩ = (⟨29491753,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12036,by decide⟩ = (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12036_0_0j0
  · exact n12036_0_0j1
  · exact n12036_0_0j2
  · exact n12036_0_0j3
  · exact n12036_0_0j4
  · exact n12036_0_0j5
  · exact n12036_0_0j6
  · exact n12036_0_0j7
  · exact n12036_0_0j8
  · exact n12036_0_0j9
  · exact n12036_0_0j10
private theorem n12037_0_0j0 : SpanFeatureComponent (atomOwner ⟨12037,by decide⟩) 140 (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) (⟨99537347,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12037_0_0v (by simp) n12037_0_0t0
private theorem n12037_0_0j1 : SpanFeatureComponent (atomOwner ⟨12037,by decide⟩) 140 (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) (⟨99537347,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12037_0_0v (by simp) n12037_0_0t1
private theorem n12037_0_0j2 : SpanFeatureComponent (atomOwner ⟨12037,by decide⟩) 140 (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) (⟨99537347,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12037_0_0v (by simp) n12037_0_0t2
private theorem n12037_0_0j3 : SpanFeatureComponent (atomOwner ⟨12037,by decide⟩) 140 (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) (⟨99537347,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12037_0_0v (by simp) n12037_0_0t3
private theorem n12037_0_0j5 : SpanFeatureComponent (atomOwner ⟨12037,by decide⟩) 140 (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) (⟨99537347,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12037_0_0v (by simp) n12037_0_0t5
private theorem n12037_0_0j6 : SpanFeatureComponent (atomOwner ⟨12037,by decide⟩) 140 (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) (⟨99537347,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12037_0_0v (fun _ => activeSpan140) n12037_0_0t6
private theorem n12037_0_0j7 : SpanFeatureComponent (atomOwner ⟨12037,by decide⟩) 140 (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) (⟨99537347,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12037_0_0v (by simp) n12037_0_0t7
private theorem n12037_0_0j8 : SpanFeatureComponent (atomOwner ⟨12037,by decide⟩) 140 (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) (⟨99537347,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12037_0_0v (by simp) n12037_0_0t8
private theorem n12037_0_0j9 : SpanFeatureComponent (atomOwner ⟨12037,by decide⟩) 140 (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) (⟨99537347,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12037_0_0v (by simp) n12037_0_0t9
private theorem n12037_0_0j4 : SpanFeatureComponent (atomOwner ⟨12037,by decide⟩) 140 (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) (⟨99537347,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12037_valid endpointValue12038_valid endpointPass12037_4
private theorem n12037_0_0j10 : SpanFeatureComponent (atomOwner ⟨12037,by decide⟩) 140 (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) (⟨99537347,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12037_valid endpointValue12038_valid endpointPass12037_10
theorem atomReplay12037 : Numerics.SpanFeatureBounds (atomOwner ⟨12037,by decide⟩) (atomSpan ⟨12037,by decide⟩) (atomLeft ⟨12037,by decide⟩) (atomRight ⟨12037,by decide⟩) := by
  have hs : atomSpan ⟨12037,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12037,by decide⟩ = (⟨31851522341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12037,by decide⟩ = (⟨99537347,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12037_0_0j0
  · exact n12037_0_0j1
  · exact n12037_0_0j2
  · exact n12037_0_0j3
  · exact n12037_0_0j4
  · exact n12037_0_0j5
  · exact n12037_0_0j6
  · exact n12037_0_0j7
  · exact n12037_0_0j8
  · exact n12037_0_0j9
  · exact n12037_0_0j10
private theorem n12038_0_0j0 : SpanFeatureComponent (atomOwner ⟨12038,by decide⟩) 140 (⟨99537347,141557760,by decide,by decide⟩ : ℚ) (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12038_0_0v (by simp) n12038_0_0t0
private theorem n12038_0_0j1 : SpanFeatureComponent (atomOwner ⟨12038,by decide⟩) 140 (⟨99537347,141557760,by decide,by decide⟩ : ℚ) (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12038_0_0v (by simp) n12038_0_0t1
private theorem n12038_0_0j2 : SpanFeatureComponent (atomOwner ⟨12038,by decide⟩) 140 (⟨99537347,141557760,by decide,by decide⟩ : ℚ) (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12038_0_0v (by simp) n12038_0_0t2
private theorem n12038_0_0j3 : SpanFeatureComponent (atomOwner ⟨12038,by decide⟩) 140 (⟨99537347,141557760,by decide,by decide⟩ : ℚ) (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12038_0_0v (by simp) n12038_0_0t3
private theorem n12038_0_0j5 : SpanFeatureComponent (atomOwner ⟨12038,by decide⟩) 140 (⟨99537347,141557760,by decide,by decide⟩ : ℚ) (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12038_0_0v (by simp) n12038_0_0t5
private theorem n12038_0_0j6 : SpanFeatureComponent (atomOwner ⟨12038,by decide⟩) 140 (⟨99537347,141557760,by decide,by decide⟩ : ℚ) (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12038_0_0v (fun _ => activeSpan140) n12038_0_0t6
private theorem n12038_0_0j7 : SpanFeatureComponent (atomOwner ⟨12038,by decide⟩) 140 (⟨99537347,141557760,by decide,by decide⟩ : ℚ) (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12038_0_0v (by simp) n12038_0_0t7
private theorem n12038_0_0j8 : SpanFeatureComponent (atomOwner ⟨12038,by decide⟩) 140 (⟨99537347,141557760,by decide,by decide⟩ : ℚ) (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12038_0_0v (by simp) n12038_0_0t8
private theorem n12038_0_0j9 : SpanFeatureComponent (atomOwner ⟨12038,by decide⟩) 140 (⟨99537347,141557760,by decide,by decide⟩ : ℚ) (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12038_0_0v (by simp) n12038_0_0t9
private theorem n12038_0_0j4 : SpanFeatureComponent (atomOwner ⟨12038,by decide⟩) 140 (⟨99537347,141557760,by decide,by decide⟩ : ℚ) (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12038_valid endpointValue12039_valid endpointPass12038_4
private theorem n12038_0_0j10 : SpanFeatureComponent (atomOwner ⟨12038,by decide⟩) 140 (⟨99537347,141557760,by decide,by decide⟩ : ℚ) (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12038_valid endpointValue12039_valid endpointPass12038_10
theorem atomReplay12038 : Numerics.SpanFeatureBounds (atomOwner ⟨12038,by decide⟩) (atomSpan ⟨12038,by decide⟩) (atomLeft ⟨12038,by decide⟩) (atomRight ⟨12038,by decide⟩) := by
  have hs : atomSpan ⟨12038,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12038,by decide⟩ = (⟨99537347,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12038,by decide⟩ = (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12038_0_0j0
  · exact n12038_0_0j1
  · exact n12038_0_0j2
  · exact n12038_0_0j3
  · exact n12038_0_0j4
  · exact n12038_0_0j5
  · exact n12038_0_0j6
  · exact n12038_0_0j7
  · exact n12038_0_0j8
  · exact n12038_0_0j9
  · exact n12038_0_0j10
private theorem n12039_0_0j0 : SpanFeatureComponent (atomOwner ⟨12039,by decide⟩) 140 (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12039_0_0v (by simp) n12039_0_0t0
private theorem n12039_0_0j1 : SpanFeatureComponent (atomOwner ⟨12039,by decide⟩) 140 (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12039_0_0v (by simp) n12039_0_0t1
private theorem n12039_0_0j2 : SpanFeatureComponent (atomOwner ⟨12039,by decide⟩) 140 (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12039_0_0v (by simp) n12039_0_0t2
private theorem n12039_0_0j3 : SpanFeatureComponent (atomOwner ⟨12039,by decide⟩) 140 (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12039_0_0v (by simp) n12039_0_0t3
private theorem n12039_0_0j5 : SpanFeatureComponent (atomOwner ⟨12039,by decide⟩) 140 (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12039_0_0v (by simp) n12039_0_0t5
private theorem n12039_0_0j6 : SpanFeatureComponent (atomOwner ⟨12039,by decide⟩) 140 (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12039_0_0v (fun _ => activeSpan140) n12039_0_0t6
private theorem n12039_0_0j7 : SpanFeatureComponent (atomOwner ⟨12039,by decide⟩) 140 (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12039_0_0v (by simp) n12039_0_0t7
private theorem n12039_0_0j8 : SpanFeatureComponent (atomOwner ⟨12039,by decide⟩) 140 (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12039_0_0v (by simp) n12039_0_0t8
private theorem n12039_0_0j9 : SpanFeatureComponent (atomOwner ⟨12039,by decide⟩) 140 (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12039_0_0v (by simp) n12039_0_0t9
private theorem n12039_0_0j4 : SpanFeatureComponent (atomOwner ⟨12039,by decide⟩) 140 (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12039_valid endpointValue12040_valid endpointPass12039_4
private theorem n12039_0_0j10 : SpanFeatureComponent (atomOwner ⟨12039,by decide⟩) 140 (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12039_valid endpointValue12040_valid endpointPass12039_10
theorem atomReplay12039 : Numerics.SpanFeatureBounds (atomOwner ⟨12039,by decide⟩) (atomSpan ⟨12039,by decide⟩) (atomLeft ⟨12039,by decide⟩) (atomRight ⟨12039,by decide⟩) := by
  have hs : atomSpan ⟨12039,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12039,by decide⟩ = (⟨1179717753,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12039,by decide⟩ = (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12039_0_0j0
  · exact n12039_0_0j1
  · exact n12039_0_0j2
  · exact n12039_0_0j3
  · exact n12039_0_0j4
  · exact n12039_0_0j5
  · exact n12039_0_0j6
  · exact n12039_0_0j7
  · exact n12039_0_0j8
  · exact n12039_0_0j9
  · exact n12039_0_0j10
private theorem n12040_0_0j0 : SpanFeatureComponent (atomOwner ⟨12040,by decide⟩) 140 (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12040_0_0v (by simp) n12040_0_0t0
private theorem n12040_0_0j1 : SpanFeatureComponent (atomOwner ⟨12040,by decide⟩) 140 (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12040_0_0v (by simp) n12040_0_0t1
private theorem n12040_0_0j2 : SpanFeatureComponent (atomOwner ⟨12040,by decide⟩) 140 (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12040_0_0v (by simp) n12040_0_0t2
private theorem n12040_0_0j3 : SpanFeatureComponent (atomOwner ⟨12040,by decide⟩) 140 (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12040_0_0v (by simp) n12040_0_0t3
private theorem n12040_0_0j5 : SpanFeatureComponent (atomOwner ⟨12040,by decide⟩) 140 (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12040_0_0v (by simp) n12040_0_0t5
private theorem n12040_0_0j6 : SpanFeatureComponent (atomOwner ⟨12040,by decide⟩) 140 (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12040_0_0v (fun _ => activeSpan140) n12040_0_0t6
private theorem n12040_0_0j7 : SpanFeatureComponent (atomOwner ⟨12040,by decide⟩) 140 (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12040_0_0v (by simp) n12040_0_0t7
private theorem n12040_0_0j8 : SpanFeatureComponent (atomOwner ⟨12040,by decide⟩) 140 (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12040_0_0v (by simp) n12040_0_0t8
private theorem n12040_0_0j9 : SpanFeatureComponent (atomOwner ⟨12040,by decide⟩) 140 (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12040_0_0v (by simp) n12040_0_0t9
private theorem n12040_0_0j4 : SpanFeatureComponent (atomOwner ⟨12040,by decide⟩) 140 (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12040_valid endpointValue12041_valid endpointPass12040_4
private theorem n12040_0_0j10 : SpanFeatureComponent (atomOwner ⟨12040,by decide⟩) 140 (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12040_valid endpointValue12041_valid endpointPass12040_10
theorem atomReplay12040 : Numerics.SpanFeatureBounds (atomOwner ⟨12040,by decide⟩) (atomSpan ⟨12040,by decide⟩) (atomLeft ⟨12040,by decide⟩) (atomRight ⟨12040,by decide⟩) := by
  have hs : atomSpan ⟨12040,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12040,by decide⟩ = (⟨3981600901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12040,by decide⟩ = (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12040_0_0j0
  · exact n12040_0_0j1
  · exact n12040_0_0j2
  · exact n12040_0_0j3
  · exact n12040_0_0j4
  · exact n12040_0_0j5
  · exact n12040_0_0j6
  · exact n12040_0_0j7
  · exact n12040_0_0j8
  · exact n12040_0_0j9
  · exact n12040_0_0j10
private theorem n12041_0_0j0 : SpanFeatureComponent (atomOwner ⟨12041,by decide⟩) 140 (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) (⟨2304229,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12041_0_0v (by simp) n12041_0_0t0
private theorem n12041_0_0j1 : SpanFeatureComponent (atomOwner ⟨12041,by decide⟩) 140 (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) (⟨2304229,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12041_0_0v (by simp) n12041_0_0t1
private theorem n12041_0_0j2 : SpanFeatureComponent (atomOwner ⟨12041,by decide⟩) 140 (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) (⟨2304229,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12041_0_0v (by simp) n12041_0_0t2
private theorem n12041_0_0j3 : SpanFeatureComponent (atomOwner ⟨12041,by decide⟩) 140 (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) (⟨2304229,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12041_0_0v (by simp) n12041_0_0t3
private theorem n12041_0_0j5 : SpanFeatureComponent (atomOwner ⟨12041,by decide⟩) 140 (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) (⟨2304229,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12041_0_0v (by simp) n12041_0_0t5
private theorem n12041_0_0j6 : SpanFeatureComponent (atomOwner ⟨12041,by decide⟩) 140 (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) (⟨2304229,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12041_0_0v (fun _ => activeSpan140) n12041_0_0t6
private theorem n12041_0_0j7 : SpanFeatureComponent (atomOwner ⟨12041,by decide⟩) 140 (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) (⟨2304229,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12041_0_0v (by simp) n12041_0_0t7
private theorem n12041_0_0j8 : SpanFeatureComponent (atomOwner ⟨12041,by decide⟩) 140 (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) (⟨2304229,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12041_0_0v (by simp) n12041_0_0t8
private theorem n12041_0_0j9 : SpanFeatureComponent (atomOwner ⟨12041,by decide⟩) 140 (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) (⟨2304229,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12041_0_0v (by simp) n12041_0_0t9
private theorem n12041_0_0j4 : SpanFeatureComponent (atomOwner ⟨12041,by decide⟩) 140 (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) (⟨2304229,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12041_valid endpointValue12042_valid endpointPass12041_4
private theorem n12041_0_0j10 : SpanFeatureComponent (atomOwner ⟨12041,by decide⟩) 140 (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) (⟨2304229,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12041_valid endpointValue12042_valid endpointPass12041_10
theorem atomReplay12041 : Numerics.SpanFeatureBounds (atomOwner ⟨12041,by decide⟩) (atomSpan ⟨12041,by decide⟩) (atomLeft ⟨12041,by decide⟩) (atomRight ⟨12041,by decide⟩) := by
  have hs : atomSpan ⟨12041,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12041,by decide⟩ = (⟨6370646933,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12041,by decide⟩ = (⟨2304229,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12041_0_0j0
  · exact n12041_0_0j1
  · exact n12041_0_0j2
  · exact n12041_0_0j3
  · exact n12041_0_0j4
  · exact n12041_0_0j5
  · exact n12041_0_0j6
  · exact n12041_0_0j7
  · exact n12041_0_0j8
  · exact n12041_0_0j9
  · exact n12041_0_0j10
private theorem n12042_0_0j0 : SpanFeatureComponent (atomOwner ⟨12042,by decide⟩) 140 (⟨2304229,3276800,by decide,by decide⟩ : ℚ) (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12042_0_0v (by simp) n12042_0_0t0
private theorem n12042_0_0j1 : SpanFeatureComponent (atomOwner ⟨12042,by decide⟩) 140 (⟨2304229,3276800,by decide,by decide⟩ : ℚ) (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12042_0_0v (by simp) n12042_0_0t1
private theorem n12042_0_0j2 : SpanFeatureComponent (atomOwner ⟨12042,by decide⟩) 140 (⟨2304229,3276800,by decide,by decide⟩ : ℚ) (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12042_0_0v (by simp) n12042_0_0t2
private theorem n12042_0_0j3 : SpanFeatureComponent (atomOwner ⟨12042,by decide⟩) 140 (⟨2304229,3276800,by decide,by decide⟩ : ℚ) (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12042_0_0v (by simp) n12042_0_0t3
private theorem n12042_0_0j5 : SpanFeatureComponent (atomOwner ⟨12042,by decide⟩) 140 (⟨2304229,3276800,by decide,by decide⟩ : ℚ) (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12042_0_0v (by simp) n12042_0_0t5
private theorem n12042_0_0j6 : SpanFeatureComponent (atomOwner ⟨12042,by decide⟩) 140 (⟨2304229,3276800,by decide,by decide⟩ : ℚ) (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12042_0_0v (fun _ => activeSpan140) n12042_0_0t6
private theorem n12042_0_0j7 : SpanFeatureComponent (atomOwner ⟨12042,by decide⟩) 140 (⟨2304229,3276800,by decide,by decide⟩ : ℚ) (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12042_0_0v (by simp) n12042_0_0t7
private theorem n12042_0_0j8 : SpanFeatureComponent (atomOwner ⟨12042,by decide⟩) 140 (⟨2304229,3276800,by decide,by decide⟩ : ℚ) (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12042_0_0v (by simp) n12042_0_0t8
private theorem n12042_0_0j9 : SpanFeatureComponent (atomOwner ⟨12042,by decide⟩) 140 (⟨2304229,3276800,by decide,by decide⟩ : ℚ) (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12042_0_0v (by simp) n12042_0_0t9
private theorem n12042_0_0j4 : SpanFeatureComponent (atomOwner ⟨12042,by decide⟩) 140 (⟨2304229,3276800,by decide,by decide⟩ : ℚ) (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12042_valid endpointValue12043_valid endpointPass12042_4
private theorem n12042_0_0j10 : SpanFeatureComponent (atomOwner ⟨12042,by decide⟩) 140 (⟨2304229,3276800,by decide,by decide⟩ : ℚ) (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12042_valid endpointValue12043_valid endpointPass12042_10
theorem atomReplay12042 : Numerics.SpanFeatureBounds (atomOwner ⟨12042,by decide⟩) (atomSpan ⟨12042,by decide⟩) (atomLeft ⟨12042,by decide⟩) (atomRight ⟨12042,by decide⟩) := by
  have hs : atomSpan ⟨12042,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12042,by decide⟩ = (⟨2304229,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12042,by decide⟩ = (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12042_0_0j0
  · exact n12042_0_0j1
  · exact n12042_0_0j2
  · exact n12042_0_0j3
  · exact n12042_0_0j4
  · exact n12042_0_0j5
  · exact n12042_0_0j6
  · exact n12042_0_0j7
  · exact n12042_0_0j8
  · exact n12042_0_0j9
  · exact n12042_0_0j10
private theorem n12043_0_0j0 : SpanFeatureComponent (atomOwner ⟨12043,by decide⟩) 140 (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12043_0_0v (by simp) n12043_0_0t0
private theorem n12043_0_0j1 : SpanFeatureComponent (atomOwner ⟨12043,by decide⟩) 140 (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12043_0_0v (by simp) n12043_0_0t1
private theorem n12043_0_0j2 : SpanFeatureComponent (atomOwner ⟨12043,by decide⟩) 140 (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12043_0_0v (by simp) n12043_0_0t2
private theorem n12043_0_0j3 : SpanFeatureComponent (atomOwner ⟨12043,by decide⟩) 140 (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12043_0_0v (by simp) n12043_0_0t3
private theorem n12043_0_0j5 : SpanFeatureComponent (atomOwner ⟨12043,by decide⟩) 140 (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12043_0_0v (by simp) n12043_0_0t5
private theorem n12043_0_0j6 : SpanFeatureComponent (atomOwner ⟨12043,by decide⟩) 140 (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12043_0_0v (fun _ => activeSpan140) n12043_0_0t6
private theorem n12043_0_0j7 : SpanFeatureComponent (atomOwner ⟨12043,by decide⟩) 140 (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12043_0_0v (by simp) n12043_0_0t7
private theorem n12043_0_0j8 : SpanFeatureComponent (atomOwner ⟨12043,by decide⟩) 140 (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12043_0_0v (by simp) n12043_0_0t8
private theorem n12043_0_0j9 : SpanFeatureComponent (atomOwner ⟨12043,by decide⟩) 140 (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12043_0_0v (by simp) n12043_0_0t9
private theorem n12043_0_0j4 : SpanFeatureComponent (atomOwner ⟨12043,by decide⟩) 140 (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12043_valid endpointValue12044_valid endpointPass12043_4
private theorem n12043_0_0j10 : SpanFeatureComponent (atomOwner ⟨12043,by decide⟩) 140 (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12043_valid endpointValue12044_valid endpointPass12043_10
theorem atomReplay12043 : Numerics.SpanFeatureBounds (atomOwner ⟨12043,by decide⟩) (atomSpan ⟨12043,by decide⟩) (atomLeft ⟨12043,by decide⟩) (atomRight ⟨12043,by decide⟩) := by
  have hs : atomSpan ⟨12043,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12043,by decide⟩ = (⟨6370817659,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12043,by decide⟩ = (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12043_0_0j0
  · exact n12043_0_0j1
  · exact n12043_0_0j2
  · exact n12043_0_0j3
  · exact n12043_0_0j4
  · exact n12043_0_0j5
  · exact n12043_0_0j6
  · exact n12043_0_0j7
  · exact n12043_0_0j8
  · exact n12043_0_0j9
  · exact n12043_0_0j10
private theorem n12044_0_0j0 : SpanFeatureComponent (atomOwner ⟨12044,by decide⟩) 140 (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12044_0_0v (by simp) n12044_0_0t0
private theorem n12044_0_0j1 : SpanFeatureComponent (atomOwner ⟨12044,by decide⟩) 140 (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12044_0_0v (by simp) n12044_0_0t1
private theorem n12044_0_0j2 : SpanFeatureComponent (atomOwner ⟨12044,by decide⟩) 140 (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12044_0_0v (by simp) n12044_0_0t2
private theorem n12044_0_0j3 : SpanFeatureComponent (atomOwner ⟨12044,by decide⟩) 140 (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12044_0_0v (by simp) n12044_0_0t3
private theorem n12044_0_0j5 : SpanFeatureComponent (atomOwner ⟨12044,by decide⟩) 140 (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12044_0_0v (by simp) n12044_0_0t5
private theorem n12044_0_0j6 : SpanFeatureComponent (atomOwner ⟨12044,by decide⟩) 140 (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12044_0_0v (fun _ => activeSpan140) n12044_0_0t6
private theorem n12044_0_0j7 : SpanFeatureComponent (atomOwner ⟨12044,by decide⟩) 140 (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12044_0_0v (by simp) n12044_0_0t7
private theorem n12044_0_0j8 : SpanFeatureComponent (atomOwner ⟨12044,by decide⟩) 140 (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12044_0_0v (by simp) n12044_0_0t8
private theorem n12044_0_0j9 : SpanFeatureComponent (atomOwner ⟨12044,by decide⟩) 140 (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12044_0_0v (by simp) n12044_0_0t9
private theorem n12044_0_0j4 : SpanFeatureComponent (atomOwner ⟨12044,by decide⟩) 140 (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12044_valid endpointValue12045_valid endpointPass12044_4
private theorem n12044_0_0j10 : SpanFeatureComponent (atomOwner ⟨12044,by decide⟩) 140 (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12044_valid endpointValue12045_valid endpointPass12044_10
theorem atomReplay12044 : Numerics.SpanFeatureBounds (atomOwner ⟨12044,by decide⟩) (atomSpan ⟨12044,by decide⟩) (atomLeft ⟨12044,by decide⟩) (atomRight ⟨12044,by decide⟩) := by
  have hs : atomSpan ⟨12044,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12044,by decide⟩ = (⟨3981814307,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12044,by decide⟩ = (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12044_0_0j0
  · exact n12044_0_0j1
  · exact n12044_0_0j2
  · exact n12044_0_0j3
  · exact n12044_0_0j4
  · exact n12044_0_0j5
  · exact n12044_0_0j6
  · exact n12044_0_0j7
  · exact n12044_0_0j8
  · exact n12044_0_0j9
  · exact n12044_0_0j10
private theorem n12045_0_0j0 : SpanFeatureComponent (atomOwner ⟨12045,by decide⟩) 140 (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) (⟨99548017,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12045_0_0v (by simp) n12045_0_0t0
private theorem n12045_0_0j1 : SpanFeatureComponent (atomOwner ⟨12045,by decide⟩) 140 (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) (⟨99548017,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12045_0_0v (by simp) n12045_0_0t1
private theorem n12045_0_0j2 : SpanFeatureComponent (atomOwner ⟨12045,by decide⟩) 140 (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) (⟨99548017,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12045_0_0v (by simp) n12045_0_0t2
private theorem n12045_0_0j3 : SpanFeatureComponent (atomOwner ⟨12045,by decide⟩) 140 (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) (⟨99548017,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12045_0_0v (by simp) n12045_0_0t3
private theorem n12045_0_0j5 : SpanFeatureComponent (atomOwner ⟨12045,by decide⟩) 140 (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) (⟨99548017,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12045_0_0v (by simp) n12045_0_0t5
private theorem n12045_0_0j6 : SpanFeatureComponent (atomOwner ⟨12045,by decide⟩) 140 (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) (⟨99548017,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12045_0_0v (fun _ => activeSpan140) n12045_0_0t6
private theorem n12045_0_0j7 : SpanFeatureComponent (atomOwner ⟨12045,by decide⟩) 140 (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) (⟨99548017,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12045_0_0v (by simp) n12045_0_0t7
private theorem n12045_0_0j8 : SpanFeatureComponent (atomOwner ⟨12045,by decide⟩) 140 (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) (⟨99548017,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12045_0_0v (by simp) n12045_0_0t8
private theorem n12045_0_0j9 : SpanFeatureComponent (atomOwner ⟨12045,by decide⟩) 140 (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) (⟨99548017,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12045_0_0v (by simp) n12045_0_0t9
private theorem n12045_0_0j4 : SpanFeatureComponent (atomOwner ⟨12045,by decide⟩) 140 (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) (⟨99548017,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12045_valid endpointValue12046_valid endpointPass12045_4
private theorem n12045_0_0j10 : SpanFeatureComponent (atomOwner ⟨12045,by decide⟩) 140 (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) (⟨99548017,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12045_valid endpointValue12046_valid endpointPass12045_10
theorem atomReplay12045 : Numerics.SpanFeatureBounds (atomOwner ⟨12045,by decide⟩) (atomSpan ⟨12045,by decide⟩) (atomLeft ⟨12045,by decide⟩) (atomRight ⟨12045,by decide⟩) := by
  have hs : atomSpan ⟨12045,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12045,by decide⟩ = (⟨1179812599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12045,by decide⟩ = (⟨99548017,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12045_0_0j0
  · exact n12045_0_0j1
  · exact n12045_0_0j2
  · exact n12045_0_0j3
  · exact n12045_0_0j4
  · exact n12045_0_0j5
  · exact n12045_0_0j6
  · exact n12045_0_0j7
  · exact n12045_0_0j8
  · exact n12045_0_0j9
  · exact n12045_0_0j10
private theorem n12046_0_0j0 : SpanFeatureComponent (atomOwner ⟨12046,by decide⟩) 140 (⟨99548017,141557760,by decide,by decide⟩ : ℚ) (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12046_0_0v (by simp) n12046_0_0t0
private theorem n12046_0_0j1 : SpanFeatureComponent (atomOwner ⟨12046,by decide⟩) 140 (⟨99548017,141557760,by decide,by decide⟩ : ℚ) (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12046_0_0v (by simp) n12046_0_0t1
private theorem n12046_0_0j2 : SpanFeatureComponent (atomOwner ⟨12046,by decide⟩) 140 (⟨99548017,141557760,by decide,by decide⟩ : ℚ) (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12046_0_0v (by simp) n12046_0_0t2
private theorem n12046_0_0j3 : SpanFeatureComponent (atomOwner ⟨12046,by decide⟩) 140 (⟨99548017,141557760,by decide,by decide⟩ : ℚ) (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12046_0_0v (by simp) n12046_0_0t3
private theorem n12046_0_0j5 : SpanFeatureComponent (atomOwner ⟨12046,by decide⟩) 140 (⟨99548017,141557760,by decide,by decide⟩ : ℚ) (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12046_0_0v (by simp) n12046_0_0t5
private theorem n12046_0_0j6 : SpanFeatureComponent (atomOwner ⟨12046,by decide⟩) 140 (⟨99548017,141557760,by decide,by decide⟩ : ℚ) (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12046_0_0v (fun _ => activeSpan140) n12046_0_0t6
private theorem n12046_0_0j7 : SpanFeatureComponent (atomOwner ⟨12046,by decide⟩) 140 (⟨99548017,141557760,by decide,by decide⟩ : ℚ) (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12046_0_0v (by simp) n12046_0_0t7
private theorem n12046_0_0j8 : SpanFeatureComponent (atomOwner ⟨12046,by decide⟩) 140 (⟨99548017,141557760,by decide,by decide⟩ : ℚ) (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12046_0_0v (by simp) n12046_0_0t8
private theorem n12046_0_0j9 : SpanFeatureComponent (atomOwner ⟨12046,by decide⟩) 140 (⟨99548017,141557760,by decide,by decide⟩ : ℚ) (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12046_0_0v (by simp) n12046_0_0t9
private theorem n12046_0_0j4 : SpanFeatureComponent (atomOwner ⟨12046,by decide⟩) 140 (⟨99548017,141557760,by decide,by decide⟩ : ℚ) (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12046_valid endpointValue12047_valid endpointPass12046_4
private theorem n12046_0_0j10 : SpanFeatureComponent (atomOwner ⟨12046,by decide⟩) 140 (⟨99548017,141557760,by decide,by decide⟩ : ℚ) (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12046_valid endpointValue12047_valid endpointPass12046_10
theorem atomReplay12046 : Numerics.SpanFeatureBounds (atomOwner ⟨12046,by decide⟩) (atomSpan ⟨12046,by decide⟩) (atomLeft ⟨12046,by decide⟩) (atomRight ⟨12046,by decide⟩) := by
  have hs : atomSpan ⟨12046,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12046,by decide⟩ = (⟨99548017,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12046,by decide⟩ = (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12046_0_0j0
  · exact n12046_0_0j1
  · exact n12046_0_0j2
  · exact n12046_0_0j3
  · exact n12046_0_0j4
  · exact n12046_0_0j5
  · exact n12046_0_0j6
  · exact n12046_0_0j7
  · exact n12046_0_0j8
  · exact n12046_0_0j9
  · exact n12046_0_0j10
private theorem n12047_0_0j0 : SpanFeatureComponent (atomOwner ⟨12047,by decide⟩) 140 (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) (⟨5899299,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12047_0_0v (by simp) n12047_0_0t0
private theorem n12047_0_0j1 : SpanFeatureComponent (atomOwner ⟨12047,by decide⟩) 140 (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) (⟨5899299,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12047_0_0v (by simp) n12047_0_0t1
private theorem n12047_0_0j2 : SpanFeatureComponent (atomOwner ⟨12047,by decide⟩) 140 (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) (⟨5899299,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12047_0_0v (by simp) n12047_0_0t2
private theorem n12047_0_0j3 : SpanFeatureComponent (atomOwner ⟨12047,by decide⟩) 140 (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) (⟨5899299,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12047_0_0v (by simp) n12047_0_0t3
private theorem n12047_0_0j5 : SpanFeatureComponent (atomOwner ⟨12047,by decide⟩) 140 (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) (⟨5899299,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12047_0_0v (by simp) n12047_0_0t5
private theorem n12047_0_0j6 : SpanFeatureComponent (atomOwner ⟨12047,by decide⟩) 140 (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) (⟨5899299,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12047_0_0v (fun _ => activeSpan140) n12047_0_0t6
private theorem n12047_0_0j7 : SpanFeatureComponent (atomOwner ⟨12047,by decide⟩) 140 (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) (⟨5899299,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12047_0_0v (by simp) n12047_0_0t7
private theorem n12047_0_0j8 : SpanFeatureComponent (atomOwner ⟨12047,by decide⟩) 140 (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) (⟨5899299,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12047_0_0v (by simp) n12047_0_0t8
private theorem n12047_0_0j9 : SpanFeatureComponent (atomOwner ⟨12047,by decide⟩) 140 (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) (⟨5899299,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12047_0_0v (by simp) n12047_0_0t9
private theorem n12047_0_0j4 : SpanFeatureComponent (atomOwner ⟨12047,by decide⟩) 140 (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) (⟨5899299,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12047_valid endpointValue12048_valid endpointPass12047_4
private theorem n12047_0_0j10 : SpanFeatureComponent (atomOwner ⟨12047,by decide⟩) 140 (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) (⟨5899299,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12047_valid endpointValue12048_valid endpointPass12047_10
theorem atomReplay12047 : Numerics.SpanFeatureBounds (atomOwner ⟨12047,by decide⟩) (atomSpan ⟨12047,by decide⟩) (atomLeft ⟨12047,by decide⟩) (atomRight ⟨12047,by decide⟩) := by
  have hs : atomSpan ⟨12047,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12047,by decide⟩ = (⟨31855790251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12047,by decide⟩ = (⟨5899299,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12047_0_0j0
  · exact n12047_0_0j1
  · exact n12047_0_0j2
  · exact n12047_0_0j3
  · exact n12047_0_0j4
  · exact n12047_0_0j5
  · exact n12047_0_0j6
  · exact n12047_0_0j7
  · exact n12047_0_0j8
  · exact n12047_0_0j9
  · exact n12047_0_0j10
private theorem n12048_0_0j0 : SpanFeatureComponent (atomOwner ⟨12048,by decide⟩) 140 (⟨5899299,8388608,by decide,by decide⟩ : ℚ) (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12048_0_0v (by simp) n12048_0_0t0
private theorem n12048_0_0j1 : SpanFeatureComponent (atomOwner ⟨12048,by decide⟩) 140 (⟨5899299,8388608,by decide,by decide⟩ : ℚ) (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12048_0_0v (by simp) n12048_0_0t1
private theorem n12048_0_0j2 : SpanFeatureComponent (atomOwner ⟨12048,by decide⟩) 140 (⟨5899299,8388608,by decide,by decide⟩ : ℚ) (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12048_0_0v (by simp) n12048_0_0t2
private theorem n12048_0_0j3 : SpanFeatureComponent (atomOwner ⟨12048,by decide⟩) 140 (⟨5899299,8388608,by decide,by decide⟩ : ℚ) (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12048_0_0v (by simp) n12048_0_0t3
private theorem n12048_0_0j5 : SpanFeatureComponent (atomOwner ⟨12048,by decide⟩) 140 (⟨5899299,8388608,by decide,by decide⟩ : ℚ) (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12048_0_0v (by simp) n12048_0_0t5
private theorem n12048_0_0j6 : SpanFeatureComponent (atomOwner ⟨12048,by decide⟩) 140 (⟨5899299,8388608,by decide,by decide⟩ : ℚ) (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12048_0_0v (fun _ => activeSpan140) n12048_0_0t6
private theorem n12048_0_0j7 : SpanFeatureComponent (atomOwner ⟨12048,by decide⟩) 140 (⟨5899299,8388608,by decide,by decide⟩ : ℚ) (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12048_0_0v (by simp) n12048_0_0t7
private theorem n12048_0_0j8 : SpanFeatureComponent (atomOwner ⟨12048,by decide⟩) 140 (⟨5899299,8388608,by decide,by decide⟩ : ℚ) (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12048_0_0v (by simp) n12048_0_0t8
private theorem n12048_0_0j9 : SpanFeatureComponent (atomOwner ⟨12048,by decide⟩) 140 (⟨5899299,8388608,by decide,by decide⟩ : ℚ) (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12048_0_0v (by simp) n12048_0_0t9
private theorem n12048_0_0j4 : SpanFeatureComponent (atomOwner ⟨12048,by decide⟩) 140 (⟨5899299,8388608,by decide,by decide⟩ : ℚ) (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12048_valid endpointValue12049_valid endpointPass12048_4
private theorem n12048_0_0j10 : SpanFeatureComponent (atomOwner ⟨12048,by decide⟩) 140 (⟨5899299,8388608,by decide,by decide⟩ : ℚ) (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12048_valid endpointValue12049_valid endpointPass12048_10
theorem atomReplay12048 : Numerics.SpanFeatureBounds (atomOwner ⟨12048,by decide⟩) (atomSpan ⟨12048,by decide⟩) (atomLeft ⟨12048,by decide⟩) (atomRight ⟨12048,by decide⟩) := by
  have hs : atomSpan ⟨12048,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12048,by decide⟩ = (⟨5899299,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12048,by decide⟩ = (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12048_0_0j0
  · exact n12048_0_0j1
  · exact n12048_0_0j2
  · exact n12048_0_0j3
  · exact n12048_0_0j4
  · exact n12048_0_0j5
  · exact n12048_0_0j6
  · exact n12048_0_0j7
  · exact n12048_0_0j8
  · exact n12048_0_0j9
  · exact n12048_0_0j10
private theorem n12049_0_0j0 : SpanFeatureComponent (atomOwner ⟨12049,by decide⟩) 140 (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) (⟨7777603,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12049_0_0v (by simp) n12049_0_0t0
private theorem n12049_0_0j1 : SpanFeatureComponent (atomOwner ⟨12049,by decide⟩) 140 (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) (⟨7777603,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12049_0_0v (by simp) n12049_0_0t1
private theorem n12049_0_0j2 : SpanFeatureComponent (atomOwner ⟨12049,by decide⟩) 140 (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) (⟨7777603,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12049_0_0v (by simp) n12049_0_0t2
private theorem n12049_0_0j3 : SpanFeatureComponent (atomOwner ⟨12049,by decide⟩) 140 (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) (⟨7777603,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12049_0_0v (by simp) n12049_0_0t3
private theorem n12049_0_0j5 : SpanFeatureComponent (atomOwner ⟨12049,by decide⟩) 140 (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) (⟨7777603,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12049_0_0v (by simp) n12049_0_0t5
private theorem n12049_0_0j6 : SpanFeatureComponent (atomOwner ⟨12049,by decide⟩) 140 (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) (⟨7777603,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12049_0_0v (fun _ => activeSpan140) n12049_0_0t6
private theorem n12049_0_0j7 : SpanFeatureComponent (atomOwner ⟨12049,by decide⟩) 140 (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) (⟨7777603,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12049_0_0v (by simp) n12049_0_0t7
private theorem n12049_0_0j8 : SpanFeatureComponent (atomOwner ⟨12049,by decide⟩) 140 (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) (⟨7777603,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12049_0_0v (by simp) n12049_0_0t8
private theorem n12049_0_0j9 : SpanFeatureComponent (atomOwner ⟨12049,by decide⟩) 140 (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) (⟨7777603,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12049_0_0v (by simp) n12049_0_0t9
private theorem n12049_0_0j4 : SpanFeatureComponent (atomOwner ⟨12049,by decide⟩) 140 (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) (⟨7777603,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12049_valid endpointValue12050_valid endpointPass12049_4
private theorem n12049_0_0j10 : SpanFeatureComponent (atomOwner ⟨12049,by decide⟩) 140 (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) (⟨7777603,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12049_valid endpointValue12050_valid endpointPass12049_10
theorem atomReplay12049 : Numerics.SpanFeatureBounds (atomOwner ⟨12049,by decide⟩) (atomSpan ⟨12049,by decide⟩) (atomLeft ⟨12049,by decide⟩) (atomRight ⟨12049,by decide⟩) := by
  have hs : atomSpan ⟨12049,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12049,by decide⟩ = (⟨31856638481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12049,by decide⟩ = (⟨7777603,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12049_0_0j0
  · exact n12049_0_0j1
  · exact n12049_0_0j2
  · exact n12049_0_0j3
  · exact n12049_0_0j4
  · exact n12049_0_0j5
  · exact n12049_0_0j6
  · exact n12049_0_0j7
  · exact n12049_0_0j8
  · exact n12049_0_0j9
  · exact n12049_0_0j10
private theorem n12050_0_0j0 : SpanFeatureComponent (atomOwner ⟨12050,by decide⟩) 140 (⟨7777603,11059200,by decide,by decide⟩ : ℚ) (⟨235981369,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12050_0_0v (by simp) n12050_0_0t0
private theorem n12050_0_0j1 : SpanFeatureComponent (atomOwner ⟨12050,by decide⟩) 140 (⟨7777603,11059200,by decide,by decide⟩ : ℚ) (⟨235981369,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12050_0_0v (by simp) n12050_0_0t1
private theorem n12050_0_0j2 : SpanFeatureComponent (atomOwner ⟨12050,by decide⟩) 140 (⟨7777603,11059200,by decide,by decide⟩ : ℚ) (⟨235981369,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12050_0_0v (by simp) n12050_0_0t2
private theorem n12050_0_0j3 : SpanFeatureComponent (atomOwner ⟨12050,by decide⟩) 140 (⟨7777603,11059200,by decide,by decide⟩ : ℚ) (⟨235981369,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12050_0_0v (by simp) n12050_0_0t3
private theorem n12050_0_0j5 : SpanFeatureComponent (atomOwner ⟨12050,by decide⟩) 140 (⟨7777603,11059200,by decide,by decide⟩ : ℚ) (⟨235981369,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12050_0_0v (by simp) n12050_0_0t5
private theorem n12050_0_0j6 : SpanFeatureComponent (atomOwner ⟨12050,by decide⟩) 140 (⟨7777603,11059200,by decide,by decide⟩ : ℚ) (⟨235981369,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12050_0_0v (fun _ => activeSpan140) n12050_0_0t6
private theorem n12050_0_0j7 : SpanFeatureComponent (atomOwner ⟨12050,by decide⟩) 140 (⟨7777603,11059200,by decide,by decide⟩ : ℚ) (⟨235981369,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12050_0_0v (by simp) n12050_0_0t7
private theorem n12050_0_0j8 : SpanFeatureComponent (atomOwner ⟨12050,by decide⟩) 140 (⟨7777603,11059200,by decide,by decide⟩ : ℚ) (⟨235981369,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12050_0_0v (by simp) n12050_0_0t8
private theorem n12050_0_0j9 : SpanFeatureComponent (atomOwner ⟨12050,by decide⟩) 140 (⟨7777603,11059200,by decide,by decide⟩ : ℚ) (⟨235981369,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12050_0_0v (by simp) n12050_0_0t9
private theorem n12050_0_0j4 : SpanFeatureComponent (atomOwner ⟨12050,by decide⟩) 140 (⟨7777603,11059200,by decide,by decide⟩ : ℚ) (⟨235981369,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12050_valid endpointValue12051_valid endpointPass12050_4
private theorem n12050_0_0j10 : SpanFeatureComponent (atomOwner ⟨12050,by decide⟩) 140 (⟨7777603,11059200,by decide,by decide⟩ : ℚ) (⟨235981369,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12050_valid endpointValue12051_valid endpointPass12050_10
theorem atomReplay12050 : Numerics.SpanFeatureBounds (atomOwner ⟨12050,by decide⟩) (atomSpan ⟨12050,by decide⟩) (atomLeft ⟨12050,by decide⟩) (atomRight ⟨12050,by decide⟩) := by
  have hs : atomSpan ⟨12050,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12050,by decide⟩ = (⟨7777603,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12050,by decide⟩ = (⟨235981369,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12050_0_0j0
  · exact n12050_0_0j1
  · exact n12050_0_0j2
  · exact n12050_0_0j3
  · exact n12050_0_0j4
  · exact n12050_0_0j5
  · exact n12050_0_0j6
  · exact n12050_0_0j7
  · exact n12050_0_0j8
  · exact n12050_0_0j9
  · exact n12050_0_0j10
private theorem n12051_0_0j0 : SpanFeatureComponent (atomOwner ⟨12051,by decide⟩) 140 (⟨235981369,335544320,by decide,by decide⟩ : ℚ) (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12051_0_0v (by simp) n12051_0_0t0
private theorem n12051_0_0j1 : SpanFeatureComponent (atomOwner ⟨12051,by decide⟩) 140 (⟨235981369,335544320,by decide,by decide⟩ : ℚ) (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12051_0_0v (by simp) n12051_0_0t1
private theorem n12051_0_0j2 : SpanFeatureComponent (atomOwner ⟨12051,by decide⟩) 140 (⟨235981369,335544320,by decide,by decide⟩ : ℚ) (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12051_0_0v (by simp) n12051_0_0t2
private theorem n12051_0_0j3 : SpanFeatureComponent (atomOwner ⟨12051,by decide⟩) 140 (⟨235981369,335544320,by decide,by decide⟩ : ℚ) (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12051_0_0v (by simp) n12051_0_0t3
private theorem n12051_0_0j5 : SpanFeatureComponent (atomOwner ⟨12051,by decide⟩) 140 (⟨235981369,335544320,by decide,by decide⟩ : ℚ) (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12051_0_0v (by simp) n12051_0_0t5
private theorem n12051_0_0j6 : SpanFeatureComponent (atomOwner ⟨12051,by decide⟩) 140 (⟨235981369,335544320,by decide,by decide⟩ : ℚ) (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12051_0_0v (fun _ => activeSpan140) n12051_0_0t6
private theorem n12051_0_0j7 : SpanFeatureComponent (atomOwner ⟨12051,by decide⟩) 140 (⟨235981369,335544320,by decide,by decide⟩ : ℚ) (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12051_0_0v (by simp) n12051_0_0t7
private theorem n12051_0_0j8 : SpanFeatureComponent (atomOwner ⟨12051,by decide⟩) 140 (⟨235981369,335544320,by decide,by decide⟩ : ℚ) (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12051_0_0v (by simp) n12051_0_0t8
private theorem n12051_0_0j9 : SpanFeatureComponent (atomOwner ⟨12051,by decide⟩) 140 (⟨235981369,335544320,by decide,by decide⟩ : ℚ) (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12051_0_0v (by simp) n12051_0_0t9
private theorem n12051_0_0j4 : SpanFeatureComponent (atomOwner ⟨12051,by decide⟩) 140 (⟨235981369,335544320,by decide,by decide⟩ : ℚ) (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12051_valid endpointValue12052_valid endpointPass12051_4
private theorem n12051_0_0j10 : SpanFeatureComponent (atomOwner ⟨12051,by decide⟩) 140 (⟨235981369,335544320,by decide,by decide⟩ : ℚ) (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12051_valid endpointValue12052_valid endpointPass12051_10
theorem atomReplay12051 : Numerics.SpanFeatureBounds (atomOwner ⟨12051,by decide⟩) (atomSpan ⟨12051,by decide⟩) (atomLeft ⟨12051,by decide⟩) (atomRight ⟨12051,by decide⟩) := by
  have hs : atomSpan ⟨12051,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12051,by decide⟩ = (⟨235981369,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12051,by decide⟩ = (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12051_0_0j0
  · exact n12051_0_0j1
  · exact n12051_0_0j2
  · exact n12051_0_0j3
  · exact n12051_0_0j4
  · exact n12051_0_0j5
  · exact n12051_0_0j6
  · exact n12051_0_0j7
  · exact n12051_0_0j8
  · exact n12051_0_0j9
  · exact n12051_0_0j10
private theorem n12052_0_0j0 : SpanFeatureComponent (atomOwner ⟨12052,by decide⟩) 140 (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12052_0_0v (by simp) n12052_0_0t0
private theorem n12052_0_0j1 : SpanFeatureComponent (atomOwner ⟨12052,by decide⟩) 140 (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12052_0_0v (by simp) n12052_0_0t1
private theorem n12052_0_0j2 : SpanFeatureComponent (atomOwner ⟨12052,by decide⟩) 140 (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12052_0_0v (by simp) n12052_0_0t2
private theorem n12052_0_0j3 : SpanFeatureComponent (atomOwner ⟨12052,by decide⟩) 140 (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12052_0_0v (by simp) n12052_0_0t3
private theorem n12052_0_0j5 : SpanFeatureComponent (atomOwner ⟨12052,by decide⟩) 140 (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12052_0_0v (by simp) n12052_0_0t5
private theorem n12052_0_0j6 : SpanFeatureComponent (atomOwner ⟨12052,by decide⟩) 140 (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12052_0_0v (fun _ => activeSpan140) n12052_0_0t6
private theorem n12052_0_0j7 : SpanFeatureComponent (atomOwner ⟨12052,by decide⟩) 140 (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12052_0_0v (by simp) n12052_0_0t7
private theorem n12052_0_0j8 : SpanFeatureComponent (atomOwner ⟨12052,by decide⟩) 140 (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12052_0_0v (by simp) n12052_0_0t8
private theorem n12052_0_0j9 : SpanFeatureComponent (atomOwner ⟨12052,by decide⟩) 140 (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12052_0_0v (by simp) n12052_0_0t9
private theorem n12052_0_0j4 : SpanFeatureComponent (atomOwner ⟨12052,by decide⟩) 140 (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12052_valid endpointValue12053_valid endpointPass12052_4
private theorem n12052_0_0j10 : SpanFeatureComponent (atomOwner ⟨12052,by decide⟩) 140 (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12052_valid endpointValue12053_valid endpointPass12052_10
theorem atomReplay12052 : Numerics.SpanFeatureBounds (atomOwner ⟨12052,by decide⟩) (atomSpan ⟨12052,by decide⟩) (atomLeft ⟨12052,by decide⟩) (atomRight ⟨12052,by decide⟩) := by
  have hs : atomSpan ⟨12052,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12052,by decide⟩ = (⟨3982238407,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12052,by decide⟩ = (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12052_0_0j0
  · exact n12052_0_0j1
  · exact n12052_0_0j2
  · exact n12052_0_0j3
  · exact n12052_0_0j4
  · exact n12052_0_0j5
  · exact n12052_0_0j6
  · exact n12052_0_0j7
  · exact n12052_0_0j8
  · exact n12052_0_0j9
  · exact n12052_0_0j10
private theorem n12053_0_0j0 : SpanFeatureComponent (atomOwner ⟨12053,by decide⟩) 140 (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) (⟨18436777,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12053_0_0v (by simp) n12053_0_0t0
private theorem n12053_0_0j1 : SpanFeatureComponent (atomOwner ⟨12053,by decide⟩) 140 (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) (⟨18436777,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12053_0_0v (by simp) n12053_0_0t1
private theorem n12053_0_0j2 : SpanFeatureComponent (atomOwner ⟨12053,by decide⟩) 140 (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) (⟨18436777,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12053_0_0v (by simp) n12053_0_0t2
private theorem n12053_0_0j3 : SpanFeatureComponent (atomOwner ⟨12053,by decide⟩) 140 (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) (⟨18436777,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12053_0_0v (by simp) n12053_0_0t3
private theorem n12053_0_0j5 : SpanFeatureComponent (atomOwner ⟨12053,by decide⟩) 140 (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) (⟨18436777,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12053_0_0v (by simp) n12053_0_0t5
private theorem n12053_0_0j6 : SpanFeatureComponent (atomOwner ⟨12053,by decide⟩) 140 (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) (⟨18436777,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12053_0_0v (fun _ => activeSpan140) n12053_0_0t6
private theorem n12053_0_0j7 : SpanFeatureComponent (atomOwner ⟨12053,by decide⟩) 140 (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) (⟨18436777,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12053_0_0v (by simp) n12053_0_0t7
private theorem n12053_0_0j8 : SpanFeatureComponent (atomOwner ⟨12053,by decide⟩) 140 (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) (⟨18436777,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12053_0_0v (by simp) n12053_0_0t8
private theorem n12053_0_0j9 : SpanFeatureComponent (atomOwner ⟨12053,by decide⟩) 140 (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) (⟨18436777,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12053_0_0v (by simp) n12053_0_0t9
private theorem n12053_0_0j4 : SpanFeatureComponent (atomOwner ⟨12053,by decide⟩) 140 (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) (⟨18436777,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12053_valid endpointValue12054_valid endpointPass12053_4
private theorem n12053_0_0j10 : SpanFeatureComponent (atomOwner ⟨12053,by decide⟩) 140 (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) (⟨18436777,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12053_valid endpointValue12054_valid endpointPass12053_10
theorem atomReplay12053 : Numerics.SpanFeatureBounds (atomOwner ⟨12053,by decide⟩) (atomSpan ⟨12053,by decide⟩) (atomLeft ⟨12053,by decide⟩) (atomRight ⟨12053,by decide⟩) := by
  have hs : atomSpan ⟨12053,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12053,by decide⟩ = (⟨6371665841,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12053,by decide⟩ = (⟨18436777,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12053_0_0j0
  · exact n12053_0_0j1
  · exact n12053_0_0j2
  · exact n12053_0_0j3
  · exact n12053_0_0j4
  · exact n12053_0_0j5
  · exact n12053_0_0j6
  · exact n12053_0_0j7
  · exact n12053_0_0j8
  · exact n12053_0_0j9
  · exact n12053_0_0j10
private theorem n12054_0_0j0 : SpanFeatureComponent (atomOwner ⟨12054,by decide⟩) 140 (⟨18436777,26214400,by decide,by decide⟩ : ℚ) (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12054_0_0v (by simp) n12054_0_0t0
private theorem n12054_0_0j1 : SpanFeatureComponent (atomOwner ⟨12054,by decide⟩) 140 (⟨18436777,26214400,by decide,by decide⟩ : ℚ) (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12054_0_0v (by simp) n12054_0_0t1
private theorem n12054_0_0j2 : SpanFeatureComponent (atomOwner ⟨12054,by decide⟩) 140 (⟨18436777,26214400,by decide,by decide⟩ : ℚ) (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12054_0_0v (by simp) n12054_0_0t2
private theorem n12054_0_0j3 : SpanFeatureComponent (atomOwner ⟨12054,by decide⟩) 140 (⟨18436777,26214400,by decide,by decide⟩ : ℚ) (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12054_0_0v (by simp) n12054_0_0t3
private theorem n12054_0_0j5 : SpanFeatureComponent (atomOwner ⟨12054,by decide⟩) 140 (⟨18436777,26214400,by decide,by decide⟩ : ℚ) (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12054_0_0v (by simp) n12054_0_0t5
private theorem n12054_0_0j6 : SpanFeatureComponent (atomOwner ⟨12054,by decide⟩) 140 (⟨18436777,26214400,by decide,by decide⟩ : ℚ) (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12054_0_0v (fun _ => activeSpan140) n12054_0_0t6
private theorem n12054_0_0j7 : SpanFeatureComponent (atomOwner ⟨12054,by decide⟩) 140 (⟨18436777,26214400,by decide,by decide⟩ : ℚ) (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12054_0_0v (by simp) n12054_0_0t7
private theorem n12054_0_0j8 : SpanFeatureComponent (atomOwner ⟨12054,by decide⟩) 140 (⟨18436777,26214400,by decide,by decide⟩ : ℚ) (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12054_0_0v (by simp) n12054_0_0t8
private theorem n12054_0_0j9 : SpanFeatureComponent (atomOwner ⟨12054,by decide⟩) 140 (⟨18436777,26214400,by decide,by decide⟩ : ℚ) (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12054_0_0v (by simp) n12054_0_0t9
private theorem n12054_0_0j4 : SpanFeatureComponent (atomOwner ⟨12054,by decide⟩) 140 (⟨18436777,26214400,by decide,by decide⟩ : ℚ) (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12054_valid endpointValue12055_valid endpointPass12054_4
private theorem n12054_0_0j10 : SpanFeatureComponent (atomOwner ⟨12054,by decide⟩) 140 (⟨18436777,26214400,by decide,by decide⟩ : ℚ) (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12054_valid endpointValue12055_valid endpointPass12054_10
theorem atomReplay12054 : Numerics.SpanFeatureBounds (atomOwner ⟨12054,by decide⟩) (atomSpan ⟨12054,by decide⟩) (atomLeft ⟨12054,by decide⟩) (atomRight ⟨12054,by decide⟩) := by
  have hs : atomSpan ⟨12054,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12054,by decide⟩ = (⟨18436777,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12054,by decide⟩ = (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12054_0_0j0
  · exact n12054_0_0j1
  · exact n12054_0_0j2
  · exact n12054_0_0j3
  · exact n12054_0_0j4
  · exact n12054_0_0j5
  · exact n12054_0_0j6
  · exact n12054_0_0j7
  · exact n12054_0_0j8
  · exact n12054_0_0j9
  · exact n12054_0_0j10
private theorem n12055_0_0j0 : SpanFeatureComponent (atomOwner ⟨12055,by decide⟩) 140 (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12055_0_0v (by simp) n12055_0_0t0
private theorem n12055_0_0j1 : SpanFeatureComponent (atomOwner ⟨12055,by decide⟩) 140 (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12055_0_0v (by simp) n12055_0_0t1
private theorem n12055_0_0j2 : SpanFeatureComponent (atomOwner ⟨12055,by decide⟩) 140 (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12055_0_0v (by simp) n12055_0_0t2
private theorem n12055_0_0j3 : SpanFeatureComponent (atomOwner ⟨12055,by decide⟩) 140 (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12055_0_0v (by simp) n12055_0_0t3
private theorem n12055_0_0j5 : SpanFeatureComponent (atomOwner ⟨12055,by decide⟩) 140 (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12055_0_0v (by simp) n12055_0_0t5
private theorem n12055_0_0j6 : SpanFeatureComponent (atomOwner ⟨12055,by decide⟩) 140 (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12055_0_0v (fun _ => activeSpan140) n12055_0_0t6
private theorem n12055_0_0j7 : SpanFeatureComponent (atomOwner ⟨12055,by decide⟩) 140 (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12055_0_0v (by simp) n12055_0_0t7
private theorem n12055_0_0j8 : SpanFeatureComponent (atomOwner ⟨12055,by decide⟩) 140 (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12055_0_0v (by simp) n12055_0_0t8
private theorem n12055_0_0j9 : SpanFeatureComponent (atomOwner ⟨12055,by decide⟩) 140 (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12055_0_0v (by simp) n12055_0_0t9
private theorem n12055_0_0j4 : SpanFeatureComponent (atomOwner ⟨12055,by decide⟩) 140 (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12055_valid endpointValue12056_valid endpointPass12055_4
private theorem n12055_0_0j10 : SpanFeatureComponent (atomOwner ⟨12055,by decide⟩) 140 (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12055_valid endpointValue12056_valid endpointPass12055_10
theorem atomReplay12055 : Numerics.SpanFeatureBounds (atomOwner ⟨12055,by decide⟩) (atomSpan ⟨12055,by decide⟩) (atomLeft ⟨12055,by decide⟩) (atomRight ⟨12055,by decide⟩) := by
  have hs : atomSpan ⟨12055,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12055,by decide⟩ = (⟨31859171603,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12055,by decide⟩ = (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12055_0_0j0
  · exact n12055_0_0j1
  · exact n12055_0_0j2
  · exact n12055_0_0j3
  · exact n12055_0_0j4
  · exact n12055_0_0j5
  · exact n12055_0_0j6
  · exact n12055_0_0j7
  · exact n12055_0_0j8
  · exact n12055_0_0j9
  · exact n12055_0_0j10
private theorem n12056_0_0j0 : SpanFeatureComponent (atomOwner ⟨12056,by decide⟩) 140 (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12056_0_0v (by simp) n12056_0_0t0
private theorem n12056_0_0j1 : SpanFeatureComponent (atomOwner ⟨12056,by decide⟩) 140 (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12056_0_0v (by simp) n12056_0_0t1
private theorem n12056_0_0j2 : SpanFeatureComponent (atomOwner ⟨12056,by decide⟩) 140 (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12056_0_0v (by simp) n12056_0_0t2
private theorem n12056_0_0j3 : SpanFeatureComponent (atomOwner ⟨12056,by decide⟩) 140 (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12056_0_0v (by simp) n12056_0_0t3
private theorem n12056_0_0j5 : SpanFeatureComponent (atomOwner ⟨12056,by decide⟩) 140 (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12056_0_0v (by simp) n12056_0_0t5
private theorem n12056_0_0j6 : SpanFeatureComponent (atomOwner ⟨12056,by decide⟩) 140 (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12056_0_0v (fun _ => activeSpan140) n12056_0_0t6
private theorem n12056_0_0j7 : SpanFeatureComponent (atomOwner ⟨12056,by decide⟩) 140 (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12056_0_0v (by simp) n12056_0_0t7
private theorem n12056_0_0j8 : SpanFeatureComponent (atomOwner ⟨12056,by decide⟩) 140 (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12056_0_0v (by simp) n12056_0_0t8
private theorem n12056_0_0j9 : SpanFeatureComponent (atomOwner ⟨12056,by decide⟩) 140 (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12056_0_0v (by simp) n12056_0_0t9
private theorem n12056_0_0j4 : SpanFeatureComponent (atomOwner ⟨12056,by decide⟩) 140 (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12056_valid endpointValue12057_valid endpointPass12056_4
private theorem n12056_0_0j10 : SpanFeatureComponent (atomOwner ⟨12056,by decide⟩) 140 (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12056_valid endpointValue12057_valid endpointPass12056_10
theorem atomReplay12056 : Numerics.SpanFeatureBounds (atomOwner ⟨12056,by decide⟩) (atomSpan ⟨12056,by decide⟩) (atomLeft ⟨12056,by decide⟩) (atomRight ⟨12056,by decide⟩) := by
  have hs : atomSpan ⟨12056,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12056,by decide⟩ = (⟨796489801,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12056,by decide⟩ = (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12056_0_0j0
  · exact n12056_0_0j1
  · exact n12056_0_0j2
  · exact n12056_0_0j3
  · exact n12056_0_0j4
  · exact n12056_0_0j5
  · exact n12056_0_0j6
  · exact n12056_0_0j7
  · exact n12056_0_0j8
  · exact n12056_0_0j9
  · exact n12056_0_0j10
private theorem n12057_0_0j0 : SpanFeatureComponent (atomOwner ⟨12057,by decide⟩) 140 (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) (⟨12445481,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12057_0_0v (by simp) n12057_0_0t0
private theorem n12057_0_0j1 : SpanFeatureComponent (atomOwner ⟨12057,by decide⟩) 140 (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) (⟨12445481,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12057_0_0v (by simp) n12057_0_0t1
private theorem n12057_0_0j2 : SpanFeatureComponent (atomOwner ⟨12057,by decide⟩) 140 (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) (⟨12445481,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12057_0_0v (by simp) n12057_0_0t2
private theorem n12057_0_0j3 : SpanFeatureComponent (atomOwner ⟨12057,by decide⟩) 140 (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) (⟨12445481,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12057_0_0v (by simp) n12057_0_0t3
private theorem n12057_0_0j5 : SpanFeatureComponent (atomOwner ⟨12057,by decide⟩) 140 (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) (⟨12445481,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12057_0_0v (by simp) n12057_0_0t5
private theorem n12057_0_0j6 : SpanFeatureComponent (atomOwner ⟨12057,by decide⟩) 140 (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) (⟨12445481,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12057_0_0v (fun _ => activeSpan140) n12057_0_0t6
private theorem n12057_0_0j7 : SpanFeatureComponent (atomOwner ⟨12057,by decide⟩) 140 (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) (⟨12445481,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12057_0_0v (by simp) n12057_0_0t7
private theorem n12057_0_0j8 : SpanFeatureComponent (atomOwner ⟨12057,by decide⟩) 140 (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) (⟨12445481,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12057_0_0v (by simp) n12057_0_0t8
private theorem n12057_0_0j9 : SpanFeatureComponent (atomOwner ⟨12057,by decide⟩) 140 (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) (⟨12445481,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12057_0_0v (by simp) n12057_0_0t9
private theorem n12057_0_0j4 : SpanFeatureComponent (atomOwner ⟨12057,by decide⟩) 140 (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) (⟨12445481,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12057_valid endpointValue12058_valid endpointPass12057_4
private theorem n12057_0_0j10 : SpanFeatureComponent (atomOwner ⟨12057,by decide⟩) 140 (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) (⟨12445481,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12057_valid endpointValue12058_valid endpointPass12057_10
theorem atomReplay12057 : Numerics.SpanFeatureBounds (atomOwner ⟨12057,by decide⟩) (atomSpan ⟨12057,by decide⟩) (atomLeft ⟨12057,by decide⟩) (atomRight ⟨12057,by decide⟩) := by
  have hs : atomSpan ⟨12057,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12057,by decide⟩ = (⟨1180000443,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12057,by decide⟩ = (⟨12445481,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12057_0_0j0
  · exact n12057_0_0j1
  · exact n12057_0_0j2
  · exact n12057_0_0j3
  · exact n12057_0_0j4
  · exact n12057_0_0j5
  · exact n12057_0_0j6
  · exact n12057_0_0j7
  · exact n12057_0_0j8
  · exact n12057_0_0j9
  · exact n12057_0_0j10
private theorem n12058_0_0j0 : SpanFeatureComponent (atomOwner ⟨12058,by decide⟩) 140 (⟨12445481,17694720,by decide,by decide⟩ : ℚ) (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12058_0_0v (by simp) n12058_0_0t0
private theorem n12058_0_0j1 : SpanFeatureComponent (atomOwner ⟨12058,by decide⟩) 140 (⟨12445481,17694720,by decide,by decide⟩ : ℚ) (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12058_0_0v (by simp) n12058_0_0t1
private theorem n12058_0_0j2 : SpanFeatureComponent (atomOwner ⟨12058,by decide⟩) 140 (⟨12445481,17694720,by decide,by decide⟩ : ℚ) (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12058_0_0v (by simp) n12058_0_0t2
private theorem n12058_0_0j3 : SpanFeatureComponent (atomOwner ⟨12058,by decide⟩) 140 (⟨12445481,17694720,by decide,by decide⟩ : ℚ) (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12058_0_0v (by simp) n12058_0_0t3
private theorem n12058_0_0j5 : SpanFeatureComponent (atomOwner ⟨12058,by decide⟩) 140 (⟨12445481,17694720,by decide,by decide⟩ : ℚ) (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12058_0_0v (by simp) n12058_0_0t5
private theorem n12058_0_0j6 : SpanFeatureComponent (atomOwner ⟨12058,by decide⟩) 140 (⟨12445481,17694720,by decide,by decide⟩ : ℚ) (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12058_0_0v (fun _ => activeSpan140) n12058_0_0t6
private theorem n12058_0_0j7 : SpanFeatureComponent (atomOwner ⟨12058,by decide⟩) 140 (⟨12445481,17694720,by decide,by decide⟩ : ℚ) (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12058_0_0v (by simp) n12058_0_0t7
private theorem n12058_0_0j8 : SpanFeatureComponent (atomOwner ⟨12058,by decide⟩) 140 (⟨12445481,17694720,by decide,by decide⟩ : ℚ) (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12058_0_0v (by simp) n12058_0_0t8
private theorem n12058_0_0j9 : SpanFeatureComponent (atomOwner ⟨12058,by decide⟩) 140 (⟨12445481,17694720,by decide,by decide⟩ : ℚ) (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12058_0_0v (by simp) n12058_0_0t9
private theorem n12058_0_0j4 : SpanFeatureComponent (atomOwner ⟨12058,by decide⟩) 140 (⟨12445481,17694720,by decide,by decide⟩ : ℚ) (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12058_valid endpointValue12059_valid endpointPass12058_4
private theorem n12058_0_0j10 : SpanFeatureComponent (atomOwner ⟨12058,by decide⟩) 140 (⟨12445481,17694720,by decide,by decide⟩ : ℚ) (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12058_valid endpointValue12059_valid endpointPass12058_10
theorem atomReplay12058 : Numerics.SpanFeatureBounds (atomOwner ⟨12058,by decide⟩) (atomSpan ⟨12058,by decide⟩) (atomLeft ⟨12058,by decide⟩) (atomRight ⟨12058,by decide⟩) := by
  have hs : atomSpan ⟨12058,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12058,by decide⟩ = (⟨12445481,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12058,by decide⟩ = (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12058_0_0j0
  · exact n12058_0_0j1
  · exact n12058_0_0j2
  · exact n12058_0_0j3
  · exact n12058_0_0j4
  · exact n12058_0_0j5
  · exact n12058_0_0j6
  · exact n12058_0_0j7
  · exact n12058_0_0j8
  · exact n12058_0_0j9
  · exact n12058_0_0j10
private theorem n12059_0_0j0 : SpanFeatureComponent (atomOwner ⟨12059,by decide⟩) 140 (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) (⟨147505873,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12059_0_0v (by simp) n12059_0_0t0
private theorem n12059_0_0j1 : SpanFeatureComponent (atomOwner ⟨12059,by decide⟩) 140 (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) (⟨147505873,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12059_0_0v (by simp) n12059_0_0t1
private theorem n12059_0_0j2 : SpanFeatureComponent (atomOwner ⟨12059,by decide⟩) 140 (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) (⟨147505873,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12059_0_0v (by simp) n12059_0_0t2
private theorem n12059_0_0j3 : SpanFeatureComponent (atomOwner ⟨12059,by decide⟩) 140 (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) (⟨147505873,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12059_0_0v (by simp) n12059_0_0t3
private theorem n12059_0_0j5 : SpanFeatureComponent (atomOwner ⟨12059,by decide⟩) 140 (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) (⟨147505873,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12059_0_0v (by simp) n12059_0_0t5
private theorem n12059_0_0j6 : SpanFeatureComponent (atomOwner ⟨12059,by decide⟩) 140 (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) (⟨147505873,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12059_0_0v (fun _ => activeSpan140) n12059_0_0t6
private theorem n12059_0_0j7 : SpanFeatureComponent (atomOwner ⟨12059,by decide⟩) 140 (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) (⟨147505873,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12059_0_0v (by simp) n12059_0_0t7
private theorem n12059_0_0j8 : SpanFeatureComponent (atomOwner ⟨12059,by decide⟩) 140 (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) (⟨147505873,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12059_0_0v (by simp) n12059_0_0t8
private theorem n12059_0_0j9 : SpanFeatureComponent (atomOwner ⟨12059,by decide⟩) 140 (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) (⟨147505873,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12059_0_0v (by simp) n12059_0_0t9
private theorem n12059_0_0j4 : SpanFeatureComponent (atomOwner ⟨12059,by decide⟩) 140 (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) (⟨147505873,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12059_valid endpointValue12060_valid endpointPass12059_4
private theorem n12059_0_0j10 : SpanFeatureComponent (atomOwner ⟨12059,by decide⟩) 140 (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) (⟨147505873,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12059_valid endpointValue12060_valid endpointPass12059_10
theorem atomReplay12059 : Numerics.SpanFeatureBounds (atomOwner ⟨12059,by decide⟩) (atomSpan ⟨12059,by decide⟩) (atomLeft ⟨12059,by decide⟩) (atomRight ⟨12059,by decide⟩) := by
  have hs : atomSpan ⟨12059,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12059,by decide⟩ = (⟨31860850231,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12059,by decide⟩ = (⟨147505873,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12059_0_0j0
  · exact n12059_0_0j1
  · exact n12059_0_0j2
  · exact n12059_0_0j3
  · exact n12059_0_0j4
  · exact n12059_0_0j5
  · exact n12059_0_0j6
  · exact n12059_0_0j7
  · exact n12059_0_0j8
  · exact n12059_0_0j9
  · exact n12059_0_0j10
private theorem n12060_0_0j0 : SpanFeatureComponent (atomOwner ⟨12060,by decide⟩) 140 (⟨147505873,209715200,by decide,by decide⟩ : ℚ) (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12060_0_0v (by simp) n12060_0_0t0
private theorem n12060_0_0j1 : SpanFeatureComponent (atomOwner ⟨12060,by decide⟩) 140 (⟨147505873,209715200,by decide,by decide⟩ : ℚ) (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12060_0_0v (by simp) n12060_0_0t1
private theorem n12060_0_0j2 : SpanFeatureComponent (atomOwner ⟨12060,by decide⟩) 140 (⟨147505873,209715200,by decide,by decide⟩ : ℚ) (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12060_0_0v (by simp) n12060_0_0t2
private theorem n12060_0_0j3 : SpanFeatureComponent (atomOwner ⟨12060,by decide⟩) 140 (⟨147505873,209715200,by decide,by decide⟩ : ℚ) (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12060_0_0v (by simp) n12060_0_0t3
private theorem n12060_0_0j5 : SpanFeatureComponent (atomOwner ⟨12060,by decide⟩) 140 (⟨147505873,209715200,by decide,by decide⟩ : ℚ) (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12060_0_0v (by simp) n12060_0_0t5
private theorem n12060_0_0j6 : SpanFeatureComponent (atomOwner ⟨12060,by decide⟩) 140 (⟨147505873,209715200,by decide,by decide⟩ : ℚ) (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12060_0_0v (fun _ => activeSpan140) n12060_0_0t6
private theorem n12060_0_0j7 : SpanFeatureComponent (atomOwner ⟨12060,by decide⟩) 140 (⟨147505873,209715200,by decide,by decide⟩ : ℚ) (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12060_0_0v (by simp) n12060_0_0t7
private theorem n12060_0_0j8 : SpanFeatureComponent (atomOwner ⟨12060,by decide⟩) 140 (⟨147505873,209715200,by decide,by decide⟩ : ℚ) (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12060_0_0v (by simp) n12060_0_0t8
private theorem n12060_0_0j9 : SpanFeatureComponent (atomOwner ⟨12060,by decide⟩) 140 (⟨147505873,209715200,by decide,by decide⟩ : ℚ) (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12060_0_0v (by simp) n12060_0_0t9
private theorem n12060_0_0j4 : SpanFeatureComponent (atomOwner ⟨12060,by decide⟩) 140 (⟨147505873,209715200,by decide,by decide⟩ : ℚ) (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12060_valid endpointValue12061_valid endpointPass12060_4
private theorem n12060_0_0j10 : SpanFeatureComponent (atomOwner ⟨12060,by decide⟩) 140 (⟨147505873,209715200,by decide,by decide⟩ : ℚ) (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12060_valid endpointValue12061_valid endpointPass12060_10
theorem atomReplay12060 : Numerics.SpanFeatureBounds (atomOwner ⟨12060,by decide⟩) (atomSpan ⟨12060,by decide⟩) (atomLeft ⟨12060,by decide⟩) (atomRight ⟨12060,by decide⟩) := by
  have hs : atomSpan ⟨12060,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12060,by decide⟩ = (⟨147505873,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12060,by decide⟩ = (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12060_0_0j0
  · exact n12060_0_0j1
  · exact n12060_0_0j2
  · exact n12060_0_0j3
  · exact n12060_0_0j4
  · exact n12060_0_0j5
  · exact n12060_0_0j6
  · exact n12060_0_0j7
  · exact n12060_0_0j8
  · exact n12060_0_0j9
  · exact n12060_0_0j10
private theorem n12061_0_0j0 : SpanFeatureComponent (atomOwner ⟨12061,by decide⟩) 140 (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) (⟨497845369,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12061_0_0v (by simp) n12061_0_0t0
private theorem n12061_0_0j1 : SpanFeatureComponent (atomOwner ⟨12061,by decide⟩) 140 (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) (⟨497845369,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12061_0_0v (by simp) n12061_0_0t1
private theorem n12061_0_0j2 : SpanFeatureComponent (atomOwner ⟨12061,by decide⟩) 140 (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) (⟨497845369,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12061_0_0v (by simp) n12061_0_0t2
private theorem n12061_0_0j3 : SpanFeatureComponent (atomOwner ⟨12061,by decide⟩) 140 (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) (⟨497845369,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12061_0_0v (by simp) n12061_0_0t3
private theorem n12061_0_0j5 : SpanFeatureComponent (atomOwner ⟨12061,by decide⟩) 140 (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) (⟨497845369,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12061_0_0v (by simp) n12061_0_0t5
private theorem n12061_0_0j6 : SpanFeatureComponent (atomOwner ⟨12061,by decide⟩) 140 (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) (⟨497845369,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12061_0_0v (fun _ => activeSpan140) n12061_0_0t6
private theorem n12061_0_0j7 : SpanFeatureComponent (atomOwner ⟨12061,by decide⟩) 140 (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) (⟨497845369,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12061_0_0v (by simp) n12061_0_0t7
private theorem n12061_0_0j8 : SpanFeatureComponent (atomOwner ⟨12061,by decide⟩) 140 (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) (⟨497845369,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12061_0_0v (by simp) n12061_0_0t8
private theorem n12061_0_0j9 : SpanFeatureComponent (atomOwner ⟨12061,by decide⟩) 140 (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) (⟨497845369,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12061_0_0v (by simp) n12061_0_0t9
private theorem n12061_0_0j4 : SpanFeatureComponent (atomOwner ⟨12061,by decide⟩) 140 (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) (⟨497845369,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12061_valid endpointValue12062_valid endpointPass12061_4
private theorem n12061_0_0j10 : SpanFeatureComponent (atomOwner ⟨12061,by decide⟩) 140 (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) (⟨497845369,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12061_valid endpointValue12062_valid endpointPass12061_10
theorem atomReplay12061 : Numerics.SpanFeatureBounds (atomOwner ⟨12061,by decide⟩) (atomSpan ⟨12061,by decide⟩) (atomLeft ⟨12061,by decide⟩) (atomRight ⟨12061,by decide⟩) := by
  have hs : atomSpan ⟨12061,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12061,by decide⟩ = (⟨6372337273,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12061,by decide⟩ = (⟨497845369,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12061_0_0j0
  · exact n12061_0_0j1
  · exact n12061_0_0j2
  · exact n12061_0_0j3
  · exact n12061_0_0j4
  · exact n12061_0_0j5
  · exact n12061_0_0j6
  · exact n12061_0_0j7
  · exact n12061_0_0j8
  · exact n12061_0_0j9
  · exact n12061_0_0j10
private theorem n12062_0_0j0 : SpanFeatureComponent (atomOwner ⟨12062,by decide⟩) 140 (⟨497845369,707788800,by decide,by decide⟩ : ℚ) (⟨236018669,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12062_0_0v (by simp) n12062_0_0t0
private theorem n12062_0_0j1 : SpanFeatureComponent (atomOwner ⟨12062,by decide⟩) 140 (⟨497845369,707788800,by decide,by decide⟩ : ℚ) (⟨236018669,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12062_0_0v (by simp) n12062_0_0t1
private theorem n12062_0_0j2 : SpanFeatureComponent (atomOwner ⟨12062,by decide⟩) 140 (⟨497845369,707788800,by decide,by decide⟩ : ℚ) (⟨236018669,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12062_0_0v (by simp) n12062_0_0t2
private theorem n12062_0_0j3 : SpanFeatureComponent (atomOwner ⟨12062,by decide⟩) 140 (⟨497845369,707788800,by decide,by decide⟩ : ℚ) (⟨236018669,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12062_0_0v (by simp) n12062_0_0t3
private theorem n12062_0_0j5 : SpanFeatureComponent (atomOwner ⟨12062,by decide⟩) 140 (⟨497845369,707788800,by decide,by decide⟩ : ℚ) (⟨236018669,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12062_0_0v (by simp) n12062_0_0t5
private theorem n12062_0_0j6 : SpanFeatureComponent (atomOwner ⟨12062,by decide⟩) 140 (⟨497845369,707788800,by decide,by decide⟩ : ℚ) (⟨236018669,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12062_0_0v (fun _ => activeSpan140) n12062_0_0t6
private theorem n12062_0_0j7 : SpanFeatureComponent (atomOwner ⟨12062,by decide⟩) 140 (⟨497845369,707788800,by decide,by decide⟩ : ℚ) (⟨236018669,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12062_0_0v (by simp) n12062_0_0t7
private theorem n12062_0_0j8 : SpanFeatureComponent (atomOwner ⟨12062,by decide⟩) 140 (⟨497845369,707788800,by decide,by decide⟩ : ℚ) (⟨236018669,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12062_0_0v (by simp) n12062_0_0t8
private theorem n12062_0_0j9 : SpanFeatureComponent (atomOwner ⟨12062,by decide⟩) 140 (⟨497845369,707788800,by decide,by decide⟩ : ℚ) (⟨236018669,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12062_0_0v (by simp) n12062_0_0t9
private theorem n12062_0_0j4 : SpanFeatureComponent (atomOwner ⟨12062,by decide⟩) 140 (⟨497845369,707788800,by decide,by decide⟩ : ℚ) (⟨236018669,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12062_valid endpointValue12063_valid endpointPass12062_4
private theorem n12062_0_0j10 : SpanFeatureComponent (atomOwner ⟨12062,by decide⟩) 140 (⟨497845369,707788800,by decide,by decide⟩ : ℚ) (⟨236018669,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12062_valid endpointValue12063_valid endpointPass12062_10
theorem atomReplay12062 : Numerics.SpanFeatureBounds (atomOwner ⟨12062,by decide⟩) (atomSpan ⟨12062,by decide⟩) (atomLeft ⟨12062,by decide⟩) (atomRight ⟨12062,by decide⟩) := by
  have hs : atomSpan ⟨12062,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12062,by decide⟩ = (⟨497845369,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12062,by decide⟩ = (⟨236018669,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12062_0_0j0
  · exact n12062_0_0j1
  · exact n12062_0_0j2
  · exact n12062_0_0j3
  · exact n12062_0_0j4
  · exact n12062_0_0j5
  · exact n12062_0_0j6
  · exact n12062_0_0j7
  · exact n12062_0_0j8
  · exact n12062_0_0j9
  · exact n12062_0_0j10
private theorem n12063_0_0j0 : SpanFeatureComponent (atomOwner ⟨12063,by decide⟩) 140 (⟨236018669,335544320,by decide,by decide⟩ : ℚ) (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12063_0_0v (by simp) n12063_0_0t0
private theorem n12063_0_0j1 : SpanFeatureComponent (atomOwner ⟨12063,by decide⟩) 140 (⟨236018669,335544320,by decide,by decide⟩ : ℚ) (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12063_0_0v (by simp) n12063_0_0t1
private theorem n12063_0_0j2 : SpanFeatureComponent (atomOwner ⟨12063,by decide⟩) 140 (⟨236018669,335544320,by decide,by decide⟩ : ℚ) (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12063_0_0v (by simp) n12063_0_0t2
private theorem n12063_0_0j3 : SpanFeatureComponent (atomOwner ⟨12063,by decide⟩) 140 (⟨236018669,335544320,by decide,by decide⟩ : ℚ) (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12063_0_0v (by simp) n12063_0_0t3
private theorem n12063_0_0j5 : SpanFeatureComponent (atomOwner ⟨12063,by decide⟩) 140 (⟨236018669,335544320,by decide,by decide⟩ : ℚ) (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12063_0_0v (by simp) n12063_0_0t5
private theorem n12063_0_0j6 : SpanFeatureComponent (atomOwner ⟨12063,by decide⟩) 140 (⟨236018669,335544320,by decide,by decide⟩ : ℚ) (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12063_0_0v (fun _ => activeSpan140) n12063_0_0t6
private theorem n12063_0_0j7 : SpanFeatureComponent (atomOwner ⟨12063,by decide⟩) 140 (⟨236018669,335544320,by decide,by decide⟩ : ℚ) (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12063_0_0v (by simp) n12063_0_0t7
private theorem n12063_0_0j8 : SpanFeatureComponent (atomOwner ⟨12063,by decide⟩) 140 (⟨236018669,335544320,by decide,by decide⟩ : ℚ) (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12063_0_0v (by simp) n12063_0_0t8
private theorem n12063_0_0j9 : SpanFeatureComponent (atomOwner ⟨12063,by decide⟩) 140 (⟨236018669,335544320,by decide,by decide⟩ : ℚ) (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12063_0_0v (by simp) n12063_0_0t9
private theorem n12063_0_0j4 : SpanFeatureComponent (atomOwner ⟨12063,by decide⟩) 140 (⟨236018669,335544320,by decide,by decide⟩ : ℚ) (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12063_valid endpointValue12064_valid endpointPass12063_4
private theorem n12063_0_0j10 : SpanFeatureComponent (atomOwner ⟨12063,by decide⟩) 140 (⟨236018669,335544320,by decide,by decide⟩ : ℚ) (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12063_valid endpointValue12064_valid endpointPass12063_10
theorem atomReplay12063 : Numerics.SpanFeatureBounds (atomOwner ⟨12063,by decide⟩) (atomSpan ⟨12063,by decide⟩) (atomLeft ⟨12063,by decide⟩) (atomRight ⟨12063,by decide⟩) := by
  have hs : atomSpan ⟨12063,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12063,by decide⟩ = (⟨236018669,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12063,by decide⟩ = (⟨3982867057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12063_0_0j0
  · exact n12063_0_0j1
  · exact n12063_0_0j2
  · exact n12063_0_0j3
  · exact n12063_0_0j4
  · exact n12063_0_0j5
  · exact n12063_0_0j6
  · exact n12063_0_0j7
  · exact n12063_0_0j8
  · exact n12063_0_0j9
  · exact n12063_0_0j10

theorem replayPart376 : CoversIndices AtomReplayed 12032 12064 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12032 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12032
  · intro h
    exact atomReplay12033
  · intro h
    exact atomReplay12034
  · intro h
    exact atomReplay12035
  · intro h
    exact atomReplay12036
  · intro h
    exact atomReplay12037
  · intro h
    exact atomReplay12038
  · intro h
    exact atomReplay12039
  · intro h
    exact atomReplay12040
  · intro h
    exact atomReplay12041
  · intro h
    exact atomReplay12042
  · intro h
    exact atomReplay12043
  · intro h
    exact atomReplay12044
  · intro h
    exact atomReplay12045
  · intro h
    exact atomReplay12046
  · intro h
    exact atomReplay12047
  · intro h
    exact atomReplay12048
  · intro h
    exact atomReplay12049
  · intro h
    exact atomReplay12050
  · intro h
    exact atomReplay12051
  · intro h
    exact atomReplay12052
  · intro h
    exact atomReplay12053
  · intro h
    exact atomReplay12054
  · intro h
    exact atomReplay12055
  · intro h
    exact atomReplay12056
  · intro h
    exact atomReplay12057
  · intro h
    exact atomReplay12058
  · intro h
    exact atomReplay12059
  · intro h
    exact atomReplay12060
  · intro h
    exact atomReplay12061
  · intro h
    exact atomReplay12062
  · intro h
    exact atomReplay12063
end Frankl.CertificateFeature
