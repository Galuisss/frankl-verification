import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part016
import Frankl.CertificateFeatureReplay.Part014
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part001
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n512_0_0j0 : SpanFeatureComponent (atomOwner ⟨512,by decide⟩) 1 (⟨62677,11059200,by decide,by decide⟩ : ℚ) (⟨506377,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n512_0_0v (by simp) n512_0_0t0
private theorem n512_0_0j1 : SpanFeatureComponent (atomOwner ⟨512,by decide⟩) 1 (⟨62677,11059200,by decide,by decide⟩ : ℚ) (⟨506377,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n512_0_0v (by simp) n512_0_0t1
private theorem n512_0_0j2 : SpanFeatureComponent (atomOwner ⟨512,by decide⟩) 1 (⟨62677,11059200,by decide,by decide⟩ : ℚ) (⟨506377,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n512_0_0v (by simp) n512_0_0t2
private theorem n512_0_0j3 : SpanFeatureComponent (atomOwner ⟨512,by decide⟩) 1 (⟨62677,11059200,by decide,by decide⟩ : ℚ) (⟨506377,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n512_0_0v (by simp) n512_0_0t3
private theorem n512_0_0j5 : SpanFeatureComponent (atomOwner ⟨512,by decide⟩) 1 (⟨62677,11059200,by decide,by decide⟩ : ℚ) (⟨506377,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n512_0_0v (by simp) n512_0_0t5
private theorem n512_0_0j6 : SpanFeatureComponent (atomOwner ⟨512,by decide⟩) 1 (⟨62677,11059200,by decide,by decide⟩ : ℚ) (⟨506377,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n512_0_0v (fun _ => activeSpan1) n512_0_0t6
private theorem n512_0_0j7 : SpanFeatureComponent (atomOwner ⟨512,by decide⟩) 1 (⟨62677,11059200,by decide,by decide⟩ : ℚ) (⟨506377,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n512_0_0v (by simp) n512_0_0t7
private theorem n512_0_0j8 : SpanFeatureComponent (atomOwner ⟨512,by decide⟩) 1 (⟨62677,11059200,by decide,by decide⟩ : ℚ) (⟨506377,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n512_0_0v (by simp) n512_0_0t8
private theorem n512_0_0j9 : SpanFeatureComponent (atomOwner ⟨512,by decide⟩) 1 (⟨62677,11059200,by decide,by decide⟩ : ℚ) (⟨506377,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n512_0_0v (by simp) n512_0_0t9
private theorem n512_0_0j4 : SpanFeatureComponent (atomOwner ⟨512,by decide⟩) 1 (⟨62677,11059200,by decide,by decide⟩ : ℚ) (⟨506377,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue512_valid endpointValue513_valid endpointPass512_4
private theorem n512_0_0j10 : SpanFeatureComponent (atomOwner ⟨512,by decide⟩) 1 (⟨62677,11059200,by decide,by decide⟩ : ℚ) (⟨506377,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue512_valid endpointValue513_valid endpointPass512_10
theorem atomReplay512 : Numerics.SpanFeatureBounds (atomOwner ⟨512,by decide⟩) (atomSpan ⟨512,by decide⟩) (atomLeft ⟨512,by decide⟩) (atomRight ⟨512,by decide⟩) := by
  have hs : atomSpan ⟨512,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨512,by decide⟩ = (⟨62677,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨512,by decide⟩ = (⟨506377,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n512_0_0j0
  · exact n512_0_0j1
  · exact n512_0_0j2
  · exact n512_0_0j3
  · exact n512_0_0j4
  · exact n512_0_0j5
  · exact n512_0_0j6
  · exact n512_0_0j7
  · exact n512_0_0j8
  · exact n512_0_0j9
  · exact n512_0_0j10
private theorem n513_0_0j0 : SpanFeatureComponent (atomOwner ⟨513,by decide⟩) 1 (⟨506377,88473600,by decide,by decide⟩ : ℚ) (⟨37,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n513_0_0v (by simp) n513_0_0t0
private theorem n513_0_0j1 : SpanFeatureComponent (atomOwner ⟨513,by decide⟩) 1 (⟨506377,88473600,by decide,by decide⟩ : ℚ) (⟨37,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n513_0_0v (by simp) n513_0_0t1
private theorem n513_0_0j2 : SpanFeatureComponent (atomOwner ⟨513,by decide⟩) 1 (⟨506377,88473600,by decide,by decide⟩ : ℚ) (⟨37,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n513_0_0v (by simp) n513_0_0t2
private theorem n513_0_0j3 : SpanFeatureComponent (atomOwner ⟨513,by decide⟩) 1 (⟨506377,88473600,by decide,by decide⟩ : ℚ) (⟨37,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n513_0_0v (by simp) n513_0_0t3
private theorem n513_0_0j5 : SpanFeatureComponent (atomOwner ⟨513,by decide⟩) 1 (⟨506377,88473600,by decide,by decide⟩ : ℚ) (⟨37,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n513_0_0v (by simp) n513_0_0t5
private theorem n513_0_0j6 : SpanFeatureComponent (atomOwner ⟨513,by decide⟩) 1 (⟨506377,88473600,by decide,by decide⟩ : ℚ) (⟨37,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n513_0_0v (fun _ => activeSpan1) n513_0_0t6
private theorem n513_0_0j7 : SpanFeatureComponent (atomOwner ⟨513,by decide⟩) 1 (⟨506377,88473600,by decide,by decide⟩ : ℚ) (⟨37,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n513_0_0v (by simp) n513_0_0t7
private theorem n513_0_0j8 : SpanFeatureComponent (atomOwner ⟨513,by decide⟩) 1 (⟨506377,88473600,by decide,by decide⟩ : ℚ) (⟨37,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n513_0_0v (by simp) n513_0_0t8
private theorem n513_0_0j9 : SpanFeatureComponent (atomOwner ⟨513,by decide⟩) 1 (⟨506377,88473600,by decide,by decide⟩ : ℚ) (⟨37,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n513_0_0v (by simp) n513_0_0t9
private theorem n513_0_0j4 : SpanFeatureComponent (atomOwner ⟨513,by decide⟩) 1 (⟨506377,88473600,by decide,by decide⟩ : ℚ) (⟨37,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue513_valid endpointValue514_valid endpointPass513_4
private theorem n513_0_0j10 : SpanFeatureComponent (atomOwner ⟨513,by decide⟩) 1 (⟨506377,88473600,by decide,by decide⟩ : ℚ) (⟨37,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue513_valid endpointValue514_valid endpointPass513_10
theorem atomReplay513 : Numerics.SpanFeatureBounds (atomOwner ⟨513,by decide⟩) (atomSpan ⟨513,by decide⟩) (atomLeft ⟨513,by decide⟩) (atomRight ⟨513,by decide⟩) := by
  have hs : atomSpan ⟨513,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨513,by decide⟩ = (⟨506377,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨513,by decide⟩ = (⟨37,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n513_0_0j0
  · exact n513_0_0j1
  · exact n513_0_0j2
  · exact n513_0_0j3
  · exact n513_0_0j4
  · exact n513_0_0j5
  · exact n513_0_0j6
  · exact n513_0_0j7
  · exact n513_0_0j8
  · exact n513_0_0j9
  · exact n513_0_0j10
private theorem n514_0_0j0 : SpanFeatureComponent (atomOwner ⟨514,by decide⟩) 1 (⟨37,6400,by decide,by decide⟩ : ℚ) (⟨516743,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n514_0_0v (by simp) n514_0_0t0
private theorem n514_0_0j1 : SpanFeatureComponent (atomOwner ⟨514,by decide⟩) 1 (⟨37,6400,by decide,by decide⟩ : ℚ) (⟨516743,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n514_0_0v (by simp) n514_0_0t1
private theorem n514_0_0j2 : SpanFeatureComponent (atomOwner ⟨514,by decide⟩) 1 (⟨37,6400,by decide,by decide⟩ : ℚ) (⟨516743,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n514_0_0v (by simp) n514_0_0t2
private theorem n514_0_0j3 : SpanFeatureComponent (atomOwner ⟨514,by decide⟩) 1 (⟨37,6400,by decide,by decide⟩ : ℚ) (⟨516743,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n514_0_0v (by simp) n514_0_0t3
private theorem n514_0_0j5 : SpanFeatureComponent (atomOwner ⟨514,by decide⟩) 1 (⟨37,6400,by decide,by decide⟩ : ℚ) (⟨516743,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n514_0_0v (by simp) n514_0_0t5
private theorem n514_0_0j6 : SpanFeatureComponent (atomOwner ⟨514,by decide⟩) 1 (⟨37,6400,by decide,by decide⟩ : ℚ) (⟨516743,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n514_0_0v (fun _ => activeSpan1) n514_0_0t6
private theorem n514_0_0j7 : SpanFeatureComponent (atomOwner ⟨514,by decide⟩) 1 (⟨37,6400,by decide,by decide⟩ : ℚ) (⟨516743,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n514_0_0v (by simp) n514_0_0t7
private theorem n514_0_0j8 : SpanFeatureComponent (atomOwner ⟨514,by decide⟩) 1 (⟨37,6400,by decide,by decide⟩ : ℚ) (⟨516743,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n514_0_0v (by simp) n514_0_0t8
private theorem n514_0_0j9 : SpanFeatureComponent (atomOwner ⟨514,by decide⟩) 1 (⟨37,6400,by decide,by decide⟩ : ℚ) (⟨516743,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n514_0_0v (by simp) n514_0_0t9
private theorem n514_0_0j4 : SpanFeatureComponent (atomOwner ⟨514,by decide⟩) 1 (⟨37,6400,by decide,by decide⟩ : ℚ) (⟨516743,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue514_valid endpointValue515_valid endpointPass514_4
private theorem n514_0_0j10 : SpanFeatureComponent (atomOwner ⟨514,by decide⟩) 1 (⟨37,6400,by decide,by decide⟩ : ℚ) (⟨516743,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue514_valid endpointValue515_valid endpointPass514_10
theorem atomReplay514 : Numerics.SpanFeatureBounds (atomOwner ⟨514,by decide⟩) (atomSpan ⟨514,by decide⟩) (atomLeft ⟨514,by decide⟩) (atomRight ⟨514,by decide⟩) := by
  have hs : atomSpan ⟨514,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨514,by decide⟩ = (⟨37,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨514,by decide⟩ = (⟨516743,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n514_0_0j0
  · exact n514_0_0j1
  · exact n514_0_0j2
  · exact n514_0_0j3
  · exact n514_0_0j4
  · exact n514_0_0j5
  · exact n514_0_0j6
  · exact n514_0_0j7
  · exact n514_0_0j8
  · exact n514_0_0j9
  · exact n514_0_0j10
private theorem n515_0_0j0 : SpanFeatureComponent (atomOwner ⟨515,by decide⟩) 1 (⟨516743,88473600,by decide,by decide⟩ : ℚ) (⟨65267,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n515_0_0v (by simp) n515_0_0t0
private theorem n515_0_0j1 : SpanFeatureComponent (atomOwner ⟨515,by decide⟩) 1 (⟨516743,88473600,by decide,by decide⟩ : ℚ) (⟨65267,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n515_0_0v (by simp) n515_0_0t1
private theorem n515_0_0j2 : SpanFeatureComponent (atomOwner ⟨515,by decide⟩) 1 (⟨516743,88473600,by decide,by decide⟩ : ℚ) (⟨65267,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n515_0_0v (by simp) n515_0_0t2
private theorem n515_0_0j3 : SpanFeatureComponent (atomOwner ⟨515,by decide⟩) 1 (⟨516743,88473600,by decide,by decide⟩ : ℚ) (⟨65267,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n515_0_0v (by simp) n515_0_0t3
private theorem n515_0_0j5 : SpanFeatureComponent (atomOwner ⟨515,by decide⟩) 1 (⟨516743,88473600,by decide,by decide⟩ : ℚ) (⟨65267,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n515_0_0v (by simp) n515_0_0t5
private theorem n515_0_0j6 : SpanFeatureComponent (atomOwner ⟨515,by decide⟩) 1 (⟨516743,88473600,by decide,by decide⟩ : ℚ) (⟨65267,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n515_0_0v (fun _ => activeSpan1) n515_0_0t6
private theorem n515_0_0j7 : SpanFeatureComponent (atomOwner ⟨515,by decide⟩) 1 (⟨516743,88473600,by decide,by decide⟩ : ℚ) (⟨65267,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n515_0_0v (by simp) n515_0_0t7
private theorem n515_0_0j8 : SpanFeatureComponent (atomOwner ⟨515,by decide⟩) 1 (⟨516743,88473600,by decide,by decide⟩ : ℚ) (⟨65267,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n515_0_0v (by simp) n515_0_0t8
private theorem n515_0_0j9 : SpanFeatureComponent (atomOwner ⟨515,by decide⟩) 1 (⟨516743,88473600,by decide,by decide⟩ : ℚ) (⟨65267,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n515_0_0v (by simp) n515_0_0t9
private theorem n515_0_0j4 : SpanFeatureComponent (atomOwner ⟨515,by decide⟩) 1 (⟨516743,88473600,by decide,by decide⟩ : ℚ) (⟨65267,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue515_valid endpointValue516_valid endpointPass515_4
private theorem n515_0_0j10 : SpanFeatureComponent (atomOwner ⟨515,by decide⟩) 1 (⟨516743,88473600,by decide,by decide⟩ : ℚ) (⟨65267,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue515_valid endpointValue516_valid endpointPass515_10
theorem atomReplay515 : Numerics.SpanFeatureBounds (atomOwner ⟨515,by decide⟩) (atomSpan ⟨515,by decide⟩) (atomLeft ⟨515,by decide⟩) (atomRight ⟨515,by decide⟩) := by
  have hs : atomSpan ⟨515,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨515,by decide⟩ = (⟨516743,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨515,by decide⟩ = (⟨65267,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n515_0_0j0
  · exact n515_0_0j1
  · exact n515_0_0j2
  · exact n515_0_0j3
  · exact n515_0_0j4
  · exact n515_0_0j5
  · exact n515_0_0j6
  · exact n515_0_0j7
  · exact n515_0_0j8
  · exact n515_0_0j9
  · exact n515_0_0j10
private theorem n516_0_0j0 : SpanFeatureComponent (atomOwner ⟨516,by decide⟩) 1 (⟨65267,11059200,by decide,by decide⟩ : ℚ) (⟨19543,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n516_0_0v (by simp) n516_0_0t0
private theorem n516_0_0j1 : SpanFeatureComponent (atomOwner ⟨516,by decide⟩) 1 (⟨65267,11059200,by decide,by decide⟩ : ℚ) (⟨19543,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n516_0_0v (by simp) n516_0_0t1
private theorem n516_0_0j2 : SpanFeatureComponent (atomOwner ⟨516,by decide⟩) 1 (⟨65267,11059200,by decide,by decide⟩ : ℚ) (⟨19543,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n516_0_0v (by simp) n516_0_0t2
private theorem n516_0_0j3 : SpanFeatureComponent (atomOwner ⟨516,by decide⟩) 1 (⟨65267,11059200,by decide,by decide⟩ : ℚ) (⟨19543,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n516_0_0v (by simp) n516_0_0t3
private theorem n516_0_0j5 : SpanFeatureComponent (atomOwner ⟨516,by decide⟩) 1 (⟨65267,11059200,by decide,by decide⟩ : ℚ) (⟨19543,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n516_0_0v (by simp) n516_0_0t5
private theorem n516_0_0j6 : SpanFeatureComponent (atomOwner ⟨516,by decide⟩) 1 (⟨65267,11059200,by decide,by decide⟩ : ℚ) (⟨19543,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n516_0_0v (fun _ => activeSpan1) n516_0_0t6
private theorem n516_0_0j7 : SpanFeatureComponent (atomOwner ⟨516,by decide⟩) 1 (⟨65267,11059200,by decide,by decide⟩ : ℚ) (⟨19543,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n516_0_0v (by simp) n516_0_0t7
private theorem n516_0_0j8 : SpanFeatureComponent (atomOwner ⟨516,by decide⟩) 1 (⟨65267,11059200,by decide,by decide⟩ : ℚ) (⟨19543,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n516_0_0v (by simp) n516_0_0t8
private theorem n516_0_0j9 : SpanFeatureComponent (atomOwner ⟨516,by decide⟩) 1 (⟨65267,11059200,by decide,by decide⟩ : ℚ) (⟨19543,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n516_0_0v (by simp) n516_0_0t9
private theorem n516_0_0j4 : SpanFeatureComponent (atomOwner ⟨516,by decide⟩) 1 (⟨65267,11059200,by decide,by decide⟩ : ℚ) (⟨19543,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue516_valid endpointValue517_valid endpointPass516_4
private theorem n516_0_0j10 : SpanFeatureComponent (atomOwner ⟨516,by decide⟩) 1 (⟨65267,11059200,by decide,by decide⟩ : ℚ) (⟨19543,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue516_valid endpointValue517_valid endpointPass516_10
theorem atomReplay516 : Numerics.SpanFeatureBounds (atomOwner ⟨516,by decide⟩) (atomSpan ⟨516,by decide⟩) (atomLeft ⟨516,by decide⟩) (atomRight ⟨516,by decide⟩) := by
  have hs : atomSpan ⟨516,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨516,by decide⟩ = (⟨65267,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨516,by decide⟩ = (⟨19543,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n516_0_0j0
  · exact n516_0_0j1
  · exact n516_0_0j2
  · exact n516_0_0j3
  · exact n516_0_0j4
  · exact n516_0_0j5
  · exact n516_0_0j6
  · exact n516_0_0j7
  · exact n516_0_0j8
  · exact n516_0_0j9
  · exact n516_0_0j10
private theorem n517_0_0j0 : SpanFeatureComponent (atomOwner ⟨517,by decide⟩) 1 (⟨19543,3276800,by decide,by decide⟩ : ℚ) (⟨8333,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n517_0_0v (by simp) n517_0_0t0
private theorem n517_0_0j1 : SpanFeatureComponent (atomOwner ⟨517,by decide⟩) 1 (⟨19543,3276800,by decide,by decide⟩ : ℚ) (⟨8333,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n517_0_0v (by simp) n517_0_0t1
private theorem n517_0_0j2 : SpanFeatureComponent (atomOwner ⟨517,by decide⟩) 1 (⟨19543,3276800,by decide,by decide⟩ : ℚ) (⟨8333,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n517_0_0v (by simp) n517_0_0t2
private theorem n517_0_0j3 : SpanFeatureComponent (atomOwner ⟨517,by decide⟩) 1 (⟨19543,3276800,by decide,by decide⟩ : ℚ) (⟨8333,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n517_0_0v (by simp) n517_0_0t3
private theorem n517_0_0j5 : SpanFeatureComponent (atomOwner ⟨517,by decide⟩) 1 (⟨19543,3276800,by decide,by decide⟩ : ℚ) (⟨8333,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n517_0_0v (by simp) n517_0_0t5
private theorem n517_0_0j6 : SpanFeatureComponent (atomOwner ⟨517,by decide⟩) 1 (⟨19543,3276800,by decide,by decide⟩ : ℚ) (⟨8333,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n517_0_0v (fun _ => activeSpan1) n517_0_0t6
private theorem n517_0_0j7 : SpanFeatureComponent (atomOwner ⟨517,by decide⟩) 1 (⟨19543,3276800,by decide,by decide⟩ : ℚ) (⟨8333,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n517_0_0v (by simp) n517_0_0t7
private theorem n517_0_0j8 : SpanFeatureComponent (atomOwner ⟨517,by decide⟩) 1 (⟨19543,3276800,by decide,by decide⟩ : ℚ) (⟨8333,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n517_0_0v (by simp) n517_0_0t8
private theorem n517_0_0j9 : SpanFeatureComponent (atomOwner ⟨517,by decide⟩) 1 (⟨19543,3276800,by decide,by decide⟩ : ℚ) (⟨8333,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n517_0_0v (by simp) n517_0_0t9
private theorem n517_0_0j4 : SpanFeatureComponent (atomOwner ⟨517,by decide⟩) 1 (⟨19543,3276800,by decide,by decide⟩ : ℚ) (⟨8333,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue517_valid endpointValue518_valid endpointPass517_4
private theorem n517_0_0j10 : SpanFeatureComponent (atomOwner ⟨517,by decide⟩) 1 (⟨19543,3276800,by decide,by decide⟩ : ℚ) (⟨8333,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue517_valid endpointValue518_valid endpointPass517_10
theorem atomReplay517 : Numerics.SpanFeatureBounds (atomOwner ⟨517,by decide⟩) (atomSpan ⟨517,by decide⟩) (atomLeft ⟨517,by decide⟩) (atomRight ⟨517,by decide⟩) := by
  have hs : atomSpan ⟨517,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨517,by decide⟩ = (⟨19543,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨517,by decide⟩ = (⟨8333,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n517_0_0j0
  · exact n517_0_0j1
  · exact n517_0_0j2
  · exact n517_0_0j3
  · exact n517_0_0j4
  · exact n517_0_0j5
  · exact n517_0_0j6
  · exact n517_0_0j7
  · exact n517_0_0j8
  · exact n517_0_0j9
  · exact n517_0_0j10
private theorem n518_0_0j0 : SpanFeatureComponent (atomOwner ⟨518,by decide⟩) 1 (⟨8333,1382400,by decide,by decide⟩ : ℚ) (⟨539083,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n518_0_0v (by simp) n518_0_0t0
private theorem n518_0_0j1 : SpanFeatureComponent (atomOwner ⟨518,by decide⟩) 1 (⟨8333,1382400,by decide,by decide⟩ : ℚ) (⟨539083,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n518_0_0v (by simp) n518_0_0t1
private theorem n518_0_0j2 : SpanFeatureComponent (atomOwner ⟨518,by decide⟩) 1 (⟨8333,1382400,by decide,by decide⟩ : ℚ) (⟨539083,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n518_0_0v (by simp) n518_0_0t2
private theorem n518_0_0j3 : SpanFeatureComponent (atomOwner ⟨518,by decide⟩) 1 (⟨8333,1382400,by decide,by decide⟩ : ℚ) (⟨539083,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n518_0_0v (by simp) n518_0_0t3
private theorem n518_0_0j5 : SpanFeatureComponent (atomOwner ⟨518,by decide⟩) 1 (⟨8333,1382400,by decide,by decide⟩ : ℚ) (⟨539083,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n518_0_0v (by simp) n518_0_0t5
private theorem n518_0_0j6 : SpanFeatureComponent (atomOwner ⟨518,by decide⟩) 1 (⟨8333,1382400,by decide,by decide⟩ : ℚ) (⟨539083,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n518_0_0v (fun _ => activeSpan1) n518_0_0t6
private theorem n518_0_0j7 : SpanFeatureComponent (atomOwner ⟨518,by decide⟩) 1 (⟨8333,1382400,by decide,by decide⟩ : ℚ) (⟨539083,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n518_0_0v (by simp) n518_0_0t7
private theorem n518_0_0j8 : SpanFeatureComponent (atomOwner ⟨518,by decide⟩) 1 (⟨8333,1382400,by decide,by decide⟩ : ℚ) (⟨539083,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n518_0_0v (by simp) n518_0_0t8
private theorem n518_0_0j9 : SpanFeatureComponent (atomOwner ⟨518,by decide⟩) 1 (⟨8333,1382400,by decide,by decide⟩ : ℚ) (⟨539083,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n518_0_0v (by simp) n518_0_0t9
private theorem n518_0_0j4 : SpanFeatureComponent (atomOwner ⟨518,by decide⟩) 1 (⟨8333,1382400,by decide,by decide⟩ : ℚ) (⟨539083,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue518_valid endpointValue519_valid endpointPass518_4
private theorem n518_0_0j10 : SpanFeatureComponent (atomOwner ⟨518,by decide⟩) 1 (⟨8333,1382400,by decide,by decide⟩ : ℚ) (⟨539083,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue518_valid endpointValue519_valid endpointPass518_10
theorem atomReplay518 : Numerics.SpanFeatureBounds (atomOwner ⟨518,by decide⟩) (atomSpan ⟨518,by decide⟩) (atomLeft ⟨518,by decide⟩) (atomRight ⟨518,by decide⟩) := by
  have hs : atomSpan ⟨518,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨518,by decide⟩ = (⟨8333,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨518,by decide⟩ = (⟨539083,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n518_0_0j0
  · exact n518_0_0j1
  · exact n518_0_0j2
  · exact n518_0_0j3
  · exact n518_0_0j4
  · exact n518_0_0j5
  · exact n518_0_0j6
  · exact n518_0_0j7
  · exact n518_0_0j8
  · exact n518_0_0j9
  · exact n518_0_0j10
private theorem n519_0_0j0 : SpanFeatureComponent (atomOwner ⟨519,by decide⟩) 1 (⟨539083,88473600,by decide,by decide⟩ : ℚ) (⟨2523,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n519_0_0v (by simp) n519_0_0t0
private theorem n519_0_0j1 : SpanFeatureComponent (atomOwner ⟨519,by decide⟩) 1 (⟨539083,88473600,by decide,by decide⟩ : ℚ) (⟨2523,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n519_0_0v (by simp) n519_0_0t1
private theorem n519_0_0j2 : SpanFeatureComponent (atomOwner ⟨519,by decide⟩) 1 (⟨539083,88473600,by decide,by decide⟩ : ℚ) (⟨2523,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n519_0_0v (by simp) n519_0_0t2
private theorem n519_0_0j3 : SpanFeatureComponent (atomOwner ⟨519,by decide⟩) 1 (⟨539083,88473600,by decide,by decide⟩ : ℚ) (⟨2523,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n519_0_0v (by simp) n519_0_0t3
private theorem n519_0_0j5 : SpanFeatureComponent (atomOwner ⟨519,by decide⟩) 1 (⟨539083,88473600,by decide,by decide⟩ : ℚ) (⟨2523,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n519_0_0v (by simp) n519_0_0t5
private theorem n519_0_0j6 : SpanFeatureComponent (atomOwner ⟨519,by decide⟩) 1 (⟨539083,88473600,by decide,by decide⟩ : ℚ) (⟨2523,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n519_0_0v (fun _ => activeSpan1) n519_0_0t6
private theorem n519_0_0j7 : SpanFeatureComponent (atomOwner ⟨519,by decide⟩) 1 (⟨539083,88473600,by decide,by decide⟩ : ℚ) (⟨2523,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n519_0_0v (by simp) n519_0_0t7
private theorem n519_0_0j8 : SpanFeatureComponent (atomOwner ⟨519,by decide⟩) 1 (⟨539083,88473600,by decide,by decide⟩ : ℚ) (⟨2523,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n519_0_0v (by simp) n519_0_0t8
private theorem n519_0_0j9 : SpanFeatureComponent (atomOwner ⟨519,by decide⟩) 1 (⟨539083,88473600,by decide,by decide⟩ : ℚ) (⟨2523,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n519_0_0v (by simp) n519_0_0t9
private theorem n519_0_0j4 : SpanFeatureComponent (atomOwner ⟨519,by decide⟩) 1 (⟨539083,88473600,by decide,by decide⟩ : ℚ) (⟨2523,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue519_valid endpointValue520_valid endpointPass519_4
private theorem n519_0_0j10 : SpanFeatureComponent (atomOwner ⟨519,by decide⟩) 1 (⟨539083,88473600,by decide,by decide⟩ : ℚ) (⟨2523,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue519_valid endpointValue520_valid endpointPass519_10
theorem atomReplay519 : Numerics.SpanFeatureBounds (atomOwner ⟨519,by decide⟩) (atomSpan ⟨519,by decide⟩) (atomLeft ⟨519,by decide⟩) (atomRight ⟨519,by decide⟩) := by
  have hs : atomSpan ⟨519,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨519,by decide⟩ = (⟨539083,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨519,by decide⟩ = (⟨2523,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n519_0_0j0
  · exact n519_0_0j1
  · exact n519_0_0j2
  · exact n519_0_0j3
  · exact n519_0_0j4
  · exact n519_0_0j5
  · exact n519_0_0j6
  · exact n519_0_0j7
  · exact n519_0_0j8
  · exact n519_0_0j9
  · exact n519_0_0j10
private theorem n520_0_0j0 : SpanFeatureComponent (atomOwner ⟨520,by decide⟩) 1 (⟨2523,409600,by decide,by decide⟩ : ℚ) (⟨550961,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n520_0_0v (by simp) n520_0_0t0
private theorem n520_0_0j1 : SpanFeatureComponent (atomOwner ⟨520,by decide⟩) 1 (⟨2523,409600,by decide,by decide⟩ : ℚ) (⟨550961,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n520_0_0v (by simp) n520_0_0t1
private theorem n520_0_0j2 : SpanFeatureComponent (atomOwner ⟨520,by decide⟩) 1 (⟨2523,409600,by decide,by decide⟩ : ℚ) (⟨550961,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n520_0_0v (by simp) n520_0_0t2
private theorem n520_0_0j3 : SpanFeatureComponent (atomOwner ⟨520,by decide⟩) 1 (⟨2523,409600,by decide,by decide⟩ : ℚ) (⟨550961,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n520_0_0v (by simp) n520_0_0t3
private theorem n520_0_0j5 : SpanFeatureComponent (atomOwner ⟨520,by decide⟩) 1 (⟨2523,409600,by decide,by decide⟩ : ℚ) (⟨550961,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n520_0_0v (by simp) n520_0_0t5
private theorem n520_0_0j6 : SpanFeatureComponent (atomOwner ⟨520,by decide⟩) 1 (⟨2523,409600,by decide,by decide⟩ : ℚ) (⟨550961,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n520_0_0v (fun _ => activeSpan1) n520_0_0t6
private theorem n520_0_0j7 : SpanFeatureComponent (atomOwner ⟨520,by decide⟩) 1 (⟨2523,409600,by decide,by decide⟩ : ℚ) (⟨550961,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n520_0_0v (by simp) n520_0_0t7
private theorem n520_0_0j8 : SpanFeatureComponent (atomOwner ⟨520,by decide⟩) 1 (⟨2523,409600,by decide,by decide⟩ : ℚ) (⟨550961,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n520_0_0v (by simp) n520_0_0t8
private theorem n520_0_0j9 : SpanFeatureComponent (atomOwner ⟨520,by decide⟩) 1 (⟨2523,409600,by decide,by decide⟩ : ℚ) (⟨550961,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n520_0_0v (by simp) n520_0_0t9
private theorem n520_0_0j4 : SpanFeatureComponent (atomOwner ⟨520,by decide⟩) 1 (⟨2523,409600,by decide,by decide⟩ : ℚ) (⟨550961,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue520_valid endpointValue521_valid endpointPass520_4
private theorem n520_0_0j10 : SpanFeatureComponent (atomOwner ⟨520,by decide⟩) 1 (⟨2523,409600,by decide,by decide⟩ : ℚ) (⟨550961,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue520_valid endpointValue521_valid endpointPass520_10
theorem atomReplay520 : Numerics.SpanFeatureBounds (atomOwner ⟨520,by decide⟩) (atomSpan ⟨520,by decide⟩) (atomLeft ⟨520,by decide⟩) (atomRight ⟨520,by decide⟩) := by
  have hs : atomSpan ⟨520,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨520,by decide⟩ = (⟨2523,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨520,by decide⟩ = (⟨550961,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n520_0_0j0
  · exact n520_0_0j1
  · exact n520_0_0j2
  · exact n520_0_0j3
  · exact n520_0_0j4
  · exact n520_0_0j5
  · exact n520_0_0j6
  · exact n520_0_0j7
  · exact n520_0_0j8
  · exact n520_0_0j9
  · exact n520_0_0j10
private theorem n521_0_0j0 : SpanFeatureComponent (atomOwner ⟨521,by decide⟩) 1 (⟨550961,88473600,by decide,by decide⟩ : ℚ) (⟨17,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n521_0_0v (by simp) n521_0_0t0
private theorem n521_0_0j1 : SpanFeatureComponent (atomOwner ⟨521,by decide⟩) 1 (⟨550961,88473600,by decide,by decide⟩ : ℚ) (⟨17,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n521_0_0v (by simp) n521_0_0t1
private theorem n521_0_0j2 : SpanFeatureComponent (atomOwner ⟨521,by decide⟩) 1 (⟨550961,88473600,by decide,by decide⟩ : ℚ) (⟨17,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n521_0_0v (by simp) n521_0_0t2
private theorem n521_0_0j3 : SpanFeatureComponent (atomOwner ⟨521,by decide⟩) 1 (⟨550961,88473600,by decide,by decide⟩ : ℚ) (⟨17,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n521_0_0v (by simp) n521_0_0t3
private theorem n521_0_0j5 : SpanFeatureComponent (atomOwner ⟨521,by decide⟩) 1 (⟨550961,88473600,by decide,by decide⟩ : ℚ) (⟨17,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n521_0_0v (by simp) n521_0_0t5
private theorem n521_0_0j6 : SpanFeatureComponent (atomOwner ⟨521,by decide⟩) 1 (⟨550961,88473600,by decide,by decide⟩ : ℚ) (⟨17,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n521_0_0v (fun _ => activeSpan1) n521_0_0t6
private theorem n521_0_0j7 : SpanFeatureComponent (atomOwner ⟨521,by decide⟩) 1 (⟨550961,88473600,by decide,by decide⟩ : ℚ) (⟨17,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n521_0_0v (by simp) n521_0_0t7
private theorem n521_0_0j8 : SpanFeatureComponent (atomOwner ⟨521,by decide⟩) 1 (⟨550961,88473600,by decide,by decide⟩ : ℚ) (⟨17,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n521_0_0v (by simp) n521_0_0t8
private theorem n521_0_0j9 : SpanFeatureComponent (atomOwner ⟨521,by decide⟩) 1 (⟨550961,88473600,by decide,by decide⟩ : ℚ) (⟨17,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n521_0_0v (by simp) n521_0_0t9
private theorem n521_0_0j4 : SpanFeatureComponent (atomOwner ⟨521,by decide⟩) 1 (⟨550961,88473600,by decide,by decide⟩ : ℚ) (⟨17,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue521_valid endpointValue522_valid endpointPass521_4
private theorem n521_0_0j10 : SpanFeatureComponent (atomOwner ⟨521,by decide⟩) 1 (⟨550961,88473600,by decide,by decide⟩ : ℚ) (⟨17,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue521_valid endpointValue522_valid endpointPass521_10
theorem atomReplay521 : Numerics.SpanFeatureBounds (atomOwner ⟨521,by decide⟩) (atomSpan ⟨521,by decide⟩) (atomLeft ⟨521,by decide⟩) (atomRight ⟨521,by decide⟩) := by
  have hs : atomSpan ⟨521,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨521,by decide⟩ = (⟨550961,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨521,by decide⟩ = (⟨17,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n521_0_0j0
  · exact n521_0_0j1
  · exact n521_0_0j2
  · exact n521_0_0j3
  · exact n521_0_0j4
  · exact n521_0_0j5
  · exact n521_0_0j6
  · exact n521_0_0j7
  · exact n521_0_0j8
  · exact n521_0_0j9
  · exact n521_0_0j10
private theorem n522_0_0j0 : SpanFeatureComponent (atomOwner ⟨522,by decide⟩) 1 (⟨17,2700,by decide,by decide⟩ : ℚ) (⟨20861,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n522_0_0v (by simp) n522_0_0t0
private theorem n522_0_0j1 : SpanFeatureComponent (atomOwner ⟨522,by decide⟩) 1 (⟨17,2700,by decide,by decide⟩ : ℚ) (⟨20861,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n522_0_0v (by simp) n522_0_0t1
private theorem n522_0_0j2 : SpanFeatureComponent (atomOwner ⟨522,by decide⟩) 1 (⟨17,2700,by decide,by decide⟩ : ℚ) (⟨20861,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n522_0_0v (by simp) n522_0_0t2
private theorem n522_0_0j3 : SpanFeatureComponent (atomOwner ⟨522,by decide⟩) 1 (⟨17,2700,by decide,by decide⟩ : ℚ) (⟨20861,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n522_0_0v (by simp) n522_0_0t3
private theorem n522_0_0j5 : SpanFeatureComponent (atomOwner ⟨522,by decide⟩) 1 (⟨17,2700,by decide,by decide⟩ : ℚ) (⟨20861,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n522_0_0v (by simp) n522_0_0t5
private theorem n522_0_0j6 : SpanFeatureComponent (atomOwner ⟨522,by decide⟩) 1 (⟨17,2700,by decide,by decide⟩ : ℚ) (⟨20861,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n522_0_0v (fun _ => activeSpan1) n522_0_0t6
private theorem n522_0_0j7 : SpanFeatureComponent (atomOwner ⟨522,by decide⟩) 1 (⟨17,2700,by decide,by decide⟩ : ℚ) (⟨20861,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n522_0_0v (by simp) n522_0_0t7
private theorem n522_0_0j8 : SpanFeatureComponent (atomOwner ⟨522,by decide⟩) 1 (⟨17,2700,by decide,by decide⟩ : ℚ) (⟨20861,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n522_0_0v (by simp) n522_0_0t8
private theorem n522_0_0j9 : SpanFeatureComponent (atomOwner ⟨522,by decide⟩) 1 (⟨17,2700,by decide,by decide⟩ : ℚ) (⟨20861,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n522_0_0v (by simp) n522_0_0t9
private theorem n522_0_0j4 : SpanFeatureComponent (atomOwner ⟨522,by decide⟩) 1 (⟨17,2700,by decide,by decide⟩ : ℚ) (⟨20861,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue522_valid endpointValue523_valid endpointPass522_4
private theorem n522_0_0j10 : SpanFeatureComponent (atomOwner ⟨522,by decide⟩) 1 (⟨17,2700,by decide,by decide⟩ : ℚ) (⟨20861,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue522_valid endpointValue523_valid endpointPass522_10
theorem atomReplay522 : Numerics.SpanFeatureBounds (atomOwner ⟨522,by decide⟩) (atomSpan ⟨522,by decide⟩) (atomLeft ⟨522,by decide⟩) (atomRight ⟨522,by decide⟩) := by
  have hs : atomSpan ⟨522,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨522,by decide⟩ = (⟨17,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨522,by decide⟩ = (⟨20861,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n522_0_0j0
  · exact n522_0_0j1
  · exact n522_0_0j2
  · exact n522_0_0j3
  · exact n522_0_0j4
  · exact n522_0_0j5
  · exact n522_0_0j6
  · exact n522_0_0j7
  · exact n522_0_0j8
  · exact n522_0_0j9
  · exact n522_0_0j10
private theorem n523_0_0j0 : SpanFeatureComponent (atomOwner ⟨523,by decide⟩) 1 (⟨20861,3276800,by decide,by decide⟩ : ℚ) (⟨71191,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n523_0_0v (by simp) n523_0_0t0
private theorem n523_0_0j1 : SpanFeatureComponent (atomOwner ⟨523,by decide⟩) 1 (⟨20861,3276800,by decide,by decide⟩ : ℚ) (⟨71191,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n523_0_0v (by simp) n523_0_0t1
private theorem n523_0_0j2 : SpanFeatureComponent (atomOwner ⟨523,by decide⟩) 1 (⟨20861,3276800,by decide,by decide⟩ : ℚ) (⟨71191,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n523_0_0v (by simp) n523_0_0t2
private theorem n523_0_0j3 : SpanFeatureComponent (atomOwner ⟨523,by decide⟩) 1 (⟨20861,3276800,by decide,by decide⟩ : ℚ) (⟨71191,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n523_0_0v (by simp) n523_0_0t3
private theorem n523_0_0j5 : SpanFeatureComponent (atomOwner ⟨523,by decide⟩) 1 (⟨20861,3276800,by decide,by decide⟩ : ℚ) (⟨71191,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n523_0_0v (by simp) n523_0_0t5
private theorem n523_0_0j6 : SpanFeatureComponent (atomOwner ⟨523,by decide⟩) 1 (⟨20861,3276800,by decide,by decide⟩ : ℚ) (⟨71191,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n523_0_0v (fun _ => activeSpan1) n523_0_0t6
private theorem n523_0_0j7 : SpanFeatureComponent (atomOwner ⟨523,by decide⟩) 1 (⟨20861,3276800,by decide,by decide⟩ : ℚ) (⟨71191,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n523_0_0v (by simp) n523_0_0t7
private theorem n523_0_0j8 : SpanFeatureComponent (atomOwner ⟨523,by decide⟩) 1 (⟨20861,3276800,by decide,by decide⟩ : ℚ) (⟨71191,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n523_0_0v (by simp) n523_0_0t8
private theorem n523_0_0j9 : SpanFeatureComponent (atomOwner ⟨523,by decide⟩) 1 (⟨20861,3276800,by decide,by decide⟩ : ℚ) (⟨71191,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n523_0_0v (by simp) n523_0_0t9
private theorem n523_0_0j4 : SpanFeatureComponent (atomOwner ⟨523,by decide⟩) 1 (⟨20861,3276800,by decide,by decide⟩ : ℚ) (⟨71191,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue523_valid endpointValue524_valid endpointPass523_4
private theorem n523_0_0j10 : SpanFeatureComponent (atomOwner ⟨523,by decide⟩) 1 (⟨20861,3276800,by decide,by decide⟩ : ℚ) (⟨71191,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue523_valid endpointValue524_valid endpointPass523_10
theorem atomReplay523 : Numerics.SpanFeatureBounds (atomOwner ⟨523,by decide⟩) (atomSpan ⟨523,by decide⟩) (atomLeft ⟨523,by decide⟩) (atomRight ⟨523,by decide⟩) := by
  have hs : atomSpan ⟨523,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨523,by decide⟩ = (⟨20861,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨523,by decide⟩ = (⟨71191,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n523_0_0j0
  · exact n523_0_0j1
  · exact n523_0_0j2
  · exact n523_0_0j3
  · exact n523_0_0j4
  · exact n523_0_0j5
  · exact n523_0_0j6
  · exact n523_0_0j7
  · exact n523_0_0j8
  · exact n523_0_0j9
  · exact n523_0_0j10
private theorem n524_0_0j0 : SpanFeatureComponent (atomOwner ⟨524,by decide⟩) 1 (⟨71191,11059200,by decide,by decide⟩ : ℚ) (⟨575893,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n524_0_0v (by simp) n524_0_0t0
private theorem n524_0_0j1 : SpanFeatureComponent (atomOwner ⟨524,by decide⟩) 1 (⟨71191,11059200,by decide,by decide⟩ : ℚ) (⟨575893,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n524_0_0v (by simp) n524_0_0t1
private theorem n524_0_0j2 : SpanFeatureComponent (atomOwner ⟨524,by decide⟩) 1 (⟨71191,11059200,by decide,by decide⟩ : ℚ) (⟨575893,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n524_0_0v (by simp) n524_0_0t2
private theorem n524_0_0j3 : SpanFeatureComponent (atomOwner ⟨524,by decide⟩) 1 (⟨71191,11059200,by decide,by decide⟩ : ℚ) (⟨575893,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n524_0_0v (by simp) n524_0_0t3
private theorem n524_0_0j5 : SpanFeatureComponent (atomOwner ⟨524,by decide⟩) 1 (⟨71191,11059200,by decide,by decide⟩ : ℚ) (⟨575893,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n524_0_0v (by simp) n524_0_0t5
private theorem n524_0_0j6 : SpanFeatureComponent (atomOwner ⟨524,by decide⟩) 1 (⟨71191,11059200,by decide,by decide⟩ : ℚ) (⟨575893,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n524_0_0v (fun _ => activeSpan1) n524_0_0t6
private theorem n524_0_0j7 : SpanFeatureComponent (atomOwner ⟨524,by decide⟩) 1 (⟨71191,11059200,by decide,by decide⟩ : ℚ) (⟨575893,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n524_0_0v (by simp) n524_0_0t7
private theorem n524_0_0j8 : SpanFeatureComponent (atomOwner ⟨524,by decide⟩) 1 (⟨71191,11059200,by decide,by decide⟩ : ℚ) (⟨575893,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n524_0_0v (by simp) n524_0_0t8
private theorem n524_0_0j9 : SpanFeatureComponent (atomOwner ⟨524,by decide⟩) 1 (⟨71191,11059200,by decide,by decide⟩ : ℚ) (⟨575893,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n524_0_0v (by simp) n524_0_0t9
private theorem n524_0_0j4 : SpanFeatureComponent (atomOwner ⟨524,by decide⟩) 1 (⟨71191,11059200,by decide,by decide⟩ : ℚ) (⟨575893,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue524_valid endpointValue525_valid endpointPass524_4
private theorem n524_0_0j10 : SpanFeatureComponent (atomOwner ⟨524,by decide⟩) 1 (⟨71191,11059200,by decide,by decide⟩ : ℚ) (⟨575893,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue524_valid endpointValue525_valid endpointPass524_10
theorem atomReplay524 : Numerics.SpanFeatureBounds (atomOwner ⟨524,by decide⟩) (atomSpan ⟨524,by decide⟩) (atomLeft ⟨524,by decide⟩) (atomRight ⟨524,by decide⟩) := by
  have hs : atomSpan ⟨524,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨524,by decide⟩ = (⟨71191,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨524,by decide⟩ = (⟨575893,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n524_0_0j0
  · exact n524_0_0j1
  · exact n524_0_0j2
  · exact n524_0_0j3
  · exact n524_0_0j4
  · exact n524_0_0j5
  · exact n524_0_0j6
  · exact n524_0_0j7
  · exact n524_0_0j8
  · exact n524_0_0j9
  · exact n524_0_0j10
private theorem n525_0_0j0 : SpanFeatureComponent (atomOwner ⟨525,by decide⟩) 1 (⟨575893,88473600,by decide,by decide⟩ : ℚ) (⟨337,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n525_0_0v (by simp) n525_0_0t0
private theorem n525_0_0j1 : SpanFeatureComponent (atomOwner ⟨525,by decide⟩) 1 (⟨575893,88473600,by decide,by decide⟩ : ℚ) (⟨337,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n525_0_0v (by simp) n525_0_0t1
private theorem n525_0_0j2 : SpanFeatureComponent (atomOwner ⟨525,by decide⟩) 1 (⟨575893,88473600,by decide,by decide⟩ : ℚ) (⟨337,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n525_0_0v (by simp) n525_0_0t2
private theorem n525_0_0j3 : SpanFeatureComponent (atomOwner ⟨525,by decide⟩) 1 (⟨575893,88473600,by decide,by decide⟩ : ℚ) (⟨337,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n525_0_0v (by simp) n525_0_0t3
private theorem n525_0_0j5 : SpanFeatureComponent (atomOwner ⟨525,by decide⟩) 1 (⟨575893,88473600,by decide,by decide⟩ : ℚ) (⟨337,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n525_0_0v (by simp) n525_0_0t5
private theorem n525_0_0j6 : SpanFeatureComponent (atomOwner ⟨525,by decide⟩) 1 (⟨575893,88473600,by decide,by decide⟩ : ℚ) (⟨337,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n525_0_0v (fun _ => activeSpan1) n525_0_0t6
private theorem n525_0_0j7 : SpanFeatureComponent (atomOwner ⟨525,by decide⟩) 1 (⟨575893,88473600,by decide,by decide⟩ : ℚ) (⟨337,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n525_0_0v (by simp) n525_0_0t7
private theorem n525_0_0j8 : SpanFeatureComponent (atomOwner ⟨525,by decide⟩) 1 (⟨575893,88473600,by decide,by decide⟩ : ℚ) (⟨337,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n525_0_0v (by simp) n525_0_0t8
private theorem n525_0_0j9 : SpanFeatureComponent (atomOwner ⟨525,by decide⟩) 1 (⟨575893,88473600,by decide,by decide⟩ : ℚ) (⟨337,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n525_0_0v (by simp) n525_0_0t9
private theorem n525_0_0j4 : SpanFeatureComponent (atomOwner ⟨525,by decide⟩) 1 (⟨575893,88473600,by decide,by decide⟩ : ℚ) (⟨337,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue525_valid endpointValue526_valid endpointPass525_4
private theorem n525_0_0j10 : SpanFeatureComponent (atomOwner ⟨525,by decide⟩) 1 (⟨575893,88473600,by decide,by decide⟩ : ℚ) (⟨337,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue525_valid endpointValue526_valid endpointPass525_10
theorem atomReplay525 : Numerics.SpanFeatureBounds (atomOwner ⟨525,by decide⟩) (atomSpan ⟨525,by decide⟩) (atomLeft ⟨525,by decide⟩) (atomRight ⟨525,by decide⟩) := by
  have hs : atomSpan ⟨525,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨525,by decide⟩ = (⟨575893,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨525,by decide⟩ = (⟨337,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n525_0_0j0
  · exact n525_0_0j1
  · exact n525_0_0j2
  · exact n525_0_0j3
  · exact n525_0_0j4
  · exact n525_0_0j5
  · exact n525_0_0j6
  · exact n525_0_0j7
  · exact n525_0_0j8
  · exact n525_0_0j9
  · exact n525_0_0j10
private theorem n526_0_0j0 : SpanFeatureComponent (atomOwner ⟨526,by decide⟩) 1 (⟨337,51200,by decide,by decide⟩ : ℚ) (⟨588851,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n526_0_0v (by simp) n526_0_0t0
private theorem n526_0_0j1 : SpanFeatureComponent (atomOwner ⟨526,by decide⟩) 1 (⟨337,51200,by decide,by decide⟩ : ℚ) (⟨588851,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n526_0_0v (by simp) n526_0_0t1
private theorem n526_0_0j2 : SpanFeatureComponent (atomOwner ⟨526,by decide⟩) 1 (⟨337,51200,by decide,by decide⟩ : ℚ) (⟨588851,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n526_0_0v (by simp) n526_0_0t2
private theorem n526_0_0j3 : SpanFeatureComponent (atomOwner ⟨526,by decide⟩) 1 (⟨337,51200,by decide,by decide⟩ : ℚ) (⟨588851,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n526_0_0v (by simp) n526_0_0t3
private theorem n526_0_0j5 : SpanFeatureComponent (atomOwner ⟨526,by decide⟩) 1 (⟨337,51200,by decide,by decide⟩ : ℚ) (⟨588851,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n526_0_0v (by simp) n526_0_0t5
private theorem n526_0_0j6 : SpanFeatureComponent (atomOwner ⟨526,by decide⟩) 1 (⟨337,51200,by decide,by decide⟩ : ℚ) (⟨588851,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n526_0_0v (fun _ => activeSpan1) n526_0_0t6
private theorem n526_0_0j7 : SpanFeatureComponent (atomOwner ⟨526,by decide⟩) 1 (⟨337,51200,by decide,by decide⟩ : ℚ) (⟨588851,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n526_0_0v (by simp) n526_0_0t7
private theorem n526_0_0j8 : SpanFeatureComponent (atomOwner ⟨526,by decide⟩) 1 (⟨337,51200,by decide,by decide⟩ : ℚ) (⟨588851,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n526_0_0v (by simp) n526_0_0t8
private theorem n526_0_0j9 : SpanFeatureComponent (atomOwner ⟨526,by decide⟩) 1 (⟨337,51200,by decide,by decide⟩ : ℚ) (⟨588851,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n526_0_0v (by simp) n526_0_0t9
private theorem n526_0_0j4 : SpanFeatureComponent (atomOwner ⟨526,by decide⟩) 1 (⟨337,51200,by decide,by decide⟩ : ℚ) (⟨588851,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue526_valid endpointValue527_valid endpointPass526_4
private theorem n526_0_0j10 : SpanFeatureComponent (atomOwner ⟨526,by decide⟩) 1 (⟨337,51200,by decide,by decide⟩ : ℚ) (⟨588851,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue526_valid endpointValue527_valid endpointPass526_10
theorem atomReplay526 : Numerics.SpanFeatureBounds (atomOwner ⟨526,by decide⟩) (atomSpan ⟨526,by decide⟩) (atomLeft ⟨526,by decide⟩) (atomRight ⟨526,by decide⟩) := by
  have hs : atomSpan ⟨526,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨526,by decide⟩ = (⟨337,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨526,by decide⟩ = (⟨588851,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n526_0_0j0
  · exact n526_0_0j1
  · exact n526_0_0j2
  · exact n526_0_0j3
  · exact n526_0_0j4
  · exact n526_0_0j5
  · exact n526_0_0j6
  · exact n526_0_0j7
  · exact n526_0_0j8
  · exact n526_0_0j9
  · exact n526_0_0j10
private theorem n527_0_0j0 : SpanFeatureComponent (atomOwner ⟨527,by decide⟩) 1 (⟨588851,88473600,by decide,by decide⟩ : ℚ) (⟨74429,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n527_0_0v (by simp) n527_0_0t0
private theorem n527_0_0j1 : SpanFeatureComponent (atomOwner ⟨527,by decide⟩) 1 (⟨588851,88473600,by decide,by decide⟩ : ℚ) (⟨74429,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n527_0_0v (by simp) n527_0_0t1
private theorem n527_0_0j2 : SpanFeatureComponent (atomOwner ⟨527,by decide⟩) 1 (⟨588851,88473600,by decide,by decide⟩ : ℚ) (⟨74429,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n527_0_0v (by simp) n527_0_0t2
private theorem n527_0_0j3 : SpanFeatureComponent (atomOwner ⟨527,by decide⟩) 1 (⟨588851,88473600,by decide,by decide⟩ : ℚ) (⟨74429,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n527_0_0v (by simp) n527_0_0t3
private theorem n527_0_0j5 : SpanFeatureComponent (atomOwner ⟨527,by decide⟩) 1 (⟨588851,88473600,by decide,by decide⟩ : ℚ) (⟨74429,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n527_0_0v (by simp) n527_0_0t5
private theorem n527_0_0j6 : SpanFeatureComponent (atomOwner ⟨527,by decide⟩) 1 (⟨588851,88473600,by decide,by decide⟩ : ℚ) (⟨74429,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n527_0_0v (fun _ => activeSpan1) n527_0_0t6
private theorem n527_0_0j7 : SpanFeatureComponent (atomOwner ⟨527,by decide⟩) 1 (⟨588851,88473600,by decide,by decide⟩ : ℚ) (⟨74429,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n527_0_0v (by simp) n527_0_0t7
private theorem n527_0_0j8 : SpanFeatureComponent (atomOwner ⟨527,by decide⟩) 1 (⟨588851,88473600,by decide,by decide⟩ : ℚ) (⟨74429,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n527_0_0v (by simp) n527_0_0t8
private theorem n527_0_0j9 : SpanFeatureComponent (atomOwner ⟨527,by decide⟩) 1 (⟨588851,88473600,by decide,by decide⟩ : ℚ) (⟨74429,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n527_0_0v (by simp) n527_0_0t9
private theorem n527_0_0j4 : SpanFeatureComponent (atomOwner ⟨527,by decide⟩) 1 (⟨588851,88473600,by decide,by decide⟩ : ℚ) (⟨74429,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue527_valid endpointValue528_valid endpointPass527_4
private theorem n527_0_0j10 : SpanFeatureComponent (atomOwner ⟨527,by decide⟩) 1 (⟨588851,88473600,by decide,by decide⟩ : ℚ) (⟨74429,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue527_valid endpointValue528_valid endpointPass527_10
theorem atomReplay527 : Numerics.SpanFeatureBounds (atomOwner ⟨527,by decide⟩) (atomSpan ⟨527,by decide⟩) (atomLeft ⟨527,by decide⟩) (atomRight ⟨527,by decide⟩) := by
  have hs : atomSpan ⟨527,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨527,by decide⟩ = (⟨588851,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨527,by decide⟩ = (⟨74429,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n527_0_0j0
  · exact n527_0_0j1
  · exact n527_0_0j2
  · exact n527_0_0j3
  · exact n527_0_0j4
  · exact n527_0_0j5
  · exact n527_0_0j6
  · exact n527_0_0j7
  · exact n527_0_0j8
  · exact n527_0_0j9
  · exact n527_0_0j10
private theorem n528_0_0j0 : SpanFeatureComponent (atomOwner ⟨528,by decide⟩) 1 (⟨74429,11059200,by decide,by decide⟩ : ℚ) (⟨22299,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n528_0_0v (by simp) n528_0_0t0
private theorem n528_0_0j1 : SpanFeatureComponent (atomOwner ⟨528,by decide⟩) 1 (⟨74429,11059200,by decide,by decide⟩ : ℚ) (⟨22299,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n528_0_0v (by simp) n528_0_0t1
private theorem n528_0_0j2 : SpanFeatureComponent (atomOwner ⟨528,by decide⟩) 1 (⟨74429,11059200,by decide,by decide⟩ : ℚ) (⟨22299,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n528_0_0v (by simp) n528_0_0t2
private theorem n528_0_0j3 : SpanFeatureComponent (atomOwner ⟨528,by decide⟩) 1 (⟨74429,11059200,by decide,by decide⟩ : ℚ) (⟨22299,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n528_0_0v (by simp) n528_0_0t3
private theorem n528_0_0j5 : SpanFeatureComponent (atomOwner ⟨528,by decide⟩) 1 (⟨74429,11059200,by decide,by decide⟩ : ℚ) (⟨22299,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n528_0_0v (by simp) n528_0_0t5
private theorem n528_0_0j6 : SpanFeatureComponent (atomOwner ⟨528,by decide⟩) 1 (⟨74429,11059200,by decide,by decide⟩ : ℚ) (⟨22299,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n528_0_0v (fun _ => activeSpan1) n528_0_0t6
private theorem n528_0_0j7 : SpanFeatureComponent (atomOwner ⟨528,by decide⟩) 1 (⟨74429,11059200,by decide,by decide⟩ : ℚ) (⟨22299,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n528_0_0v (by simp) n528_0_0t7
private theorem n528_0_0j8 : SpanFeatureComponent (atomOwner ⟨528,by decide⟩) 1 (⟨74429,11059200,by decide,by decide⟩ : ℚ) (⟨22299,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n528_0_0v (by simp) n528_0_0t8
private theorem n528_0_0j9 : SpanFeatureComponent (atomOwner ⟨528,by decide⟩) 1 (⟨74429,11059200,by decide,by decide⟩ : ℚ) (⟨22299,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n528_0_0v (by simp) n528_0_0t9
private theorem n528_0_0j4 : SpanFeatureComponent (atomOwner ⟨528,by decide⟩) 1 (⟨74429,11059200,by decide,by decide⟩ : ℚ) (⟨22299,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue528_valid endpointValue529_valid endpointPass528_4
private theorem n528_0_0j10 : SpanFeatureComponent (atomOwner ⟨528,by decide⟩) 1 (⟨74429,11059200,by decide,by decide⟩ : ℚ) (⟨22299,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue528_valid endpointValue529_valid endpointPass528_10
theorem atomReplay528 : Numerics.SpanFeatureBounds (atomOwner ⟨528,by decide⟩) (atomSpan ⟨528,by decide⟩) (atomLeft ⟨528,by decide⟩) (atomRight ⟨528,by decide⟩) := by
  have hs : atomSpan ⟨528,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨528,by decide⟩ = (⟨74429,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨528,by decide⟩ = (⟨22299,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n528_0_0j0
  · exact n528_0_0j1
  · exact n528_0_0j2
  · exact n528_0_0j3
  · exact n528_0_0j4
  · exact n528_0_0j5
  · exact n528_0_0j6
  · exact n528_0_0j7
  · exact n528_0_0j8
  · exact n528_0_0j9
  · exact n528_0_0j10
private theorem n529_0_0j0 : SpanFeatureComponent (atomOwner ⟨529,by decide⟩) 1 (⟨22299,3276800,by decide,by decide⟩ : ℚ) (⟨1189,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n529_0_0v (by simp) n529_0_0t0
private theorem n529_0_0j1 : SpanFeatureComponent (atomOwner ⟨529,by decide⟩) 1 (⟨22299,3276800,by decide,by decide⟩ : ℚ) (⟨1189,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n529_0_0v (by simp) n529_0_0t1
private theorem n529_0_0j2 : SpanFeatureComponent (atomOwner ⟨529,by decide⟩) 1 (⟨22299,3276800,by decide,by decide⟩ : ℚ) (⟨1189,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n529_0_0v (by simp) n529_0_0t2
private theorem n529_0_0j3 : SpanFeatureComponent (atomOwner ⟨529,by decide⟩) 1 (⟨22299,3276800,by decide,by decide⟩ : ℚ) (⟨1189,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n529_0_0v (by simp) n529_0_0t3
private theorem n529_0_0j5 : SpanFeatureComponent (atomOwner ⟨529,by decide⟩) 1 (⟨22299,3276800,by decide,by decide⟩ : ℚ) (⟨1189,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n529_0_0v (by simp) n529_0_0t5
private theorem n529_0_0j6 : SpanFeatureComponent (atomOwner ⟨529,by decide⟩) 1 (⟨22299,3276800,by decide,by decide⟩ : ℚ) (⟨1189,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n529_0_0v (fun _ => activeSpan1) n529_0_0t6
private theorem n529_0_0j7 : SpanFeatureComponent (atomOwner ⟨529,by decide⟩) 1 (⟨22299,3276800,by decide,by decide⟩ : ℚ) (⟨1189,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n529_0_0v (by simp) n529_0_0t7
private theorem n529_0_0j8 : SpanFeatureComponent (atomOwner ⟨529,by decide⟩) 1 (⟨22299,3276800,by decide,by decide⟩ : ℚ) (⟨1189,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n529_0_0v (by simp) n529_0_0t8
private theorem n529_0_0j9 : SpanFeatureComponent (atomOwner ⟨529,by decide⟩) 1 (⟨22299,3276800,by decide,by decide⟩ : ℚ) (⟨1189,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n529_0_0v (by simp) n529_0_0t9
private theorem n529_0_0j4 : SpanFeatureComponent (atomOwner ⟨529,by decide⟩) 1 (⟨22299,3276800,by decide,by decide⟩ : ℚ) (⟨1189,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue529_valid endpointValue530_valid endpointPass529_4
private theorem n529_0_0j10 : SpanFeatureComponent (atomOwner ⟨529,by decide⟩) 1 (⟨22299,3276800,by decide,by decide⟩ : ℚ) (⟨1189,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue529_valid endpointValue530_valid endpointPass529_10
theorem atomReplay529 : Numerics.SpanFeatureBounds (atomOwner ⟨529,by decide⟩) (atomSpan ⟨529,by decide⟩) (atomLeft ⟨529,by decide⟩) (atomRight ⟨529,by decide⟩) := by
  have hs : atomSpan ⟨529,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨529,by decide⟩ = (⟨22299,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨529,by decide⟩ = (⟨1189,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n529_0_0j0
  · exact n529_0_0j1
  · exact n529_0_0j2
  · exact n529_0_0j3
  · exact n529_0_0j4
  · exact n529_0_0j5
  · exact n529_0_0j6
  · exact n529_0_0j7
  · exact n529_0_0j8
  · exact n529_0_0j9
  · exact n529_0_0j10
private theorem n530_0_0j0 : SpanFeatureComponent (atomOwner ⟨530,by decide⟩) 1 (⟨1189,172800,by decide,by decide⟩ : ℚ) (⟨615511,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n530_0_0v (by simp) n530_0_0t0
private theorem n530_0_0j1 : SpanFeatureComponent (atomOwner ⟨530,by decide⟩) 1 (⟨1189,172800,by decide,by decide⟩ : ℚ) (⟨615511,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n530_0_0v (by simp) n530_0_0t1
private theorem n530_0_0j2 : SpanFeatureComponent (atomOwner ⟨530,by decide⟩) 1 (⟨1189,172800,by decide,by decide⟩ : ℚ) (⟨615511,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n530_0_0v (by simp) n530_0_0t2
private theorem n530_0_0j3 : SpanFeatureComponent (atomOwner ⟨530,by decide⟩) 1 (⟨1189,172800,by decide,by decide⟩ : ℚ) (⟨615511,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n530_0_0v (by simp) n530_0_0t3
private theorem n530_0_0j5 : SpanFeatureComponent (atomOwner ⟨530,by decide⟩) 1 (⟨1189,172800,by decide,by decide⟩ : ℚ) (⟨615511,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n530_0_0v (by simp) n530_0_0t5
private theorem n530_0_0j6 : SpanFeatureComponent (atomOwner ⟨530,by decide⟩) 1 (⟨1189,172800,by decide,by decide⟩ : ℚ) (⟨615511,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n530_0_0v (fun _ => activeSpan1) n530_0_0t6
private theorem n530_0_0j7 : SpanFeatureComponent (atomOwner ⟨530,by decide⟩) 1 (⟨1189,172800,by decide,by decide⟩ : ℚ) (⟨615511,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n530_0_0v (by simp) n530_0_0t7
private theorem n530_0_0j8 : SpanFeatureComponent (atomOwner ⟨530,by decide⟩) 1 (⟨1189,172800,by decide,by decide⟩ : ℚ) (⟨615511,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n530_0_0v (by simp) n530_0_0t8
private theorem n530_0_0j9 : SpanFeatureComponent (atomOwner ⟨530,by decide⟩) 1 (⟨1189,172800,by decide,by decide⟩ : ℚ) (⟨615511,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n530_0_0v (by simp) n530_0_0t9
private theorem n530_0_0j4 : SpanFeatureComponent (atomOwner ⟨530,by decide⟩) 1 (⟨1189,172800,by decide,by decide⟩ : ℚ) (⟨615511,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue530_valid endpointValue531_valid endpointPass530_4
private theorem n530_0_0j10 : SpanFeatureComponent (atomOwner ⟨530,by decide⟩) 1 (⟨1189,172800,by decide,by decide⟩ : ℚ) (⟨615511,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue530_valid endpointValue531_valid endpointPass530_10
theorem atomReplay530 : Numerics.SpanFeatureBounds (atomOwner ⟨530,by decide⟩) (atomSpan ⟨530,by decide⟩) (atomLeft ⟨530,by decide⟩) (atomRight ⟨530,by decide⟩) := by
  have hs : atomSpan ⟨530,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨530,by decide⟩ = (⟨1189,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨530,by decide⟩ = (⟨615511,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n530_0_0j0
  · exact n530_0_0j1
  · exact n530_0_0j2
  · exact n530_0_0j3
  · exact n530_0_0j4
  · exact n530_0_0j5
  · exact n530_0_0j6
  · exact n530_0_0j7
  · exact n530_0_0j8
  · exact n530_0_0j9
  · exact n530_0_0j10
private theorem n531_0_0j0 : SpanFeatureComponent (atomOwner ⟨531,by decide⟩) 1 (⟨615511,88473600,by decide,by decide⟩ : ℚ) (⟨2881,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n531_0_0v (by simp) n531_0_0t0
private theorem n531_0_0j1 : SpanFeatureComponent (atomOwner ⟨531,by decide⟩) 1 (⟨615511,88473600,by decide,by decide⟩ : ℚ) (⟨2881,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n531_0_0v (by simp) n531_0_0t1
private theorem n531_0_0j2 : SpanFeatureComponent (atomOwner ⟨531,by decide⟩) 1 (⟨615511,88473600,by decide,by decide⟩ : ℚ) (⟨2881,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n531_0_0v (by simp) n531_0_0t2
private theorem n531_0_0j3 : SpanFeatureComponent (atomOwner ⟨531,by decide⟩) 1 (⟨615511,88473600,by decide,by decide⟩ : ℚ) (⟨2881,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n531_0_0v (by simp) n531_0_0t3
private theorem n531_0_0j5 : SpanFeatureComponent (atomOwner ⟨531,by decide⟩) 1 (⟨615511,88473600,by decide,by decide⟩ : ℚ) (⟨2881,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n531_0_0v (by simp) n531_0_0t5
private theorem n531_0_0j6 : SpanFeatureComponent (atomOwner ⟨531,by decide⟩) 1 (⟨615511,88473600,by decide,by decide⟩ : ℚ) (⟨2881,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n531_0_0v (fun _ => activeSpan1) n531_0_0t6
private theorem n531_0_0j7 : SpanFeatureComponent (atomOwner ⟨531,by decide⟩) 1 (⟨615511,88473600,by decide,by decide⟩ : ℚ) (⟨2881,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n531_0_0v (by simp) n531_0_0t7
private theorem n531_0_0j8 : SpanFeatureComponent (atomOwner ⟨531,by decide⟩) 1 (⟨615511,88473600,by decide,by decide⟩ : ℚ) (⟨2881,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n531_0_0v (by simp) n531_0_0t8
private theorem n531_0_0j9 : SpanFeatureComponent (atomOwner ⟨531,by decide⟩) 1 (⟨615511,88473600,by decide,by decide⟩ : ℚ) (⟨2881,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n531_0_0v (by simp) n531_0_0t9
private theorem n531_0_0j4 : SpanFeatureComponent (atomOwner ⟨531,by decide⟩) 1 (⟨615511,88473600,by decide,by decide⟩ : ℚ) (⟨2881,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue531_valid endpointValue532_valid endpointPass531_4
private theorem n531_0_0j10 : SpanFeatureComponent (atomOwner ⟨531,by decide⟩) 1 (⟨615511,88473600,by decide,by decide⟩ : ℚ) (⟨2881,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue531_valid endpointValue532_valid endpointPass531_10
theorem atomReplay531 : Numerics.SpanFeatureBounds (atomOwner ⟨531,by decide⟩) (atomSpan ⟨531,by decide⟩) (atomLeft ⟨531,by decide⟩) (atomRight ⟨531,by decide⟩) := by
  have hs : atomSpan ⟨531,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨531,by decide⟩ = (⟨615511,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨531,by decide⟩ = (⟨2881,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n531_0_0j0
  · exact n531_0_0j1
  · exact n531_0_0j2
  · exact n531_0_0j3
  · exact n531_0_0j4
  · exact n531_0_0j5
  · exact n531_0_0j6
  · exact n531_0_0j7
  · exact n531_0_0j8
  · exact n531_0_0j9
  · exact n531_0_0j10
private theorem n532_0_0j0 : SpanFeatureComponent (atomOwner ⟨532,by decide⟩) 1 (⟨2881,409600,by decide,by decide⟩ : ℚ) (⟨629117,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n532_0_0v (by simp) n532_0_0t0
private theorem n532_0_0j1 : SpanFeatureComponent (atomOwner ⟨532,by decide⟩) 1 (⟨2881,409600,by decide,by decide⟩ : ℚ) (⟨629117,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n532_0_0v (by simp) n532_0_0t1
private theorem n532_0_0j2 : SpanFeatureComponent (atomOwner ⟨532,by decide⟩) 1 (⟨2881,409600,by decide,by decide⟩ : ℚ) (⟨629117,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n532_0_0v (by simp) n532_0_0t2
private theorem n532_0_0j3 : SpanFeatureComponent (atomOwner ⟨532,by decide⟩) 1 (⟨2881,409600,by decide,by decide⟩ : ℚ) (⟨629117,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n532_0_0v (by simp) n532_0_0t3
private theorem n532_0_0j5 : SpanFeatureComponent (atomOwner ⟨532,by decide⟩) 1 (⟨2881,409600,by decide,by decide⟩ : ℚ) (⟨629117,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n532_0_0v (by simp) n532_0_0t5
private theorem n532_0_0j6 : SpanFeatureComponent (atomOwner ⟨532,by decide⟩) 1 (⟨2881,409600,by decide,by decide⟩ : ℚ) (⟨629117,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n532_0_0v (fun _ => activeSpan1) n532_0_0t6
private theorem n532_0_0j7 : SpanFeatureComponent (atomOwner ⟨532,by decide⟩) 1 (⟨2881,409600,by decide,by decide⟩ : ℚ) (⟨629117,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n532_0_0v (by simp) n532_0_0t7
private theorem n532_0_0j8 : SpanFeatureComponent (atomOwner ⟨532,by decide⟩) 1 (⟨2881,409600,by decide,by decide⟩ : ℚ) (⟨629117,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n532_0_0v (by simp) n532_0_0t8
private theorem n532_0_0j9 : SpanFeatureComponent (atomOwner ⟨532,by decide⟩) 1 (⟨2881,409600,by decide,by decide⟩ : ℚ) (⟨629117,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n532_0_0v (by simp) n532_0_0t9
private theorem n532_0_0j4 : SpanFeatureComponent (atomOwner ⟨532,by decide⟩) 1 (⟨2881,409600,by decide,by decide⟩ : ℚ) (⟨629117,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue532_valid endpointValue533_valid endpointPass532_4
private theorem n532_0_0j10 : SpanFeatureComponent (atomOwner ⟨532,by decide⟩) 1 (⟨2881,409600,by decide,by decide⟩ : ℚ) (⟨629117,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue532_valid endpointValue533_valid endpointPass532_10
theorem atomReplay532 : Numerics.SpanFeatureBounds (atomOwner ⟨532,by decide⟩) (atomSpan ⟨532,by decide⟩) (atomLeft ⟨532,by decide⟩) (atomRight ⟨532,by decide⟩) := by
  have hs : atomSpan ⟨532,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨532,by decide⟩ = (⟨2881,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨532,by decide⟩ = (⟨629117,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n532_0_0j0
  · exact n532_0_0j1
  · exact n532_0_0j2
  · exact n532_0_0j3
  · exact n532_0_0j4
  · exact n532_0_0j5
  · exact n532_0_0j6
  · exact n532_0_0j7
  · exact n532_0_0j8
  · exact n532_0_0j9
  · exact n532_0_0j10
private theorem n533_0_0j0 : SpanFeatureComponent (atomOwner ⟨533,by decide⟩) 1 (⟨629117,88473600,by decide,by decide⟩ : ℚ) (⟨9937,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n533_0_0v (by simp) n533_0_0t0
private theorem n533_0_0j1 : SpanFeatureComponent (atomOwner ⟨533,by decide⟩) 1 (⟨629117,88473600,by decide,by decide⟩ : ℚ) (⟨9937,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n533_0_0v (by simp) n533_0_0t1
private theorem n533_0_0j2 : SpanFeatureComponent (atomOwner ⟨533,by decide⟩) 1 (⟨629117,88473600,by decide,by decide⟩ : ℚ) (⟨9937,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n533_0_0v (by simp) n533_0_0t2
private theorem n533_0_0j3 : SpanFeatureComponent (atomOwner ⟨533,by decide⟩) 1 (⟨629117,88473600,by decide,by decide⟩ : ℚ) (⟨9937,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n533_0_0v (by simp) n533_0_0t3
private theorem n533_0_0j5 : SpanFeatureComponent (atomOwner ⟨533,by decide⟩) 1 (⟨629117,88473600,by decide,by decide⟩ : ℚ) (⟨9937,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n533_0_0v (by simp) n533_0_0t5
private theorem n533_0_0j6 : SpanFeatureComponent (atomOwner ⟨533,by decide⟩) 1 (⟨629117,88473600,by decide,by decide⟩ : ℚ) (⟨9937,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n533_0_0v (fun _ => activeSpan1) n533_0_0t6
private theorem n533_0_0j7 : SpanFeatureComponent (atomOwner ⟨533,by decide⟩) 1 (⟨629117,88473600,by decide,by decide⟩ : ℚ) (⟨9937,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n533_0_0v (by simp) n533_0_0t7
private theorem n533_0_0j8 : SpanFeatureComponent (atomOwner ⟨533,by decide⟩) 1 (⟨629117,88473600,by decide,by decide⟩ : ℚ) (⟨9937,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n533_0_0v (by simp) n533_0_0t8
private theorem n533_0_0j9 : SpanFeatureComponent (atomOwner ⟨533,by decide⟩) 1 (⟨629117,88473600,by decide,by decide⟩ : ℚ) (⟨9937,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n533_0_0v (by simp) n533_0_0t9
private theorem n533_0_0j4 : SpanFeatureComponent (atomOwner ⟨533,by decide⟩) 1 (⟨629117,88473600,by decide,by decide⟩ : ℚ) (⟨9937,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue533_valid endpointValue534_valid endpointPass533_4
private theorem n533_0_0j10 : SpanFeatureComponent (atomOwner ⟨533,by decide⟩) 1 (⟨629117,88473600,by decide,by decide⟩ : ℚ) (⟨9937,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue533_valid endpointValue534_valid endpointPass533_10
theorem atomReplay533 : Numerics.SpanFeatureBounds (atomOwner ⟨533,by decide⟩) (atomSpan ⟨533,by decide⟩) (atomLeft ⟨533,by decide⟩) (atomRight ⟨533,by decide⟩) := by
  have hs : atomSpan ⟨533,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨533,by decide⟩ = (⟨629117,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨533,by decide⟩ = (⟨9937,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n533_0_0j0
  · exact n533_0_0j1
  · exact n533_0_0j2
  · exact n533_0_0j3
  · exact n533_0_0j4
  · exact n533_0_0j5
  · exact n533_0_0j6
  · exact n533_0_0j7
  · exact n533_0_0j8
  · exact n533_0_0j9
  · exact n533_0_0j10
private theorem n534_0_0j0 : SpanFeatureComponent (atomOwner ⟨534,by decide⟩) 1 (⟨9937,1382400,by decide,by decide⟩ : ℚ) (⟨23809,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n534_0_0v (by simp) n534_0_0t0
private theorem n534_0_0j1 : SpanFeatureComponent (atomOwner ⟨534,by decide⟩) 1 (⟨9937,1382400,by decide,by decide⟩ : ℚ) (⟨23809,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n534_0_0v (by simp) n534_0_0t1
private theorem n534_0_0j2 : SpanFeatureComponent (atomOwner ⟨534,by decide⟩) 1 (⟨9937,1382400,by decide,by decide⟩ : ℚ) (⟨23809,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n534_0_0v (by simp) n534_0_0t2
private theorem n534_0_0j3 : SpanFeatureComponent (atomOwner ⟨534,by decide⟩) 1 (⟨9937,1382400,by decide,by decide⟩ : ℚ) (⟨23809,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n534_0_0v (by simp) n534_0_0t3
private theorem n534_0_0j5 : SpanFeatureComponent (atomOwner ⟨534,by decide⟩) 1 (⟨9937,1382400,by decide,by decide⟩ : ℚ) (⟨23809,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n534_0_0v (by simp) n534_0_0t5
private theorem n534_0_0j6 : SpanFeatureComponent (atomOwner ⟨534,by decide⟩) 1 (⟨9937,1382400,by decide,by decide⟩ : ℚ) (⟨23809,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n534_0_0v (fun _ => activeSpan1) n534_0_0t6
private theorem n534_0_0j7 : SpanFeatureComponent (atomOwner ⟨534,by decide⟩) 1 (⟨9937,1382400,by decide,by decide⟩ : ℚ) (⟨23809,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n534_0_0v (by simp) n534_0_0t7
private theorem n534_0_0j8 : SpanFeatureComponent (atomOwner ⟨534,by decide⟩) 1 (⟨9937,1382400,by decide,by decide⟩ : ℚ) (⟨23809,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n534_0_0v (by simp) n534_0_0t8
private theorem n534_0_0j9 : SpanFeatureComponent (atomOwner ⟨534,by decide⟩) 1 (⟨9937,1382400,by decide,by decide⟩ : ℚ) (⟨23809,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n534_0_0v (by simp) n534_0_0t9
private theorem n534_0_0j4 : SpanFeatureComponent (atomOwner ⟨534,by decide⟩) 1 (⟨9937,1382400,by decide,by decide⟩ : ℚ) (⟨23809,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue534_valid endpointValue535_valid endpointPass534_4
private theorem n534_0_0j10 : SpanFeatureComponent (atomOwner ⟨534,by decide⟩) 1 (⟨9937,1382400,by decide,by decide⟩ : ℚ) (⟨23809,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue534_valid endpointValue535_valid endpointPass534_10
theorem atomReplay534 : Numerics.SpanFeatureBounds (atomOwner ⟨534,by decide⟩) (atomSpan ⟨534,by decide⟩) (atomLeft ⟨534,by decide⟩) (atomRight ⟨534,by decide⟩) := by
  have hs : atomSpan ⟨534,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨534,by decide⟩ = (⟨9937,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨534,by decide⟩ = (⟨23809,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n534_0_0j0
  · exact n534_0_0j1
  · exact n534_0_0j2
  · exact n534_0_0j3
  · exact n534_0_0j4
  · exact n534_0_0j5
  · exact n534_0_0j6
  · exact n534_0_0j7
  · exact n534_0_0j8
  · exact n534_0_0j9
  · exact n534_0_0j10
private theorem n535_0_0j0 : SpanFeatureComponent (atomOwner ⟨535,by decide⟩) 1 (⟨23809,3276800,by decide,by decide⟩ : ℚ) (⟨81217,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n535_0_0v (by simp) n535_0_0t0
private theorem n535_0_0j1 : SpanFeatureComponent (atomOwner ⟨535,by decide⟩) 1 (⟨23809,3276800,by decide,by decide⟩ : ℚ) (⟨81217,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n535_0_0v (by simp) n535_0_0t1
private theorem n535_0_0j2 : SpanFeatureComponent (atomOwner ⟨535,by decide⟩) 1 (⟨23809,3276800,by decide,by decide⟩ : ℚ) (⟨81217,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n535_0_0v (by simp) n535_0_0t2
private theorem n535_0_0j3 : SpanFeatureComponent (atomOwner ⟨535,by decide⟩) 1 (⟨23809,3276800,by decide,by decide⟩ : ℚ) (⟨81217,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n535_0_0v (by simp) n535_0_0t3
private theorem n535_0_0j5 : SpanFeatureComponent (atomOwner ⟨535,by decide⟩) 1 (⟨23809,3276800,by decide,by decide⟩ : ℚ) (⟨81217,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n535_0_0v (by simp) n535_0_0t5
private theorem n535_0_0j6 : SpanFeatureComponent (atomOwner ⟨535,by decide⟩) 1 (⟨23809,3276800,by decide,by decide⟩ : ℚ) (⟨81217,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n535_0_0v (fun _ => activeSpan1) n535_0_0t6
private theorem n535_0_0j7 : SpanFeatureComponent (atomOwner ⟨535,by decide⟩) 1 (⟨23809,3276800,by decide,by decide⟩ : ℚ) (⟨81217,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n535_0_0v (by simp) n535_0_0t7
private theorem n535_0_0j8 : SpanFeatureComponent (atomOwner ⟨535,by decide⟩) 1 (⟨23809,3276800,by decide,by decide⟩ : ℚ) (⟨81217,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n535_0_0v (by simp) n535_0_0t8
private theorem n535_0_0j9 : SpanFeatureComponent (atomOwner ⟨535,by decide⟩) 1 (⟨23809,3276800,by decide,by decide⟩ : ℚ) (⟨81217,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n535_0_0v (by simp) n535_0_0t9
private theorem n535_0_0j4 : SpanFeatureComponent (atomOwner ⟨535,by decide⟩) 1 (⟨23809,3276800,by decide,by decide⟩ : ℚ) (⟨81217,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue535_valid endpointValue536_valid endpointPass535_4
private theorem n535_0_0j10 : SpanFeatureComponent (atomOwner ⟨535,by decide⟩) 1 (⟨23809,3276800,by decide,by decide⟩ : ℚ) (⟨81217,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue535_valid endpointValue536_valid endpointPass535_10
theorem atomReplay535 : Numerics.SpanFeatureBounds (atomOwner ⟨535,by decide⟩) (atomSpan ⟨535,by decide⟩) (atomLeft ⟨535,by decide⟩) (atomRight ⟨535,by decide⟩) := by
  have hs : atomSpan ⟨535,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨535,by decide⟩ = (⟨23809,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨535,by decide⟩ = (⟨81217,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n535_0_0j0
  · exact n535_0_0j1
  · exact n535_0_0j2
  · exact n535_0_0j3
  · exact n535_0_0j4
  · exact n535_0_0j5
  · exact n535_0_0j6
  · exact n535_0_0j7
  · exact n535_0_0j8
  · exact n535_0_0j9
  · exact n535_0_0j10
private theorem n536_0_0j0 : SpanFeatureComponent (atomOwner ⟨536,by decide⟩) 1 (⟨81217,11059200,by decide,by decide⟩ : ℚ) (⟨656641,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n536_0_0v (by simp) n536_0_0t0
private theorem n536_0_0j1 : SpanFeatureComponent (atomOwner ⟨536,by decide⟩) 1 (⟨81217,11059200,by decide,by decide⟩ : ℚ) (⟨656641,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n536_0_0v (by simp) n536_0_0t1
private theorem n536_0_0j2 : SpanFeatureComponent (atomOwner ⟨536,by decide⟩) 1 (⟨81217,11059200,by decide,by decide⟩ : ℚ) (⟨656641,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n536_0_0v (by simp) n536_0_0t2
private theorem n536_0_0j3 : SpanFeatureComponent (atomOwner ⟨536,by decide⟩) 1 (⟨81217,11059200,by decide,by decide⟩ : ℚ) (⟨656641,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n536_0_0v (by simp) n536_0_0t3
private theorem n536_0_0j5 : SpanFeatureComponent (atomOwner ⟨536,by decide⟩) 1 (⟨81217,11059200,by decide,by decide⟩ : ℚ) (⟨656641,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n536_0_0v (by simp) n536_0_0t5
private theorem n536_0_0j6 : SpanFeatureComponent (atomOwner ⟨536,by decide⟩) 1 (⟨81217,11059200,by decide,by decide⟩ : ℚ) (⟨656641,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n536_0_0v (fun _ => activeSpan1) n536_0_0t6
private theorem n536_0_0j7 : SpanFeatureComponent (atomOwner ⟨536,by decide⟩) 1 (⟨81217,11059200,by decide,by decide⟩ : ℚ) (⟨656641,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n536_0_0v (by simp) n536_0_0t7
private theorem n536_0_0j8 : SpanFeatureComponent (atomOwner ⟨536,by decide⟩) 1 (⟨81217,11059200,by decide,by decide⟩ : ℚ) (⟨656641,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n536_0_0v (by simp) n536_0_0t8
private theorem n536_0_0j9 : SpanFeatureComponent (atomOwner ⟨536,by decide⟩) 1 (⟨81217,11059200,by decide,by decide⟩ : ℚ) (⟨656641,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n536_0_0v (by simp) n536_0_0t9
private theorem n536_0_0j4 : SpanFeatureComponent (atomOwner ⟨536,by decide⟩) 1 (⟨81217,11059200,by decide,by decide⟩ : ℚ) (⟨656641,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue536_valid endpointValue537_valid endpointPass536_4
private theorem n536_0_0j10 : SpanFeatureComponent (atomOwner ⟨536,by decide⟩) 1 (⟨81217,11059200,by decide,by decide⟩ : ℚ) (⟨656641,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue536_valid endpointValue537_valid endpointPass536_10
theorem atomReplay536 : Numerics.SpanFeatureBounds (atomOwner ⟨536,by decide⟩) (atomSpan ⟨536,by decide⟩) (atomLeft ⟨536,by decide⟩) (atomRight ⟨536,by decide⟩) := by
  have hs : atomSpan ⟨536,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨536,by decide⟩ = (⟨81217,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨536,by decide⟩ = (⟨656641,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n536_0_0j0
  · exact n536_0_0j1
  · exact n536_0_0j2
  · exact n536_0_0j3
  · exact n536_0_0j4
  · exact n536_0_0j5
  · exact n536_0_0j6
  · exact n536_0_0j7
  · exact n536_0_0j8
  · exact n536_0_0j9
  · exact n536_0_0j10
private theorem n537_0_0j0 : SpanFeatureComponent (atomOwner ⟨537,by decide⟩) 1 (⟨656641,88473600,by decide,by decide⟩ : ℚ) (⟨3,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n537_0_0v (by simp) n537_0_0t0
private theorem n537_0_0j1 : SpanFeatureComponent (atomOwner ⟨537,by decide⟩) 1 (⟨656641,88473600,by decide,by decide⟩ : ℚ) (⟨3,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n537_0_0v (by simp) n537_0_0t1
private theorem n537_0_0j2 : SpanFeatureComponent (atomOwner ⟨537,by decide⟩) 1 (⟨656641,88473600,by decide,by decide⟩ : ℚ) (⟨3,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n537_0_0v (by simp) n537_0_0t2
private theorem n537_0_0j3 : SpanFeatureComponent (atomOwner ⟨537,by decide⟩) 1 (⟨656641,88473600,by decide,by decide⟩ : ℚ) (⟨3,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n537_0_0v (by simp) n537_0_0t3
private theorem n537_0_0j5 : SpanFeatureComponent (atomOwner ⟨537,by decide⟩) 1 (⟨656641,88473600,by decide,by decide⟩ : ℚ) (⟨3,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n537_0_0v (by simp) n537_0_0t5
private theorem n537_0_0j6 : SpanFeatureComponent (atomOwner ⟨537,by decide⟩) 1 (⟨656641,88473600,by decide,by decide⟩ : ℚ) (⟨3,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n537_0_0v (fun _ => activeSpan1) n537_0_0t6
private theorem n537_0_0j7 : SpanFeatureComponent (atomOwner ⟨537,by decide⟩) 1 (⟨656641,88473600,by decide,by decide⟩ : ℚ) (⟨3,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n537_0_0v (by simp) n537_0_0t7
private theorem n537_0_0j8 : SpanFeatureComponent (atomOwner ⟨537,by decide⟩) 1 (⟨656641,88473600,by decide,by decide⟩ : ℚ) (⟨3,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n537_0_0v (by simp) n537_0_0t8
private theorem n537_0_0j9 : SpanFeatureComponent (atomOwner ⟨537,by decide⟩) 1 (⟨656641,88473600,by decide,by decide⟩ : ℚ) (⟨3,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n537_0_0v (by simp) n537_0_0t9
private theorem n537_0_0j4 : SpanFeatureComponent (atomOwner ⟨537,by decide⟩) 1 (⟨656641,88473600,by decide,by decide⟩ : ℚ) (⟨3,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue537_valid endpointValue538_valid endpointPass537_4
private theorem n537_0_0j10 : SpanFeatureComponent (atomOwner ⟨537,by decide⟩) 1 (⟨656641,88473600,by decide,by decide⟩ : ℚ) (⟨3,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue537_valid endpointValue538_valid endpointPass537_10
theorem atomReplay537 : Numerics.SpanFeatureBounds (atomOwner ⟨537,by decide⟩) (atomSpan ⟨537,by decide⟩) (atomLeft ⟨537,by decide⟩) (atomRight ⟨537,by decide⟩) := by
  have hs : atomSpan ⟨537,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨537,by decide⟩ = (⟨656641,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨537,by decide⟩ = (⟨3,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n537_0_0j0
  · exact n537_0_0j1
  · exact n537_0_0j2
  · exact n537_0_0j3
  · exact n537_0_0j4
  · exact n537_0_0j5
  · exact n537_0_0j6
  · exact n537_0_0j7
  · exact n537_0_0j8
  · exact n537_0_0j9
  · exact n537_0_0j10
private theorem n538_0_0j0 : SpanFeatureComponent (atomOwner ⟨538,by decide⟩) 1 (⟨3,400,by decide,by decide⟩ : ℚ) (⟨670463,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n538_0_0v (by simp) n538_0_0t0
private theorem n538_0_0j1 : SpanFeatureComponent (atomOwner ⟨538,by decide⟩) 1 (⟨3,400,by decide,by decide⟩ : ℚ) (⟨670463,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n538_0_0v (by simp) n538_0_0t1
private theorem n538_0_0j2 : SpanFeatureComponent (atomOwner ⟨538,by decide⟩) 1 (⟨3,400,by decide,by decide⟩ : ℚ) (⟨670463,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n538_0_0v (by simp) n538_0_0t2
private theorem n538_0_0j3 : SpanFeatureComponent (atomOwner ⟨538,by decide⟩) 1 (⟨3,400,by decide,by decide⟩ : ℚ) (⟨670463,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n538_0_0v (by simp) n538_0_0t3
private theorem n538_0_0j5 : SpanFeatureComponent (atomOwner ⟨538,by decide⟩) 1 (⟨3,400,by decide,by decide⟩ : ℚ) (⟨670463,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n538_0_0v (by simp) n538_0_0t5
private theorem n538_0_0j6 : SpanFeatureComponent (atomOwner ⟨538,by decide⟩) 1 (⟨3,400,by decide,by decide⟩ : ℚ) (⟨670463,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n538_0_0v (fun _ => activeSpan1) n538_0_0t6
private theorem n538_0_0j7 : SpanFeatureComponent (atomOwner ⟨538,by decide⟩) 1 (⟨3,400,by decide,by decide⟩ : ℚ) (⟨670463,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n538_0_0v (by simp) n538_0_0t7
private theorem n538_0_0j8 : SpanFeatureComponent (atomOwner ⟨538,by decide⟩) 1 (⟨3,400,by decide,by decide⟩ : ℚ) (⟨670463,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n538_0_0v (by simp) n538_0_0t8
private theorem n538_0_0j9 : SpanFeatureComponent (atomOwner ⟨538,by decide⟩) 1 (⟨3,400,by decide,by decide⟩ : ℚ) (⟨670463,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n538_0_0v (by simp) n538_0_0t9
private theorem n538_0_0j4 : SpanFeatureComponent (atomOwner ⟨538,by decide⟩) 1 (⟨3,400,by decide,by decide⟩ : ℚ) (⟨670463,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue538_valid endpointValue539_valid endpointPass538_4
private theorem n538_0_0j10 : SpanFeatureComponent (atomOwner ⟨538,by decide⟩) 1 (⟨3,400,by decide,by decide⟩ : ℚ) (⟨670463,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue538_valid endpointValue539_valid endpointPass538_10
theorem atomReplay538 : Numerics.SpanFeatureBounds (atomOwner ⟨538,by decide⟩) (atomSpan ⟨538,by decide⟩) (atomLeft ⟨538,by decide⟩) (atomRight ⟨538,by decide⟩) := by
  have hs : atomSpan ⟨538,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨538,by decide⟩ = (⟨3,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨538,by decide⟩ = (⟨670463,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n538_0_0j0
  · exact n538_0_0j1
  · exact n538_0_0j2
  · exact n538_0_0j3
  · exact n538_0_0j4
  · exact n538_0_0j5
  · exact n538_0_0j6
  · exact n538_0_0j7
  · exact n538_0_0j8
  · exact n538_0_0j9
  · exact n538_0_0j10
private theorem n539_0_0j0 : SpanFeatureComponent (atomOwner ⟨539,by decide⟩) 1 (⟨670463,88473600,by decide,by decide⟩ : ℚ) (⟨84671,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n539_0_0v (by simp) n539_0_0t0
private theorem n539_0_0j1 : SpanFeatureComponent (atomOwner ⟨539,by decide⟩) 1 (⟨670463,88473600,by decide,by decide⟩ : ℚ) (⟨84671,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n539_0_0v (by simp) n539_0_0t1
private theorem n539_0_0j2 : SpanFeatureComponent (atomOwner ⟨539,by decide⟩) 1 (⟨670463,88473600,by decide,by decide⟩ : ℚ) (⟨84671,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n539_0_0v (by simp) n539_0_0t2
private theorem n539_0_0j3 : SpanFeatureComponent (atomOwner ⟨539,by decide⟩) 1 (⟨670463,88473600,by decide,by decide⟩ : ℚ) (⟨84671,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n539_0_0v (by simp) n539_0_0t3
private theorem n539_0_0j5 : SpanFeatureComponent (atomOwner ⟨539,by decide⟩) 1 (⟨670463,88473600,by decide,by decide⟩ : ℚ) (⟨84671,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n539_0_0v (by simp) n539_0_0t5
private theorem n539_0_0j6 : SpanFeatureComponent (atomOwner ⟨539,by decide⟩) 1 (⟨670463,88473600,by decide,by decide⟩ : ℚ) (⟨84671,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n539_0_0v (fun _ => activeSpan1) n539_0_0t6
private theorem n539_0_0j7 : SpanFeatureComponent (atomOwner ⟨539,by decide⟩) 1 (⟨670463,88473600,by decide,by decide⟩ : ℚ) (⟨84671,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n539_0_0v (by simp) n539_0_0t7
private theorem n539_0_0j8 : SpanFeatureComponent (atomOwner ⟨539,by decide⟩) 1 (⟨670463,88473600,by decide,by decide⟩ : ℚ) (⟨84671,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n539_0_0v (by simp) n539_0_0t8
private theorem n539_0_0j9 : SpanFeatureComponent (atomOwner ⟨539,by decide⟩) 1 (⟨670463,88473600,by decide,by decide⟩ : ℚ) (⟨84671,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n539_0_0v (by simp) n539_0_0t9
private theorem n539_0_0j4 : SpanFeatureComponent (atomOwner ⟨539,by decide⟩) 1 (⟨670463,88473600,by decide,by decide⟩ : ℚ) (⟨84671,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue539_valid endpointValue540_valid endpointPass539_4
private theorem n539_0_0j10 : SpanFeatureComponent (atomOwner ⟨539,by decide⟩) 1 (⟨670463,88473600,by decide,by decide⟩ : ℚ) (⟨84671,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue539_valid endpointValue540_valid endpointPass539_10
theorem atomReplay539 : Numerics.SpanFeatureBounds (atomOwner ⟨539,by decide⟩) (atomSpan ⟨539,by decide⟩) (atomLeft ⟨539,by decide⟩) (atomRight ⟨539,by decide⟩) := by
  have hs : atomSpan ⟨539,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨539,by decide⟩ = (⟨670463,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨539,by decide⟩ = (⟨84671,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n539_0_0j0
  · exact n539_0_0j1
  · exact n539_0_0j2
  · exact n539_0_0j3
  · exact n539_0_0j4
  · exact n539_0_0j5
  · exact n539_0_0j6
  · exact n539_0_0j7
  · exact n539_0_0j8
  · exact n539_0_0j9
  · exact n539_0_0j10
private theorem n540_0_0j0 : SpanFeatureComponent (atomOwner ⟨540,by decide⟩) 1 (⟨84671,11059200,by decide,by decide⟩ : ℚ) (⟨25343,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n540_0_0v (by simp) n540_0_0t0
private theorem n540_0_0j1 : SpanFeatureComponent (atomOwner ⟨540,by decide⟩) 1 (⟨84671,11059200,by decide,by decide⟩ : ℚ) (⟨25343,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n540_0_0v (by simp) n540_0_0t1
private theorem n540_0_0j2 : SpanFeatureComponent (atomOwner ⟨540,by decide⟩) 1 (⟨84671,11059200,by decide,by decide⟩ : ℚ) (⟨25343,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n540_0_0v (by simp) n540_0_0t2
private theorem n540_0_0j3 : SpanFeatureComponent (atomOwner ⟨540,by decide⟩) 1 (⟨84671,11059200,by decide,by decide⟩ : ℚ) (⟨25343,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n540_0_0v (by simp) n540_0_0t3
private theorem n540_0_0j5 : SpanFeatureComponent (atomOwner ⟨540,by decide⟩) 1 (⟨84671,11059200,by decide,by decide⟩ : ℚ) (⟨25343,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n540_0_0v (by simp) n540_0_0t5
private theorem n540_0_0j6 : SpanFeatureComponent (atomOwner ⟨540,by decide⟩) 1 (⟨84671,11059200,by decide,by decide⟩ : ℚ) (⟨25343,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n540_0_0v (fun _ => activeSpan1) n540_0_0t6
private theorem n540_0_0j7 : SpanFeatureComponent (atomOwner ⟨540,by decide⟩) 1 (⟨84671,11059200,by decide,by decide⟩ : ℚ) (⟨25343,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n540_0_0v (by simp) n540_0_0t7
private theorem n540_0_0j8 : SpanFeatureComponent (atomOwner ⟨540,by decide⟩) 1 (⟨84671,11059200,by decide,by decide⟩ : ℚ) (⟨25343,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n540_0_0v (by simp) n540_0_0t8
private theorem n540_0_0j9 : SpanFeatureComponent (atomOwner ⟨540,by decide⟩) 1 (⟨84671,11059200,by decide,by decide⟩ : ℚ) (⟨25343,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n540_0_0v (by simp) n540_0_0t9
private theorem n540_0_0j4 : SpanFeatureComponent (atomOwner ⟨540,by decide⟩) 1 (⟨84671,11059200,by decide,by decide⟩ : ℚ) (⟨25343,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue540_valid endpointValue541_valid endpointPass540_4
private theorem n540_0_0j10 : SpanFeatureComponent (atomOwner ⟨540,by decide⟩) 1 (⟨84671,11059200,by decide,by decide⟩ : ℚ) (⟨25343,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue540_valid endpointValue541_valid endpointPass540_10
theorem atomReplay540 : Numerics.SpanFeatureBounds (atomOwner ⟨540,by decide⟩) (atomSpan ⟨540,by decide⟩) (atomLeft ⟨540,by decide⟩) (atomRight ⟨540,by decide⟩) := by
  have hs : atomSpan ⟨540,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨540,by decide⟩ = (⟨84671,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨540,by decide⟩ = (⟨25343,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n540_0_0j0
  · exact n540_0_0j1
  · exact n540_0_0j2
  · exact n540_0_0j3
  · exact n540_0_0j4
  · exact n540_0_0j5
  · exact n540_0_0j6
  · exact n540_0_0j7
  · exact n540_0_0j8
  · exact n540_0_0j9
  · exact n540_0_0j10
private theorem n541_0_0j0 : SpanFeatureComponent (atomOwner ⟨541,by decide⟩) 1 (⟨25343,3276800,by decide,by decide⟩ : ℚ) (⟨10799,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n541_0_0v (by simp) n541_0_0t0
private theorem n541_0_0j1 : SpanFeatureComponent (atomOwner ⟨541,by decide⟩) 1 (⟨25343,3276800,by decide,by decide⟩ : ℚ) (⟨10799,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n541_0_0v (by simp) n541_0_0t1
private theorem n541_0_0j2 : SpanFeatureComponent (atomOwner ⟨541,by decide⟩) 1 (⟨25343,3276800,by decide,by decide⟩ : ℚ) (⟨10799,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n541_0_0v (by simp) n541_0_0t2
private theorem n541_0_0j3 : SpanFeatureComponent (atomOwner ⟨541,by decide⟩) 1 (⟨25343,3276800,by decide,by decide⟩ : ℚ) (⟨10799,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n541_0_0v (by simp) n541_0_0t3
private theorem n541_0_0j5 : SpanFeatureComponent (atomOwner ⟨541,by decide⟩) 1 (⟨25343,3276800,by decide,by decide⟩ : ℚ) (⟨10799,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n541_0_0v (by simp) n541_0_0t5
private theorem n541_0_0j6 : SpanFeatureComponent (atomOwner ⟨541,by decide⟩) 1 (⟨25343,3276800,by decide,by decide⟩ : ℚ) (⟨10799,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n541_0_0v (fun _ => activeSpan1) n541_0_0t6
private theorem n541_0_0j7 : SpanFeatureComponent (atomOwner ⟨541,by decide⟩) 1 (⟨25343,3276800,by decide,by decide⟩ : ℚ) (⟨10799,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n541_0_0v (by simp) n541_0_0t7
private theorem n541_0_0j8 : SpanFeatureComponent (atomOwner ⟨541,by decide⟩) 1 (⟨25343,3276800,by decide,by decide⟩ : ℚ) (⟨10799,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n541_0_0v (by simp) n541_0_0t8
private theorem n541_0_0j9 : SpanFeatureComponent (atomOwner ⟨541,by decide⟩) 1 (⟨25343,3276800,by decide,by decide⟩ : ℚ) (⟨10799,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n541_0_0v (by simp) n541_0_0t9
private theorem n541_0_0j4 : SpanFeatureComponent (atomOwner ⟨541,by decide⟩) 1 (⟨25343,3276800,by decide,by decide⟩ : ℚ) (⟨10799,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue541_valid endpointValue542_valid endpointPass541_4
private theorem n541_0_0j10 : SpanFeatureComponent (atomOwner ⟨541,by decide⟩) 1 (⟨25343,3276800,by decide,by decide⟩ : ℚ) (⟨10799,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue541_valid endpointValue542_valid endpointPass541_10
theorem atomReplay541 : Numerics.SpanFeatureBounds (atomOwner ⟨541,by decide⟩) (atomSpan ⟨541,by decide⟩) (atomLeft ⟨541,by decide⟩) (atomRight ⟨541,by decide⟩) := by
  have hs : atomSpan ⟨541,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨541,by decide⟩ = (⟨25343,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨541,by decide⟩ = (⟨10799,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n541_0_0j0
  · exact n541_0_0j1
  · exact n541_0_0j2
  · exact n541_0_0j3
  · exact n541_0_0j4
  · exact n541_0_0j5
  · exact n541_0_0j6
  · exact n541_0_0j7
  · exact n541_0_0j8
  · exact n541_0_0j9
  · exact n541_0_0j10
private theorem n542_0_0j0 : SpanFeatureComponent (atomOwner ⟨542,by decide⟩) 1 (⟨10799,1382400,by decide,by decide⟩ : ℚ) (⟨697987,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n542_0_0v (by simp) n542_0_0t0
private theorem n542_0_0j1 : SpanFeatureComponent (atomOwner ⟨542,by decide⟩) 1 (⟨10799,1382400,by decide,by decide⟩ : ℚ) (⟨697987,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n542_0_0v (by simp) n542_0_0t1
private theorem n542_0_0j2 : SpanFeatureComponent (atomOwner ⟨542,by decide⟩) 1 (⟨10799,1382400,by decide,by decide⟩ : ℚ) (⟨697987,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n542_0_0v (by simp) n542_0_0t2
private theorem n542_0_0j3 : SpanFeatureComponent (atomOwner ⟨542,by decide⟩) 1 (⟨10799,1382400,by decide,by decide⟩ : ℚ) (⟨697987,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n542_0_0v (by simp) n542_0_0t3
private theorem n542_0_0j5 : SpanFeatureComponent (atomOwner ⟨542,by decide⟩) 1 (⟨10799,1382400,by decide,by decide⟩ : ℚ) (⟨697987,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n542_0_0v (by simp) n542_0_0t5
private theorem n542_0_0j6 : SpanFeatureComponent (atomOwner ⟨542,by decide⟩) 1 (⟨10799,1382400,by decide,by decide⟩ : ℚ) (⟨697987,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n542_0_0v (fun _ => activeSpan1) n542_0_0t6
private theorem n542_0_0j7 : SpanFeatureComponent (atomOwner ⟨542,by decide⟩) 1 (⟨10799,1382400,by decide,by decide⟩ : ℚ) (⟨697987,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n542_0_0v (by simp) n542_0_0t7
private theorem n542_0_0j8 : SpanFeatureComponent (atomOwner ⟨542,by decide⟩) 1 (⟨10799,1382400,by decide,by decide⟩ : ℚ) (⟨697987,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n542_0_0v (by simp) n542_0_0t8
private theorem n542_0_0j9 : SpanFeatureComponent (atomOwner ⟨542,by decide⟩) 1 (⟨10799,1382400,by decide,by decide⟩ : ℚ) (⟨697987,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n542_0_0v (by simp) n542_0_0t9
private theorem n542_0_0j4 : SpanFeatureComponent (atomOwner ⟨542,by decide⟩) 1 (⟨10799,1382400,by decide,by decide⟩ : ℚ) (⟨697987,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue542_valid endpointValue543_valid endpointPass542_4
private theorem n542_0_0j10 : SpanFeatureComponent (atomOwner ⟨542,by decide⟩) 1 (⟨10799,1382400,by decide,by decide⟩ : ℚ) (⟨697987,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue542_valid endpointValue543_valid endpointPass542_10
theorem atomReplay542 : Numerics.SpanFeatureBounds (atomOwner ⟨542,by decide⟩) (atomSpan ⟨542,by decide⟩) (atomLeft ⟨542,by decide⟩) (atomRight ⟨542,by decide⟩) := by
  have hs : atomSpan ⟨542,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨542,by decide⟩ = (⟨10799,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨542,by decide⟩ = (⟨697987,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n542_0_0j0
  · exact n542_0_0j1
  · exact n542_0_0j2
  · exact n542_0_0j3
  · exact n542_0_0j4
  · exact n542_0_0j5
  · exact n542_0_0j6
  · exact n542_0_0j7
  · exact n542_0_0j8
  · exact n542_0_0j9
  · exact n542_0_0j10
private theorem n543_0_0j0 : SpanFeatureComponent (atomOwner ⟨543,by decide⟩) 1 (⟨697987,88473600,by decide,by decide⟩ : ℚ) (⟨3263,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n543_0_0v (by simp) n543_0_0t0
private theorem n543_0_0j1 : SpanFeatureComponent (atomOwner ⟨543,by decide⟩) 1 (⟨697987,88473600,by decide,by decide⟩ : ℚ) (⟨3263,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n543_0_0v (by simp) n543_0_0t1
private theorem n543_0_0j2 : SpanFeatureComponent (atomOwner ⟨543,by decide⟩) 1 (⟨697987,88473600,by decide,by decide⟩ : ℚ) (⟨3263,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n543_0_0v (by simp) n543_0_0t2
private theorem n543_0_0j3 : SpanFeatureComponent (atomOwner ⟨543,by decide⟩) 1 (⟨697987,88473600,by decide,by decide⟩ : ℚ) (⟨3263,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n543_0_0v (by simp) n543_0_0t3
private theorem n543_0_0j5 : SpanFeatureComponent (atomOwner ⟨543,by decide⟩) 1 (⟨697987,88473600,by decide,by decide⟩ : ℚ) (⟨3263,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n543_0_0v (by simp) n543_0_0t5
private theorem n543_0_0j6 : SpanFeatureComponent (atomOwner ⟨543,by decide⟩) 1 (⟨697987,88473600,by decide,by decide⟩ : ℚ) (⟨3263,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n543_0_0v (fun _ => activeSpan1) n543_0_0t6
private theorem n543_0_0j7 : SpanFeatureComponent (atomOwner ⟨543,by decide⟩) 1 (⟨697987,88473600,by decide,by decide⟩ : ℚ) (⟨3263,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n543_0_0v (by simp) n543_0_0t7
private theorem n543_0_0j8 : SpanFeatureComponent (atomOwner ⟨543,by decide⟩) 1 (⟨697987,88473600,by decide,by decide⟩ : ℚ) (⟨3263,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n543_0_0v (by simp) n543_0_0t8
private theorem n543_0_0j9 : SpanFeatureComponent (atomOwner ⟨543,by decide⟩) 1 (⟨697987,88473600,by decide,by decide⟩ : ℚ) (⟨3263,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n543_0_0v (by simp) n543_0_0t9
private theorem n543_0_0j4 : SpanFeatureComponent (atomOwner ⟨543,by decide⟩) 1 (⟨697987,88473600,by decide,by decide⟩ : ℚ) (⟨3263,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue543_valid endpointValue544_valid endpointPass543_4
private theorem n543_0_0j10 : SpanFeatureComponent (atomOwner ⟨543,by decide⟩) 1 (⟨697987,88473600,by decide,by decide⟩ : ℚ) (⟨3263,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue543_valid endpointValue544_valid endpointPass543_10
theorem atomReplay543 : Numerics.SpanFeatureBounds (atomOwner ⟨543,by decide⟩) (atomSpan ⟨543,by decide⟩) (atomLeft ⟨543,by decide⟩) (atomRight ⟨543,by decide⟩) := by
  have hs : atomSpan ⟨543,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨543,by decide⟩ = (⟨697987,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨543,by decide⟩ = (⟨3263,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n543_0_0j0
  · exact n543_0_0j1
  · exact n543_0_0j2
  · exact n543_0_0j3
  · exact n543_0_0j4
  · exact n543_0_0j5
  · exact n543_0_0j6
  · exact n543_0_0j7
  · exact n543_0_0j8
  · exact n543_0_0j9
  · exact n543_0_0j10

theorem replayPart16 : CoversIndices AtomReplayed 512 544 := by
  refine coversIndices_of_fin (P := AtomReplayed) 512 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay512
  · intro h
    exact atomReplay513
  · intro h
    exact atomReplay514
  · intro h
    exact atomReplay515
  · intro h
    exact atomReplay516
  · intro h
    exact atomReplay517
  · intro h
    exact atomReplay518
  · intro h
    exact atomReplay519
  · intro h
    exact atomReplay520
  · intro h
    exact atomReplay521
  · intro h
    exact atomReplay522
  · intro h
    exact atomReplay523
  · intro h
    exact atomReplay524
  · intro h
    exact atomReplay525
  · intro h
    exact atomReplay526
  · intro h
    exact atomReplay527
  · intro h
    exact atomReplay528
  · intro h
    exact atomReplay529
  · intro h
    exact atomReplay530
  · intro h
    exact atomReplay531
  · intro h
    exact atomReplay532
  · intro h
    exact atomReplay533
  · intro h
    exact atomReplay534
  · intro h
    exact atomReplay535
  · intro h
    exact atomReplay536
  · intro h
    exact atomReplay537
  · intro h
    exact atomReplay538
  · intro h
    exact atomReplay539
  · intro h
    exact atomReplay540
  · intro h
    exact atomReplay541
  · intro h
    exact atomReplay542
  · intro h
    exact atomReplay543
end Frankl.CertificateFeature
