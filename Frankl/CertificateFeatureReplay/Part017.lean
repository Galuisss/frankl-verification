import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part017
import Frankl.CertificateFeatureReplay.Part015
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part001
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n544_0_0j0 : SpanFeatureComponent (atomOwner ⟨544,by decide⟩) 1 (⟨3263,409600,by decide,by decide⟩ : ℚ) (⟨711593,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n544_0_0v (by simp) n544_0_0t0
private theorem n544_0_0j1 : SpanFeatureComponent (atomOwner ⟨544,by decide⟩) 1 (⟨3263,409600,by decide,by decide⟩ : ℚ) (⟨711593,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n544_0_0v (by simp) n544_0_0t1
private theorem n544_0_0j2 : SpanFeatureComponent (atomOwner ⟨544,by decide⟩) 1 (⟨3263,409600,by decide,by decide⟩ : ℚ) (⟨711593,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n544_0_0v (by simp) n544_0_0t2
private theorem n544_0_0j3 : SpanFeatureComponent (atomOwner ⟨544,by decide⟩) 1 (⟨3263,409600,by decide,by decide⟩ : ℚ) (⟨711593,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n544_0_0v (by simp) n544_0_0t3
private theorem n544_0_0j5 : SpanFeatureComponent (atomOwner ⟨544,by decide⟩) 1 (⟨3263,409600,by decide,by decide⟩ : ℚ) (⟨711593,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n544_0_0v (by simp) n544_0_0t5
private theorem n544_0_0j6 : SpanFeatureComponent (atomOwner ⟨544,by decide⟩) 1 (⟨3263,409600,by decide,by decide⟩ : ℚ) (⟨711593,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n544_0_0v (fun _ => activeSpan1) n544_0_0t6
private theorem n544_0_0j7 : SpanFeatureComponent (atomOwner ⟨544,by decide⟩) 1 (⟨3263,409600,by decide,by decide⟩ : ℚ) (⟨711593,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n544_0_0v (by simp) n544_0_0t7
private theorem n544_0_0j8 : SpanFeatureComponent (atomOwner ⟨544,by decide⟩) 1 (⟨3263,409600,by decide,by decide⟩ : ℚ) (⟨711593,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n544_0_0v (by simp) n544_0_0t8
private theorem n544_0_0j9 : SpanFeatureComponent (atomOwner ⟨544,by decide⟩) 1 (⟨3263,409600,by decide,by decide⟩ : ℚ) (⟨711593,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n544_0_0v (by simp) n544_0_0t9
private theorem n544_0_0j4 : SpanFeatureComponent (atomOwner ⟨544,by decide⟩) 1 (⟨3263,409600,by decide,by decide⟩ : ℚ) (⟨711593,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue544_valid endpointValue545_valid endpointPass544_4
private theorem n544_0_0j10 : SpanFeatureComponent (atomOwner ⟨544,by decide⟩) 1 (⟨3263,409600,by decide,by decide⟩ : ℚ) (⟨711593,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue544_valid endpointValue545_valid endpointPass544_10
theorem atomReplay544 : Numerics.SpanFeatureBounds (atomOwner ⟨544,by decide⟩) (atomSpan ⟨544,by decide⟩) (atomLeft ⟨544,by decide⟩) (atomRight ⟨544,by decide⟩) := by
  have hs : atomSpan ⟨544,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨544,by decide⟩ = (⟨3263,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨544,by decide⟩ = (⟨711593,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n544_0_0j0
  · exact n544_0_0j1
  · exact n544_0_0j2
  · exact n544_0_0j3
  · exact n544_0_0j4
  · exact n544_0_0j5
  · exact n544_0_0j6
  · exact n544_0_0j7
  · exact n544_0_0j8
  · exact n544_0_0j9
  · exact n544_0_0j10
private theorem n545_0_0j0 : SpanFeatureComponent (atomOwner ⟨545,by decide⟩) 1 (⟨711593,88473600,by decide,by decide⟩ : ℚ) (⟨1403,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n545_0_0v (by simp) n545_0_0t0
private theorem n545_0_0j1 : SpanFeatureComponent (atomOwner ⟨545,by decide⟩) 1 (⟨711593,88473600,by decide,by decide⟩ : ℚ) (⟨1403,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n545_0_0v (by simp) n545_0_0t1
private theorem n545_0_0j2 : SpanFeatureComponent (atomOwner ⟨545,by decide⟩) 1 (⟨711593,88473600,by decide,by decide⟩ : ℚ) (⟨1403,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n545_0_0v (by simp) n545_0_0t2
private theorem n545_0_0j3 : SpanFeatureComponent (atomOwner ⟨545,by decide⟩) 1 (⟨711593,88473600,by decide,by decide⟩ : ℚ) (⟨1403,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n545_0_0v (by simp) n545_0_0t3
private theorem n545_0_0j5 : SpanFeatureComponent (atomOwner ⟨545,by decide⟩) 1 (⟨711593,88473600,by decide,by decide⟩ : ℚ) (⟨1403,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n545_0_0v (by simp) n545_0_0t5
private theorem n545_0_0j6 : SpanFeatureComponent (atomOwner ⟨545,by decide⟩) 1 (⟨711593,88473600,by decide,by decide⟩ : ℚ) (⟨1403,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n545_0_0v (fun _ => activeSpan1) n545_0_0t6
private theorem n545_0_0j7 : SpanFeatureComponent (atomOwner ⟨545,by decide⟩) 1 (⟨711593,88473600,by decide,by decide⟩ : ℚ) (⟨1403,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n545_0_0v (by simp) n545_0_0t7
private theorem n545_0_0j8 : SpanFeatureComponent (atomOwner ⟨545,by decide⟩) 1 (⟨711593,88473600,by decide,by decide⟩ : ℚ) (⟨1403,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n545_0_0v (by simp) n545_0_0t8
private theorem n545_0_0j9 : SpanFeatureComponent (atomOwner ⟨545,by decide⟩) 1 (⟨711593,88473600,by decide,by decide⟩ : ℚ) (⟨1403,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n545_0_0v (by simp) n545_0_0t9
private theorem n545_0_0j4 : SpanFeatureComponent (atomOwner ⟨545,by decide⟩) 1 (⟨711593,88473600,by decide,by decide⟩ : ℚ) (⟨1403,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue545_valid endpointValue546_valid endpointPass545_4
private theorem n545_0_0j10 : SpanFeatureComponent (atomOwner ⟨545,by decide⟩) 1 (⟨711593,88473600,by decide,by decide⟩ : ℚ) (⟨1403,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue545_valid endpointValue546_valid endpointPass545_10
theorem atomReplay545 : Numerics.SpanFeatureBounds (atomOwner ⟨545,by decide⟩) (atomSpan ⟨545,by decide⟩) (atomLeft ⟨545,by decide⟩) (atomRight ⟨545,by decide⟩) := by
  have hs : atomSpan ⟨545,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨545,by decide⟩ = (⟨711593,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨545,by decide⟩ = (⟨1403,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n545_0_0j0
  · exact n545_0_0j1
  · exact n545_0_0j2
  · exact n545_0_0j3
  · exact n545_0_0j4
  · exact n545_0_0j5
  · exact n545_0_0j6
  · exact n545_0_0j7
  · exact n545_0_0j8
  · exact n545_0_0j9
  · exact n545_0_0j10
private theorem n546_0_0j0 : SpanFeatureComponent (atomOwner ⟨546,by decide⟩) 1 (⟨1403,172800,by decide,by decide⟩ : ℚ) (⟨26853,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n546_0_0v (by simp) n546_0_0t0
private theorem n546_0_0j1 : SpanFeatureComponent (atomOwner ⟨546,by decide⟩) 1 (⟨1403,172800,by decide,by decide⟩ : ℚ) (⟨26853,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n546_0_0v (by simp) n546_0_0t1
private theorem n546_0_0j2 : SpanFeatureComponent (atomOwner ⟨546,by decide⟩) 1 (⟨1403,172800,by decide,by decide⟩ : ℚ) (⟨26853,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n546_0_0v (by simp) n546_0_0t2
private theorem n546_0_0j3 : SpanFeatureComponent (atomOwner ⟨546,by decide⟩) 1 (⟨1403,172800,by decide,by decide⟩ : ℚ) (⟨26853,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n546_0_0v (by simp) n546_0_0t3
private theorem n546_0_0j5 : SpanFeatureComponent (atomOwner ⟨546,by decide⟩) 1 (⟨1403,172800,by decide,by decide⟩ : ℚ) (⟨26853,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n546_0_0v (by simp) n546_0_0t5
private theorem n546_0_0j6 : SpanFeatureComponent (atomOwner ⟨546,by decide⟩) 1 (⟨1403,172800,by decide,by decide⟩ : ℚ) (⟨26853,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n546_0_0v (fun _ => activeSpan1) n546_0_0t6
private theorem n546_0_0j7 : SpanFeatureComponent (atomOwner ⟨546,by decide⟩) 1 (⟨1403,172800,by decide,by decide⟩ : ℚ) (⟨26853,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n546_0_0v (by simp) n546_0_0t7
private theorem n546_0_0j8 : SpanFeatureComponent (atomOwner ⟨546,by decide⟩) 1 (⟨1403,172800,by decide,by decide⟩ : ℚ) (⟨26853,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n546_0_0v (by simp) n546_0_0t8
private theorem n546_0_0j9 : SpanFeatureComponent (atomOwner ⟨546,by decide⟩) 1 (⟨1403,172800,by decide,by decide⟩ : ℚ) (⟨26853,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n546_0_0v (by simp) n546_0_0t9
private theorem n546_0_0j4 : SpanFeatureComponent (atomOwner ⟨546,by decide⟩) 1 (⟨1403,172800,by decide,by decide⟩ : ℚ) (⟨26853,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue546_valid endpointValue547_valid endpointPass546_4
private theorem n546_0_0j10 : SpanFeatureComponent (atomOwner ⟨546,by decide⟩) 1 (⟨1403,172800,by decide,by decide⟩ : ℚ) (⟨26853,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue546_valid endpointValue547_valid endpointPass546_10
theorem atomReplay546 : Numerics.SpanFeatureBounds (atomOwner ⟨546,by decide⟩) (atomSpan ⟨546,by decide⟩) (atomLeft ⟨546,by decide⟩) (atomRight ⟨546,by decide⟩) := by
  have hs : atomSpan ⟨546,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨546,by decide⟩ = (⟨1403,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨546,by decide⟩ = (⟨26853,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n546_0_0j0
  · exact n546_0_0j1
  · exact n546_0_0j2
  · exact n546_0_0j3
  · exact n546_0_0j4
  · exact n546_0_0j5
  · exact n546_0_0j6
  · exact n546_0_0j7
  · exact n546_0_0j8
  · exact n546_0_0j9
  · exact n546_0_0j10
private theorem n547_0_0j0 : SpanFeatureComponent (atomOwner ⟨547,by decide⟩) 1 (⟨26853,3276800,by decide,by decide⟩ : ℚ) (⟨91459,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n547_0_0v (by simp) n547_0_0t0
private theorem n547_0_0j1 : SpanFeatureComponent (atomOwner ⟨547,by decide⟩) 1 (⟨26853,3276800,by decide,by decide⟩ : ℚ) (⟨91459,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n547_0_0v (by simp) n547_0_0t1
private theorem n547_0_0j2 : SpanFeatureComponent (atomOwner ⟨547,by decide⟩) 1 (⟨26853,3276800,by decide,by decide⟩ : ℚ) (⟨91459,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n547_0_0v (by simp) n547_0_0t2
private theorem n547_0_0j3 : SpanFeatureComponent (atomOwner ⟨547,by decide⟩) 1 (⟨26853,3276800,by decide,by decide⟩ : ℚ) (⟨91459,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n547_0_0v (by simp) n547_0_0t3
private theorem n547_0_0j5 : SpanFeatureComponent (atomOwner ⟨547,by decide⟩) 1 (⟨26853,3276800,by decide,by decide⟩ : ℚ) (⟨91459,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n547_0_0v (by simp) n547_0_0t5
private theorem n547_0_0j6 : SpanFeatureComponent (atomOwner ⟨547,by decide⟩) 1 (⟨26853,3276800,by decide,by decide⟩ : ℚ) (⟨91459,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n547_0_0v (fun _ => activeSpan1) n547_0_0t6
private theorem n547_0_0j7 : SpanFeatureComponent (atomOwner ⟨547,by decide⟩) 1 (⟨26853,3276800,by decide,by decide⟩ : ℚ) (⟨91459,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n547_0_0v (by simp) n547_0_0t7
private theorem n547_0_0j8 : SpanFeatureComponent (atomOwner ⟨547,by decide⟩) 1 (⟨26853,3276800,by decide,by decide⟩ : ℚ) (⟨91459,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n547_0_0v (by simp) n547_0_0t8
private theorem n547_0_0j9 : SpanFeatureComponent (atomOwner ⟨547,by decide⟩) 1 (⟨26853,3276800,by decide,by decide⟩ : ℚ) (⟨91459,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n547_0_0v (by simp) n547_0_0t9
private theorem n547_0_0j4 : SpanFeatureComponent (atomOwner ⟨547,by decide⟩) 1 (⟨26853,3276800,by decide,by decide⟩ : ℚ) (⟨91459,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue547_valid endpointValue548_valid endpointPass547_4
private theorem n547_0_0j10 : SpanFeatureComponent (atomOwner ⟨547,by decide⟩) 1 (⟨26853,3276800,by decide,by decide⟩ : ℚ) (⟨91459,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue547_valid endpointValue548_valid endpointPass547_10
theorem atomReplay547 : Numerics.SpanFeatureBounds (atomOwner ⟨547,by decide⟩) (atomSpan ⟨547,by decide⟩) (atomLeft ⟨547,by decide⟩) (atomRight ⟨547,by decide⟩) := by
  have hs : atomSpan ⟨547,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨547,by decide⟩ = (⟨26853,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨547,by decide⟩ = (⟨91459,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n547_0_0j0
  · exact n547_0_0j1
  · exact n547_0_0j2
  · exact n547_0_0j3
  · exact n547_0_0j4
  · exact n547_0_0j5
  · exact n547_0_0j6
  · exact n547_0_0j7
  · exact n547_0_0j8
  · exact n547_0_0j9
  · exact n547_0_0j10
private theorem n548_0_0j0 : SpanFeatureComponent (atomOwner ⟨548,by decide⟩) 1 (⟨91459,11059200,by decide,by decide⟩ : ℚ) (⟨738253,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n548_0_0v (by simp) n548_0_0t0
private theorem n548_0_0j1 : SpanFeatureComponent (atomOwner ⟨548,by decide⟩) 1 (⟨91459,11059200,by decide,by decide⟩ : ℚ) (⟨738253,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n548_0_0v (by simp) n548_0_0t1
private theorem n548_0_0j2 : SpanFeatureComponent (atomOwner ⟨548,by decide⟩) 1 (⟨91459,11059200,by decide,by decide⟩ : ℚ) (⟨738253,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n548_0_0v (by simp) n548_0_0t2
private theorem n548_0_0j3 : SpanFeatureComponent (atomOwner ⟨548,by decide⟩) 1 (⟨91459,11059200,by decide,by decide⟩ : ℚ) (⟨738253,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n548_0_0v (by simp) n548_0_0t3
private theorem n548_0_0j5 : SpanFeatureComponent (atomOwner ⟨548,by decide⟩) 1 (⟨91459,11059200,by decide,by decide⟩ : ℚ) (⟨738253,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n548_0_0v (by simp) n548_0_0t5
private theorem n548_0_0j6 : SpanFeatureComponent (atomOwner ⟨548,by decide⟩) 1 (⟨91459,11059200,by decide,by decide⟩ : ℚ) (⟨738253,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n548_0_0v (fun _ => activeSpan1) n548_0_0t6
private theorem n548_0_0j7 : SpanFeatureComponent (atomOwner ⟨548,by decide⟩) 1 (⟨91459,11059200,by decide,by decide⟩ : ℚ) (⟨738253,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n548_0_0v (by simp) n548_0_0t7
private theorem n548_0_0j8 : SpanFeatureComponent (atomOwner ⟨548,by decide⟩) 1 (⟨91459,11059200,by decide,by decide⟩ : ℚ) (⟨738253,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n548_0_0v (by simp) n548_0_0t8
private theorem n548_0_0j9 : SpanFeatureComponent (atomOwner ⟨548,by decide⟩) 1 (⟨91459,11059200,by decide,by decide⟩ : ℚ) (⟨738253,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n548_0_0v (by simp) n548_0_0t9
private theorem n548_0_0j4 : SpanFeatureComponent (atomOwner ⟨548,by decide⟩) 1 (⟨91459,11059200,by decide,by decide⟩ : ℚ) (⟨738253,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue548_valid endpointValue549_valid endpointPass548_4
private theorem n548_0_0j10 : SpanFeatureComponent (atomOwner ⟨548,by decide⟩) 1 (⟨91459,11059200,by decide,by decide⟩ : ℚ) (⟨738253,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue548_valid endpointValue549_valid endpointPass548_10
theorem atomReplay548 : Numerics.SpanFeatureBounds (atomOwner ⟨548,by decide⟩) (atomSpan ⟨548,by decide⟩) (atomLeft ⟨548,by decide⟩) (atomRight ⟨548,by decide⟩) := by
  have hs : atomSpan ⟨548,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨548,by decide⟩ = (⟨91459,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨548,by decide⟩ = (⟨738253,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n548_0_0j0
  · exact n548_0_0j1
  · exact n548_0_0j2
  · exact n548_0_0j3
  · exact n548_0_0j4
  · exact n548_0_0j5
  · exact n548_0_0j6
  · exact n548_0_0j7
  · exact n548_0_0j8
  · exact n548_0_0j9
  · exact n548_0_0j10
private theorem n549_0_0j0 : SpanFeatureComponent (atomOwner ⟨549,by decide⟩) 1 (⟨738253,88473600,by decide,by decide⟩ : ℚ) (⟨431,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n549_0_0v (by simp) n549_0_0t0
private theorem n549_0_0j1 : SpanFeatureComponent (atomOwner ⟨549,by decide⟩) 1 (⟨738253,88473600,by decide,by decide⟩ : ℚ) (⟨431,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n549_0_0v (by simp) n549_0_0t1
private theorem n549_0_0j2 : SpanFeatureComponent (atomOwner ⟨549,by decide⟩) 1 (⟨738253,88473600,by decide,by decide⟩ : ℚ) (⟨431,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n549_0_0v (by simp) n549_0_0t2
private theorem n549_0_0j3 : SpanFeatureComponent (atomOwner ⟨549,by decide⟩) 1 (⟨738253,88473600,by decide,by decide⟩ : ℚ) (⟨431,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n549_0_0v (by simp) n549_0_0t3
private theorem n549_0_0j5 : SpanFeatureComponent (atomOwner ⟨549,by decide⟩) 1 (⟨738253,88473600,by decide,by decide⟩ : ℚ) (⟨431,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n549_0_0v (by simp) n549_0_0t5
private theorem n549_0_0j6 : SpanFeatureComponent (atomOwner ⟨549,by decide⟩) 1 (⟨738253,88473600,by decide,by decide⟩ : ℚ) (⟨431,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n549_0_0v (fun _ => activeSpan1) n549_0_0t6
private theorem n549_0_0j7 : SpanFeatureComponent (atomOwner ⟨549,by decide⟩) 1 (⟨738253,88473600,by decide,by decide⟩ : ℚ) (⟨431,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n549_0_0v (by simp) n549_0_0t7
private theorem n549_0_0j8 : SpanFeatureComponent (atomOwner ⟨549,by decide⟩) 1 (⟨738253,88473600,by decide,by decide⟩ : ℚ) (⟨431,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n549_0_0v (by simp) n549_0_0t8
private theorem n549_0_0j9 : SpanFeatureComponent (atomOwner ⟨549,by decide⟩) 1 (⟨738253,88473600,by decide,by decide⟩ : ℚ) (⟨431,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n549_0_0v (by simp) n549_0_0t9
private theorem n549_0_0j4 : SpanFeatureComponent (atomOwner ⟨549,by decide⟩) 1 (⟨738253,88473600,by decide,by decide⟩ : ℚ) (⟨431,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue549_valid endpointValue550_valid endpointPass549_4
private theorem n549_0_0j10 : SpanFeatureComponent (atomOwner ⟨549,by decide⟩) 1 (⟨738253,88473600,by decide,by decide⟩ : ℚ) (⟨431,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue549_valid endpointValue550_valid endpointPass549_10
theorem atomReplay549 : Numerics.SpanFeatureBounds (atomOwner ⟨549,by decide⟩) (atomSpan ⟨549,by decide⟩) (atomLeft ⟨549,by decide⟩) (atomRight ⟨549,by decide⟩) := by
  have hs : atomSpan ⟨549,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨549,by decide⟩ = (⟨738253,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨549,by decide⟩ = (⟨431,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n549_0_0j0
  · exact n549_0_0j1
  · exact n549_0_0j2
  · exact n549_0_0j3
  · exact n549_0_0j4
  · exact n549_0_0j5
  · exact n549_0_0j6
  · exact n549_0_0j7
  · exact n549_0_0j8
  · exact n549_0_0j9
  · exact n549_0_0j10
private theorem n550_0_0j0 : SpanFeatureComponent (atomOwner ⟨550,by decide⟩) 1 (⟨431,51200,by decide,by decide⟩ : ℚ) (⟨751211,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n550_0_0v (by simp) n550_0_0t0
private theorem n550_0_0j1 : SpanFeatureComponent (atomOwner ⟨550,by decide⟩) 1 (⟨431,51200,by decide,by decide⟩ : ℚ) (⟨751211,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n550_0_0v (by simp) n550_0_0t1
private theorem n550_0_0j2 : SpanFeatureComponent (atomOwner ⟨550,by decide⟩) 1 (⟨431,51200,by decide,by decide⟩ : ℚ) (⟨751211,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n550_0_0v (by simp) n550_0_0t2
private theorem n550_0_0j3 : SpanFeatureComponent (atomOwner ⟨550,by decide⟩) 1 (⟨431,51200,by decide,by decide⟩ : ℚ) (⟨751211,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n550_0_0v (by simp) n550_0_0t3
private theorem n550_0_0j5 : SpanFeatureComponent (atomOwner ⟨550,by decide⟩) 1 (⟨431,51200,by decide,by decide⟩ : ℚ) (⟨751211,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n550_0_0v (by simp) n550_0_0t5
private theorem n550_0_0j6 : SpanFeatureComponent (atomOwner ⟨550,by decide⟩) 1 (⟨431,51200,by decide,by decide⟩ : ℚ) (⟨751211,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n550_0_0v (fun _ => activeSpan1) n550_0_0t6
private theorem n550_0_0j7 : SpanFeatureComponent (atomOwner ⟨550,by decide⟩) 1 (⟨431,51200,by decide,by decide⟩ : ℚ) (⟨751211,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n550_0_0v (by simp) n550_0_0t7
private theorem n550_0_0j8 : SpanFeatureComponent (atomOwner ⟨550,by decide⟩) 1 (⟨431,51200,by decide,by decide⟩ : ℚ) (⟨751211,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n550_0_0v (by simp) n550_0_0t8
private theorem n550_0_0j9 : SpanFeatureComponent (atomOwner ⟨550,by decide⟩) 1 (⟨431,51200,by decide,by decide⟩ : ℚ) (⟨751211,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n550_0_0v (by simp) n550_0_0t9
private theorem n550_0_0j4 : SpanFeatureComponent (atomOwner ⟨550,by decide⟩) 1 (⟨431,51200,by decide,by decide⟩ : ℚ) (⟨751211,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue550_valid endpointValue551_valid endpointPass550_4
private theorem n550_0_0j10 : SpanFeatureComponent (atomOwner ⟨550,by decide⟩) 1 (⟨431,51200,by decide,by decide⟩ : ℚ) (⟨751211,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue550_valid endpointValue551_valid endpointPass550_10
theorem atomReplay550 : Numerics.SpanFeatureBounds (atomOwner ⟨550,by decide⟩) (atomSpan ⟨550,by decide⟩) (atomLeft ⟨550,by decide⟩) (atomRight ⟨550,by decide⟩) := by
  have hs : atomSpan ⟨550,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨550,by decide⟩ = (⟨431,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨550,by decide⟩ = (⟨751211,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n550_0_0j0
  · exact n550_0_0j1
  · exact n550_0_0j2
  · exact n550_0_0j3
  · exact n550_0_0j4
  · exact n550_0_0j5
  · exact n550_0_0j6
  · exact n550_0_0j7
  · exact n550_0_0j8
  · exact n550_0_0j9
  · exact n550_0_0j10
private theorem n551_0_0j0 : SpanFeatureComponent (atomOwner ⟨551,by decide⟩) 1 (⟨751211,88473600,by decide,by decide⟩ : ℚ) (⟨94697,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n551_0_0v (by simp) n551_0_0t0
private theorem n551_0_0j1 : SpanFeatureComponent (atomOwner ⟨551,by decide⟩) 1 (⟨751211,88473600,by decide,by decide⟩ : ℚ) (⟨94697,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n551_0_0v (by simp) n551_0_0t1
private theorem n551_0_0j2 : SpanFeatureComponent (atomOwner ⟨551,by decide⟩) 1 (⟨751211,88473600,by decide,by decide⟩ : ℚ) (⟨94697,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n551_0_0v (by simp) n551_0_0t2
private theorem n551_0_0j3 : SpanFeatureComponent (atomOwner ⟨551,by decide⟩) 1 (⟨751211,88473600,by decide,by decide⟩ : ℚ) (⟨94697,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n551_0_0v (by simp) n551_0_0t3
private theorem n551_0_0j5 : SpanFeatureComponent (atomOwner ⟨551,by decide⟩) 1 (⟨751211,88473600,by decide,by decide⟩ : ℚ) (⟨94697,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n551_0_0v (by simp) n551_0_0t5
private theorem n551_0_0j6 : SpanFeatureComponent (atomOwner ⟨551,by decide⟩) 1 (⟨751211,88473600,by decide,by decide⟩ : ℚ) (⟨94697,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n551_0_0v (fun _ => activeSpan1) n551_0_0t6
private theorem n551_0_0j7 : SpanFeatureComponent (atomOwner ⟨551,by decide⟩) 1 (⟨751211,88473600,by decide,by decide⟩ : ℚ) (⟨94697,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n551_0_0v (by simp) n551_0_0t7
private theorem n551_0_0j8 : SpanFeatureComponent (atomOwner ⟨551,by decide⟩) 1 (⟨751211,88473600,by decide,by decide⟩ : ℚ) (⟨94697,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n551_0_0v (by simp) n551_0_0t8
private theorem n551_0_0j9 : SpanFeatureComponent (atomOwner ⟨551,by decide⟩) 1 (⟨751211,88473600,by decide,by decide⟩ : ℚ) (⟨94697,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n551_0_0v (by simp) n551_0_0t9
private theorem n551_0_0j4 : SpanFeatureComponent (atomOwner ⟨551,by decide⟩) 1 (⟨751211,88473600,by decide,by decide⟩ : ℚ) (⟨94697,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue551_valid endpointValue552_valid endpointPass551_4
private theorem n551_0_0j10 : SpanFeatureComponent (atomOwner ⟨551,by decide⟩) 1 (⟨751211,88473600,by decide,by decide⟩ : ℚ) (⟨94697,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue551_valid endpointValue552_valid endpointPass551_10
theorem atomReplay551 : Numerics.SpanFeatureBounds (atomOwner ⟨551,by decide⟩) (atomSpan ⟨551,by decide⟩) (atomLeft ⟨551,by decide⟩) (atomRight ⟨551,by decide⟩) := by
  have hs : atomSpan ⟨551,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨551,by decide⟩ = (⟨751211,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨551,by decide⟩ = (⟨94697,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n551_0_0j0
  · exact n551_0_0j1
  · exact n551_0_0j2
  · exact n551_0_0j3
  · exact n551_0_0j4
  · exact n551_0_0j5
  · exact n551_0_0j6
  · exact n551_0_0j7
  · exact n551_0_0j8
  · exact n551_0_0j9
  · exact n551_0_0j10
private theorem n552_0_0j0 : SpanFeatureComponent (atomOwner ⟨552,by decide⟩) 1 (⟨94697,11059200,by decide,by decide⟩ : ℚ) (⟨28291,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n552_0_0v (by simp) n552_0_0t0
private theorem n552_0_0j1 : SpanFeatureComponent (atomOwner ⟨552,by decide⟩) 1 (⟨94697,11059200,by decide,by decide⟩ : ℚ) (⟨28291,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n552_0_0v (by simp) n552_0_0t1
private theorem n552_0_0j2 : SpanFeatureComponent (atomOwner ⟨552,by decide⟩) 1 (⟨94697,11059200,by decide,by decide⟩ : ℚ) (⟨28291,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n552_0_0v (by simp) n552_0_0t2
private theorem n552_0_0j3 : SpanFeatureComponent (atomOwner ⟨552,by decide⟩) 1 (⟨94697,11059200,by decide,by decide⟩ : ℚ) (⟨28291,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n552_0_0v (by simp) n552_0_0t3
private theorem n552_0_0j5 : SpanFeatureComponent (atomOwner ⟨552,by decide⟩) 1 (⟨94697,11059200,by decide,by decide⟩ : ℚ) (⟨28291,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n552_0_0v (by simp) n552_0_0t5
private theorem n552_0_0j6 : SpanFeatureComponent (atomOwner ⟨552,by decide⟩) 1 (⟨94697,11059200,by decide,by decide⟩ : ℚ) (⟨28291,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n552_0_0v (fun _ => activeSpan1) n552_0_0t6
private theorem n552_0_0j7 : SpanFeatureComponent (atomOwner ⟨552,by decide⟩) 1 (⟨94697,11059200,by decide,by decide⟩ : ℚ) (⟨28291,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n552_0_0v (by simp) n552_0_0t7
private theorem n552_0_0j8 : SpanFeatureComponent (atomOwner ⟨552,by decide⟩) 1 (⟨94697,11059200,by decide,by decide⟩ : ℚ) (⟨28291,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n552_0_0v (by simp) n552_0_0t8
private theorem n552_0_0j9 : SpanFeatureComponent (atomOwner ⟨552,by decide⟩) 1 (⟨94697,11059200,by decide,by decide⟩ : ℚ) (⟨28291,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n552_0_0v (by simp) n552_0_0t9
private theorem n552_0_0j4 : SpanFeatureComponent (atomOwner ⟨552,by decide⟩) 1 (⟨94697,11059200,by decide,by decide⟩ : ℚ) (⟨28291,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue552_valid endpointValue553_valid endpointPass552_4
private theorem n552_0_0j10 : SpanFeatureComponent (atomOwner ⟨552,by decide⟩) 1 (⟨94697,11059200,by decide,by decide⟩ : ℚ) (⟨28291,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue552_valid endpointValue553_valid endpointPass552_10
theorem atomReplay552 : Numerics.SpanFeatureBounds (atomOwner ⟨552,by decide⟩) (atomSpan ⟨552,by decide⟩) (atomLeft ⟨552,by decide⟩) (atomRight ⟨552,by decide⟩) := by
  have hs : atomSpan ⟨552,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨552,by decide⟩ = (⟨94697,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨552,by decide⟩ = (⟨28291,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n552_0_0j0
  · exact n552_0_0j1
  · exact n552_0_0j2
  · exact n552_0_0j3
  · exact n552_0_0j4
  · exact n552_0_0j5
  · exact n552_0_0j6
  · exact n552_0_0j7
  · exact n552_0_0j8
  · exact n552_0_0j9
  · exact n552_0_0j10
private theorem n553_0_0j0 : SpanFeatureComponent (atomOwner ⟨553,by decide⟩) 1 (⟨28291,3276800,by decide,by decide⟩ : ℚ) (⟨47,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n553_0_0v (by simp) n553_0_0t0
private theorem n553_0_0j1 : SpanFeatureComponent (atomOwner ⟨553,by decide⟩) 1 (⟨28291,3276800,by decide,by decide⟩ : ℚ) (⟨47,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n553_0_0v (by simp) n553_0_0t1
private theorem n553_0_0j2 : SpanFeatureComponent (atomOwner ⟨553,by decide⟩) 1 (⟨28291,3276800,by decide,by decide⟩ : ℚ) (⟨47,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n553_0_0v (by simp) n553_0_0t2
private theorem n553_0_0j3 : SpanFeatureComponent (atomOwner ⟨553,by decide⟩) 1 (⟨28291,3276800,by decide,by decide⟩ : ℚ) (⟨47,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n553_0_0v (by simp) n553_0_0t3
private theorem n553_0_0j5 : SpanFeatureComponent (atomOwner ⟨553,by decide⟩) 1 (⟨28291,3276800,by decide,by decide⟩ : ℚ) (⟨47,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n553_0_0v (by simp) n553_0_0t5
private theorem n553_0_0j6 : SpanFeatureComponent (atomOwner ⟨553,by decide⟩) 1 (⟨28291,3276800,by decide,by decide⟩ : ℚ) (⟨47,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n553_0_0v (fun _ => activeSpan1) n553_0_0t6
private theorem n553_0_0j7 : SpanFeatureComponent (atomOwner ⟨553,by decide⟩) 1 (⟨28291,3276800,by decide,by decide⟩ : ℚ) (⟨47,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n553_0_0v (by simp) n553_0_0t7
private theorem n553_0_0j8 : SpanFeatureComponent (atomOwner ⟨553,by decide⟩) 1 (⟨28291,3276800,by decide,by decide⟩ : ℚ) (⟨47,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n553_0_0v (by simp) n553_0_0t8
private theorem n553_0_0j9 : SpanFeatureComponent (atomOwner ⟨553,by decide⟩) 1 (⟨28291,3276800,by decide,by decide⟩ : ℚ) (⟨47,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n553_0_0v (by simp) n553_0_0t9
private theorem n553_0_0j4 : SpanFeatureComponent (atomOwner ⟨553,by decide⟩) 1 (⟨28291,3276800,by decide,by decide⟩ : ℚ) (⟨47,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue553_valid endpointValue554_valid endpointPass553_4
private theorem n553_0_0j10 : SpanFeatureComponent (atomOwner ⟨553,by decide⟩) 1 (⟨28291,3276800,by decide,by decide⟩ : ℚ) (⟨47,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue553_valid endpointValue554_valid endpointPass553_10
theorem atomReplay553 : Numerics.SpanFeatureBounds (atomOwner ⟨553,by decide⟩) (atomSpan ⟨553,by decide⟩) (atomLeft ⟨553,by decide⟩) (atomRight ⟨553,by decide⟩) := by
  have hs : atomSpan ⟨553,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨553,by decide⟩ = (⟨28291,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨553,by decide⟩ = (⟨47,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n553_0_0j0
  · exact n553_0_0j1
  · exact n553_0_0j2
  · exact n553_0_0j3
  · exact n553_0_0j4
  · exact n553_0_0j5
  · exact n553_0_0j6
  · exact n553_0_0j7
  · exact n553_0_0j8
  · exact n553_0_0j9
  · exact n553_0_0j10
private theorem n554_0_0j0 : SpanFeatureComponent (atomOwner ⟨554,by decide⟩) 1 (⟨47,5400,by decide,by decide⟩ : ℚ) (⟨776143,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n554_0_0v (by simp) n554_0_0t0
private theorem n554_0_0j1 : SpanFeatureComponent (atomOwner ⟨554,by decide⟩) 1 (⟨47,5400,by decide,by decide⟩ : ℚ) (⟨776143,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n554_0_0v (by simp) n554_0_0t1
private theorem n554_0_0j2 : SpanFeatureComponent (atomOwner ⟨554,by decide⟩) 1 (⟨47,5400,by decide,by decide⟩ : ℚ) (⟨776143,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n554_0_0v (by simp) n554_0_0t2
private theorem n554_0_0j3 : SpanFeatureComponent (atomOwner ⟨554,by decide⟩) 1 (⟨47,5400,by decide,by decide⟩ : ℚ) (⟨776143,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n554_0_0v (by simp) n554_0_0t3
private theorem n554_0_0j5 : SpanFeatureComponent (atomOwner ⟨554,by decide⟩) 1 (⟨47,5400,by decide,by decide⟩ : ℚ) (⟨776143,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n554_0_0v (by simp) n554_0_0t5
private theorem n554_0_0j6 : SpanFeatureComponent (atomOwner ⟨554,by decide⟩) 1 (⟨47,5400,by decide,by decide⟩ : ℚ) (⟨776143,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n554_0_0v (fun _ => activeSpan1) n554_0_0t6
private theorem n554_0_0j7 : SpanFeatureComponent (atomOwner ⟨554,by decide⟩) 1 (⟨47,5400,by decide,by decide⟩ : ℚ) (⟨776143,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n554_0_0v (by simp) n554_0_0t7
private theorem n554_0_0j8 : SpanFeatureComponent (atomOwner ⟨554,by decide⟩) 1 (⟨47,5400,by decide,by decide⟩ : ℚ) (⟨776143,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n554_0_0v (by simp) n554_0_0t8
private theorem n554_0_0j9 : SpanFeatureComponent (atomOwner ⟨554,by decide⟩) 1 (⟨47,5400,by decide,by decide⟩ : ℚ) (⟨776143,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n554_0_0v (by simp) n554_0_0t9
private theorem n554_0_0j4 : SpanFeatureComponent (atomOwner ⟨554,by decide⟩) 1 (⟨47,5400,by decide,by decide⟩ : ℚ) (⟨776143,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue554_valid endpointValue555_valid endpointPass554_4
private theorem n554_0_0j10 : SpanFeatureComponent (atomOwner ⟨554,by decide⟩) 1 (⟨47,5400,by decide,by decide⟩ : ℚ) (⟨776143,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue554_valid endpointValue555_valid endpointPass554_10
theorem atomReplay554 : Numerics.SpanFeatureBounds (atomOwner ⟨554,by decide⟩) (atomSpan ⟨554,by decide⟩) (atomLeft ⟨554,by decide⟩) (atomRight ⟨554,by decide⟩) := by
  have hs : atomSpan ⟨554,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨554,by decide⟩ = (⟨47,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨554,by decide⟩ = (⟨776143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n554_0_0j0
  · exact n554_0_0j1
  · exact n554_0_0j2
  · exact n554_0_0j3
  · exact n554_0_0j4
  · exact n554_0_0j5
  · exact n554_0_0j6
  · exact n554_0_0j7
  · exact n554_0_0j8
  · exact n554_0_0j9
  · exact n554_0_0j10
private theorem n555_0_0j0 : SpanFeatureComponent (atomOwner ⟨555,by decide⟩) 1 (⟨776143,88473600,by decide,by decide⟩ : ℚ) (⟨3621,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n555_0_0v (by simp) n555_0_0t0
private theorem n555_0_0j1 : SpanFeatureComponent (atomOwner ⟨555,by decide⟩) 1 (⟨776143,88473600,by decide,by decide⟩ : ℚ) (⟨3621,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n555_0_0v (by simp) n555_0_0t1
private theorem n555_0_0j2 : SpanFeatureComponent (atomOwner ⟨555,by decide⟩) 1 (⟨776143,88473600,by decide,by decide⟩ : ℚ) (⟨3621,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n555_0_0v (by simp) n555_0_0t2
private theorem n555_0_0j3 : SpanFeatureComponent (atomOwner ⟨555,by decide⟩) 1 (⟨776143,88473600,by decide,by decide⟩ : ℚ) (⟨3621,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n555_0_0v (by simp) n555_0_0t3
private theorem n555_0_0j5 : SpanFeatureComponent (atomOwner ⟨555,by decide⟩) 1 (⟨776143,88473600,by decide,by decide⟩ : ℚ) (⟨3621,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n555_0_0v (by simp) n555_0_0t5
private theorem n555_0_0j6 : SpanFeatureComponent (atomOwner ⟨555,by decide⟩) 1 (⟨776143,88473600,by decide,by decide⟩ : ℚ) (⟨3621,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n555_0_0v (fun _ => activeSpan1) n555_0_0t6
private theorem n555_0_0j7 : SpanFeatureComponent (atomOwner ⟨555,by decide⟩) 1 (⟨776143,88473600,by decide,by decide⟩ : ℚ) (⟨3621,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n555_0_0v (by simp) n555_0_0t7
private theorem n555_0_0j8 : SpanFeatureComponent (atomOwner ⟨555,by decide⟩) 1 (⟨776143,88473600,by decide,by decide⟩ : ℚ) (⟨3621,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n555_0_0v (by simp) n555_0_0t8
private theorem n555_0_0j9 : SpanFeatureComponent (atomOwner ⟨555,by decide⟩) 1 (⟨776143,88473600,by decide,by decide⟩ : ℚ) (⟨3621,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n555_0_0v (by simp) n555_0_0t9
private theorem n555_0_0j4 : SpanFeatureComponent (atomOwner ⟨555,by decide⟩) 1 (⟨776143,88473600,by decide,by decide⟩ : ℚ) (⟨3621,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue555_valid endpointValue556_valid endpointPass555_4
private theorem n555_0_0j10 : SpanFeatureComponent (atomOwner ⟨555,by decide⟩) 1 (⟨776143,88473600,by decide,by decide⟩ : ℚ) (⟨3621,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue555_valid endpointValue556_valid endpointPass555_10
theorem atomReplay555 : Numerics.SpanFeatureBounds (atomOwner ⟨555,by decide⟩) (atomSpan ⟨555,by decide⟩) (atomLeft ⟨555,by decide⟩) (atomRight ⟨555,by decide⟩) := by
  have hs : atomSpan ⟨555,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨555,by decide⟩ = (⟨776143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨555,by decide⟩ = (⟨3621,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n555_0_0j0
  · exact n555_0_0j1
  · exact n555_0_0j2
  · exact n555_0_0j3
  · exact n555_0_0j4
  · exact n555_0_0j5
  · exact n555_0_0j6
  · exact n555_0_0j7
  · exact n555_0_0j8
  · exact n555_0_0j9
  · exact n555_0_0j10
private theorem n556_0_0j0 : SpanFeatureComponent (atomOwner ⟨556,by decide⟩) 1 (⟨3621,409600,by decide,by decide⟩ : ℚ) (⟨12403,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n556_0_0v (by simp) n556_0_0t0
private theorem n556_0_0j1 : SpanFeatureComponent (atomOwner ⟨556,by decide⟩) 1 (⟨3621,409600,by decide,by decide⟩ : ℚ) (⟨12403,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n556_0_0v (by simp) n556_0_0t1
private theorem n556_0_0j2 : SpanFeatureComponent (atomOwner ⟨556,by decide⟩) 1 (⟨3621,409600,by decide,by decide⟩ : ℚ) (⟨12403,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n556_0_0v (by simp) n556_0_0t2
private theorem n556_0_0j3 : SpanFeatureComponent (atomOwner ⟨556,by decide⟩) 1 (⟨3621,409600,by decide,by decide⟩ : ℚ) (⟨12403,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n556_0_0v (by simp) n556_0_0t3
private theorem n556_0_0j5 : SpanFeatureComponent (atomOwner ⟨556,by decide⟩) 1 (⟨3621,409600,by decide,by decide⟩ : ℚ) (⟨12403,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n556_0_0v (by simp) n556_0_0t5
private theorem n556_0_0j6 : SpanFeatureComponent (atomOwner ⟨556,by decide⟩) 1 (⟨3621,409600,by decide,by decide⟩ : ℚ) (⟨12403,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n556_0_0v (fun _ => activeSpan1) n556_0_0t6
private theorem n556_0_0j7 : SpanFeatureComponent (atomOwner ⟨556,by decide⟩) 1 (⟨3621,409600,by decide,by decide⟩ : ℚ) (⟨12403,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n556_0_0v (by simp) n556_0_0t7
private theorem n556_0_0j8 : SpanFeatureComponent (atomOwner ⟨556,by decide⟩) 1 (⟨3621,409600,by decide,by decide⟩ : ℚ) (⟨12403,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n556_0_0v (by simp) n556_0_0t8
private theorem n556_0_0j9 : SpanFeatureComponent (atomOwner ⟨556,by decide⟩) 1 (⟨3621,409600,by decide,by decide⟩ : ℚ) (⟨12403,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n556_0_0v (by simp) n556_0_0t9
private theorem n556_0_0j4 : SpanFeatureComponent (atomOwner ⟨556,by decide⟩) 1 (⟨3621,409600,by decide,by decide⟩ : ℚ) (⟨12403,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue556_valid endpointValue557_valid endpointPass556_4
private theorem n556_0_0j10 : SpanFeatureComponent (atomOwner ⟨556,by decide⟩) 1 (⟨3621,409600,by decide,by decide⟩ : ℚ) (⟨12403,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue556_valid endpointValue557_valid endpointPass556_10
theorem atomReplay556 : Numerics.SpanFeatureBounds (atomOwner ⟨556,by decide⟩) (atomSpan ⟨556,by decide⟩) (atomLeft ⟨556,by decide⟩) (atomRight ⟨556,by decide⟩) := by
  have hs : atomSpan ⟨556,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨556,by decide⟩ = (⟨3621,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨556,by decide⟩ = (⟨12403,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n556_0_0j0
  · exact n556_0_0j1
  · exact n556_0_0j2
  · exact n556_0_0j3
  · exact n556_0_0j4
  · exact n556_0_0j5
  · exact n556_0_0j6
  · exact n556_0_0j7
  · exact n556_0_0j8
  · exact n556_0_0j9
  · exact n556_0_0j10
private theorem n557_0_0j0 : SpanFeatureComponent (atomOwner ⟨557,by decide⟩) 1 (⟨12403,1382400,by decide,by decide⟩ : ℚ) (⟨100621,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n557_0_0v (by simp) n557_0_0t0
private theorem n557_0_0j1 : SpanFeatureComponent (atomOwner ⟨557,by decide⟩) 1 (⟨12403,1382400,by decide,by decide⟩ : ℚ) (⟨100621,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n557_0_0v (by simp) n557_0_0t1
private theorem n557_0_0j2 : SpanFeatureComponent (atomOwner ⟨557,by decide⟩) 1 (⟨12403,1382400,by decide,by decide⟩ : ℚ) (⟨100621,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n557_0_0v (by simp) n557_0_0t2
private theorem n557_0_0j3 : SpanFeatureComponent (atomOwner ⟨557,by decide⟩) 1 (⟨12403,1382400,by decide,by decide⟩ : ℚ) (⟨100621,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n557_0_0v (by simp) n557_0_0t3
private theorem n557_0_0j5 : SpanFeatureComponent (atomOwner ⟨557,by decide⟩) 1 (⟨12403,1382400,by decide,by decide⟩ : ℚ) (⟨100621,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n557_0_0v (by simp) n557_0_0t5
private theorem n557_0_0j6 : SpanFeatureComponent (atomOwner ⟨557,by decide⟩) 1 (⟨12403,1382400,by decide,by decide⟩ : ℚ) (⟨100621,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n557_0_0v (fun _ => activeSpan1) n557_0_0t6
private theorem n557_0_0j7 : SpanFeatureComponent (atomOwner ⟨557,by decide⟩) 1 (⟨12403,1382400,by decide,by decide⟩ : ℚ) (⟨100621,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n557_0_0v (by simp) n557_0_0t7
private theorem n557_0_0j8 : SpanFeatureComponent (atomOwner ⟨557,by decide⟩) 1 (⟨12403,1382400,by decide,by decide⟩ : ℚ) (⟨100621,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n557_0_0v (by simp) n557_0_0t8
private theorem n557_0_0j9 : SpanFeatureComponent (atomOwner ⟨557,by decide⟩) 1 (⟨12403,1382400,by decide,by decide⟩ : ℚ) (⟨100621,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n557_0_0v (by simp) n557_0_0t9
private theorem n557_0_0j4 : SpanFeatureComponent (atomOwner ⟨557,by decide⟩) 1 (⟨12403,1382400,by decide,by decide⟩ : ℚ) (⟨100621,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue557_valid endpointValue558_valid endpointPass557_4
private theorem n557_0_0j10 : SpanFeatureComponent (atomOwner ⟨557,by decide⟩) 1 (⟨12403,1382400,by decide,by decide⟩ : ℚ) (⟨100621,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue557_valid endpointValue558_valid endpointPass557_10
theorem atomReplay557 : Numerics.SpanFeatureBounds (atomOwner ⟨557,by decide⟩) (atomSpan ⟨557,by decide⟩) (atomLeft ⟨557,by decide⟩) (atomRight ⟨557,by decide⟩) := by
  have hs : atomSpan ⟨557,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨557,by decide⟩ = (⟨12403,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨557,by decide⟩ = (⟨100621,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n557_0_0j0
  · exact n557_0_0j1
  · exact n557_0_0j2
  · exact n557_0_0j3
  · exact n557_0_0j4
  · exact n557_0_0j5
  · exact n557_0_0j6
  · exact n557_0_0j7
  · exact n557_0_0j8
  · exact n557_0_0j9
  · exact n557_0_0j10
private theorem n558_0_0j0 : SpanFeatureComponent (atomOwner ⟨558,by decide⟩) 1 (⟨100621,11059200,by decide,by decide⟩ : ℚ) (⟨59,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n558_0_0v (by simp) n558_0_0t0
private theorem n558_0_0j1 : SpanFeatureComponent (atomOwner ⟨558,by decide⟩) 1 (⟨100621,11059200,by decide,by decide⟩ : ℚ) (⟨59,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n558_0_0v (by simp) n558_0_0t1
private theorem n558_0_0j2 : SpanFeatureComponent (atomOwner ⟨558,by decide⟩) 1 (⟨100621,11059200,by decide,by decide⟩ : ℚ) (⟨59,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n558_0_0v (by simp) n558_0_0t2
private theorem n558_0_0j3 : SpanFeatureComponent (atomOwner ⟨558,by decide⟩) 1 (⟨100621,11059200,by decide,by decide⟩ : ℚ) (⟨59,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n558_0_0v (by simp) n558_0_0t3
private theorem n558_0_0j5 : SpanFeatureComponent (atomOwner ⟨558,by decide⟩) 1 (⟨100621,11059200,by decide,by decide⟩ : ℚ) (⟨59,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n558_0_0v (by simp) n558_0_0t5
private theorem n558_0_0j6 : SpanFeatureComponent (atomOwner ⟨558,by decide⟩) 1 (⟨100621,11059200,by decide,by decide⟩ : ℚ) (⟨59,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n558_0_0v (fun _ => activeSpan1) n558_0_0t6
private theorem n558_0_0j7 : SpanFeatureComponent (atomOwner ⟨558,by decide⟩) 1 (⟨100621,11059200,by decide,by decide⟩ : ℚ) (⟨59,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n558_0_0v (by simp) n558_0_0t7
private theorem n558_0_0j8 : SpanFeatureComponent (atomOwner ⟨558,by decide⟩) 1 (⟨100621,11059200,by decide,by decide⟩ : ℚ) (⟨59,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n558_0_0v (by simp) n558_0_0t8
private theorem n558_0_0j9 : SpanFeatureComponent (atomOwner ⟨558,by decide⟩) 1 (⟨100621,11059200,by decide,by decide⟩ : ℚ) (⟨59,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n558_0_0v (by simp) n558_0_0t9
private theorem n558_0_0j4 : SpanFeatureComponent (atomOwner ⟨558,by decide⟩) 1 (⟨100621,11059200,by decide,by decide⟩ : ℚ) (⟨59,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue558_valid endpointValue559_valid endpointPass558_4
private theorem n558_0_0j10 : SpanFeatureComponent (atomOwner ⟨558,by decide⟩) 1 (⟨100621,11059200,by decide,by decide⟩ : ℚ) (⟨59,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue558_valid endpointValue559_valid endpointPass558_10
theorem atomReplay558 : Numerics.SpanFeatureBounds (atomOwner ⟨558,by decide⟩) (atomSpan ⟨558,by decide⟩) (atomLeft ⟨558,by decide⟩) (atomRight ⟨558,by decide⟩) := by
  have hs : atomSpan ⟨558,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨558,by decide⟩ = (⟨100621,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨558,by decide⟩ = (⟨59,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n558_0_0j0
  · exact n558_0_0j1
  · exact n558_0_0j2
  · exact n558_0_0j3
  · exact n558_0_0j4
  · exact n558_0_0j5
  · exact n558_0_0j6
  · exact n558_0_0j7
  · exact n558_0_0j8
  · exact n558_0_0j9
  · exact n558_0_0j10
private theorem n559_0_0j0 : SpanFeatureComponent (atomOwner ⟨559,by decide⟩) 1 (⟨59,6400,by decide,by decide⟩ : ℚ) (⟨103211,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n559_0_0v (by simp) n559_0_0t0
private theorem n559_0_0j1 : SpanFeatureComponent (atomOwner ⟨559,by decide⟩) 1 (⟨59,6400,by decide,by decide⟩ : ℚ) (⟨103211,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n559_0_0v (by simp) n559_0_0t1
private theorem n559_0_0j2 : SpanFeatureComponent (atomOwner ⟨559,by decide⟩) 1 (⟨59,6400,by decide,by decide⟩ : ℚ) (⟨103211,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n559_0_0v (by simp) n559_0_0t2
private theorem n559_0_0j3 : SpanFeatureComponent (atomOwner ⟨559,by decide⟩) 1 (⟨59,6400,by decide,by decide⟩ : ℚ) (⟨103211,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n559_0_0v (by simp) n559_0_0t3
private theorem n559_0_0j5 : SpanFeatureComponent (atomOwner ⟨559,by decide⟩) 1 (⟨59,6400,by decide,by decide⟩ : ℚ) (⟨103211,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n559_0_0v (by simp) n559_0_0t5
private theorem n559_0_0j6 : SpanFeatureComponent (atomOwner ⟨559,by decide⟩) 1 (⟨59,6400,by decide,by decide⟩ : ℚ) (⟨103211,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n559_0_0v (fun _ => activeSpan1) n559_0_0t6
private theorem n559_0_0j7 : SpanFeatureComponent (atomOwner ⟨559,by decide⟩) 1 (⟨59,6400,by decide,by decide⟩ : ℚ) (⟨103211,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n559_0_0v (by simp) n559_0_0t7
private theorem n559_0_0j8 : SpanFeatureComponent (atomOwner ⟨559,by decide⟩) 1 (⟨59,6400,by decide,by decide⟩ : ℚ) (⟨103211,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n559_0_0v (by simp) n559_0_0t8
private theorem n559_0_0j9 : SpanFeatureComponent (atomOwner ⟨559,by decide⟩) 1 (⟨59,6400,by decide,by decide⟩ : ℚ) (⟨103211,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n559_0_0v (by simp) n559_0_0t9
private theorem n559_0_0j4 : SpanFeatureComponent (atomOwner ⟨559,by decide⟩) 1 (⟨59,6400,by decide,by decide⟩ : ℚ) (⟨103211,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue559_valid endpointValue560_valid endpointPass559_4
private theorem n559_0_0j10 : SpanFeatureComponent (atomOwner ⟨559,by decide⟩) 1 (⟨59,6400,by decide,by decide⟩ : ℚ) (⟨103211,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue559_valid endpointValue560_valid endpointPass559_10
theorem atomReplay559 : Numerics.SpanFeatureBounds (atomOwner ⟨559,by decide⟩) (atomSpan ⟨559,by decide⟩) (atomLeft ⟨559,by decide⟩) (atomRight ⟨559,by decide⟩) := by
  have hs : atomSpan ⟨559,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨559,by decide⟩ = (⟨59,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨559,by decide⟩ = (⟨103211,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n559_0_0j0
  · exact n559_0_0j1
  · exact n559_0_0j2
  · exact n559_0_0j3
  · exact n559_0_0j4
  · exact n559_0_0j5
  · exact n559_0_0j6
  · exact n559_0_0j7
  · exact n559_0_0j8
  · exact n559_0_0j9
  · exact n559_0_0j10
private theorem n560_0_0j0 : SpanFeatureComponent (atomOwner ⟨560,by decide⟩) 1 (⟨103211,11059200,by decide,by decide⟩ : ℚ) (⟨13049,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n560_0_0v (by simp) n560_0_0t0
private theorem n560_0_0j1 : SpanFeatureComponent (atomOwner ⟨560,by decide⟩) 1 (⟨103211,11059200,by decide,by decide⟩ : ℚ) (⟨13049,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n560_0_0v (by simp) n560_0_0t1
private theorem n560_0_0j2 : SpanFeatureComponent (atomOwner ⟨560,by decide⟩) 1 (⟨103211,11059200,by decide,by decide⟩ : ℚ) (⟨13049,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n560_0_0v (by simp) n560_0_0t2
private theorem n560_0_0j3 : SpanFeatureComponent (atomOwner ⟨560,by decide⟩) 1 (⟨103211,11059200,by decide,by decide⟩ : ℚ) (⟨13049,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n560_0_0v (by simp) n560_0_0t3
private theorem n560_0_0j5 : SpanFeatureComponent (atomOwner ⟨560,by decide⟩) 1 (⟨103211,11059200,by decide,by decide⟩ : ℚ) (⟨13049,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n560_0_0v (by simp) n560_0_0t5
private theorem n560_0_0j6 : SpanFeatureComponent (atomOwner ⟨560,by decide⟩) 1 (⟨103211,11059200,by decide,by decide⟩ : ℚ) (⟨13049,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n560_0_0v (fun _ => activeSpan1) n560_0_0t6
private theorem n560_0_0j7 : SpanFeatureComponent (atomOwner ⟨560,by decide⟩) 1 (⟨103211,11059200,by decide,by decide⟩ : ℚ) (⟨13049,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n560_0_0v (by simp) n560_0_0t7
private theorem n560_0_0j8 : SpanFeatureComponent (atomOwner ⟨560,by decide⟩) 1 (⟨103211,11059200,by decide,by decide⟩ : ℚ) (⟨13049,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n560_0_0v (by simp) n560_0_0t8
private theorem n560_0_0j9 : SpanFeatureComponent (atomOwner ⟨560,by decide⟩) 1 (⟨103211,11059200,by decide,by decide⟩ : ℚ) (⟨13049,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n560_0_0v (by simp) n560_0_0t9
private theorem n560_0_0j4 : SpanFeatureComponent (atomOwner ⟨560,by decide⟩) 1 (⟨103211,11059200,by decide,by decide⟩ : ℚ) (⟨13049,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue560_valid endpointValue561_valid endpointPass560_4
private theorem n560_0_0j10 : SpanFeatureComponent (atomOwner ⟨560,by decide⟩) 1 (⟨103211,11059200,by decide,by decide⟩ : ℚ) (⟨13049,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue560_valid endpointValue561_valid endpointPass560_10
theorem atomReplay560 : Numerics.SpanFeatureBounds (atomOwner ⟨560,by decide⟩) (atomSpan ⟨560,by decide⟩) (atomLeft ⟨560,by decide⟩) (atomRight ⟨560,by decide⟩) := by
  have hs : atomSpan ⟨560,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨560,by decide⟩ = (⟨103211,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨560,by decide⟩ = (⟨13049,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n560_0_0j0
  · exact n560_0_0j1
  · exact n560_0_0j2
  · exact n560_0_0j3
  · exact n560_0_0j4
  · exact n560_0_0j5
  · exact n560_0_0j6
  · exact n560_0_0j7
  · exact n560_0_0j8
  · exact n560_0_0j9
  · exact n560_0_0j10
private theorem n561_0_0j0 : SpanFeatureComponent (atomOwner ⟨561,by decide⟩) 1 (⟨13049,1382400,by decide,by decide⟩ : ℚ) (⟨3907,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n561_0_0v (by simp) n561_0_0t0
private theorem n561_0_0j1 : SpanFeatureComponent (atomOwner ⟨561,by decide⟩) 1 (⟨13049,1382400,by decide,by decide⟩ : ℚ) (⟨3907,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n561_0_0v (by simp) n561_0_0t1
private theorem n561_0_0j2 : SpanFeatureComponent (atomOwner ⟨561,by decide⟩) 1 (⟨13049,1382400,by decide,by decide⟩ : ℚ) (⟨3907,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n561_0_0v (by simp) n561_0_0t2
private theorem n561_0_0j3 : SpanFeatureComponent (atomOwner ⟨561,by decide⟩) 1 (⟨13049,1382400,by decide,by decide⟩ : ℚ) (⟨3907,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n561_0_0v (by simp) n561_0_0t3
private theorem n561_0_0j5 : SpanFeatureComponent (atomOwner ⟨561,by decide⟩) 1 (⟨13049,1382400,by decide,by decide⟩ : ℚ) (⟨3907,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n561_0_0v (by simp) n561_0_0t5
private theorem n561_0_0j6 : SpanFeatureComponent (atomOwner ⟨561,by decide⟩) 1 (⟨13049,1382400,by decide,by decide⟩ : ℚ) (⟨3907,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n561_0_0v (fun _ => activeSpan1) n561_0_0t6
private theorem n561_0_0j7 : SpanFeatureComponent (atomOwner ⟨561,by decide⟩) 1 (⟨13049,1382400,by decide,by decide⟩ : ℚ) (⟨3907,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n561_0_0v (by simp) n561_0_0t7
private theorem n561_0_0j8 : SpanFeatureComponent (atomOwner ⟨561,by decide⟩) 1 (⟨13049,1382400,by decide,by decide⟩ : ℚ) (⟨3907,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n561_0_0v (by simp) n561_0_0t8
private theorem n561_0_0j9 : SpanFeatureComponent (atomOwner ⟨561,by decide⟩) 1 (⟨13049,1382400,by decide,by decide⟩ : ℚ) (⟨3907,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n561_0_0v (by simp) n561_0_0t9
private theorem n561_0_0j4 : SpanFeatureComponent (atomOwner ⟨561,by decide⟩) 1 (⟨13049,1382400,by decide,by decide⟩ : ℚ) (⟨3907,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue561_valid endpointValue562_valid endpointPass561_4
private theorem n561_0_0j10 : SpanFeatureComponent (atomOwner ⟨561,by decide⟩) 1 (⟨13049,1382400,by decide,by decide⟩ : ℚ) (⟨3907,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue561_valid endpointValue562_valid endpointPass561_10
theorem atomReplay561 : Numerics.SpanFeatureBounds (atomOwner ⟨561,by decide⟩) (atomSpan ⟨561,by decide⟩) (atomLeft ⟨561,by decide⟩) (atomRight ⟨561,by decide⟩) := by
  have hs : atomSpan ⟨561,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨561,by decide⟩ = (⟨13049,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨561,by decide⟩ = (⟨3907,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n561_0_0j0
  · exact n561_0_0j1
  · exact n561_0_0j2
  · exact n561_0_0j3
  · exact n561_0_0j4
  · exact n561_0_0j5
  · exact n561_0_0j6
  · exact n561_0_0j7
  · exact n561_0_0j8
  · exact n561_0_0j9
  · exact n561_0_0j10
private theorem n562_0_0j0 : SpanFeatureComponent (atomOwner ⟨562,by decide⟩) 1 (⟨3907,409600,by decide,by decide⟩ : ℚ) (⟨13,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n562_0_0v (by simp) n562_0_0t0
private theorem n562_0_0j1 : SpanFeatureComponent (atomOwner ⟨562,by decide⟩) 1 (⟨3907,409600,by decide,by decide⟩ : ℚ) (⟨13,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n562_0_0v (by simp) n562_0_0t1
private theorem n562_0_0j2 : SpanFeatureComponent (atomOwner ⟨562,by decide⟩) 1 (⟨3907,409600,by decide,by decide⟩ : ℚ) (⟨13,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n562_0_0v (by simp) n562_0_0t2
private theorem n562_0_0j3 : SpanFeatureComponent (atomOwner ⟨562,by decide⟩) 1 (⟨3907,409600,by decide,by decide⟩ : ℚ) (⟨13,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n562_0_0v (by simp) n562_0_0t3
private theorem n562_0_0j5 : SpanFeatureComponent (atomOwner ⟨562,by decide⟩) 1 (⟨3907,409600,by decide,by decide⟩ : ℚ) (⟨13,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n562_0_0v (by simp) n562_0_0t5
private theorem n562_0_0j6 : SpanFeatureComponent (atomOwner ⟨562,by decide⟩) 1 (⟨3907,409600,by decide,by decide⟩ : ℚ) (⟨13,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n562_0_0v (fun _ => activeSpan1) n562_0_0t6
private theorem n562_0_0j7 : SpanFeatureComponent (atomOwner ⟨562,by decide⟩) 1 (⟨3907,409600,by decide,by decide⟩ : ℚ) (⟨13,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n562_0_0v (by simp) n562_0_0t7
private theorem n562_0_0j8 : SpanFeatureComponent (atomOwner ⟨562,by decide⟩) 1 (⟨3907,409600,by decide,by decide⟩ : ℚ) (⟨13,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n562_0_0v (by simp) n562_0_0t8
private theorem n562_0_0j9 : SpanFeatureComponent (atomOwner ⟨562,by decide⟩) 1 (⟨3907,409600,by decide,by decide⟩ : ℚ) (⟨13,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n562_0_0v (by simp) n562_0_0t9
private theorem n562_0_0j4 : SpanFeatureComponent (atomOwner ⟨562,by decide⟩) 1 (⟨3907,409600,by decide,by decide⟩ : ℚ) (⟨13,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue562_valid endpointValue563_valid endpointPass562_4
private theorem n562_0_0j10 : SpanFeatureComponent (atomOwner ⟨562,by decide⟩) 1 (⟨3907,409600,by decide,by decide⟩ : ℚ) (⟨13,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue562_valid endpointValue563_valid endpointPass562_10
theorem atomReplay562 : Numerics.SpanFeatureBounds (atomOwner ⟨562,by decide⟩) (atomSpan ⟨562,by decide⟩) (atomLeft ⟨562,by decide⟩) (atomRight ⟨562,by decide⟩) := by
  have hs : atomSpan ⟨562,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨562,by decide⟩ = (⟨3907,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨562,by decide⟩ = (⟨13,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n562_0_0j0
  · exact n562_0_0j1
  · exact n562_0_0j2
  · exact n562_0_0j3
  · exact n562_0_0j4
  · exact n562_0_0j5
  · exact n562_0_0j6
  · exact n562_0_0j7
  · exact n562_0_0j8
  · exact n562_0_0j9
  · exact n562_0_0j10
private theorem n563_0_0j0 : SpanFeatureComponent (atomOwner ⟨563,by decide⟩) 1 (⟨13,1350,by decide,by decide⟩ : ℚ) (⟨107407,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n563_0_0v (by simp) n563_0_0t0
private theorem n563_0_0j1 : SpanFeatureComponent (atomOwner ⟨563,by decide⟩) 1 (⟨13,1350,by decide,by decide⟩ : ℚ) (⟨107407,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n563_0_0v (by simp) n563_0_0t1
private theorem n563_0_0j2 : SpanFeatureComponent (atomOwner ⟨563,by decide⟩) 1 (⟨13,1350,by decide,by decide⟩ : ℚ) (⟨107407,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n563_0_0v (by simp) n563_0_0t2
private theorem n563_0_0j3 : SpanFeatureComponent (atomOwner ⟨563,by decide⟩) 1 (⟨13,1350,by decide,by decide⟩ : ℚ) (⟨107407,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n563_0_0v (by simp) n563_0_0t3
private theorem n563_0_0j5 : SpanFeatureComponent (atomOwner ⟨563,by decide⟩) 1 (⟨13,1350,by decide,by decide⟩ : ℚ) (⟨107407,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n563_0_0v (by simp) n563_0_0t5
private theorem n563_0_0j6 : SpanFeatureComponent (atomOwner ⟨563,by decide⟩) 1 (⟨13,1350,by decide,by decide⟩ : ℚ) (⟨107407,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n563_0_0v (fun _ => activeSpan1) n563_0_0t6
private theorem n563_0_0j7 : SpanFeatureComponent (atomOwner ⟨563,by decide⟩) 1 (⟨13,1350,by decide,by decide⟩ : ℚ) (⟨107407,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n563_0_0v (by simp) n563_0_0t7
private theorem n563_0_0j8 : SpanFeatureComponent (atomOwner ⟨563,by decide⟩) 1 (⟨13,1350,by decide,by decide⟩ : ℚ) (⟨107407,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n563_0_0v (by simp) n563_0_0t8
private theorem n563_0_0j9 : SpanFeatureComponent (atomOwner ⟨563,by decide⟩) 1 (⟨13,1350,by decide,by decide⟩ : ℚ) (⟨107407,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n563_0_0v (by simp) n563_0_0t9
private theorem n563_0_0j4 : SpanFeatureComponent (atomOwner ⟨563,by decide⟩) 1 (⟨13,1350,by decide,by decide⟩ : ℚ) (⟨107407,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue563_valid endpointValue564_valid endpointPass563_4
private theorem n563_0_0j10 : SpanFeatureComponent (atomOwner ⟨563,by decide⟩) 1 (⟨13,1350,by decide,by decide⟩ : ℚ) (⟨107407,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue563_valid endpointValue564_valid endpointPass563_10
theorem atomReplay563 : Numerics.SpanFeatureBounds (atomOwner ⟨563,by decide⟩) (atomSpan ⟨563,by decide⟩) (atomLeft ⟨563,by decide⟩) (atomRight ⟨563,by decide⟩) := by
  have hs : atomSpan ⟨563,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨563,by decide⟩ = (⟨13,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨563,by decide⟩ = (⟨107407,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n563_0_0j0
  · exact n563_0_0j1
  · exact n563_0_0j2
  · exact n563_0_0j3
  · exact n563_0_0j4
  · exact n563_0_0j5
  · exact n563_0_0j6
  · exact n563_0_0j7
  · exact n563_0_0j8
  · exact n563_0_0j9
  · exact n563_0_0j10
private theorem n564_0_0j0 : SpanFeatureComponent (atomOwner ⟨564,by decide⟩) 1 (⟨107407,11059200,by decide,by decide⟩ : ℚ) (⟨501,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n564_0_0v (by simp) n564_0_0t0
private theorem n564_0_0j1 : SpanFeatureComponent (atomOwner ⟨564,by decide⟩) 1 (⟨107407,11059200,by decide,by decide⟩ : ℚ) (⟨501,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n564_0_0v (by simp) n564_0_0t1
private theorem n564_0_0j2 : SpanFeatureComponent (atomOwner ⟨564,by decide⟩) 1 (⟨107407,11059200,by decide,by decide⟩ : ℚ) (⟨501,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n564_0_0v (by simp) n564_0_0t2
private theorem n564_0_0j3 : SpanFeatureComponent (atomOwner ⟨564,by decide⟩) 1 (⟨107407,11059200,by decide,by decide⟩ : ℚ) (⟨501,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n564_0_0v (by simp) n564_0_0t3
private theorem n564_0_0j5 : SpanFeatureComponent (atomOwner ⟨564,by decide⟩) 1 (⟨107407,11059200,by decide,by decide⟩ : ℚ) (⟨501,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n564_0_0v (by simp) n564_0_0t5
private theorem n564_0_0j6 : SpanFeatureComponent (atomOwner ⟨564,by decide⟩) 1 (⟨107407,11059200,by decide,by decide⟩ : ℚ) (⟨501,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n564_0_0v (fun _ => activeSpan1) n564_0_0t6
private theorem n564_0_0j7 : SpanFeatureComponent (atomOwner ⟨564,by decide⟩) 1 (⟨107407,11059200,by decide,by decide⟩ : ℚ) (⟨501,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n564_0_0v (by simp) n564_0_0t7
private theorem n564_0_0j8 : SpanFeatureComponent (atomOwner ⟨564,by decide⟩) 1 (⟨107407,11059200,by decide,by decide⟩ : ℚ) (⟨501,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n564_0_0v (by simp) n564_0_0t8
private theorem n564_0_0j9 : SpanFeatureComponent (atomOwner ⟨564,by decide⟩) 1 (⟨107407,11059200,by decide,by decide⟩ : ℚ) (⟨501,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n564_0_0v (by simp) n564_0_0t9
private theorem n564_0_0j4 : SpanFeatureComponent (atomOwner ⟨564,by decide⟩) 1 (⟨107407,11059200,by decide,by decide⟩ : ℚ) (⟨501,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue564_valid endpointValue565_valid endpointPass564_4
private theorem n564_0_0j10 : SpanFeatureComponent (atomOwner ⟨564,by decide⟩) 1 (⟨107407,11059200,by decide,by decide⟩ : ℚ) (⟨501,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue564_valid endpointValue565_valid endpointPass564_10
theorem atomReplay564 : Numerics.SpanFeatureBounds (atomOwner ⟨564,by decide⟩) (atomSpan ⟨564,by decide⟩) (atomLeft ⟨564,by decide⟩) (atomRight ⟨564,by decide⟩) := by
  have hs : atomSpan ⟨564,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨564,by decide⟩ = (⟨107407,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨564,by decide⟩ = (⟨501,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n564_0_0j0
  · exact n564_0_0j1
  · exact n564_0_0j2
  · exact n564_0_0j3
  · exact n564_0_0j4
  · exact n564_0_0j5
  · exact n564_0_0j6
  · exact n564_0_0j7
  · exact n564_0_0j8
  · exact n564_0_0j9
  · exact n564_0_0j10
private theorem n565_0_0j0 : SpanFeatureComponent (atomOwner ⟨565,by decide⟩) 1 (⟨501,51200,by decide,by decide⟩ : ℚ) (⟨1711,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n565_0_0v (by simp) n565_0_0t0
private theorem n565_0_0j1 : SpanFeatureComponent (atomOwner ⟨565,by decide⟩) 1 (⟨501,51200,by decide,by decide⟩ : ℚ) (⟨1711,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n565_0_0v (by simp) n565_0_0t1
private theorem n565_0_0j2 : SpanFeatureComponent (atomOwner ⟨565,by decide⟩) 1 (⟨501,51200,by decide,by decide⟩ : ℚ) (⟨1711,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n565_0_0v (by simp) n565_0_0t2
private theorem n565_0_0j3 : SpanFeatureComponent (atomOwner ⟨565,by decide⟩) 1 (⟨501,51200,by decide,by decide⟩ : ℚ) (⟨1711,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n565_0_0v (by simp) n565_0_0t3
private theorem n565_0_0j5 : SpanFeatureComponent (atomOwner ⟨565,by decide⟩) 1 (⟨501,51200,by decide,by decide⟩ : ℚ) (⟨1711,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n565_0_0v (by simp) n565_0_0t5
private theorem n565_0_0j6 : SpanFeatureComponent (atomOwner ⟨565,by decide⟩) 1 (⟨501,51200,by decide,by decide⟩ : ℚ) (⟨1711,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n565_0_0v (fun _ => activeSpan1) n565_0_0t6
private theorem n565_0_0j7 : SpanFeatureComponent (atomOwner ⟨565,by decide⟩) 1 (⟨501,51200,by decide,by decide⟩ : ℚ) (⟨1711,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n565_0_0v (by simp) n565_0_0t7
private theorem n565_0_0j8 : SpanFeatureComponent (atomOwner ⟨565,by decide⟩) 1 (⟨501,51200,by decide,by decide⟩ : ℚ) (⟨1711,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n565_0_0v (by simp) n565_0_0t8
private theorem n565_0_0j9 : SpanFeatureComponent (atomOwner ⟨565,by decide⟩) 1 (⟨501,51200,by decide,by decide⟩ : ℚ) (⟨1711,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n565_0_0v (by simp) n565_0_0t9
private theorem n565_0_0j4 : SpanFeatureComponent (atomOwner ⟨565,by decide⟩) 1 (⟨501,51200,by decide,by decide⟩ : ℚ) (⟨1711,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue565_valid endpointValue566_valid endpointPass565_4
private theorem n565_0_0j10 : SpanFeatureComponent (atomOwner ⟨565,by decide⟩) 1 (⟨501,51200,by decide,by decide⟩ : ℚ) (⟨1711,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue565_valid endpointValue566_valid endpointPass565_10
theorem atomReplay565 : Numerics.SpanFeatureBounds (atomOwner ⟨565,by decide⟩) (atomSpan ⟨565,by decide⟩) (atomLeft ⟨565,by decide⟩) (atomRight ⟨565,by decide⟩) := by
  have hs : atomSpan ⟨565,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨565,by decide⟩ = (⟨501,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨565,by decide⟩ = (⟨1711,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n565_0_0j0
  · exact n565_0_0j1
  · exact n565_0_0j2
  · exact n565_0_0j3
  · exact n565_0_0j4
  · exact n565_0_0j5
  · exact n565_0_0j6
  · exact n565_0_0j7
  · exact n565_0_0j8
  · exact n565_0_0j9
  · exact n565_0_0j10
private theorem n566_0_0j0 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨1711,172800,by decide,by decide⟩ : ℚ) (⟨1,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n566_0_0v (by simp) n566_0_0t0
private theorem n566_0_0j1 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨1711,172800,by decide,by decide⟩ : ℚ) (⟨1,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n566_0_0v (by simp) n566_0_0t1
private theorem n566_0_0j2 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨1711,172800,by decide,by decide⟩ : ℚ) (⟨1,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n566_0_0v (by simp) n566_0_0t2
private theorem n566_0_0j3 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨1711,172800,by decide,by decide⟩ : ℚ) (⟨1,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n566_0_0v (by simp) n566_0_0t3
private theorem n566_0_0j7 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨1711,172800,by decide,by decide⟩ : ℚ) (⟨1,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n566_0_0v (by simp) n566_0_0t7
private theorem n566_0_0j8 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨1711,172800,by decide,by decide⟩ : ℚ) (⟨1,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n566_0_0v (by simp) n566_0_0t8
private theorem n566_0_0j9 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨1711,172800,by decide,by decide⟩ : ℚ) (⟨1,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n566_0_0v (by simp) n566_0_0t9
private theorem n566_1_0j5 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨1711,172800,by decide,by decide⟩ : ℚ) (⟨13789,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n566_1_0v (by simp) n566_1_0t5
private theorem n566_1_0j6 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨1711,172800,by decide,by decide⟩ : ℚ) (⟨13789,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n566_1_0v (fun _ => activeSpan1) n566_1_0t6
private theorem n566_1_1j5 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨13789,1382400,by decide,by decide⟩ : ℚ) (⟨1,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n566_1_1v (by simp) n566_1_1t5
private theorem n566_1_1j6 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨13789,1382400,by decide,by decide⟩ : ℚ) (⟨1,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n566_1_1v (fun _ => activeSpan1) n566_1_1t6
private theorem n566_0_0j5 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨1711,172800,by decide,by decide⟩ : ℚ) (⟨1,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n566_1_0j5 n566_1_1j5
private theorem n566_0_0j6 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨1711,172800,by decide,by decide⟩ : ℚ) (⟨1,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n566_1_0j6 n566_1_1j6
private theorem n566_0_0j4 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨1711,172800,by decide,by decide⟩ : ℚ) (⟨1,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue566_valid endpointValue567_valid endpointPass566_4
private theorem n566_0_0j10 : SpanFeatureComponent (atomOwner ⟨566,by decide⟩) 1 (⟨1711,172800,by decide,by decide⟩ : ℚ) (⟨1,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue566_valid endpointValue567_valid endpointPass566_10
theorem atomReplay566 : Numerics.SpanFeatureBounds (atomOwner ⟨566,by decide⟩) (atomSpan ⟨566,by decide⟩) (atomLeft ⟨566,by decide⟩) (atomRight ⟨566,by decide⟩) := by
  have hs : atomSpan ⟨566,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨566,by decide⟩ = (⟨1711,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨566,by decide⟩ = (⟨1,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n566_0_0j0
  · exact n566_0_0j1
  · exact n566_0_0j2
  · exact n566_0_0j3
  · exact n566_0_0j4
  · exact n566_0_0j5
  · exact n566_0_0j6
  · exact n566_0_0j7
  · exact n566_0_0j8
  · exact n566_0_0j9
  · exact n566_0_0j10
private theorem n567_0_0j0 : SpanFeatureComponent (atomOwner ⟨567,by decide⟩) 2 (⟨1,100,by decide,by decide⟩ : ℚ) (⟨349,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n567_0_0v (by simp) n567_0_0t0
private theorem n567_0_0j1 : SpanFeatureComponent (atomOwner ⟨567,by decide⟩) 2 (⟨1,100,by decide,by decide⟩ : ℚ) (⟨349,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n567_0_0v (by simp) n567_0_0t1
private theorem n567_0_0j2 : SpanFeatureComponent (atomOwner ⟨567,by decide⟩) 2 (⟨1,100,by decide,by decide⟩ : ℚ) (⟨349,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n567_0_0v (by simp) n567_0_0t2
private theorem n567_0_0j3 : SpanFeatureComponent (atomOwner ⟨567,by decide⟩) 2 (⟨1,100,by decide,by decide⟩ : ℚ) (⟨349,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n567_0_0v (by simp) n567_0_0t3
private theorem n567_0_0j5 : SpanFeatureComponent (atomOwner ⟨567,by decide⟩) 2 (⟨1,100,by decide,by decide⟩ : ℚ) (⟨349,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n567_0_0v (by simp) n567_0_0t5
private theorem n567_0_0j6 : SpanFeatureComponent (atomOwner ⟨567,by decide⟩) 2 (⟨1,100,by decide,by decide⟩ : ℚ) (⟨349,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n567_0_0v (fun _ => activeSpan2) n567_0_0t6
private theorem n567_0_0j7 : SpanFeatureComponent (atomOwner ⟨567,by decide⟩) 2 (⟨1,100,by decide,by decide⟩ : ℚ) (⟨349,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n567_0_0v (by simp) n567_0_0t7
private theorem n567_0_0j8 : SpanFeatureComponent (atomOwner ⟨567,by decide⟩) 2 (⟨1,100,by decide,by decide⟩ : ℚ) (⟨349,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n567_0_0v (by simp) n567_0_0t8
private theorem n567_0_0j9 : SpanFeatureComponent (atomOwner ⟨567,by decide⟩) 2 (⟨1,100,by decide,by decide⟩ : ℚ) (⟨349,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n567_0_0v (by simp) n567_0_0t9
private theorem n567_0_0j4 : SpanFeatureComponent (atomOwner ⟨567,by decide⟩) 2 (⟨1,100,by decide,by decide⟩ : ℚ) (⟨349,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue567_valid endpointValue568_valid endpointPass567_4
private theorem n567_0_0j10 : SpanFeatureComponent (atomOwner ⟨567,by decide⟩) 2 (⟨1,100,by decide,by decide⟩ : ℚ) (⟨349,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue567_valid endpointValue568_valid endpointPass567_10
theorem atomReplay567 : Numerics.SpanFeatureBounds (atomOwner ⟨567,by decide⟩) (atomSpan ⟨567,by decide⟩) (atomLeft ⟨567,by decide⟩) (atomRight ⟨567,by decide⟩) := by
  have hs : atomSpan ⟨567,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨567,by decide⟩ = (⟨1,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨567,by decide⟩ = (⟨349,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n567_0_0j0
  · exact n567_0_0j1
  · exact n567_0_0j2
  · exact n567_0_0j3
  · exact n567_0_0j4
  · exact n567_0_0j5
  · exact n567_0_0j6
  · exact n567_0_0j7
  · exact n567_0_0j8
  · exact n567_0_0j9
  · exact n567_0_0j10
private theorem n568_0_0j0 : SpanFeatureComponent (atomOwner ⟨568,by decide⟩) 2 (⟨349,34560,by decide,by decide⟩ : ℚ) (⟨523,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n568_0_0v (by simp) n568_0_0t0
private theorem n568_0_0j1 : SpanFeatureComponent (atomOwner ⟨568,by decide⟩) 2 (⟨349,34560,by decide,by decide⟩ : ℚ) (⟨523,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n568_0_0v (by simp) n568_0_0t1
private theorem n568_0_0j2 : SpanFeatureComponent (atomOwner ⟨568,by decide⟩) 2 (⟨349,34560,by decide,by decide⟩ : ℚ) (⟨523,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n568_0_0v (by simp) n568_0_0t2
private theorem n568_0_0j3 : SpanFeatureComponent (atomOwner ⟨568,by decide⟩) 2 (⟨349,34560,by decide,by decide⟩ : ℚ) (⟨523,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n568_0_0v (by simp) n568_0_0t3
private theorem n568_0_0j5 : SpanFeatureComponent (atomOwner ⟨568,by decide⟩) 2 (⟨349,34560,by decide,by decide⟩ : ℚ) (⟨523,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n568_0_0v (by simp) n568_0_0t5
private theorem n568_0_0j6 : SpanFeatureComponent (atomOwner ⟨568,by decide⟩) 2 (⟨349,34560,by decide,by decide⟩ : ℚ) (⟨523,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n568_0_0v (fun _ => activeSpan2) n568_0_0t6
private theorem n568_0_0j7 : SpanFeatureComponent (atomOwner ⟨568,by decide⟩) 2 (⟨349,34560,by decide,by decide⟩ : ℚ) (⟨523,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n568_0_0v (by simp) n568_0_0t7
private theorem n568_0_0j8 : SpanFeatureComponent (atomOwner ⟨568,by decide⟩) 2 (⟨349,34560,by decide,by decide⟩ : ℚ) (⟨523,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n568_0_0v (by simp) n568_0_0t8
private theorem n568_0_0j9 : SpanFeatureComponent (atomOwner ⟨568,by decide⟩) 2 (⟨349,34560,by decide,by decide⟩ : ℚ) (⟨523,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n568_0_0v (by simp) n568_0_0t9
private theorem n568_0_0j4 : SpanFeatureComponent (atomOwner ⟨568,by decide⟩) 2 (⟨349,34560,by decide,by decide⟩ : ℚ) (⟨523,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue568_valid endpointValue569_valid endpointPass568_4
private theorem n568_0_0j10 : SpanFeatureComponent (atomOwner ⟨568,by decide⟩) 2 (⟨349,34560,by decide,by decide⟩ : ℚ) (⟨523,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue568_valid endpointValue569_valid endpointPass568_10
theorem atomReplay568 : Numerics.SpanFeatureBounds (atomOwner ⟨568,by decide⟩) (atomSpan ⟨568,by decide⟩) (atomLeft ⟨568,by decide⟩) (atomRight ⟨568,by decide⟩) := by
  have hs : atomSpan ⟨568,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨568,by decide⟩ = (⟨349,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨568,by decide⟩ = (⟨523,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n568_0_0j0
  · exact n568_0_0j1
  · exact n568_0_0j2
  · exact n568_0_0j3
  · exact n568_0_0j4
  · exact n568_0_0j5
  · exact n568_0_0j6
  · exact n568_0_0j7
  · exact n568_0_0j8
  · exact n568_0_0j9
  · exact n568_0_0j10
private theorem n569_0_0j0 : SpanFeatureComponent (atomOwner ⟨569,by decide⟩) 2 (⟨523,51200,by decide,by decide⟩ : ℚ) (⟨7,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n569_0_0v (by simp) n569_0_0t0
private theorem n569_0_0j1 : SpanFeatureComponent (atomOwner ⟨569,by decide⟩) 2 (⟨523,51200,by decide,by decide⟩ : ℚ) (⟨7,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n569_0_0v (by simp) n569_0_0t1
private theorem n569_0_0j2 : SpanFeatureComponent (atomOwner ⟨569,by decide⟩) 2 (⟨523,51200,by decide,by decide⟩ : ℚ) (⟨7,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n569_0_0v (by simp) n569_0_0t2
private theorem n569_0_0j3 : SpanFeatureComponent (atomOwner ⟨569,by decide⟩) 2 (⟨523,51200,by decide,by decide⟩ : ℚ) (⟨7,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n569_0_0v (by simp) n569_0_0t3
private theorem n569_0_0j5 : SpanFeatureComponent (atomOwner ⟨569,by decide⟩) 2 (⟨523,51200,by decide,by decide⟩ : ℚ) (⟨7,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n569_0_0v (by simp) n569_0_0t5
private theorem n569_0_0j6 : SpanFeatureComponent (atomOwner ⟨569,by decide⟩) 2 (⟨523,51200,by decide,by decide⟩ : ℚ) (⟨7,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n569_0_0v (fun _ => activeSpan2) n569_0_0t6
private theorem n569_0_0j7 : SpanFeatureComponent (atomOwner ⟨569,by decide⟩) 2 (⟨523,51200,by decide,by decide⟩ : ℚ) (⟨7,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n569_0_0v (by simp) n569_0_0t7
private theorem n569_0_0j8 : SpanFeatureComponent (atomOwner ⟨569,by decide⟩) 2 (⟨523,51200,by decide,by decide⟩ : ℚ) (⟨7,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n569_0_0v (by simp) n569_0_0t8
private theorem n569_0_0j9 : SpanFeatureComponent (atomOwner ⟨569,by decide⟩) 2 (⟨523,51200,by decide,by decide⟩ : ℚ) (⟨7,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n569_0_0v (by simp) n569_0_0t9
private theorem n569_0_0j4 : SpanFeatureComponent (atomOwner ⟨569,by decide⟩) 2 (⟨523,51200,by decide,by decide⟩ : ℚ) (⟨7,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue569_valid endpointValue570_valid endpointPass569_4
private theorem n569_0_0j10 : SpanFeatureComponent (atomOwner ⟨569,by decide⟩) 2 (⟨523,51200,by decide,by decide⟩ : ℚ) (⟨7,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue569_valid endpointValue570_valid endpointPass569_10
theorem atomReplay569 : Numerics.SpanFeatureBounds (atomOwner ⟨569,by decide⟩) (atomSpan ⟨569,by decide⟩) (atomLeft ⟨569,by decide⟩) (atomRight ⟨569,by decide⟩) := by
  have hs : atomSpan ⟨569,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨569,by decide⟩ = (⟨523,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨569,by decide⟩ = (⟨7,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n569_0_0j0
  · exact n569_0_0j1
  · exact n569_0_0j2
  · exact n569_0_0j3
  · exact n569_0_0j4
  · exact n569_0_0j5
  · exact n569_0_0j6
  · exact n569_0_0j7
  · exact n569_0_0j8
  · exact n569_0_0j9
  · exact n569_0_0j10
private theorem n570_0_0j0 : SpanFeatureComponent (atomOwner ⟨570,by decide⟩) 2 (⟨7,675,by decide,by decide⟩ : ℚ) (⟨857,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n570_0_0v (by simp) n570_0_0t0
private theorem n570_0_0j1 : SpanFeatureComponent (atomOwner ⟨570,by decide⟩) 2 (⟨7,675,by decide,by decide⟩ : ℚ) (⟨857,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n570_0_0v (by simp) n570_0_0t1
private theorem n570_0_0j2 : SpanFeatureComponent (atomOwner ⟨570,by decide⟩) 2 (⟨7,675,by decide,by decide⟩ : ℚ) (⟨857,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n570_0_0v (by simp) n570_0_0t2
private theorem n570_0_0j3 : SpanFeatureComponent (atomOwner ⟨570,by decide⟩) 2 (⟨7,675,by decide,by decide⟩ : ℚ) (⟨857,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n570_0_0v (by simp) n570_0_0t3
private theorem n570_0_0j5 : SpanFeatureComponent (atomOwner ⟨570,by decide⟩) 2 (⟨7,675,by decide,by decide⟩ : ℚ) (⟨857,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n570_0_0v (by simp) n570_0_0t5
private theorem n570_0_0j6 : SpanFeatureComponent (atomOwner ⟨570,by decide⟩) 2 (⟨7,675,by decide,by decide⟩ : ℚ) (⟨857,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n570_0_0v (fun _ => activeSpan2) n570_0_0t6
private theorem n570_0_0j7 : SpanFeatureComponent (atomOwner ⟨570,by decide⟩) 2 (⟨7,675,by decide,by decide⟩ : ℚ) (⟨857,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n570_0_0v (by simp) n570_0_0t7
private theorem n570_0_0j8 : SpanFeatureComponent (atomOwner ⟨570,by decide⟩) 2 (⟨7,675,by decide,by decide⟩ : ℚ) (⟨857,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n570_0_0v (by simp) n570_0_0t8
private theorem n570_0_0j9 : SpanFeatureComponent (atomOwner ⟨570,by decide⟩) 2 (⟨7,675,by decide,by decide⟩ : ℚ) (⟨857,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n570_0_0v (by simp) n570_0_0t9
private theorem n570_0_0j4 : SpanFeatureComponent (atomOwner ⟨570,by decide⟩) 2 (⟨7,675,by decide,by decide⟩ : ℚ) (⟨857,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue570_valid endpointValue571_valid endpointPass570_4
private theorem n570_0_0j10 : SpanFeatureComponent (atomOwner ⟨570,by decide⟩) 2 (⟨7,675,by decide,by decide⟩ : ℚ) (⟨857,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue570_valid endpointValue571_valid endpointPass570_10
theorem atomReplay570 : Numerics.SpanFeatureBounds (atomOwner ⟨570,by decide⟩) (atomSpan ⟨570,by decide⟩) (atomLeft ⟨570,by decide⟩) (atomRight ⟨570,by decide⟩) := by
  have hs : atomSpan ⟨570,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨570,by decide⟩ = (⟨7,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨570,by decide⟩ = (⟨857,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n570_0_0j0
  · exact n570_0_0j1
  · exact n570_0_0j2
  · exact n570_0_0j3
  · exact n570_0_0j4
  · exact n570_0_0j5
  · exact n570_0_0j6
  · exact n570_0_0j7
  · exact n570_0_0j8
  · exact n570_0_0j9
  · exact n570_0_0j10
private theorem n571_0_0j0 : SpanFeatureComponent (atomOwner ⟨571,by decide⟩) 2 (⟨857,81920,by decide,by decide⟩ : ℚ) (⟨14599,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n571_0_0v (by simp) n571_0_0t0
private theorem n571_0_0j1 : SpanFeatureComponent (atomOwner ⟨571,by decide⟩) 2 (⟨857,81920,by decide,by decide⟩ : ℚ) (⟨14599,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n571_0_0v (by simp) n571_0_0t1
private theorem n571_0_0j2 : SpanFeatureComponent (atomOwner ⟨571,by decide⟩) 2 (⟨857,81920,by decide,by decide⟩ : ℚ) (⟨14599,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n571_0_0v (by simp) n571_0_0t2
private theorem n571_0_0j3 : SpanFeatureComponent (atomOwner ⟨571,by decide⟩) 2 (⟨857,81920,by decide,by decide⟩ : ℚ) (⟨14599,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n571_0_0v (by simp) n571_0_0t3
private theorem n571_0_0j5 : SpanFeatureComponent (atomOwner ⟨571,by decide⟩) 2 (⟨857,81920,by decide,by decide⟩ : ℚ) (⟨14599,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n571_0_0v (by simp) n571_0_0t5
private theorem n571_0_0j6 : SpanFeatureComponent (atomOwner ⟨571,by decide⟩) 2 (⟨857,81920,by decide,by decide⟩ : ℚ) (⟨14599,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n571_0_0v (fun _ => activeSpan2) n571_0_0t6
private theorem n571_0_0j7 : SpanFeatureComponent (atomOwner ⟨571,by decide⟩) 2 (⟨857,81920,by decide,by decide⟩ : ℚ) (⟨14599,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n571_0_0v (by simp) n571_0_0t7
private theorem n571_0_0j8 : SpanFeatureComponent (atomOwner ⟨571,by decide⟩) 2 (⟨857,81920,by decide,by decide⟩ : ℚ) (⟨14599,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n571_0_0v (by simp) n571_0_0t8
private theorem n571_0_0j9 : SpanFeatureComponent (atomOwner ⟨571,by decide⟩) 2 (⟨857,81920,by decide,by decide⟩ : ℚ) (⟨14599,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n571_0_0v (by simp) n571_0_0t9
private theorem n571_0_0j4 : SpanFeatureComponent (atomOwner ⟨571,by decide⟩) 2 (⟨857,81920,by decide,by decide⟩ : ℚ) (⟨14599,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue571_valid endpointValue572_valid endpointPass571_4
private theorem n571_0_0j10 : SpanFeatureComponent (atomOwner ⟨571,by decide⟩) 2 (⟨857,81920,by decide,by decide⟩ : ℚ) (⟨14599,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue571_valid endpointValue572_valid endpointPass571_10
theorem atomReplay571 : Numerics.SpanFeatureBounds (atomOwner ⟨571,by decide⟩) (atomSpan ⟨571,by decide⟩) (atomLeft ⟨571,by decide⟩) (atomRight ⟨571,by decide⟩) := by
  have hs : atomSpan ⟨571,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨571,by decide⟩ = (⟨857,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨571,by decide⟩ = (⟨14599,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n571_0_0j0
  · exact n571_0_0j1
  · exact n571_0_0j2
  · exact n571_0_0j3
  · exact n571_0_0j4
  · exact n571_0_0j5
  · exact n571_0_0j6
  · exact n571_0_0j7
  · exact n571_0_0j8
  · exact n571_0_0j9
  · exact n571_0_0j10
private theorem n572_0_0j0 : SpanFeatureComponent (atomOwner ⟨572,by decide⟩) 2 (⟨14599,1382400,by decide,by decide⟩ : ℚ) (⟨117973,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n572_0_0v (by simp) n572_0_0t0
private theorem n572_0_0j1 : SpanFeatureComponent (atomOwner ⟨572,by decide⟩) 2 (⟨14599,1382400,by decide,by decide⟩ : ℚ) (⟨117973,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n572_0_0v (by simp) n572_0_0t1
private theorem n572_0_0j2 : SpanFeatureComponent (atomOwner ⟨572,by decide⟩) 2 (⟨14599,1382400,by decide,by decide⟩ : ℚ) (⟨117973,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n572_0_0v (by simp) n572_0_0t2
private theorem n572_0_0j3 : SpanFeatureComponent (atomOwner ⟨572,by decide⟩) 2 (⟨14599,1382400,by decide,by decide⟩ : ℚ) (⟨117973,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n572_0_0v (by simp) n572_0_0t3
private theorem n572_0_0j5 : SpanFeatureComponent (atomOwner ⟨572,by decide⟩) 2 (⟨14599,1382400,by decide,by decide⟩ : ℚ) (⟨117973,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n572_0_0v (by simp) n572_0_0t5
private theorem n572_0_0j6 : SpanFeatureComponent (atomOwner ⟨572,by decide⟩) 2 (⟨14599,1382400,by decide,by decide⟩ : ℚ) (⟨117973,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n572_0_0v (fun _ => activeSpan2) n572_0_0t6
private theorem n572_0_0j7 : SpanFeatureComponent (atomOwner ⟨572,by decide⟩) 2 (⟨14599,1382400,by decide,by decide⟩ : ℚ) (⟨117973,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n572_0_0v (by simp) n572_0_0t7
private theorem n572_0_0j8 : SpanFeatureComponent (atomOwner ⟨572,by decide⟩) 2 (⟨14599,1382400,by decide,by decide⟩ : ℚ) (⟨117973,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n572_0_0v (by simp) n572_0_0t8
private theorem n572_0_0j9 : SpanFeatureComponent (atomOwner ⟨572,by decide⟩) 2 (⟨14599,1382400,by decide,by decide⟩ : ℚ) (⟨117973,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n572_0_0v (by simp) n572_0_0t9
private theorem n572_0_0j4 : SpanFeatureComponent (atomOwner ⟨572,by decide⟩) 2 (⟨14599,1382400,by decide,by decide⟩ : ℚ) (⟨117973,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue572_valid endpointValue573_valid endpointPass572_4
private theorem n572_0_0j10 : SpanFeatureComponent (atomOwner ⟨572,by decide⟩) 2 (⟨14599,1382400,by decide,by decide⟩ : ℚ) (⟨117973,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue572_valid endpointValue573_valid endpointPass572_10
theorem atomReplay572 : Numerics.SpanFeatureBounds (atomOwner ⟨572,by decide⟩) (atomSpan ⟨572,by decide⟩) (atomLeft ⟨572,by decide⟩) (atomRight ⟨572,by decide⟩) := by
  have hs : atomSpan ⟨572,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨572,by decide⟩ = (⟨14599,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨572,by decide⟩ = (⟨117973,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n572_0_0j0
  · exact n572_0_0j1
  · exact n572_0_0j2
  · exact n572_0_0j3
  · exact n572_0_0j4
  · exact n572_0_0j5
  · exact n572_0_0j6
  · exact n572_0_0j7
  · exact n572_0_0j8
  · exact n572_0_0j9
  · exact n572_0_0j10
private theorem n573_0_0j0 : SpanFeatureComponent (atomOwner ⟨573,by decide⟩) 2 (⟨117973,11059200,by decide,by decide⟩ : ℚ) (⟨69,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n573_0_0v (by simp) n573_0_0t0
private theorem n573_0_0j1 : SpanFeatureComponent (atomOwner ⟨573,by decide⟩) 2 (⟨117973,11059200,by decide,by decide⟩ : ℚ) (⟨69,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n573_0_0v (by simp) n573_0_0t1
private theorem n573_0_0j2 : SpanFeatureComponent (atomOwner ⟨573,by decide⟩) 2 (⟨117973,11059200,by decide,by decide⟩ : ℚ) (⟨69,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n573_0_0v (by simp) n573_0_0t2
private theorem n573_0_0j3 : SpanFeatureComponent (atomOwner ⟨573,by decide⟩) 2 (⟨117973,11059200,by decide,by decide⟩ : ℚ) (⟨69,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n573_0_0v (by simp) n573_0_0t3
private theorem n573_0_0j5 : SpanFeatureComponent (atomOwner ⟨573,by decide⟩) 2 (⟨117973,11059200,by decide,by decide⟩ : ℚ) (⟨69,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n573_0_0v (by simp) n573_0_0t5
private theorem n573_0_0j6 : SpanFeatureComponent (atomOwner ⟨573,by decide⟩) 2 (⟨117973,11059200,by decide,by decide⟩ : ℚ) (⟨69,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n573_0_0v (fun _ => activeSpan2) n573_0_0t6
private theorem n573_0_0j7 : SpanFeatureComponent (atomOwner ⟨573,by decide⟩) 2 (⟨117973,11059200,by decide,by decide⟩ : ℚ) (⟨69,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n573_0_0v (by simp) n573_0_0t7
private theorem n573_0_0j8 : SpanFeatureComponent (atomOwner ⟨573,by decide⟩) 2 (⟨117973,11059200,by decide,by decide⟩ : ℚ) (⟨69,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n573_0_0v (by simp) n573_0_0t8
private theorem n573_0_0j9 : SpanFeatureComponent (atomOwner ⟨573,by decide⟩) 2 (⟨117973,11059200,by decide,by decide⟩ : ℚ) (⟨69,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n573_0_0v (by simp) n573_0_0t9
private theorem n573_0_0j4 : SpanFeatureComponent (atomOwner ⟨573,by decide⟩) 2 (⟨117973,11059200,by decide,by decide⟩ : ℚ) (⟨69,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue573_valid endpointValue574_valid endpointPass573_4
private theorem n573_0_0j10 : SpanFeatureComponent (atomOwner ⟨573,by decide⟩) 2 (⟨117973,11059200,by decide,by decide⟩ : ℚ) (⟨69,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue573_valid endpointValue574_valid endpointPass573_10
theorem atomReplay573 : Numerics.SpanFeatureBounds (atomOwner ⟨573,by decide⟩) (atomSpan ⟨573,by decide⟩) (atomLeft ⟨573,by decide⟩) (atomRight ⟨573,by decide⟩) := by
  have hs : atomSpan ⟨573,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨573,by decide⟩ = (⟨117973,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨573,by decide⟩ = (⟨69,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n573_0_0j0
  · exact n573_0_0j1
  · exact n573_0_0j2
  · exact n573_0_0j3
  · exact n573_0_0j4
  · exact n573_0_0j5
  · exact n573_0_0j6
  · exact n573_0_0j7
  · exact n573_0_0j8
  · exact n573_0_0j9
  · exact n573_0_0j10
private theorem n574_0_0j0 : SpanFeatureComponent (atomOwner ⟨574,by decide⟩) 2 (⟨69,6400,by decide,by decide⟩ : ℚ) (⟨120563,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n574_0_0v (by simp) n574_0_0t0
private theorem n574_0_0j1 : SpanFeatureComponent (atomOwner ⟨574,by decide⟩) 2 (⟨69,6400,by decide,by decide⟩ : ℚ) (⟨120563,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n574_0_0v (by simp) n574_0_0t1
private theorem n574_0_0j2 : SpanFeatureComponent (atomOwner ⟨574,by decide⟩) 2 (⟨69,6400,by decide,by decide⟩ : ℚ) (⟨120563,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n574_0_0v (by simp) n574_0_0t2
private theorem n574_0_0j3 : SpanFeatureComponent (atomOwner ⟨574,by decide⟩) 2 (⟨69,6400,by decide,by decide⟩ : ℚ) (⟨120563,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n574_0_0v (by simp) n574_0_0t3
private theorem n574_0_0j5 : SpanFeatureComponent (atomOwner ⟨574,by decide⟩) 2 (⟨69,6400,by decide,by decide⟩ : ℚ) (⟨120563,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n574_0_0v (by simp) n574_0_0t5
private theorem n574_0_0j6 : SpanFeatureComponent (atomOwner ⟨574,by decide⟩) 2 (⟨69,6400,by decide,by decide⟩ : ℚ) (⟨120563,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n574_0_0v (fun _ => activeSpan2) n574_0_0t6
private theorem n574_0_0j7 : SpanFeatureComponent (atomOwner ⟨574,by decide⟩) 2 (⟨69,6400,by decide,by decide⟩ : ℚ) (⟨120563,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n574_0_0v (by simp) n574_0_0t7
private theorem n574_0_0j8 : SpanFeatureComponent (atomOwner ⟨574,by decide⟩) 2 (⟨69,6400,by decide,by decide⟩ : ℚ) (⟨120563,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n574_0_0v (by simp) n574_0_0t8
private theorem n574_0_0j9 : SpanFeatureComponent (atomOwner ⟨574,by decide⟩) 2 (⟨69,6400,by decide,by decide⟩ : ℚ) (⟨120563,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n574_0_0v (by simp) n574_0_0t9
private theorem n574_0_0j4 : SpanFeatureComponent (atomOwner ⟨574,by decide⟩) 2 (⟨69,6400,by decide,by decide⟩ : ℚ) (⟨120563,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue574_valid endpointValue575_valid endpointPass574_4
private theorem n574_0_0j10 : SpanFeatureComponent (atomOwner ⟨574,by decide⟩) 2 (⟨69,6400,by decide,by decide⟩ : ℚ) (⟨120563,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue574_valid endpointValue575_valid endpointPass574_10
theorem atomReplay574 : Numerics.SpanFeatureBounds (atomOwner ⟨574,by decide⟩) (atomSpan ⟨574,by decide⟩) (atomLeft ⟨574,by decide⟩) (atomRight ⟨574,by decide⟩) := by
  have hs : atomSpan ⟨574,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨574,by decide⟩ = (⟨69,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨574,by decide⟩ = (⟨120563,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n574_0_0j0
  · exact n574_0_0j1
  · exact n574_0_0j2
  · exact n574_0_0j3
  · exact n574_0_0j4
  · exact n574_0_0j5
  · exact n574_0_0j6
  · exact n574_0_0j7
  · exact n574_0_0j8
  · exact n574_0_0j9
  · exact n574_0_0j10
private theorem n575_0_0j0 : SpanFeatureComponent (atomOwner ⟨575,by decide⟩) 2 (⟨120563,11059200,by decide,by decide⟩ : ℚ) (⟨3049,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n575_0_0v (by simp) n575_0_0t0
private theorem n575_0_0j1 : SpanFeatureComponent (atomOwner ⟨575,by decide⟩) 2 (⟨120563,11059200,by decide,by decide⟩ : ℚ) (⟨3049,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n575_0_0v (by simp) n575_0_0t1
private theorem n575_0_0j2 : SpanFeatureComponent (atomOwner ⟨575,by decide⟩) 2 (⟨120563,11059200,by decide,by decide⟩ : ℚ) (⟨3049,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n575_0_0v (by simp) n575_0_0t2
private theorem n575_0_0j3 : SpanFeatureComponent (atomOwner ⟨575,by decide⟩) 2 (⟨120563,11059200,by decide,by decide⟩ : ℚ) (⟨3049,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n575_0_0v (by simp) n575_0_0t3
private theorem n575_0_0j5 : SpanFeatureComponent (atomOwner ⟨575,by decide⟩) 2 (⟨120563,11059200,by decide,by decide⟩ : ℚ) (⟨3049,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n575_0_0v (by simp) n575_0_0t5
private theorem n575_0_0j6 : SpanFeatureComponent (atomOwner ⟨575,by decide⟩) 2 (⟨120563,11059200,by decide,by decide⟩ : ℚ) (⟨3049,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n575_0_0v (fun _ => activeSpan2) n575_0_0t6
private theorem n575_0_0j7 : SpanFeatureComponent (atomOwner ⟨575,by decide⟩) 2 (⟨120563,11059200,by decide,by decide⟩ : ℚ) (⟨3049,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n575_0_0v (by simp) n575_0_0t7
private theorem n575_0_0j8 : SpanFeatureComponent (atomOwner ⟨575,by decide⟩) 2 (⟨120563,11059200,by decide,by decide⟩ : ℚ) (⟨3049,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n575_0_0v (by simp) n575_0_0t8
private theorem n575_0_0j9 : SpanFeatureComponent (atomOwner ⟨575,by decide⟩) 2 (⟨120563,11059200,by decide,by decide⟩ : ℚ) (⟨3049,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n575_0_0v (by simp) n575_0_0t9
private theorem n575_0_0j4 : SpanFeatureComponent (atomOwner ⟨575,by decide⟩) 2 (⟨120563,11059200,by decide,by decide⟩ : ℚ) (⟨3049,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue575_valid endpointValue576_valid endpointPass575_4
private theorem n575_0_0j10 : SpanFeatureComponent (atomOwner ⟨575,by decide⟩) 2 (⟨120563,11059200,by decide,by decide⟩ : ℚ) (⟨3049,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue575_valid endpointValue576_valid endpointPass575_10
theorem atomReplay575 : Numerics.SpanFeatureBounds (atomOwner ⟨575,by decide⟩) (atomSpan ⟨575,by decide⟩) (atomLeft ⟨575,by decide⟩) (atomRight ⟨575,by decide⟩) := by
  have hs : atomSpan ⟨575,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨575,by decide⟩ = (⟨120563,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨575,by decide⟩ = (⟨3049,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n575_0_0j0
  · exact n575_0_0j1
  · exact n575_0_0j2
  · exact n575_0_0j3
  · exact n575_0_0j4
  · exact n575_0_0j5
  · exact n575_0_0j6
  · exact n575_0_0j7
  · exact n575_0_0j8
  · exact n575_0_0j9
  · exact n575_0_0j10

theorem replayPart17 : CoversIndices AtomReplayed 544 576 := by
  refine coversIndices_of_fin (P := AtomReplayed) 544 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay544
  · intro h
    exact atomReplay545
  · intro h
    exact atomReplay546
  · intro h
    exact atomReplay547
  · intro h
    exact atomReplay548
  · intro h
    exact atomReplay549
  · intro h
    exact atomReplay550
  · intro h
    exact atomReplay551
  · intro h
    exact atomReplay552
  · intro h
    exact atomReplay553
  · intro h
    exact atomReplay554
  · intro h
    exact atomReplay555
  · intro h
    exact atomReplay556
  · intro h
    exact atomReplay557
  · intro h
    exact atomReplay558
  · intro h
    exact atomReplay559
  · intro h
    exact atomReplay560
  · intro h
    exact atomReplay561
  · intro h
    exact atomReplay562
  · intro h
    exact atomReplay563
  · intro h
    exact atomReplay564
  · intro h
    exact atomReplay565
  · intro h
    exact atomReplay566
  · intro h
    exact atomReplay567
  · intro h
    exact atomReplay568
  · intro h
    exact atomReplay569
  · intro h
    exact atomReplay570
  · intro h
    exact atomReplay571
  · intro h
    exact atomReplay572
  · intro h
    exact atomReplay573
  · intro h
    exact atomReplay574
  · intro h
    exact atomReplay575
end Frankl.CertificateFeature
