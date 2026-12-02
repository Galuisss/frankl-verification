import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part400
import Frankl.CertificateFeatureReplay.Part398
import Frankl.CertificateActiveSets.Part036
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part039
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12800_0_0j0 : SpanFeatureComponent (atomOwner ⟨12800,by decide⟩) 144 (⟨58987,81920,by decide,by decide⟩ : ℚ) (⟨124433,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12800_0_0v (by simp) n12800_0_0t0
private theorem n12800_0_0j1 : SpanFeatureComponent (atomOwner ⟨12800,by decide⟩) 144 (⟨58987,81920,by decide,by decide⟩ : ℚ) (⟨124433,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12800_0_0v (by simp) n12800_0_0t1
private theorem n12800_0_0j2 : SpanFeatureComponent (atomOwner ⟨12800,by decide⟩) 144 (⟨58987,81920,by decide,by decide⟩ : ℚ) (⟨124433,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12800_0_0v (by simp) n12800_0_0t2
private theorem n12800_0_0j3 : SpanFeatureComponent (atomOwner ⟨12800,by decide⟩) 144 (⟨58987,81920,by decide,by decide⟩ : ℚ) (⟨124433,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12800_0_0v (by simp) n12800_0_0t3
private theorem n12800_0_0j5 : SpanFeatureComponent (atomOwner ⟨12800,by decide⟩) 144 (⟨58987,81920,by decide,by decide⟩ : ℚ) (⟨124433,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12800_0_0v (by simp) n12800_0_0t5
private theorem n12800_0_0j6 : SpanFeatureComponent (atomOwner ⟨12800,by decide⟩) 144 (⟨58987,81920,by decide,by decide⟩ : ℚ) (⟨124433,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12800_0_0v (fun _ => activeSpan144) n12800_0_0t6
private theorem n12800_0_0j7 : SpanFeatureComponent (atomOwner ⟨12800,by decide⟩) 144 (⟨58987,81920,by decide,by decide⟩ : ℚ) (⟨124433,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12800_0_0v (by simp) n12800_0_0t7
private theorem n12800_0_0j8 : SpanFeatureComponent (atomOwner ⟨12800,by decide⟩) 144 (⟨58987,81920,by decide,by decide⟩ : ℚ) (⟨124433,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12800_0_0v (by simp) n12800_0_0t8
private theorem n12800_0_0j9 : SpanFeatureComponent (atomOwner ⟨12800,by decide⟩) 144 (⟨58987,81920,by decide,by decide⟩ : ℚ) (⟨124433,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12800_0_0v (by simp) n12800_0_0t9
private theorem n12800_0_0j4 : SpanFeatureComponent (atomOwner ⟨12800,by decide⟩) 144 (⟨58987,81920,by decide,by decide⟩ : ℚ) (⟨124433,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12800_valid endpointValue12801_valid endpointPass12800_4
private theorem n12800_0_0j10 : SpanFeatureComponent (atomOwner ⟨12800,by decide⟩) 144 (⟨58987,81920,by decide,by decide⟩ : ℚ) (⟨124433,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12800_valid endpointValue12801_valid endpointPass12800_10
theorem atomReplay12800 : Numerics.SpanFeatureBounds (atomOwner ⟨12800,by decide⟩) (atomSpan ⟨12800,by decide⟩) (atomLeft ⟨12800,by decide⟩) (atomRight ⟨12800,by decide⟩) := by
  have hs : atomSpan ⟨12800,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12800,by decide⟩ = (⟨58987,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12800,by decide⟩ = (⟨124433,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12800_0_0j0
  · exact n12800_0_0j1
  · exact n12800_0_0j2
  · exact n12800_0_0j3
  · exact n12800_0_0j4
  · exact n12800_0_0j5
  · exact n12800_0_0j6
  · exact n12800_0_0j7
  · exact n12800_0_0j8
  · exact n12800_0_0j9
  · exact n12800_0_0j10
private theorem n12801_0_0j0 : SpanFeatureComponent (atomOwner ⟨12801,by decide⟩) 144 (⟨124433,172800,by decide,by decide⟩ : ℚ) (⟨7964299,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12801_0_0v (by simp) n12801_0_0t0
private theorem n12801_0_0j1 : SpanFeatureComponent (atomOwner ⟨12801,by decide⟩) 144 (⟨124433,172800,by decide,by decide⟩ : ℚ) (⟨7964299,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12801_0_0v (by simp) n12801_0_0t1
private theorem n12801_0_0j2 : SpanFeatureComponent (atomOwner ⟨12801,by decide⟩) 144 (⟨124433,172800,by decide,by decide⟩ : ℚ) (⟨7964299,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12801_0_0v (by simp) n12801_0_0t2
private theorem n12801_0_0j3 : SpanFeatureComponent (atomOwner ⟨12801,by decide⟩) 144 (⟨124433,172800,by decide,by decide⟩ : ℚ) (⟨7964299,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12801_0_0v (by simp) n12801_0_0t3
private theorem n12801_0_0j5 : SpanFeatureComponent (atomOwner ⟨12801,by decide⟩) 144 (⟨124433,172800,by decide,by decide⟩ : ℚ) (⟨7964299,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12801_0_0v (by simp) n12801_0_0t5
private theorem n12801_0_0j6 : SpanFeatureComponent (atomOwner ⟨12801,by decide⟩) 144 (⟨124433,172800,by decide,by decide⟩ : ℚ) (⟨7964299,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12801_0_0v (fun _ => activeSpan144) n12801_0_0t6
private theorem n12801_0_0j7 : SpanFeatureComponent (atomOwner ⟨12801,by decide⟩) 144 (⟨124433,172800,by decide,by decide⟩ : ℚ) (⟨7964299,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12801_0_0v (by simp) n12801_0_0t7
private theorem n12801_0_0j8 : SpanFeatureComponent (atomOwner ⟨12801,by decide⟩) 144 (⟨124433,172800,by decide,by decide⟩ : ℚ) (⟨7964299,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12801_0_0v (by simp) n12801_0_0t8
private theorem n12801_0_0j9 : SpanFeatureComponent (atomOwner ⟨12801,by decide⟩) 144 (⟨124433,172800,by decide,by decide⟩ : ℚ) (⟨7964299,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12801_0_0v (by simp) n12801_0_0t9
private theorem n12801_0_0j4 : SpanFeatureComponent (atomOwner ⟨12801,by decide⟩) 144 (⟨124433,172800,by decide,by decide⟩ : ℚ) (⟨7964299,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12801_valid endpointValue12802_valid endpointPass12801_4
private theorem n12801_0_0j10 : SpanFeatureComponent (atomOwner ⟨12801,by decide⟩) 144 (⟨124433,172800,by decide,by decide⟩ : ℚ) (⟨7964299,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12801_valid endpointValue12802_valid endpointPass12801_10
theorem atomReplay12801 : Numerics.SpanFeatureBounds (atomOwner ⟨12801,by decide⟩) (atomSpan ⟨12801,by decide⟩) (atomLeft ⟨12801,by decide⟩) (atomRight ⟨12801,by decide⟩) := by
  have hs : atomSpan ⟨12801,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12801,by decide⟩ = (⟨124433,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12801,by decide⟩ = (⟨7964299,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12801_0_0j0
  · exact n12801_0_0j1
  · exact n12801_0_0j2
  · exact n12801_0_0j3
  · exact n12801_0_0j4
  · exact n12801_0_0j5
  · exact n12801_0_0j6
  · exact n12801_0_0j7
  · exact n12801_0_0j8
  · exact n12801_0_0j9
  · exact n12801_0_0j10
private theorem n12802_0_0j0 : SpanFeatureComponent (atomOwner ⟨12802,by decide⟩) 144 (⟨7964299,11059200,by decide,by decide⟩ : ℚ) (⟨12743417,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12802_0_0v (by simp) n12802_0_0t0
private theorem n12802_0_0j1 : SpanFeatureComponent (atomOwner ⟨12802,by decide⟩) 144 (⟨7964299,11059200,by decide,by decide⟩ : ℚ) (⟨12743417,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12802_0_0v (by simp) n12802_0_0t1
private theorem n12802_0_0j2 : SpanFeatureComponent (atomOwner ⟨12802,by decide⟩) 144 (⟨7964299,11059200,by decide,by decide⟩ : ℚ) (⟨12743417,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12802_0_0v (by simp) n12802_0_0t2
private theorem n12802_0_0j3 : SpanFeatureComponent (atomOwner ⟨12802,by decide⟩) 144 (⟨7964299,11059200,by decide,by decide⟩ : ℚ) (⟨12743417,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12802_0_0v (by simp) n12802_0_0t3
private theorem n12802_0_0j5 : SpanFeatureComponent (atomOwner ⟨12802,by decide⟩) 144 (⟨7964299,11059200,by decide,by decide⟩ : ℚ) (⟨12743417,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12802_0_0v (by simp) n12802_0_0t5
private theorem n12802_0_0j6 : SpanFeatureComponent (atomOwner ⟨12802,by decide⟩) 144 (⟨7964299,11059200,by decide,by decide⟩ : ℚ) (⟨12743417,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12802_0_0v (fun _ => activeSpan144) n12802_0_0t6
private theorem n12802_0_0j7 : SpanFeatureComponent (atomOwner ⟨12802,by decide⟩) 144 (⟨7964299,11059200,by decide,by decide⟩ : ℚ) (⟨12743417,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12802_0_0v (by simp) n12802_0_0t7
private theorem n12802_0_0j8 : SpanFeatureComponent (atomOwner ⟨12802,by decide⟩) 144 (⟨7964299,11059200,by decide,by decide⟩ : ℚ) (⟨12743417,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12802_0_0v (by simp) n12802_0_0t8
private theorem n12802_0_0j9 : SpanFeatureComponent (atomOwner ⟨12802,by decide⟩) 144 (⟨7964299,11059200,by decide,by decide⟩ : ℚ) (⟨12743417,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12802_0_0v (by simp) n12802_0_0t9
private theorem n12802_0_0j4 : SpanFeatureComponent (atomOwner ⟨12802,by decide⟩) 144 (⟨7964299,11059200,by decide,by decide⟩ : ℚ) (⟨12743417,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12802_valid endpointValue12803_valid endpointPass12802_4
private theorem n12802_0_0j10 : SpanFeatureComponent (atomOwner ⟨12802,by decide⟩) 144 (⟨7964299,11059200,by decide,by decide⟩ : ℚ) (⟨12743417,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12802_valid endpointValue12803_valid endpointPass12802_10
theorem atomReplay12802 : Numerics.SpanFeatureBounds (atomOwner ⟨12802,by decide⟩) (atomSpan ⟨12802,by decide⟩) (atomLeft ⟨12802,by decide⟩) (atomRight ⟨12802,by decide⟩) := by
  have hs : atomSpan ⟨12802,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12802,by decide⟩ = (⟨7964299,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12802,by decide⟩ = (⟨12743417,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12802_0_0j0
  · exact n12802_0_0j1
  · exact n12802_0_0j2
  · exact n12802_0_0j3
  · exact n12802_0_0j4
  · exact n12802_0_0j5
  · exact n12802_0_0j6
  · exact n12802_0_0j7
  · exact n12802_0_0j8
  · exact n12802_0_0j9
  · exact n12802_0_0j10
private theorem n12803_0_0j0 : SpanFeatureComponent (atomOwner ⟨12803,by decide⟩) 144 (⟨12743417,17694720,by decide,by decide⟩ : ℚ) (⟨1475,2048,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12803_0_0v (by simp) n12803_0_0t0
private theorem n12803_0_0j1 : SpanFeatureComponent (atomOwner ⟨12803,by decide⟩) 144 (⟨12743417,17694720,by decide,by decide⟩ : ℚ) (⟨1475,2048,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12803_0_0v (by simp) n12803_0_0t1
private theorem n12803_0_0j2 : SpanFeatureComponent (atomOwner ⟨12803,by decide⟩) 144 (⟨12743417,17694720,by decide,by decide⟩ : ℚ) (⟨1475,2048,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12803_0_0v (by simp) n12803_0_0t2
private theorem n12803_0_0j3 : SpanFeatureComponent (atomOwner ⟨12803,by decide⟩) 144 (⟨12743417,17694720,by decide,by decide⟩ : ℚ) (⟨1475,2048,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12803_0_0v (by simp) n12803_0_0t3
private theorem n12803_0_0j5 : SpanFeatureComponent (atomOwner ⟨12803,by decide⟩) 144 (⟨12743417,17694720,by decide,by decide⟩ : ℚ) (⟨1475,2048,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12803_0_0v (by simp) n12803_0_0t5
private theorem n12803_0_0j6 : SpanFeatureComponent (atomOwner ⟨12803,by decide⟩) 144 (⟨12743417,17694720,by decide,by decide⟩ : ℚ) (⟨1475,2048,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12803_0_0v (fun _ => activeSpan144) n12803_0_0t6
private theorem n12803_0_0j7 : SpanFeatureComponent (atomOwner ⟨12803,by decide⟩) 144 (⟨12743417,17694720,by decide,by decide⟩ : ℚ) (⟨1475,2048,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12803_0_0v (by simp) n12803_0_0t7
private theorem n12803_0_0j8 : SpanFeatureComponent (atomOwner ⟨12803,by decide⟩) 144 (⟨12743417,17694720,by decide,by decide⟩ : ℚ) (⟨1475,2048,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12803_0_0v (by simp) n12803_0_0t8
private theorem n12803_0_0j9 : SpanFeatureComponent (atomOwner ⟨12803,by decide⟩) 144 (⟨12743417,17694720,by decide,by decide⟩ : ℚ) (⟨1475,2048,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12803_0_0v (by simp) n12803_0_0t9
private theorem n12803_0_0j4 : SpanFeatureComponent (atomOwner ⟨12803,by decide⟩) 144 (⟨12743417,17694720,by decide,by decide⟩ : ℚ) (⟨1475,2048,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12803_valid endpointValue12804_valid endpointPass12803_4
private theorem n12803_0_0j10 : SpanFeatureComponent (atomOwner ⟨12803,by decide⟩) 144 (⟨12743417,17694720,by decide,by decide⟩ : ℚ) (⟨1475,2048,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12803_valid endpointValue12804_valid endpointPass12803_10
theorem atomReplay12803 : Numerics.SpanFeatureBounds (atomOwner ⟨12803,by decide⟩) (atomSpan ⟨12803,by decide⟩) (atomLeft ⟨12803,by decide⟩) (atomRight ⟨12803,by decide⟩) := by
  have hs : atomSpan ⟨12803,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12803,by decide⟩ = (⟨12743417,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12803,by decide⟩ = (⟨1475,2048,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12803_0_0j0
  · exact n12803_0_0j1
  · exact n12803_0_0j2
  · exact n12803_0_0j3
  · exact n12803_0_0j4
  · exact n12803_0_0j5
  · exact n12803_0_0j6
  · exact n12803_0_0j7
  · exact n12803_0_0j8
  · exact n12803_0_0j9
  · exact n12803_0_0j10
private theorem n12804_0_0j0 : SpanFeatureComponent (atomOwner ⟨12804,by decide⟩) 144 (⟨1475,2048,by decide,by decide⟩ : ℚ) (⟨63723131,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12804_0_0v (by simp) n12804_0_0t0
private theorem n12804_0_0j1 : SpanFeatureComponent (atomOwner ⟨12804,by decide⟩) 144 (⟨1475,2048,by decide,by decide⟩ : ℚ) (⟨63723131,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12804_0_0v (by simp) n12804_0_0t1
private theorem n12804_0_0j2 : SpanFeatureComponent (atomOwner ⟨12804,by decide⟩) 144 (⟨1475,2048,by decide,by decide⟩ : ℚ) (⟨63723131,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12804_0_0v (by simp) n12804_0_0t2
private theorem n12804_0_0j3 : SpanFeatureComponent (atomOwner ⟨12804,by decide⟩) 144 (⟨1475,2048,by decide,by decide⟩ : ℚ) (⟨63723131,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12804_0_0v (by simp) n12804_0_0t3
private theorem n12804_0_0j5 : SpanFeatureComponent (atomOwner ⟨12804,by decide⟩) 144 (⟨1475,2048,by decide,by decide⟩ : ℚ) (⟨63723131,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12804_0_0v (by simp) n12804_0_0t5
private theorem n12804_0_0j6 : SpanFeatureComponent (atomOwner ⟨12804,by decide⟩) 144 (⟨1475,2048,by decide,by decide⟩ : ℚ) (⟨63723131,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12804_0_0v (fun _ => activeSpan144) n12804_0_0t6
private theorem n12804_0_0j7 : SpanFeatureComponent (atomOwner ⟨12804,by decide⟩) 144 (⟨1475,2048,by decide,by decide⟩ : ℚ) (⟨63723131,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12804_0_0v (by simp) n12804_0_0t7
private theorem n12804_0_0j8 : SpanFeatureComponent (atomOwner ⟨12804,by decide⟩) 144 (⟨1475,2048,by decide,by decide⟩ : ℚ) (⟨63723131,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12804_0_0v (by simp) n12804_0_0t8
private theorem n12804_0_0j9 : SpanFeatureComponent (atomOwner ⟨12804,by decide⟩) 144 (⟨1475,2048,by decide,by decide⟩ : ℚ) (⟨63723131,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12804_0_0v (by simp) n12804_0_0t9
private theorem n12804_0_0j4 : SpanFeatureComponent (atomOwner ⟨12804,by decide⟩) 144 (⟨1475,2048,by decide,by decide⟩ : ℚ) (⟨63723131,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12804_valid endpointValue12805_valid endpointPass12804_4
private theorem n12804_0_0j10 : SpanFeatureComponent (atomOwner ⟨12804,by decide⟩) 144 (⟨1475,2048,by decide,by decide⟩ : ℚ) (⟨63723131,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12804_valid endpointValue12805_valid endpointPass12804_10
theorem atomReplay12804 : Numerics.SpanFeatureBounds (atomOwner ⟨12804,by decide⟩) (atomSpan ⟨12804,by decide⟩) (atomLeft ⟨12804,by decide⟩) (atomRight ⟨12804,by decide⟩) := by
  have hs : atomSpan ⟨12804,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12804,by decide⟩ = (⟨1475,2048,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12804,by decide⟩ = (⟨63723131,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12804_0_0j0
  · exact n12804_0_0j1
  · exact n12804_0_0j2
  · exact n12804_0_0j3
  · exact n12804_0_0j4
  · exact n12804_0_0j5
  · exact n12804_0_0j6
  · exact n12804_0_0j7
  · exact n12804_0_0j8
  · exact n12804_0_0j9
  · exact n12804_0_0j10
private theorem n12805_0_0j0 : SpanFeatureComponent (atomOwner ⟨12805,by decide⟩) 144 (⟨63723131,88473600,by decide,by decide⟩ : ℚ) (⟨7965809,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12805_0_0v (by simp) n12805_0_0t0
private theorem n12805_0_0j1 : SpanFeatureComponent (atomOwner ⟨12805,by decide⟩) 144 (⟨63723131,88473600,by decide,by decide⟩ : ℚ) (⟨7965809,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12805_0_0v (by simp) n12805_0_0t1
private theorem n12805_0_0j2 : SpanFeatureComponent (atomOwner ⟨12805,by decide⟩) 144 (⟨63723131,88473600,by decide,by decide⟩ : ℚ) (⟨7965809,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12805_0_0v (by simp) n12805_0_0t2
private theorem n12805_0_0j3 : SpanFeatureComponent (atomOwner ⟨12805,by decide⟩) 144 (⟨63723131,88473600,by decide,by decide⟩ : ℚ) (⟨7965809,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12805_0_0v (by simp) n12805_0_0t3
private theorem n12805_0_0j5 : SpanFeatureComponent (atomOwner ⟨12805,by decide⟩) 144 (⟨63723131,88473600,by decide,by decide⟩ : ℚ) (⟨7965809,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12805_0_0v (by simp) n12805_0_0t5
private theorem n12805_0_0j6 : SpanFeatureComponent (atomOwner ⟨12805,by decide⟩) 144 (⟨63723131,88473600,by decide,by decide⟩ : ℚ) (⟨7965809,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12805_0_0v (fun _ => activeSpan144) n12805_0_0t6
private theorem n12805_0_0j7 : SpanFeatureComponent (atomOwner ⟨12805,by decide⟩) 144 (⟨63723131,88473600,by decide,by decide⟩ : ℚ) (⟨7965809,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12805_0_0v (by simp) n12805_0_0t7
private theorem n12805_0_0j8 : SpanFeatureComponent (atomOwner ⟨12805,by decide⟩) 144 (⟨63723131,88473600,by decide,by decide⟩ : ℚ) (⟨7965809,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12805_0_0v (by simp) n12805_0_0t8
private theorem n12805_0_0j9 : SpanFeatureComponent (atomOwner ⟨12805,by decide⟩) 144 (⟨63723131,88473600,by decide,by decide⟩ : ℚ) (⟨7965809,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12805_0_0v (by simp) n12805_0_0t9
private theorem n12805_0_0j4 : SpanFeatureComponent (atomOwner ⟨12805,by decide⟩) 144 (⟨63723131,88473600,by decide,by decide⟩ : ℚ) (⟨7965809,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12805_valid endpointValue12806_valid endpointPass12805_4
private theorem n12805_0_0j10 : SpanFeatureComponent (atomOwner ⟨12805,by decide⟩) 144 (⟨63723131,88473600,by decide,by decide⟩ : ℚ) (⟨7965809,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12805_valid endpointValue12806_valid endpointPass12805_10
theorem atomReplay12805 : Numerics.SpanFeatureBounds (atomOwner ⟨12805,by decide⟩) (atomSpan ⟨12805,by decide⟩) (atomLeft ⟨12805,by decide⟩) (atomRight ⟨12805,by decide⟩) := by
  have hs : atomSpan ⟨12805,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12805,by decide⟩ = (⟨63723131,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12805,by decide⟩ = (⟨7965809,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12805_0_0j0
  · exact n12805_0_0j1
  · exact n12805_0_0j2
  · exact n12805_0_0j3
  · exact n12805_0_0j4
  · exact n12805_0_0j5
  · exact n12805_0_0j6
  · exact n12805_0_0j7
  · exact n12805_0_0j8
  · exact n12805_0_0j9
  · exact n12805_0_0j10
private theorem n12806_0_0j0 : SpanFeatureComponent (atomOwner ⟨12806,by decide⟩) 144 (⟨7965809,11059200,by decide,by decide⟩ : ℚ) (⟨2360371,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12806_0_0v (by simp) n12806_0_0t0
private theorem n12806_0_0j1 : SpanFeatureComponent (atomOwner ⟨12806,by decide⟩) 144 (⟨7965809,11059200,by decide,by decide⟩ : ℚ) (⟨2360371,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12806_0_0v (by simp) n12806_0_0t1
private theorem n12806_0_0j2 : SpanFeatureComponent (atomOwner ⟨12806,by decide⟩) 144 (⟨7965809,11059200,by decide,by decide⟩ : ℚ) (⟨2360371,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12806_0_0v (by simp) n12806_0_0t2
private theorem n12806_0_0j3 : SpanFeatureComponent (atomOwner ⟨12806,by decide⟩) 144 (⟨7965809,11059200,by decide,by decide⟩ : ℚ) (⟨2360371,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12806_0_0v (by simp) n12806_0_0t3
private theorem n12806_0_0j5 : SpanFeatureComponent (atomOwner ⟨12806,by decide⟩) 144 (⟨7965809,11059200,by decide,by decide⟩ : ℚ) (⟨2360371,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12806_0_0v (by simp) n12806_0_0t5
private theorem n12806_0_0j6 : SpanFeatureComponent (atomOwner ⟨12806,by decide⟩) 144 (⟨7965809,11059200,by decide,by decide⟩ : ℚ) (⟨2360371,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12806_0_0v (fun _ => activeSpan144) n12806_0_0t6
private theorem n12806_0_0j7 : SpanFeatureComponent (atomOwner ⟨12806,by decide⟩) 144 (⟨7965809,11059200,by decide,by decide⟩ : ℚ) (⟨2360371,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12806_0_0v (by simp) n12806_0_0t7
private theorem n12806_0_0j8 : SpanFeatureComponent (atomOwner ⟨12806,by decide⟩) 144 (⟨7965809,11059200,by decide,by decide⟩ : ℚ) (⟨2360371,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12806_0_0v (by simp) n12806_0_0t8
private theorem n12806_0_0j9 : SpanFeatureComponent (atomOwner ⟨12806,by decide⟩) 144 (⟨7965809,11059200,by decide,by decide⟩ : ℚ) (⟨2360371,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12806_0_0v (by simp) n12806_0_0t9
private theorem n12806_0_0j4 : SpanFeatureComponent (atomOwner ⟨12806,by decide⟩) 144 (⟨7965809,11059200,by decide,by decide⟩ : ℚ) (⟨2360371,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12806_valid endpointValue12807_valid endpointPass12806_4
private theorem n12806_0_0j10 : SpanFeatureComponent (atomOwner ⟨12806,by decide⟩) 144 (⟨7965809,11059200,by decide,by decide⟩ : ℚ) (⟨2360371,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12806_valid endpointValue12807_valid endpointPass12806_10
theorem atomReplay12806 : Numerics.SpanFeatureBounds (atomOwner ⟨12806,by decide⟩) (atomSpan ⟨12806,by decide⟩) (atomLeft ⟨12806,by decide⟩) (atomRight ⟨12806,by decide⟩) := by
  have hs : atomSpan ⟨12806,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12806,by decide⟩ = (⟨7965809,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12806,by decide⟩ = (⟨2360371,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12806_0_0j0
  · exact n12806_0_0j1
  · exact n12806_0_0j2
  · exact n12806_0_0j3
  · exact n12806_0_0j4
  · exact n12806_0_0j5
  · exact n12806_0_0j6
  · exact n12806_0_0j7
  · exact n12806_0_0j8
  · exact n12806_0_0j9
  · exact n12806_0_0j10
private theorem n12807_0_0j0 : SpanFeatureComponent (atomOwner ⟨12807,by decide⟩) 144 (⟨2360371,3276800,by decide,by decide⟩ : ℚ) (⟨389,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12807_0_0v (by simp) n12807_0_0t0
private theorem n12807_0_0j1 : SpanFeatureComponent (atomOwner ⟨12807,by decide⟩) 144 (⟨2360371,3276800,by decide,by decide⟩ : ℚ) (⟨389,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12807_0_0v (by simp) n12807_0_0t1
private theorem n12807_0_0j2 : SpanFeatureComponent (atomOwner ⟨12807,by decide⟩) 144 (⟨2360371,3276800,by decide,by decide⟩ : ℚ) (⟨389,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12807_0_0v (by simp) n12807_0_0t2
private theorem n12807_0_0j3 : SpanFeatureComponent (atomOwner ⟨12807,by decide⟩) 144 (⟨2360371,3276800,by decide,by decide⟩ : ℚ) (⟨389,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12807_0_0v (by simp) n12807_0_0t3
private theorem n12807_0_0j5 : SpanFeatureComponent (atomOwner ⟨12807,by decide⟩) 144 (⟨2360371,3276800,by decide,by decide⟩ : ℚ) (⟨389,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12807_0_0v (by simp) n12807_0_0t5
private theorem n12807_0_0j6 : SpanFeatureComponent (atomOwner ⟨12807,by decide⟩) 144 (⟨2360371,3276800,by decide,by decide⟩ : ℚ) (⟨389,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12807_0_0v (fun _ => activeSpan144) n12807_0_0t6
private theorem n12807_0_0j7 : SpanFeatureComponent (atomOwner ⟨12807,by decide⟩) 144 (⟨2360371,3276800,by decide,by decide⟩ : ℚ) (⟨389,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12807_0_0v (by simp) n12807_0_0t7
private theorem n12807_0_0j8 : SpanFeatureComponent (atomOwner ⟨12807,by decide⟩) 144 (⟨2360371,3276800,by decide,by decide⟩ : ℚ) (⟨389,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12807_0_0v (by simp) n12807_0_0t8
private theorem n12807_0_0j9 : SpanFeatureComponent (atomOwner ⟨12807,by decide⟩) 144 (⟨2360371,3276800,by decide,by decide⟩ : ℚ) (⟨389,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12807_0_0v (by simp) n12807_0_0t9
private theorem n12807_0_0j4 : SpanFeatureComponent (atomOwner ⟨12807,by decide⟩) 144 (⟨2360371,3276800,by decide,by decide⟩ : ℚ) (⟨389,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12807_valid endpointValue12808_valid endpointPass12807_4
private theorem n12807_0_0j10 : SpanFeatureComponent (atomOwner ⟨12807,by decide⟩) 144 (⟨2360371,3276800,by decide,by decide⟩ : ℚ) (⟨389,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12807_valid endpointValue12808_valid endpointPass12807_10
theorem atomReplay12807 : Numerics.SpanFeatureBounds (atomOwner ⟨12807,by decide⟩) (atomSpan ⟨12807,by decide⟩) (atomLeft ⟨12807,by decide⟩) (atomRight ⟨12807,by decide⟩) := by
  have hs : atomSpan ⟨12807,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12807,by decide⟩ = (⟨2360371,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12807,by decide⟩ = (⟨389,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12807_0_0j0
  · exact n12807_0_0j1
  · exact n12807_0_0j2
  · exact n12807_0_0j3
  · exact n12807_0_0j4
  · exact n12807_0_0j5
  · exact n12807_0_0j6
  · exact n12807_0_0j7
  · exact n12807_0_0j8
  · exact n12807_0_0j9
  · exact n12807_0_0j10
private theorem n12808_0_0j0 : SpanFeatureComponent (atomOwner ⟨12808,by decide⟩) 144 (⟨389,540,by decide,by decide⟩ : ℚ) (⟨12747539,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12808_0_0v (by simp) n12808_0_0t0
private theorem n12808_0_0j1 : SpanFeatureComponent (atomOwner ⟨12808,by decide⟩) 144 (⟨389,540,by decide,by decide⟩ : ℚ) (⟨12747539,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12808_0_0v (by simp) n12808_0_0t1
private theorem n12808_0_0j2 : SpanFeatureComponent (atomOwner ⟨12808,by decide⟩) 144 (⟨389,540,by decide,by decide⟩ : ℚ) (⟨12747539,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12808_0_0v (by simp) n12808_0_0t2
private theorem n12808_0_0j3 : SpanFeatureComponent (atomOwner ⟨12808,by decide⟩) 144 (⟨389,540,by decide,by decide⟩ : ℚ) (⟨12747539,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12808_0_0v (by simp) n12808_0_0t3
private theorem n12808_0_0j5 : SpanFeatureComponent (atomOwner ⟨12808,by decide⟩) 144 (⟨389,540,by decide,by decide⟩ : ℚ) (⟨12747539,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12808_0_0v (by simp) n12808_0_0t5
private theorem n12808_0_0j6 : SpanFeatureComponent (atomOwner ⟨12808,by decide⟩) 144 (⟨389,540,by decide,by decide⟩ : ℚ) (⟨12747539,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12808_0_0v (fun _ => activeSpan144) n12808_0_0t6
private theorem n12808_0_0j7 : SpanFeatureComponent (atomOwner ⟨12808,by decide⟩) 144 (⟨389,540,by decide,by decide⟩ : ℚ) (⟨12747539,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12808_0_0v (by simp) n12808_0_0t7
private theorem n12808_0_0j8 : SpanFeatureComponent (atomOwner ⟨12808,by decide⟩) 144 (⟨389,540,by decide,by decide⟩ : ℚ) (⟨12747539,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12808_0_0v (by simp) n12808_0_0t8
private theorem n12808_0_0j9 : SpanFeatureComponent (atomOwner ⟨12808,by decide⟩) 144 (⟨389,540,by decide,by decide⟩ : ℚ) (⟨12747539,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12808_0_0v (by simp) n12808_0_0t9
private theorem n12808_0_0j4 : SpanFeatureComponent (atomOwner ⟨12808,by decide⟩) 144 (⟨389,540,by decide,by decide⟩ : ℚ) (⟨12747539,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12808_valid endpointValue12809_valid endpointPass12808_4
private theorem n12808_0_0j10 : SpanFeatureComponent (atomOwner ⟨12808,by decide⟩) 144 (⟨389,540,by decide,by decide⟩ : ℚ) (⟨12747539,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12808_valid endpointValue12809_valid endpointPass12808_10
theorem atomReplay12808 : Numerics.SpanFeatureBounds (atomOwner ⟨12808,by decide⟩) (atomSpan ⟨12808,by decide⟩) (atomLeft ⟨12808,by decide⟩) (atomRight ⟨12808,by decide⟩) := by
  have hs : atomSpan ⟨12808,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12808,by decide⟩ = (⟨389,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12808,by decide⟩ = (⟨12747539,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12808_0_0j0
  · exact n12808_0_0j1
  · exact n12808_0_0j2
  · exact n12808_0_0j3
  · exact n12808_0_0j4
  · exact n12808_0_0j5
  · exact n12808_0_0j6
  · exact n12808_0_0j7
  · exact n12808_0_0j8
  · exact n12808_0_0j9
  · exact n12808_0_0j10
private theorem n12809_0_0j0 : SpanFeatureComponent (atomOwner ⟨12809,by decide⟩) 144 (⟨12747539,17694720,by decide,by decide⟩ : ℚ) (⟨295101,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12809_0_0v (by simp) n12809_0_0t0
private theorem n12809_0_0j1 : SpanFeatureComponent (atomOwner ⟨12809,by decide⟩) 144 (⟨12747539,17694720,by decide,by decide⟩ : ℚ) (⟨295101,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12809_0_0v (by simp) n12809_0_0t1
private theorem n12809_0_0j2 : SpanFeatureComponent (atomOwner ⟨12809,by decide⟩) 144 (⟨12747539,17694720,by decide,by decide⟩ : ℚ) (⟨295101,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12809_0_0v (by simp) n12809_0_0t2
private theorem n12809_0_0j3 : SpanFeatureComponent (atomOwner ⟨12809,by decide⟩) 144 (⟨12747539,17694720,by decide,by decide⟩ : ℚ) (⟨295101,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12809_0_0v (by simp) n12809_0_0t3
private theorem n12809_0_0j5 : SpanFeatureComponent (atomOwner ⟨12809,by decide⟩) 144 (⟨12747539,17694720,by decide,by decide⟩ : ℚ) (⟨295101,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12809_0_0v (by simp) n12809_0_0t5
private theorem n12809_0_0j6 : SpanFeatureComponent (atomOwner ⟨12809,by decide⟩) 144 (⟨12747539,17694720,by decide,by decide⟩ : ℚ) (⟨295101,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12809_0_0v (fun _ => activeSpan144) n12809_0_0t6
private theorem n12809_0_0j7 : SpanFeatureComponent (atomOwner ⟨12809,by decide⟩) 144 (⟨12747539,17694720,by decide,by decide⟩ : ℚ) (⟨295101,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12809_0_0v (by simp) n12809_0_0t7
private theorem n12809_0_0j8 : SpanFeatureComponent (atomOwner ⟨12809,by decide⟩) 144 (⟨12747539,17694720,by decide,by decide⟩ : ℚ) (⟨295101,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12809_0_0v (by simp) n12809_0_0t8
private theorem n12809_0_0j9 : SpanFeatureComponent (atomOwner ⟨12809,by decide⟩) 144 (⟨12747539,17694720,by decide,by decide⟩ : ℚ) (⟨295101,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12809_0_0v (by simp) n12809_0_0t9
private theorem n12809_0_0j4 : SpanFeatureComponent (atomOwner ⟨12809,by decide⟩) 144 (⟨12747539,17694720,by decide,by decide⟩ : ℚ) (⟨295101,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12809_valid endpointValue12810_valid endpointPass12809_4
private theorem n12809_0_0j10 : SpanFeatureComponent (atomOwner ⟨12809,by decide⟩) 144 (⟨12747539,17694720,by decide,by decide⟩ : ℚ) (⟨295101,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12809_valid endpointValue12810_valid endpointPass12809_10
theorem atomReplay12809 : Numerics.SpanFeatureBounds (atomOwner ⟨12809,by decide⟩) (atomSpan ⟨12809,by decide⟩) (atomLeft ⟨12809,by decide⟩) (atomRight ⟨12809,by decide⟩) := by
  have hs : atomSpan ⟨12809,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12809,by decide⟩ = (⟨12747539,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12809,by decide⟩ = (⟨295101,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12809_0_0j0
  · exact n12809_0_0j1
  · exact n12809_0_0j2
  · exact n12809_0_0j3
  · exact n12809_0_0j4
  · exact n12809_0_0j5
  · exact n12809_0_0j6
  · exact n12809_0_0j7
  · exact n12809_0_0j8
  · exact n12809_0_0j9
  · exact n12809_0_0j10
private theorem n12810_0_0j0 : SpanFeatureComponent (atomOwner ⟨12810,by decide⟩) 144 (⟨295101,409600,by decide,by decide⟩ : ℚ) (⟨63746117,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12810_0_0v (by simp) n12810_0_0t0
private theorem n12810_0_0j1 : SpanFeatureComponent (atomOwner ⟨12810,by decide⟩) 144 (⟨295101,409600,by decide,by decide⟩ : ℚ) (⟨63746117,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12810_0_0v (by simp) n12810_0_0t1
private theorem n12810_0_0j2 : SpanFeatureComponent (atomOwner ⟨12810,by decide⟩) 144 (⟨295101,409600,by decide,by decide⟩ : ℚ) (⟨63746117,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12810_0_0v (by simp) n12810_0_0t2
private theorem n12810_0_0j3 : SpanFeatureComponent (atomOwner ⟨12810,by decide⟩) 144 (⟨295101,409600,by decide,by decide⟩ : ℚ) (⟨63746117,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12810_0_0v (by simp) n12810_0_0t3
private theorem n12810_0_0j5 : SpanFeatureComponent (atomOwner ⟨12810,by decide⟩) 144 (⟨295101,409600,by decide,by decide⟩ : ℚ) (⟨63746117,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12810_0_0v (by simp) n12810_0_0t5
private theorem n12810_0_0j6 : SpanFeatureComponent (atomOwner ⟨12810,by decide⟩) 144 (⟨295101,409600,by decide,by decide⟩ : ℚ) (⟨63746117,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12810_0_0v (fun _ => activeSpan144) n12810_0_0t6
private theorem n12810_0_0j7 : SpanFeatureComponent (atomOwner ⟨12810,by decide⟩) 144 (⟨295101,409600,by decide,by decide⟩ : ℚ) (⟨63746117,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12810_0_0v (by simp) n12810_0_0t7
private theorem n12810_0_0j8 : SpanFeatureComponent (atomOwner ⟨12810,by decide⟩) 144 (⟨295101,409600,by decide,by decide⟩ : ℚ) (⟨63746117,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12810_0_0v (by simp) n12810_0_0t8
private theorem n12810_0_0j9 : SpanFeatureComponent (atomOwner ⟨12810,by decide⟩) 144 (⟨295101,409600,by decide,by decide⟩ : ℚ) (⟨63746117,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12810_0_0v (by simp) n12810_0_0t9
private theorem n12810_0_0j4 : SpanFeatureComponent (atomOwner ⟨12810,by decide⟩) 144 (⟨295101,409600,by decide,by decide⟩ : ℚ) (⟨63746117,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12810_valid endpointValue12811_valid endpointPass12810_4
private theorem n12810_0_0j10 : SpanFeatureComponent (atomOwner ⟨12810,by decide⟩) 144 (⟨295101,409600,by decide,by decide⟩ : ℚ) (⟨63746117,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12810_valid endpointValue12811_valid endpointPass12810_10
theorem atomReplay12810 : Numerics.SpanFeatureBounds (atomOwner ⟨12810,by decide⟩) (atomSpan ⟨12810,by decide⟩) (atomLeft ⟨12810,by decide⟩) (atomRight ⟨12810,by decide⟩) := by
  have hs : atomSpan ⟨12810,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12810,by decide⟩ = (⟨295101,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12810,by decide⟩ = (⟨63746117,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12810_0_0j0
  · exact n12810_0_0j1
  · exact n12810_0_0j2
  · exact n12810_0_0j3
  · exact n12810_0_0j4
  · exact n12810_0_0j5
  · exact n12810_0_0j6
  · exact n12810_0_0j7
  · exact n12810_0_0j8
  · exact n12810_0_0j9
  · exact n12810_0_0j10
private theorem n12811_0_0j0 : SpanFeatureComponent (atomOwner ⟨12811,by decide⟩) 144 (⟨63746117,88473600,by decide,by decide⟩ : ℚ) (⟨3777679,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12811_0_0v (by simp) n12811_0_0t0
private theorem n12811_0_0j1 : SpanFeatureComponent (atomOwner ⟨12811,by decide⟩) 144 (⟨63746117,88473600,by decide,by decide⟩ : ℚ) (⟨3777679,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12811_0_0v (by simp) n12811_0_0t1
private theorem n12811_0_0j2 : SpanFeatureComponent (atomOwner ⟨12811,by decide⟩) 144 (⟨63746117,88473600,by decide,by decide⟩ : ℚ) (⟨3777679,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12811_0_0v (by simp) n12811_0_0t2
private theorem n12811_0_0j3 : SpanFeatureComponent (atomOwner ⟨12811,by decide⟩) 144 (⟨63746117,88473600,by decide,by decide⟩ : ℚ) (⟨3777679,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12811_0_0v (by simp) n12811_0_0t3
private theorem n12811_0_0j5 : SpanFeatureComponent (atomOwner ⟨12811,by decide⟩) 144 (⟨63746117,88473600,by decide,by decide⟩ : ℚ) (⟨3777679,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12811_0_0v (by simp) n12811_0_0t5
private theorem n12811_0_0j6 : SpanFeatureComponent (atomOwner ⟨12811,by decide⟩) 144 (⟨63746117,88473600,by decide,by decide⟩ : ℚ) (⟨3777679,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12811_0_0v (fun _ => activeSpan144) n12811_0_0t6
private theorem n12811_0_0j7 : SpanFeatureComponent (atomOwner ⟨12811,by decide⟩) 144 (⟨63746117,88473600,by decide,by decide⟩ : ℚ) (⟨3777679,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12811_0_0v (by simp) n12811_0_0t7
private theorem n12811_0_0j8 : SpanFeatureComponent (atomOwner ⟨12811,by decide⟩) 144 (⟨63746117,88473600,by decide,by decide⟩ : ℚ) (⟨3777679,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12811_0_0v (by simp) n12811_0_0t8
private theorem n12811_0_0j9 : SpanFeatureComponent (atomOwner ⟨12811,by decide⟩) 144 (⟨63746117,88473600,by decide,by decide⟩ : ℚ) (⟨3777679,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12811_0_0v (by simp) n12811_0_0t9
private theorem n12811_0_0j4 : SpanFeatureComponent (atomOwner ⟨12811,by decide⟩) 144 (⟨63746117,88473600,by decide,by decide⟩ : ℚ) (⟨3777679,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12811_valid endpointValue12812_valid endpointPass12811_4
private theorem n12811_0_0j10 : SpanFeatureComponent (atomOwner ⟨12811,by decide⟩) 144 (⟨63746117,88473600,by decide,by decide⟩ : ℚ) (⟨3777679,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12811_valid endpointValue12812_valid endpointPass12811_10
theorem atomReplay12811 : Numerics.SpanFeatureBounds (atomOwner ⟨12811,by decide⟩) (atomSpan ⟨12811,by decide⟩) (atomLeft ⟨12811,by decide⟩) (atomRight ⟨12811,by decide⟩) := by
  have hs : atomSpan ⟨12811,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12811,by decide⟩ = (⟨63746117,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12811,by decide⟩ = (⟨3777679,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12811_0_0j0
  · exact n12811_0_0j1
  · exact n12811_0_0j2
  · exact n12811_0_0j3
  · exact n12811_0_0j4
  · exact n12811_0_0j5
  · exact n12811_0_0j6
  · exact n12811_0_0j7
  · exact n12811_0_0j8
  · exact n12811_0_0j9
  · exact n12811_0_0j10
private theorem n12812_0_0j0 : SpanFeatureComponent (atomOwner ⟨12812,by decide⟩) 144 (⟨3777679,5242880,by decide,by decide⟩ : ℚ) (⟨996103,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12812_0_0v (by simp) n12812_0_0t0
private theorem n12812_0_0j1 : SpanFeatureComponent (atomOwner ⟨12812,by decide⟩) 144 (⟨3777679,5242880,by decide,by decide⟩ : ℚ) (⟨996103,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12812_0_0v (by simp) n12812_0_0t1
private theorem n12812_0_0j2 : SpanFeatureComponent (atomOwner ⟨12812,by decide⟩) 144 (⟨3777679,5242880,by decide,by decide⟩ : ℚ) (⟨996103,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12812_0_0v (by simp) n12812_0_0t2
private theorem n12812_0_0j3 : SpanFeatureComponent (atomOwner ⟨12812,by decide⟩) 144 (⟨3777679,5242880,by decide,by decide⟩ : ℚ) (⟨996103,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12812_0_0v (by simp) n12812_0_0t3
private theorem n12812_0_0j5 : SpanFeatureComponent (atomOwner ⟨12812,by decide⟩) 144 (⟨3777679,5242880,by decide,by decide⟩ : ℚ) (⟨996103,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12812_0_0v (by simp) n12812_0_0t5
private theorem n12812_0_0j6 : SpanFeatureComponent (atomOwner ⟨12812,by decide⟩) 144 (⟨3777679,5242880,by decide,by decide⟩ : ℚ) (⟨996103,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12812_0_0v (fun _ => activeSpan144) n12812_0_0t6
private theorem n12812_0_0j7 : SpanFeatureComponent (atomOwner ⟨12812,by decide⟩) 144 (⟨3777679,5242880,by decide,by decide⟩ : ℚ) (⟨996103,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12812_0_0v (by simp) n12812_0_0t7
private theorem n12812_0_0j8 : SpanFeatureComponent (atomOwner ⟨12812,by decide⟩) 144 (⟨3777679,5242880,by decide,by decide⟩ : ℚ) (⟨996103,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12812_0_0v (by simp) n12812_0_0t8
private theorem n12812_0_0j9 : SpanFeatureComponent (atomOwner ⟨12812,by decide⟩) 144 (⟨3777679,5242880,by decide,by decide⟩ : ℚ) (⟨996103,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12812_0_0v (by simp) n12812_0_0t9
private theorem n12812_0_0j4 : SpanFeatureComponent (atomOwner ⟨12812,by decide⟩) 144 (⟨3777679,5242880,by decide,by decide⟩ : ℚ) (⟨996103,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12812_valid endpointValue12813_valid endpointPass12812_4
private theorem n12812_0_0j10 : SpanFeatureComponent (atomOwner ⟨12812,by decide⟩) 144 (⟨3777679,5242880,by decide,by decide⟩ : ℚ) (⟨996103,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12812_valid endpointValue12813_valid endpointPass12812_10
theorem atomReplay12812 : Numerics.SpanFeatureBounds (atomOwner ⟨12812,by decide⟩) (atomSpan ⟨12812,by decide⟩) (atomLeft ⟨12812,by decide⟩) (atomRight ⟨12812,by decide⟩) := by
  have hs : atomSpan ⟨12812,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12812,by decide⟩ = (⟨3777679,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12812,by decide⟩ = (⟨996103,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12812_0_0j0
  · exact n12812_0_0j1
  · exact n12812_0_0j2
  · exact n12812_0_0j3
  · exact n12812_0_0j4
  · exact n12812_0_0j5
  · exact n12812_0_0j6
  · exact n12812_0_0j7
  · exact n12812_0_0j8
  · exact n12812_0_0j9
  · exact n12812_0_0j10
private theorem n12813_0_0j0 : SpanFeatureComponent (atomOwner ⟨12813,by decide⟩) 144 (⟨996103,1382400,by decide,by decide⟩ : ℚ) (⟨510023143,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12813_0_0v (by simp) n12813_0_0t0
private theorem n12813_0_0j1 : SpanFeatureComponent (atomOwner ⟨12813,by decide⟩) 144 (⟨996103,1382400,by decide,by decide⟩ : ℚ) (⟨510023143,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12813_0_0v (by simp) n12813_0_0t1
private theorem n12813_0_0j2 : SpanFeatureComponent (atomOwner ⟨12813,by decide⟩) 144 (⟨996103,1382400,by decide,by decide⟩ : ℚ) (⟨510023143,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12813_0_0v (by simp) n12813_0_0t2
private theorem n12813_0_0j3 : SpanFeatureComponent (atomOwner ⟨12813,by decide⟩) 144 (⟨996103,1382400,by decide,by decide⟩ : ℚ) (⟨510023143,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12813_0_0v (by simp) n12813_0_0t3
private theorem n12813_0_0j5 : SpanFeatureComponent (atomOwner ⟨12813,by decide⟩) 144 (⟨996103,1382400,by decide,by decide⟩ : ℚ) (⟨510023143,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12813_0_0v (by simp) n12813_0_0t5
private theorem n12813_0_0j6 : SpanFeatureComponent (atomOwner ⟨12813,by decide⟩) 144 (⟨996103,1382400,by decide,by decide⟩ : ℚ) (⟨510023143,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12813_0_0v (fun _ => activeSpan144) n12813_0_0t6
private theorem n12813_0_0j7 : SpanFeatureComponent (atomOwner ⟨12813,by decide⟩) 144 (⟨996103,1382400,by decide,by decide⟩ : ℚ) (⟨510023143,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12813_0_0v (by simp) n12813_0_0t7
private theorem n12813_0_0j8 : SpanFeatureComponent (atomOwner ⟨12813,by decide⟩) 144 (⟨996103,1382400,by decide,by decide⟩ : ℚ) (⟨510023143,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12813_0_0v (by simp) n12813_0_0t8
private theorem n12813_0_0j9 : SpanFeatureComponent (atomOwner ⟨12813,by decide⟩) 144 (⟨996103,1382400,by decide,by decide⟩ : ℚ) (⟨510023143,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12813_0_0v (by simp) n12813_0_0t9
private theorem n12813_0_0j4 : SpanFeatureComponent (atomOwner ⟨12813,by decide⟩) 144 (⟨996103,1382400,by decide,by decide⟩ : ℚ) (⟨510023143,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12813_valid endpointValue12814_valid endpointPass12813_4
private theorem n12813_0_0j10 : SpanFeatureComponent (atomOwner ⟨12813,by decide⟩) 144 (⟨996103,1382400,by decide,by decide⟩ : ℚ) (⟨510023143,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12813_valid endpointValue12814_valid endpointPass12813_10
theorem atomReplay12813 : Numerics.SpanFeatureBounds (atomOwner ⟨12813,by decide⟩) (atomSpan ⟨12813,by decide⟩) (atomLeft ⟨12813,by decide⟩) (atomRight ⟨12813,by decide⟩) := by
  have hs : atomSpan ⟨12813,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12813,by decide⟩ = (⟨996103,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12813,by decide⟩ = (⟨510023143,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12813_0_0j0
  · exact n12813_0_0j1
  · exact n12813_0_0j2
  · exact n12813_0_0j3
  · exact n12813_0_0j4
  · exact n12813_0_0j5
  · exact n12813_0_0j6
  · exact n12813_0_0j7
  · exact n12813_0_0j8
  · exact n12813_0_0j9
  · exact n12813_0_0j10
private theorem n12814_0_0j0 : SpanFeatureComponent (atomOwner ⟨12814,by decide⟩) 144 (⟨510023143,707788800,by decide,by decide⟩ : ℚ) (⟨472261,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12814_0_0v (by simp) n12814_0_0t0
private theorem n12814_0_0j1 : SpanFeatureComponent (atomOwner ⟨12814,by decide⟩) 144 (⟨510023143,707788800,by decide,by decide⟩ : ℚ) (⟨472261,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12814_0_0v (by simp) n12814_0_0t1
private theorem n12814_0_0j2 : SpanFeatureComponent (atomOwner ⟨12814,by decide⟩) 144 (⟨510023143,707788800,by decide,by decide⟩ : ℚ) (⟨472261,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12814_0_0v (by simp) n12814_0_0t2
private theorem n12814_0_0j3 : SpanFeatureComponent (atomOwner ⟨12814,by decide⟩) 144 (⟨510023143,707788800,by decide,by decide⟩ : ℚ) (⟨472261,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12814_0_0v (by simp) n12814_0_0t3
private theorem n12814_0_0j5 : SpanFeatureComponent (atomOwner ⟨12814,by decide⟩) 144 (⟨510023143,707788800,by decide,by decide⟩ : ℚ) (⟨472261,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12814_0_0v (by simp) n12814_0_0t5
private theorem n12814_0_0j6 : SpanFeatureComponent (atomOwner ⟨12814,by decide⟩) 144 (⟨510023143,707788800,by decide,by decide⟩ : ℚ) (⟨472261,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12814_0_0v (fun _ => activeSpan144) n12814_0_0t6
private theorem n12814_0_0j7 : SpanFeatureComponent (atomOwner ⟨12814,by decide⟩) 144 (⟨510023143,707788800,by decide,by decide⟩ : ℚ) (⟨472261,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12814_0_0v (by simp) n12814_0_0t7
private theorem n12814_0_0j8 : SpanFeatureComponent (atomOwner ⟨12814,by decide⟩) 144 (⟨510023143,707788800,by decide,by decide⟩ : ℚ) (⟨472261,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12814_0_0v (by simp) n12814_0_0t8
private theorem n12814_0_0j9 : SpanFeatureComponent (atomOwner ⟨12814,by decide⟩) 144 (⟨510023143,707788800,by decide,by decide⟩ : ℚ) (⟨472261,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12814_0_0v (by simp) n12814_0_0t9
private theorem n12814_0_0j4 : SpanFeatureComponent (atomOwner ⟨12814,by decide⟩) 144 (⟨510023143,707788800,by decide,by decide⟩ : ℚ) (⟨472261,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12814_valid endpointValue12815_valid endpointPass12814_4
private theorem n12814_0_0j10 : SpanFeatureComponent (atomOwner ⟨12814,by decide⟩) 144 (⟨510023143,707788800,by decide,by decide⟩ : ℚ) (⟨472261,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12814_valid endpointValue12815_valid endpointPass12814_10
theorem atomReplay12814 : Numerics.SpanFeatureBounds (atomOwner ⟨12814,by decide⟩) (atomSpan ⟨12814,by decide⟩) (atomLeft ⟨12814,by decide⟩) (atomRight ⟨12814,by decide⟩) := by
  have hs : atomSpan ⟨12814,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12814,by decide⟩ = (⟨510023143,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12814,by decide⟩ = (⟨472261,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12814_0_0j0
  · exact n12814_0_0j1
  · exact n12814_0_0j2
  · exact n12814_0_0j3
  · exact n12814_0_0j4
  · exact n12814_0_0j5
  · exact n12814_0_0j6
  · exact n12814_0_0j7
  · exact n12814_0_0j8
  · exact n12814_0_0j9
  · exact n12814_0_0j10
private theorem n12815_0_0j0 : SpanFeatureComponent (atomOwner ⟨12815,by decide⟩) 144 (⟨472261,655360,by decide,by decide⟩ : ℚ) (⟨510060941,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12815_0_0v (by simp) n12815_0_0t0
private theorem n12815_0_0j1 : SpanFeatureComponent (atomOwner ⟨12815,by decide⟩) 144 (⟨472261,655360,by decide,by decide⟩ : ℚ) (⟨510060941,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12815_0_0v (by simp) n12815_0_0t1
private theorem n12815_0_0j2 : SpanFeatureComponent (atomOwner ⟨12815,by decide⟩) 144 (⟨472261,655360,by decide,by decide⟩ : ℚ) (⟨510060941,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12815_0_0v (by simp) n12815_0_0t2
private theorem n12815_0_0j3 : SpanFeatureComponent (atomOwner ⟨12815,by decide⟩) 144 (⟨472261,655360,by decide,by decide⟩ : ℚ) (⟨510060941,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12815_0_0v (by simp) n12815_0_0t3
private theorem n12815_0_0j5 : SpanFeatureComponent (atomOwner ⟨12815,by decide⟩) 144 (⟨472261,655360,by decide,by decide⟩ : ℚ) (⟨510060941,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12815_0_0v (by simp) n12815_0_0t5
private theorem n12815_0_0j6 : SpanFeatureComponent (atomOwner ⟨12815,by decide⟩) 144 (⟨472261,655360,by decide,by decide⟩ : ℚ) (⟨510060941,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12815_0_0v (fun _ => activeSpan144) n12815_0_0t6
private theorem n12815_0_0j7 : SpanFeatureComponent (atomOwner ⟨12815,by decide⟩) 144 (⟨472261,655360,by decide,by decide⟩ : ℚ) (⟨510060941,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12815_0_0v (by simp) n12815_0_0t7
private theorem n12815_0_0j8 : SpanFeatureComponent (atomOwner ⟨12815,by decide⟩) 144 (⟨472261,655360,by decide,by decide⟩ : ℚ) (⟨510060941,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12815_0_0v (by simp) n12815_0_0t8
private theorem n12815_0_0j9 : SpanFeatureComponent (atomOwner ⟨12815,by decide⟩) 144 (⟨472261,655360,by decide,by decide⟩ : ℚ) (⟨510060941,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12815_0_0v (by simp) n12815_0_0t9
private theorem n12815_0_0j4 : SpanFeatureComponent (atomOwner ⟨12815,by decide⟩) 144 (⟨472261,655360,by decide,by decide⟩ : ℚ) (⟨510060941,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12815_valid endpointValue12816_valid endpointPass12815_4
private theorem n12815_0_0j10 : SpanFeatureComponent (atomOwner ⟨12815,by decide⟩) 144 (⟨472261,655360,by decide,by decide⟩ : ℚ) (⟨510060941,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12815_valid endpointValue12816_valid endpointPass12815_10
theorem atomReplay12815 : Numerics.SpanFeatureBounds (atomOwner ⟨12815,by decide⟩) (atomSpan ⟨12815,by decide⟩) (atomLeft ⟨12815,by decide⟩) (atomRight ⟨12815,by decide⟩) := by
  have hs : atomSpan ⟨12815,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12815,by decide⟩ = (⟨472261,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12815,by decide⟩ = (⟨510060941,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12815_0_0j0
  · exact n12815_0_0j1
  · exact n12815_0_0j2
  · exact n12815_0_0j3
  · exact n12815_0_0j4
  · exact n12815_0_0j5
  · exact n12815_0_0j6
  · exact n12815_0_0j7
  · exact n12815_0_0j8
  · exact n12815_0_0j9
  · exact n12815_0_0j10
private theorem n12816_0_0j0 : SpanFeatureComponent (atomOwner ⟨12816,by decide⟩) 144 (⟨510060941,707788800,by decide,by decide⟩ : ℚ) (⟨1594001,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12816_0_0v (by simp) n12816_0_0t0
private theorem n12816_0_0j1 : SpanFeatureComponent (atomOwner ⟨12816,by decide⟩) 144 (⟨510060941,707788800,by decide,by decide⟩ : ℚ) (⟨1594001,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12816_0_0v (by simp) n12816_0_0t1
private theorem n12816_0_0j2 : SpanFeatureComponent (atomOwner ⟨12816,by decide⟩) 144 (⟨510060941,707788800,by decide,by decide⟩ : ℚ) (⟨1594001,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12816_0_0v (by simp) n12816_0_0t2
private theorem n12816_0_0j3 : SpanFeatureComponent (atomOwner ⟨12816,by decide⟩) 144 (⟨510060941,707788800,by decide,by decide⟩ : ℚ) (⟨1594001,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12816_0_0v (by simp) n12816_0_0t3
private theorem n12816_0_0j5 : SpanFeatureComponent (atomOwner ⟨12816,by decide⟩) 144 (⟨510060941,707788800,by decide,by decide⟩ : ℚ) (⟨1594001,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12816_0_0v (by simp) n12816_0_0t5
private theorem n12816_0_0j6 : SpanFeatureComponent (atomOwner ⟨12816,by decide⟩) 144 (⟨510060941,707788800,by decide,by decide⟩ : ℚ) (⟨1594001,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12816_0_0v (fun _ => activeSpan144) n12816_0_0t6
private theorem n12816_0_0j7 : SpanFeatureComponent (atomOwner ⟨12816,by decide⟩) 144 (⟨510060941,707788800,by decide,by decide⟩ : ℚ) (⟨1594001,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12816_0_0v (by simp) n12816_0_0t7
private theorem n12816_0_0j8 : SpanFeatureComponent (atomOwner ⟨12816,by decide⟩) 144 (⟨510060941,707788800,by decide,by decide⟩ : ℚ) (⟨1594001,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12816_0_0v (by simp) n12816_0_0t8
private theorem n12816_0_0j9 : SpanFeatureComponent (atomOwner ⟨12816,by decide⟩) 144 (⟨510060941,707788800,by decide,by decide⟩ : ℚ) (⟨1594001,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12816_0_0v (by simp) n12816_0_0t9
private theorem n12816_0_0j4 : SpanFeatureComponent (atomOwner ⟨12816,by decide⟩) 144 (⟨510060941,707788800,by decide,by decide⟩ : ℚ) (⟨1594001,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12816_valid endpointValue12817_valid endpointPass12816_4
private theorem n12816_0_0j10 : SpanFeatureComponent (atomOwner ⟨12816,by decide⟩) 144 (⟨510060941,707788800,by decide,by decide⟩ : ℚ) (⟨1594001,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12816_valid endpointValue12817_valid endpointPass12816_10
theorem atomReplay12816 : Numerics.SpanFeatureBounds (atomOwner ⟨12816,by decide⟩) (atomSpan ⟨12816,by decide⟩) (atomLeft ⟨12816,by decide⟩) (atomRight ⟨12816,by decide⟩) := by
  have hs : atomSpan ⟨12816,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12816,by decide⟩ = (⟨510060941,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12816,by decide⟩ = (⟨1594001,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12816_0_0j0
  · exact n12816_0_0j1
  · exact n12816_0_0j2
  · exact n12816_0_0j3
  · exact n12816_0_0j4
  · exact n12816_0_0j5
  · exact n12816_0_0j6
  · exact n12816_0_0j7
  · exact n12816_0_0j8
  · exact n12816_0_0j9
  · exact n12816_0_0j10
private theorem n12817_0_0j0 : SpanFeatureComponent (atomOwner ⟨12817,by decide⟩) 144 (⟨1594001,2211840,by decide,by decide⟩ : ℚ) (⟨18892593,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12817_0_0v (by simp) n12817_0_0t0
private theorem n12817_0_0j1 : SpanFeatureComponent (atomOwner ⟨12817,by decide⟩) 144 (⟨1594001,2211840,by decide,by decide⟩ : ℚ) (⟨18892593,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12817_0_0v (by simp) n12817_0_0t1
private theorem n12817_0_0j2 : SpanFeatureComponent (atomOwner ⟨12817,by decide⟩) 144 (⟨1594001,2211840,by decide,by decide⟩ : ℚ) (⟨18892593,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12817_0_0v (by simp) n12817_0_0t2
private theorem n12817_0_0j3 : SpanFeatureComponent (atomOwner ⟨12817,by decide⟩) 144 (⟨1594001,2211840,by decide,by decide⟩ : ℚ) (⟨18892593,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12817_0_0v (by simp) n12817_0_0t3
private theorem n12817_0_0j5 : SpanFeatureComponent (atomOwner ⟨12817,by decide⟩) 144 (⟨1594001,2211840,by decide,by decide⟩ : ℚ) (⟨18892593,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12817_0_0v (by simp) n12817_0_0t5
private theorem n12817_0_0j6 : SpanFeatureComponent (atomOwner ⟨12817,by decide⟩) 144 (⟨1594001,2211840,by decide,by decide⟩ : ℚ) (⟨18892593,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12817_0_0v (fun _ => activeSpan144) n12817_0_0t6
private theorem n12817_0_0j7 : SpanFeatureComponent (atomOwner ⟨12817,by decide⟩) 144 (⟨1594001,2211840,by decide,by decide⟩ : ℚ) (⟨18892593,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12817_0_0v (by simp) n12817_0_0t7
private theorem n12817_0_0j8 : SpanFeatureComponent (atomOwner ⟨12817,by decide⟩) 144 (⟨1594001,2211840,by decide,by decide⟩ : ℚ) (⟨18892593,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12817_0_0v (by simp) n12817_0_0t8
private theorem n12817_0_0j9 : SpanFeatureComponent (atomOwner ⟨12817,by decide⟩) 144 (⟨1594001,2211840,by decide,by decide⟩ : ℚ) (⟨18892593,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12817_0_0v (by simp) n12817_0_0t9
private theorem n12817_0_0j4 : SpanFeatureComponent (atomOwner ⟨12817,by decide⟩) 144 (⟨1594001,2211840,by decide,by decide⟩ : ℚ) (⟨18892593,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12817_valid endpointValue12818_valid endpointPass12817_4
private theorem n12817_0_0j10 : SpanFeatureComponent (atomOwner ⟨12817,by decide⟩) 144 (⟨1594001,2211840,by decide,by decide⟩ : ℚ) (⟨18892593,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12817_valid endpointValue12818_valid endpointPass12817_10
theorem atomReplay12817 : Numerics.SpanFeatureBounds (atomOwner ⟨12817,by decide⟩) (atomSpan ⟨12817,by decide⟩) (atomLeft ⟨12817,by decide⟩) (atomRight ⟨12817,by decide⟩) := by
  have hs : atomSpan ⟨12817,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12817,by decide⟩ = (⟨1594001,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12817,by decide⟩ = (⟨18892593,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12817_0_0j0
  · exact n12817_0_0j1
  · exact n12817_0_0j2
  · exact n12817_0_0j3
  · exact n12817_0_0j4
  · exact n12817_0_0j5
  · exact n12817_0_0j6
  · exact n12817_0_0j7
  · exact n12817_0_0j8
  · exact n12817_0_0j9
  · exact n12817_0_0j10
private theorem n12818_0_0j0 : SpanFeatureComponent (atomOwner ⟨12818,by decide⟩) 144 (⟨18892593,26214400,by decide,by decide⟩ : ℚ) (⟨63765001,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12818_0_0v (by simp) n12818_0_0t0
private theorem n12818_0_0j1 : SpanFeatureComponent (atomOwner ⟨12818,by decide⟩) 144 (⟨18892593,26214400,by decide,by decide⟩ : ℚ) (⟨63765001,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12818_0_0v (by simp) n12818_0_0t1
private theorem n12818_0_0j2 : SpanFeatureComponent (atomOwner ⟨12818,by decide⟩) 144 (⟨18892593,26214400,by decide,by decide⟩ : ℚ) (⟨63765001,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12818_0_0v (by simp) n12818_0_0t2
private theorem n12818_0_0j3 : SpanFeatureComponent (atomOwner ⟨12818,by decide⟩) 144 (⟨18892593,26214400,by decide,by decide⟩ : ℚ) (⟨63765001,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12818_0_0v (by simp) n12818_0_0t3
private theorem n12818_0_0j5 : SpanFeatureComponent (atomOwner ⟨12818,by decide⟩) 144 (⟨18892593,26214400,by decide,by decide⟩ : ℚ) (⟨63765001,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12818_0_0v (by simp) n12818_0_0t5
private theorem n12818_0_0j6 : SpanFeatureComponent (atomOwner ⟨12818,by decide⟩) 144 (⟨18892593,26214400,by decide,by decide⟩ : ℚ) (⟨63765001,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12818_0_0v (fun _ => activeSpan144) n12818_0_0t6
private theorem n12818_0_0j7 : SpanFeatureComponent (atomOwner ⟨12818,by decide⟩) 144 (⟨18892593,26214400,by decide,by decide⟩ : ℚ) (⟨63765001,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12818_0_0v (by simp) n12818_0_0t7
private theorem n12818_0_0j8 : SpanFeatureComponent (atomOwner ⟨12818,by decide⟩) 144 (⟨18892593,26214400,by decide,by decide⟩ : ℚ) (⟨63765001,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12818_0_0v (by simp) n12818_0_0t8
private theorem n12818_0_0j9 : SpanFeatureComponent (atomOwner ⟨12818,by decide⟩) 144 (⟨18892593,26214400,by decide,by decide⟩ : ℚ) (⟨63765001,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12818_0_0v (by simp) n12818_0_0t9
private theorem n12818_0_0j4 : SpanFeatureComponent (atomOwner ⟨12818,by decide⟩) 144 (⟨18892593,26214400,by decide,by decide⟩ : ℚ) (⟨63765001,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12818_valid endpointValue12819_valid endpointPass12818_4
private theorem n12818_0_0j10 : SpanFeatureComponent (atomOwner ⟨12818,by decide⟩) 144 (⟨18892593,26214400,by decide,by decide⟩ : ℚ) (⟨63765001,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12818_valid endpointValue12819_valid endpointPass12818_10
theorem atomReplay12818 : Numerics.SpanFeatureBounds (atomOwner ⟨12818,by decide⟩) (atomSpan ⟨12818,by decide⟩) (atomLeft ⟨12818,by decide⟩) (atomRight ⟨12818,by decide⟩) := by
  have hs : atomSpan ⟨12818,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12818,by decide⟩ = (⟨18892593,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12818,by decide⟩ = (⟨63765001,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12818_0_0j0
  · exact n12818_0_0j1
  · exact n12818_0_0j2
  · exact n12818_0_0j3
  · exact n12818_0_0j4
  · exact n12818_0_0j5
  · exact n12818_0_0j6
  · exact n12818_0_0j7
  · exact n12818_0_0j8
  · exact n12818_0_0j9
  · exact n12818_0_0j10
private theorem n12819_0_0j0 : SpanFeatureComponent (atomOwner ⟨12819,by decide⟩) 144 (⟨63765001,88473600,by decide,by decide⟩ : ℚ) (⟨102028061,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12819_0_0v (by simp) n12819_0_0t0
private theorem n12819_0_0j1 : SpanFeatureComponent (atomOwner ⟨12819,by decide⟩) 144 (⟨63765001,88473600,by decide,by decide⟩ : ℚ) (⟨102028061,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12819_0_0v (by simp) n12819_0_0t1
private theorem n12819_0_0j2 : SpanFeatureComponent (atomOwner ⟨12819,by decide⟩) 144 (⟨63765001,88473600,by decide,by decide⟩ : ℚ) (⟨102028061,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12819_0_0v (by simp) n12819_0_0t2
private theorem n12819_0_0j3 : SpanFeatureComponent (atomOwner ⟨12819,by decide⟩) 144 (⟨63765001,88473600,by decide,by decide⟩ : ℚ) (⟨102028061,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12819_0_0v (by simp) n12819_0_0t3
private theorem n12819_0_0j5 : SpanFeatureComponent (atomOwner ⟨12819,by decide⟩) 144 (⟨63765001,88473600,by decide,by decide⟩ : ℚ) (⟨102028061,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12819_0_0v (by simp) n12819_0_0t5
private theorem n12819_0_0j6 : SpanFeatureComponent (atomOwner ⟨12819,by decide⟩) 144 (⟨63765001,88473600,by decide,by decide⟩ : ℚ) (⟨102028061,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12819_0_0v (fun _ => activeSpan144) n12819_0_0t6
private theorem n12819_0_0j7 : SpanFeatureComponent (atomOwner ⟨12819,by decide⟩) 144 (⟨63765001,88473600,by decide,by decide⟩ : ℚ) (⟨102028061,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12819_0_0v (by simp) n12819_0_0t7
private theorem n12819_0_0j8 : SpanFeatureComponent (atomOwner ⟨12819,by decide⟩) 144 (⟨63765001,88473600,by decide,by decide⟩ : ℚ) (⟨102028061,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12819_0_0v (by simp) n12819_0_0t8
private theorem n12819_0_0j9 : SpanFeatureComponent (atomOwner ⟨12819,by decide⟩) 144 (⟨63765001,88473600,by decide,by decide⟩ : ℚ) (⟨102028061,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12819_0_0v (by simp) n12819_0_0t9
private theorem n12819_0_0j4 : SpanFeatureComponent (atomOwner ⟨12819,by decide⟩) 144 (⟨63765001,88473600,by decide,by decide⟩ : ℚ) (⟨102028061,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12819_valid endpointValue12820_valid endpointPass12819_4
private theorem n12819_0_0j10 : SpanFeatureComponent (atomOwner ⟨12819,by decide⟩) 144 (⟨63765001,88473600,by decide,by decide⟩ : ℚ) (⟨102028061,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12819_valid endpointValue12820_valid endpointPass12819_10
theorem atomReplay12819 : Numerics.SpanFeatureBounds (atomOwner ⟨12819,by decide⟩) (atomSpan ⟨12819,by decide⟩) (atomLeft ⟨12819,by decide⟩) (atomRight ⟨12819,by decide⟩) := by
  have hs : atomSpan ⟨12819,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12819,by decide⟩ = (⟨63765001,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12819,by decide⟩ = (⟨102028061,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12819_0_0j0
  · exact n12819_0_0j1
  · exact n12819_0_0j2
  · exact n12819_0_0j3
  · exact n12819_0_0j4
  · exact n12819_0_0j5
  · exact n12819_0_0j6
  · exact n12819_0_0j7
  · exact n12819_0_0j8
  · exact n12819_0_0j9
  · exact n12819_0_0j10
private theorem n12820_0_0j0 : SpanFeatureComponent (atomOwner ⟨12820,by decide⟩) 144 (⟨102028061,141557760,by decide,by decide⟩ : ℚ) (⟨4613,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12820_0_0v (by simp) n12820_0_0t0
private theorem n12820_0_0j1 : SpanFeatureComponent (atomOwner ⟨12820,by decide⟩) 144 (⟨102028061,141557760,by decide,by decide⟩ : ℚ) (⟨4613,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12820_0_0v (by simp) n12820_0_0t1
private theorem n12820_0_0j2 : SpanFeatureComponent (atomOwner ⟨12820,by decide⟩) 144 (⟨102028061,141557760,by decide,by decide⟩ : ℚ) (⟨4613,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12820_0_0v (by simp) n12820_0_0t2
private theorem n12820_0_0j3 : SpanFeatureComponent (atomOwner ⟨12820,by decide⟩) 144 (⟨102028061,141557760,by decide,by decide⟩ : ℚ) (⟨4613,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12820_0_0v (by simp) n12820_0_0t3
private theorem n12820_0_0j5 : SpanFeatureComponent (atomOwner ⟨12820,by decide⟩) 144 (⟨102028061,141557760,by decide,by decide⟩ : ℚ) (⟨4613,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12820_0_0v (by simp) n12820_0_0t5
private theorem n12820_0_0j6 : SpanFeatureComponent (atomOwner ⟨12820,by decide⟩) 144 (⟨102028061,141557760,by decide,by decide⟩ : ℚ) (⟨4613,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12820_0_0v (fun _ => activeSpan144) n12820_0_0t6
private theorem n12820_0_0j7 : SpanFeatureComponent (atomOwner ⟨12820,by decide⟩) 144 (⟨102028061,141557760,by decide,by decide⟩ : ℚ) (⟨4613,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12820_0_0v (by simp) n12820_0_0t7
private theorem n12820_0_0j8 : SpanFeatureComponent (atomOwner ⟨12820,by decide⟩) 144 (⟨102028061,141557760,by decide,by decide⟩ : ℚ) (⟨4613,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12820_0_0v (by simp) n12820_0_0t8
private theorem n12820_0_0j9 : SpanFeatureComponent (atomOwner ⟨12820,by decide⟩) 144 (⟨102028061,141557760,by decide,by decide⟩ : ℚ) (⟨4613,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12820_0_0v (by simp) n12820_0_0t9
private theorem n12820_0_0j4 : SpanFeatureComponent (atomOwner ⟨12820,by decide⟩) 144 (⟨102028061,141557760,by decide,by decide⟩ : ℚ) (⟨4613,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12820_valid endpointValue12821_valid endpointPass12820_4
private theorem n12820_0_0j10 : SpanFeatureComponent (atomOwner ⟨12820,by decide⟩) 144 (⟨102028061,141557760,by decide,by decide⟩ : ℚ) (⟨4613,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12820_valid endpointValue12821_valid endpointPass12820_10
theorem atomReplay12820 : Numerics.SpanFeatureBounds (atomOwner ⟨12820,by decide⟩) (atomSpan ⟨12820,by decide⟩) (atomLeft ⟨12820,by decide⟩) (atomRight ⟨12820,by decide⟩) := by
  have hs : atomSpan ⟨12820,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12820,by decide⟩ = (⟨102028061,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12820,by decide⟩ = (⟨4613,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12820_0_0j0
  · exact n12820_0_0j1
  · exact n12820_0_0j2
  · exact n12820_0_0j3
  · exact n12820_0_0j4
  · exact n12820_0_0j5
  · exact n12820_0_0j6
  · exact n12820_0_0j7
  · exact n12820_0_0j8
  · exact n12820_0_0j9
  · exact n12820_0_0j10
private theorem n12821_0_0j0 : SpanFeatureComponent (atomOwner ⟨12821,by decide⟩) 144 (⟨4613,6400,by decide,by decide⟩ : ℚ) (⟨20407271,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12821_0_0v (by simp) n12821_0_0t0
private theorem n12821_0_0j1 : SpanFeatureComponent (atomOwner ⟨12821,by decide⟩) 144 (⟨4613,6400,by decide,by decide⟩ : ℚ) (⟨20407271,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12821_0_0v (by simp) n12821_0_0t1
private theorem n12821_0_0j2 : SpanFeatureComponent (atomOwner ⟨12821,by decide⟩) 144 (⟨4613,6400,by decide,by decide⟩ : ℚ) (⟨20407271,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12821_0_0v (by simp) n12821_0_0t2
private theorem n12821_0_0j3 : SpanFeatureComponent (atomOwner ⟨12821,by decide⟩) 144 (⟨4613,6400,by decide,by decide⟩ : ℚ) (⟨20407271,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12821_0_0v (by simp) n12821_0_0t3
private theorem n12821_0_0j5 : SpanFeatureComponent (atomOwner ⟨12821,by decide⟩) 144 (⟨4613,6400,by decide,by decide⟩ : ℚ) (⟨20407271,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12821_0_0v (by simp) n12821_0_0t5
private theorem n12821_0_0j6 : SpanFeatureComponent (atomOwner ⟨12821,by decide⟩) 144 (⟨4613,6400,by decide,by decide⟩ : ℚ) (⟨20407271,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12821_0_0v (fun _ => activeSpan144) n12821_0_0t6
private theorem n12821_0_0j7 : SpanFeatureComponent (atomOwner ⟨12821,by decide⟩) 144 (⟨4613,6400,by decide,by decide⟩ : ℚ) (⟨20407271,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12821_0_0v (by simp) n12821_0_0t7
private theorem n12821_0_0j8 : SpanFeatureComponent (atomOwner ⟨12821,by decide⟩) 144 (⟨4613,6400,by decide,by decide⟩ : ℚ) (⟨20407271,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12821_0_0v (by simp) n12821_0_0t8
private theorem n12821_0_0j9 : SpanFeatureComponent (atomOwner ⟨12821,by decide⟩) 144 (⟨4613,6400,by decide,by decide⟩ : ℚ) (⟨20407271,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12821_0_0v (by simp) n12821_0_0t9
private theorem n12821_0_0j4 : SpanFeatureComponent (atomOwner ⟨12821,by decide⟩) 144 (⟨4613,6400,by decide,by decide⟩ : ℚ) (⟨20407271,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12821_valid endpointValue12822_valid endpointPass12821_4
private theorem n12821_0_0j10 : SpanFeatureComponent (atomOwner ⟨12821,by decide⟩) 144 (⟨4613,6400,by decide,by decide⟩ : ℚ) (⟨20407271,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12821_valid endpointValue12822_valid endpointPass12821_10
theorem atomReplay12821 : Numerics.SpanFeatureBounds (atomOwner ⟨12821,by decide⟩) (atomSpan ⟨12821,by decide⟩) (atomLeft ⟨12821,by decide⟩) (atomRight ⟨12821,by decide⟩) := by
  have hs : atomSpan ⟨12821,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12821,by decide⟩ = (⟨4613,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12821,by decide⟩ = (⟨20407271,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12821_0_0j0
  · exact n12821_0_0j1
  · exact n12821_0_0j2
  · exact n12821_0_0j3
  · exact n12821_0_0j4
  · exact n12821_0_0j5
  · exact n12821_0_0j6
  · exact n12821_0_0j7
  · exact n12821_0_0j8
  · exact n12821_0_0j9
  · exact n12821_0_0j10
private theorem n12822_0_0j0 : SpanFeatureComponent (atomOwner ⟨12822,by decide⟩) 144 (⟨20407271,28311552,by decide,by decide⟩ : ℚ) (⟨63775367,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12822_0_0v (by simp) n12822_0_0t0
private theorem n12822_0_0j1 : SpanFeatureComponent (atomOwner ⟨12822,by decide⟩) 144 (⟨20407271,28311552,by decide,by decide⟩ : ℚ) (⟨63775367,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12822_0_0v (by simp) n12822_0_0t1
private theorem n12822_0_0j2 : SpanFeatureComponent (atomOwner ⟨12822,by decide⟩) 144 (⟨20407271,28311552,by decide,by decide⟩ : ℚ) (⟨63775367,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12822_0_0v (by simp) n12822_0_0t2
private theorem n12822_0_0j3 : SpanFeatureComponent (atomOwner ⟨12822,by decide⟩) 144 (⟨20407271,28311552,by decide,by decide⟩ : ℚ) (⟨63775367,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12822_0_0v (by simp) n12822_0_0t3
private theorem n12822_0_0j5 : SpanFeatureComponent (atomOwner ⟨12822,by decide⟩) 144 (⟨20407271,28311552,by decide,by decide⟩ : ℚ) (⟨63775367,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12822_0_0v (by simp) n12822_0_0t5
private theorem n12822_0_0j6 : SpanFeatureComponent (atomOwner ⟨12822,by decide⟩) 144 (⟨20407271,28311552,by decide,by decide⟩ : ℚ) (⟨63775367,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12822_0_0v (fun _ => activeSpan144) n12822_0_0t6
private theorem n12822_0_0j7 : SpanFeatureComponent (atomOwner ⟨12822,by decide⟩) 144 (⟨20407271,28311552,by decide,by decide⟩ : ℚ) (⟨63775367,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12822_0_0v (by simp) n12822_0_0t7
private theorem n12822_0_0j8 : SpanFeatureComponent (atomOwner ⟨12822,by decide⟩) 144 (⟨20407271,28311552,by decide,by decide⟩ : ℚ) (⟨63775367,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12822_0_0v (by simp) n12822_0_0t8
private theorem n12822_0_0j9 : SpanFeatureComponent (atomOwner ⟨12822,by decide⟩) 144 (⟨20407271,28311552,by decide,by decide⟩ : ℚ) (⟨63775367,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12822_0_0v (by simp) n12822_0_0t9
private theorem n12822_0_0j4 : SpanFeatureComponent (atomOwner ⟨12822,by decide⟩) 144 (⟨20407271,28311552,by decide,by decide⟩ : ℚ) (⟨63775367,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12822_valid endpointValue12823_valid endpointPass12822_4
private theorem n12822_0_0j10 : SpanFeatureComponent (atomOwner ⟨12822,by decide⟩) 144 (⟨20407271,28311552,by decide,by decide⟩ : ℚ) (⟨63775367,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12822_valid endpointValue12823_valid endpointPass12822_10
theorem atomReplay12822 : Numerics.SpanFeatureBounds (atomOwner ⟨12822,by decide⟩) (atomSpan ⟨12822,by decide⟩) (atomLeft ⟨12822,by decide⟩) (atomRight ⟨12822,by decide⟩) := by
  have hs : atomSpan ⟨12822,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12822,by decide⟩ = (⟨20407271,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12822,by decide⟩ = (⟨63775367,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12822_0_0j0
  · exact n12822_0_0j1
  · exact n12822_0_0j2
  · exact n12822_0_0j3
  · exact n12822_0_0j4
  · exact n12822_0_0j5
  · exact n12822_0_0j6
  · exact n12822_0_0j7
  · exact n12822_0_0j8
  · exact n12822_0_0j9
  · exact n12822_0_0j10
private theorem n12823_0_0j0 : SpanFeatureComponent (atomOwner ⟨12823,by decide⟩) 144 (⟨63775367,88473600,by decide,by decide⟩ : ℚ) (⟨18897199,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12823_0_0v (by simp) n12823_0_0t0
private theorem n12823_0_0j1 : SpanFeatureComponent (atomOwner ⟨12823,by decide⟩) 144 (⟨63775367,88473600,by decide,by decide⟩ : ℚ) (⟨18897199,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12823_0_0v (by simp) n12823_0_0t1
private theorem n12823_0_0j2 : SpanFeatureComponent (atomOwner ⟨12823,by decide⟩) 144 (⟨63775367,88473600,by decide,by decide⟩ : ℚ) (⟨18897199,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12823_0_0v (by simp) n12823_0_0t2
private theorem n12823_0_0j3 : SpanFeatureComponent (atomOwner ⟨12823,by decide⟩) 144 (⟨63775367,88473600,by decide,by decide⟩ : ℚ) (⟨18897199,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12823_0_0v (by simp) n12823_0_0t3
private theorem n12823_0_0j5 : SpanFeatureComponent (atomOwner ⟨12823,by decide⟩) 144 (⟨63775367,88473600,by decide,by decide⟩ : ℚ) (⟨18897199,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12823_0_0v (by simp) n12823_0_0t5
private theorem n12823_0_0j6 : SpanFeatureComponent (atomOwner ⟨12823,by decide⟩) 144 (⟨63775367,88473600,by decide,by decide⟩ : ℚ) (⟨18897199,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12823_0_0v (fun _ => activeSpan144) n12823_0_0t6
private theorem n12823_0_0j7 : SpanFeatureComponent (atomOwner ⟨12823,by decide⟩) 144 (⟨63775367,88473600,by decide,by decide⟩ : ℚ) (⟨18897199,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12823_0_0v (by simp) n12823_0_0t7
private theorem n12823_0_0j8 : SpanFeatureComponent (atomOwner ⟨12823,by decide⟩) 144 (⟨63775367,88473600,by decide,by decide⟩ : ℚ) (⟨18897199,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12823_0_0v (by simp) n12823_0_0t8
private theorem n12823_0_0j9 : SpanFeatureComponent (atomOwner ⟨12823,by decide⟩) 144 (⟨63775367,88473600,by decide,by decide⟩ : ℚ) (⟨18897199,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12823_0_0v (by simp) n12823_0_0t9
private theorem n12823_0_0j4 : SpanFeatureComponent (atomOwner ⟨12823,by decide⟩) 144 (⟨63775367,88473600,by decide,by decide⟩ : ℚ) (⟨18897199,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12823_valid endpointValue12824_valid endpointPass12823_4
private theorem n12823_0_0j10 : SpanFeatureComponent (atomOwner ⟨12823,by decide⟩) 144 (⟨63775367,88473600,by decide,by decide⟩ : ℚ) (⟨18897199,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12823_valid endpointValue12824_valid endpointPass12823_10
theorem atomReplay12823 : Numerics.SpanFeatureBounds (atomOwner ⟨12823,by decide⟩) (atomSpan ⟨12823,by decide⟩) (atomLeft ⟨12823,by decide⟩) (atomRight ⟨12823,by decide⟩) := by
  have hs : atomSpan ⟨12823,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12823,by decide⟩ = (⟨63775367,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12823,by decide⟩ = (⟨18897199,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12823_0_0j0
  · exact n12823_0_0j1
  · exact n12823_0_0j2
  · exact n12823_0_0j3
  · exact n12823_0_0j4
  · exact n12823_0_0j5
  · exact n12823_0_0j6
  · exact n12823_0_0j7
  · exact n12823_0_0j8
  · exact n12823_0_0j9
  · exact n12823_0_0j10
private theorem n12824_0_0j0 : SpanFeatureComponent (atomOwner ⟨12824,by decide⟩) 144 (⟨18897199,26214400,by decide,by decide⟩ : ℚ) (⟨1594519,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12824_0_0v (by simp) n12824_0_0t0
private theorem n12824_0_0j1 : SpanFeatureComponent (atomOwner ⟨12824,by decide⟩) 144 (⟨18897199,26214400,by decide,by decide⟩ : ℚ) (⟨1594519,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12824_0_0v (by simp) n12824_0_0t1
private theorem n12824_0_0j2 : SpanFeatureComponent (atomOwner ⟨12824,by decide⟩) 144 (⟨18897199,26214400,by decide,by decide⟩ : ℚ) (⟨1594519,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12824_0_0v (by simp) n12824_0_0t2
private theorem n12824_0_0j3 : SpanFeatureComponent (atomOwner ⟨12824,by decide⟩) 144 (⟨18897199,26214400,by decide,by decide⟩ : ℚ) (⟨1594519,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12824_0_0v (by simp) n12824_0_0t3
private theorem n12824_0_0j5 : SpanFeatureComponent (atomOwner ⟨12824,by decide⟩) 144 (⟨18897199,26214400,by decide,by decide⟩ : ℚ) (⟨1594519,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12824_0_0v (by simp) n12824_0_0t5
private theorem n12824_0_0j6 : SpanFeatureComponent (atomOwner ⟨12824,by decide⟩) 144 (⟨18897199,26214400,by decide,by decide⟩ : ℚ) (⟨1594519,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12824_0_0v (fun _ => activeSpan144) n12824_0_0t6
private theorem n12824_0_0j7 : SpanFeatureComponent (atomOwner ⟨12824,by decide⟩) 144 (⟨18897199,26214400,by decide,by decide⟩ : ℚ) (⟨1594519,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12824_0_0v (by simp) n12824_0_0t7
private theorem n12824_0_0j8 : SpanFeatureComponent (atomOwner ⟨12824,by decide⟩) 144 (⟨18897199,26214400,by decide,by decide⟩ : ℚ) (⟨1594519,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12824_0_0v (by simp) n12824_0_0t8
private theorem n12824_0_0j9 : SpanFeatureComponent (atomOwner ⟨12824,by decide⟩) 144 (⟨18897199,26214400,by decide,by decide⟩ : ℚ) (⟨1594519,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12824_0_0v (by simp) n12824_0_0t9
private theorem n12824_0_0j4 : SpanFeatureComponent (atomOwner ⟨12824,by decide⟩) 144 (⟨18897199,26214400,by decide,by decide⟩ : ℚ) (⟨1594519,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12824_valid endpointValue12825_valid endpointPass12824_4
private theorem n12824_0_0j10 : SpanFeatureComponent (atomOwner ⟨12824,by decide⟩) 144 (⟨18897199,26214400,by decide,by decide⟩ : ℚ) (⟨1594519,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12824_valid endpointValue12825_valid endpointPass12824_10
theorem atomReplay12824 : Numerics.SpanFeatureBounds (atomOwner ⟨12824,by decide⟩) (atomSpan ⟨12824,by decide⟩) (atomLeft ⟨12824,by decide⟩) (atomRight ⟨12824,by decide⟩) := by
  have hs : atomSpan ⟨12824,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12824,by decide⟩ = (⟨18897199,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12824,by decide⟩ = (⟨1594519,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12824_0_0j0
  · exact n12824_0_0j1
  · exact n12824_0_0j2
  · exact n12824_0_0j3
  · exact n12824_0_0j4
  · exact n12824_0_0j5
  · exact n12824_0_0j6
  · exact n12824_0_0j7
  · exact n12824_0_0j8
  · exact n12824_0_0j9
  · exact n12824_0_0j10
private theorem n12825_0_0j0 : SpanFeatureComponent (atomOwner ⟨12825,by decide⟩) 144 (⟨1594519,2211840,by decide,by decide⟩ : ℚ) (⟨510268051,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12825_0_0v (by simp) n12825_0_0t0
private theorem n12825_0_0j1 : SpanFeatureComponent (atomOwner ⟨12825,by decide⟩) 144 (⟨1594519,2211840,by decide,by decide⟩ : ℚ) (⟨510268051,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12825_0_0v (by simp) n12825_0_0t1
private theorem n12825_0_0j2 : SpanFeatureComponent (atomOwner ⟨12825,by decide⟩) 144 (⟨1594519,2211840,by decide,by decide⟩ : ℚ) (⟨510268051,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12825_0_0v (by simp) n12825_0_0t2
private theorem n12825_0_0j3 : SpanFeatureComponent (atomOwner ⟨12825,by decide⟩) 144 (⟨1594519,2211840,by decide,by decide⟩ : ℚ) (⟨510268051,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12825_0_0v (by simp) n12825_0_0t3
private theorem n12825_0_0j5 : SpanFeatureComponent (atomOwner ⟨12825,by decide⟩) 144 (⟨1594519,2211840,by decide,by decide⟩ : ℚ) (⟨510268051,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12825_0_0v (by simp) n12825_0_0t5
private theorem n12825_0_0j6 : SpanFeatureComponent (atomOwner ⟨12825,by decide⟩) 144 (⟨1594519,2211840,by decide,by decide⟩ : ℚ) (⟨510268051,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12825_0_0v (fun _ => activeSpan144) n12825_0_0t6
private theorem n12825_0_0j7 : SpanFeatureComponent (atomOwner ⟨12825,by decide⟩) 144 (⟨1594519,2211840,by decide,by decide⟩ : ℚ) (⟨510268051,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12825_0_0v (by simp) n12825_0_0t7
private theorem n12825_0_0j8 : SpanFeatureComponent (atomOwner ⟨12825,by decide⟩) 144 (⟨1594519,2211840,by decide,by decide⟩ : ℚ) (⟨510268051,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12825_0_0v (by simp) n12825_0_0t8
private theorem n12825_0_0j9 : SpanFeatureComponent (atomOwner ⟨12825,by decide⟩) 144 (⟨1594519,2211840,by decide,by decide⟩ : ℚ) (⟨510268051,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12825_0_0v (by simp) n12825_0_0t9
private theorem n12825_0_0j4 : SpanFeatureComponent (atomOwner ⟨12825,by decide⟩) 144 (⟨1594519,2211840,by decide,by decide⟩ : ℚ) (⟨510268051,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12825_valid endpointValue12826_valid endpointPass12825_4
private theorem n12825_0_0j10 : SpanFeatureComponent (atomOwner ⟨12825,by decide⟩) 144 (⟨1594519,2211840,by decide,by decide⟩ : ℚ) (⟨510268051,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12825_valid endpointValue12826_valid endpointPass12825_10
theorem atomReplay12825 : Numerics.SpanFeatureBounds (atomOwner ⟨12825,by decide⟩) (atomSpan ⟨12825,by decide⟩) (atomLeft ⟨12825,by decide⟩) (atomRight ⟨12825,by decide⟩) := by
  have hs : atomSpan ⟨12825,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12825,by decide⟩ = (⟨1594519,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12825,by decide⟩ = (⟨510268051,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12825_0_0j0
  · exact n12825_0_0j1
  · exact n12825_0_0j2
  · exact n12825_0_0j3
  · exact n12825_0_0j4
  · exact n12825_0_0j5
  · exact n12825_0_0j6
  · exact n12825_0_0j7
  · exact n12825_0_0j8
  · exact n12825_0_0j9
  · exact n12825_0_0j10
private theorem n12826_0_0j0 : SpanFeatureComponent (atomOwner ⟨12826,by decide⟩) 144 (⟨510268051,707788800,by decide,by decide⟩ : ℚ) (⟨472491,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12826_0_0v (by simp) n12826_0_0t0
private theorem n12826_0_0j1 : SpanFeatureComponent (atomOwner ⟨12826,by decide⟩) 144 (⟨510268051,707788800,by decide,by decide⟩ : ℚ) (⟨472491,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12826_0_0v (by simp) n12826_0_0t1
private theorem n12826_0_0j2 : SpanFeatureComponent (atomOwner ⟨12826,by decide⟩) 144 (⟨510268051,707788800,by decide,by decide⟩ : ℚ) (⟨472491,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12826_0_0v (by simp) n12826_0_0t2
private theorem n12826_0_0j3 : SpanFeatureComponent (atomOwner ⟨12826,by decide⟩) 144 (⟨510268051,707788800,by decide,by decide⟩ : ℚ) (⟨472491,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12826_0_0v (by simp) n12826_0_0t3
private theorem n12826_0_0j5 : SpanFeatureComponent (atomOwner ⟨12826,by decide⟩) 144 (⟨510268051,707788800,by decide,by decide⟩ : ℚ) (⟨472491,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12826_0_0v (by simp) n12826_0_0t5
private theorem n12826_0_0j6 : SpanFeatureComponent (atomOwner ⟨12826,by decide⟩) 144 (⟨510268051,707788800,by decide,by decide⟩ : ℚ) (⟨472491,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12826_0_0v (fun _ => activeSpan144) n12826_0_0t6
private theorem n12826_0_0j7 : SpanFeatureComponent (atomOwner ⟨12826,by decide⟩) 144 (⟨510268051,707788800,by decide,by decide⟩ : ℚ) (⟨472491,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12826_0_0v (by simp) n12826_0_0t7
private theorem n12826_0_0j8 : SpanFeatureComponent (atomOwner ⟨12826,by decide⟩) 144 (⟨510268051,707788800,by decide,by decide⟩ : ℚ) (⟨472491,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12826_0_0v (by simp) n12826_0_0t8
private theorem n12826_0_0j9 : SpanFeatureComponent (atomOwner ⟨12826,by decide⟩) 144 (⟨510268051,707788800,by decide,by decide⟩ : ℚ) (⟨472491,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12826_0_0v (by simp) n12826_0_0t9
private theorem n12826_0_0j4 : SpanFeatureComponent (atomOwner ⟨12826,by decide⟩) 144 (⟨510268051,707788800,by decide,by decide⟩ : ℚ) (⟨472491,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12826_valid endpointValue12827_valid endpointPass12826_4
private theorem n12826_0_0j10 : SpanFeatureComponent (atomOwner ⟨12826,by decide⟩) 144 (⟨510268051,707788800,by decide,by decide⟩ : ℚ) (⟨472491,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12826_valid endpointValue12827_valid endpointPass12826_10
theorem atomReplay12826 : Numerics.SpanFeatureBounds (atomOwner ⟨12826,by decide⟩) (atomSpan ⟨12826,by decide⟩) (atomLeft ⟨12826,by decide⟩) (atomRight ⟨12826,by decide⟩) := by
  have hs : atomSpan ⟨12826,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12826,by decide⟩ = (⟨510268051,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12826,by decide⟩ = (⟨472491,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12826_0_0j0
  · exact n12826_0_0j1
  · exact n12826_0_0j2
  · exact n12826_0_0j3
  · exact n12826_0_0j4
  · exact n12826_0_0j5
  · exact n12826_0_0j6
  · exact n12826_0_0j7
  · exact n12826_0_0j8
  · exact n12826_0_0j9
  · exact n12826_0_0j10
private theorem n12827_0_0j0 : SpanFeatureComponent (atomOwner ⟨12827,by decide⟩) 144 (⟨472491,655360,by decide,by decide⟩ : ℚ) (⟨510312761,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12827_0_0v (by simp) n12827_0_0t0
private theorem n12827_0_0j1 : SpanFeatureComponent (atomOwner ⟨12827,by decide⟩) 144 (⟨472491,655360,by decide,by decide⟩ : ℚ) (⟨510312761,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12827_0_0v (by simp) n12827_0_0t1
private theorem n12827_0_0j2 : SpanFeatureComponent (atomOwner ⟨12827,by decide⟩) 144 (⟨472491,655360,by decide,by decide⟩ : ℚ) (⟨510312761,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12827_0_0v (by simp) n12827_0_0t2
private theorem n12827_0_0j3 : SpanFeatureComponent (atomOwner ⟨12827,by decide⟩) 144 (⟨472491,655360,by decide,by decide⟩ : ℚ) (⟨510312761,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12827_0_0v (by simp) n12827_0_0t3
private theorem n12827_0_0j5 : SpanFeatureComponent (atomOwner ⟨12827,by decide⟩) 144 (⟨472491,655360,by decide,by decide⟩ : ℚ) (⟨510312761,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12827_0_0v (by simp) n12827_0_0t5
private theorem n12827_0_0j6 : SpanFeatureComponent (atomOwner ⟨12827,by decide⟩) 144 (⟨472491,655360,by decide,by decide⟩ : ℚ) (⟨510312761,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12827_0_0v (fun _ => activeSpan144) n12827_0_0t6
private theorem n12827_0_0j7 : SpanFeatureComponent (atomOwner ⟨12827,by decide⟩) 144 (⟨472491,655360,by decide,by decide⟩ : ℚ) (⟨510312761,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12827_0_0v (by simp) n12827_0_0t7
private theorem n12827_0_0j8 : SpanFeatureComponent (atomOwner ⟨12827,by decide⟩) 144 (⟨472491,655360,by decide,by decide⟩ : ℚ) (⟨510312761,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12827_0_0v (by simp) n12827_0_0t8
private theorem n12827_0_0j9 : SpanFeatureComponent (atomOwner ⟨12827,by decide⟩) 144 (⟨472491,655360,by decide,by decide⟩ : ℚ) (⟨510312761,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12827_0_0v (by simp) n12827_0_0t9
private theorem n12827_0_0j4 : SpanFeatureComponent (atomOwner ⟨12827,by decide⟩) 144 (⟨472491,655360,by decide,by decide⟩ : ℚ) (⟨510312761,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12827_valid endpointValue12828_valid endpointPass12827_4
private theorem n12827_0_0j10 : SpanFeatureComponent (atomOwner ⟨12827,by decide⟩) 144 (⟨472491,655360,by decide,by decide⟩ : ℚ) (⟨510312761,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12827_valid endpointValue12828_valid endpointPass12827_10
theorem atomReplay12827 : Numerics.SpanFeatureBounds (atomOwner ⟨12827,by decide⟩) (atomSpan ⟨12827,by decide⟩) (atomLeft ⟨12827,by decide⟩) (atomRight ⟨12827,by decide⟩) := by
  have hs : atomSpan ⟨12827,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12827,by decide⟩ = (⟨472491,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12827,by decide⟩ = (⟨510312761,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12827_0_0j0
  · exact n12827_0_0j1
  · exact n12827_0_0j2
  · exact n12827_0_0j3
  · exact n12827_0_0j4
  · exact n12827_0_0j5
  · exact n12827_0_0j6
  · exact n12827_0_0j7
  · exact n12827_0_0j8
  · exact n12827_0_0j9
  · exact n12827_0_0j10
private theorem n12828_0_0j0 : SpanFeatureComponent (atomOwner ⟨12828,by decide⟩) 144 (⟨510312761,707788800,by decide,by decide⟩ : ℚ) (⟨996749,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12828_0_0v (by simp) n12828_0_0t0
private theorem n12828_0_0j1 : SpanFeatureComponent (atomOwner ⟨12828,by decide⟩) 144 (⟨510312761,707788800,by decide,by decide⟩ : ℚ) (⟨996749,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12828_0_0v (by simp) n12828_0_0t1
private theorem n12828_0_0j2 : SpanFeatureComponent (atomOwner ⟨12828,by decide⟩) 144 (⟨510312761,707788800,by decide,by decide⟩ : ℚ) (⟨996749,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12828_0_0v (by simp) n12828_0_0t2
private theorem n12828_0_0j3 : SpanFeatureComponent (atomOwner ⟨12828,by decide⟩) 144 (⟨510312761,707788800,by decide,by decide⟩ : ℚ) (⟨996749,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12828_0_0v (by simp) n12828_0_0t3
private theorem n12828_0_0j5 : SpanFeatureComponent (atomOwner ⟨12828,by decide⟩) 144 (⟨510312761,707788800,by decide,by decide⟩ : ℚ) (⟨996749,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12828_0_0v (by simp) n12828_0_0t5
private theorem n12828_0_0j6 : SpanFeatureComponent (atomOwner ⟨12828,by decide⟩) 144 (⟨510312761,707788800,by decide,by decide⟩ : ℚ) (⟨996749,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12828_0_0v (fun _ => activeSpan144) n12828_0_0t6
private theorem n12828_0_0j7 : SpanFeatureComponent (atomOwner ⟨12828,by decide⟩) 144 (⟨510312761,707788800,by decide,by decide⟩ : ℚ) (⟨996749,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12828_0_0v (by simp) n12828_0_0t7
private theorem n12828_0_0j8 : SpanFeatureComponent (atomOwner ⟨12828,by decide⟩) 144 (⟨510312761,707788800,by decide,by decide⟩ : ℚ) (⟨996749,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12828_0_0v (by simp) n12828_0_0t8
private theorem n12828_0_0j9 : SpanFeatureComponent (atomOwner ⟨12828,by decide⟩) 144 (⟨510312761,707788800,by decide,by decide⟩ : ℚ) (⟨996749,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12828_0_0v (by simp) n12828_0_0t9
private theorem n12828_0_0j4 : SpanFeatureComponent (atomOwner ⟨12828,by decide⟩) 144 (⟨510312761,707788800,by decide,by decide⟩ : ℚ) (⟨996749,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12828_valid endpointValue12829_valid endpointPass12828_4
private theorem n12828_0_0j10 : SpanFeatureComponent (atomOwner ⟨12828,by decide⟩) 144 (⟨510312761,707788800,by decide,by decide⟩ : ℚ) (⟨996749,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12828_valid endpointValue12829_valid endpointPass12828_10
theorem atomReplay12828 : Numerics.SpanFeatureBounds (atomOwner ⟨12828,by decide⟩) (atomSpan ⟨12828,by decide⟩) (atomLeft ⟨12828,by decide⟩) (atomRight ⟨12828,by decide⟩) := by
  have hs : atomSpan ⟨12828,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12828,by decide⟩ = (⟨510312761,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12828,by decide⟩ = (⟨996749,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12828_0_0j0
  · exact n12828_0_0j1
  · exact n12828_0_0j2
  · exact n12828_0_0j3
  · exact n12828_0_0j4
  · exact n12828_0_0j5
  · exact n12828_0_0j6
  · exact n12828_0_0j7
  · exact n12828_0_0j8
  · exact n12828_0_0j9
  · exact n12828_0_0j10
private theorem n12829_0_0j0 : SpanFeatureComponent (atomOwner ⟨12829,by decide⟩) 144 (⟨996749,1382400,by decide,by decide⟩ : ℚ) (⟨3780433,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12829_0_0v (by simp) n12829_0_0t0
private theorem n12829_0_0j1 : SpanFeatureComponent (atomOwner ⟨12829,by decide⟩) 144 (⟨996749,1382400,by decide,by decide⟩ : ℚ) (⟨3780433,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12829_0_0v (by simp) n12829_0_0t1
private theorem n12829_0_0j2 : SpanFeatureComponent (atomOwner ⟨12829,by decide⟩) 144 (⟨996749,1382400,by decide,by decide⟩ : ℚ) (⟨3780433,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12829_0_0v (by simp) n12829_0_0t2
private theorem n12829_0_0j3 : SpanFeatureComponent (atomOwner ⟨12829,by decide⟩) 144 (⟨996749,1382400,by decide,by decide⟩ : ℚ) (⟨3780433,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12829_0_0v (by simp) n12829_0_0t3
private theorem n12829_0_0j5 : SpanFeatureComponent (atomOwner ⟨12829,by decide⟩) 144 (⟨996749,1382400,by decide,by decide⟩ : ℚ) (⟨3780433,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12829_0_0v (by simp) n12829_0_0t5
private theorem n12829_0_0j6 : SpanFeatureComponent (atomOwner ⟨12829,by decide⟩) 144 (⟨996749,1382400,by decide,by decide⟩ : ℚ) (⟨3780433,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12829_0_0v (fun _ => activeSpan144) n12829_0_0t6
private theorem n12829_0_0j7 : SpanFeatureComponent (atomOwner ⟨12829,by decide⟩) 144 (⟨996749,1382400,by decide,by decide⟩ : ℚ) (⟨3780433,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12829_0_0v (by simp) n12829_0_0t7
private theorem n12829_0_0j8 : SpanFeatureComponent (atomOwner ⟨12829,by decide⟩) 144 (⟨996749,1382400,by decide,by decide⟩ : ℚ) (⟨3780433,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12829_0_0v (by simp) n12829_0_0t8
private theorem n12829_0_0j9 : SpanFeatureComponent (atomOwner ⟨12829,by decide⟩) 144 (⟨996749,1382400,by decide,by decide⟩ : ℚ) (⟨3780433,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12829_0_0v (by simp) n12829_0_0t9
private theorem n12829_0_0j4 : SpanFeatureComponent (atomOwner ⟨12829,by decide⟩) 144 (⟨996749,1382400,by decide,by decide⟩ : ℚ) (⟨3780433,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12829_valid endpointValue12830_valid endpointPass12829_4
private theorem n12829_0_0j10 : SpanFeatureComponent (atomOwner ⟨12829,by decide⟩) 144 (⟨996749,1382400,by decide,by decide⟩ : ℚ) (⟨3780433,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12829_valid endpointValue12830_valid endpointPass12829_10
theorem atomReplay12829 : Numerics.SpanFeatureBounds (atomOwner ⟨12829,by decide⟩) (atomSpan ⟨12829,by decide⟩) (atomLeft ⟨12829,by decide⟩) (atomRight ⟨12829,by decide⟩) := by
  have hs : atomSpan ⟨12829,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12829,by decide⟩ = (⟨996749,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12829,by decide⟩ = (⟨3780433,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12829_0_0j0
  · exact n12829_0_0j1
  · exact n12829_0_0j2
  · exact n12829_0_0j3
  · exact n12829_0_0j4
  · exact n12829_0_0j5
  · exact n12829_0_0j6
  · exact n12829_0_0j7
  · exact n12829_0_0j8
  · exact n12829_0_0j9
  · exact n12829_0_0j10
private theorem n12830_0_0j0 : SpanFeatureComponent (atomOwner ⟨12830,by decide⟩) 144 (⟨3780433,5242880,by decide,by decide⟩ : ℚ) (⟨63797707,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12830_0_0v (by simp) n12830_0_0t0
private theorem n12830_0_0j1 : SpanFeatureComponent (atomOwner ⟨12830,by decide⟩) 144 (⟨3780433,5242880,by decide,by decide⟩ : ℚ) (⟨63797707,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12830_0_0v (by simp) n12830_0_0t1
private theorem n12830_0_0j2 : SpanFeatureComponent (atomOwner ⟨12830,by decide⟩) 144 (⟨3780433,5242880,by decide,by decide⟩ : ℚ) (⟨63797707,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12830_0_0v (by simp) n12830_0_0t2
private theorem n12830_0_0j3 : SpanFeatureComponent (atomOwner ⟨12830,by decide⟩) 144 (⟨3780433,5242880,by decide,by decide⟩ : ℚ) (⟨63797707,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12830_0_0v (by simp) n12830_0_0t3
private theorem n12830_0_0j5 : SpanFeatureComponent (atomOwner ⟨12830,by decide⟩) 144 (⟨3780433,5242880,by decide,by decide⟩ : ℚ) (⟨63797707,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12830_0_0v (by simp) n12830_0_0t5
private theorem n12830_0_0j6 : SpanFeatureComponent (atomOwner ⟨12830,by decide⟩) 144 (⟨3780433,5242880,by decide,by decide⟩ : ℚ) (⟨63797707,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12830_0_0v (fun _ => activeSpan144) n12830_0_0t6
private theorem n12830_0_0j7 : SpanFeatureComponent (atomOwner ⟨12830,by decide⟩) 144 (⟨3780433,5242880,by decide,by decide⟩ : ℚ) (⟨63797707,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12830_0_0v (by simp) n12830_0_0t7
private theorem n12830_0_0j8 : SpanFeatureComponent (atomOwner ⟨12830,by decide⟩) 144 (⟨3780433,5242880,by decide,by decide⟩ : ℚ) (⟨63797707,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12830_0_0v (by simp) n12830_0_0t8
private theorem n12830_0_0j9 : SpanFeatureComponent (atomOwner ⟨12830,by decide⟩) 144 (⟨3780433,5242880,by decide,by decide⟩ : ℚ) (⟨63797707,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12830_0_0v (by simp) n12830_0_0t9
private theorem n12830_0_0j4 : SpanFeatureComponent (atomOwner ⟨12830,by decide⟩) 144 (⟨3780433,5242880,by decide,by decide⟩ : ℚ) (⟨63797707,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12830_valid endpointValue12831_valid endpointPass12830_4
private theorem n12830_0_0j10 : SpanFeatureComponent (atomOwner ⟨12830,by decide⟩) 144 (⟨3780433,5242880,by decide,by decide⟩ : ℚ) (⟨63797707,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12830_valid endpointValue12831_valid endpointPass12830_10
theorem atomReplay12830 : Numerics.SpanFeatureBounds (atomOwner ⟨12830,by decide⟩) (atomSpan ⟨12830,by decide⟩) (atomLeft ⟨12830,by decide⟩) (atomRight ⟨12830,by decide⟩) := by
  have hs : atomSpan ⟨12830,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12830,by decide⟩ = (⟨3780433,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12830,by decide⟩ = (⟨63797707,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12830_0_0j0
  · exact n12830_0_0j1
  · exact n12830_0_0j2
  · exact n12830_0_0j3
  · exact n12830_0_0j4
  · exact n12830_0_0j5
  · exact n12830_0_0j6
  · exact n12830_0_0j7
  · exact n12830_0_0j8
  · exact n12830_0_0j9
  · exact n12830_0_0j10
private theorem n12831_0_0j0 : SpanFeatureComponent (atomOwner ⟨12831,by decide⟩) 144 (⟨63797707,88473600,by decide,by decide⟩ : ℚ) (⟨102081017,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12831_0_0v (by simp) n12831_0_0t0
private theorem n12831_0_0j1 : SpanFeatureComponent (atomOwner ⟨12831,by decide⟩) 144 (⟨63797707,88473600,by decide,by decide⟩ : ℚ) (⟨102081017,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12831_0_0v (by simp) n12831_0_0t1
private theorem n12831_0_0j2 : SpanFeatureComponent (atomOwner ⟨12831,by decide⟩) 144 (⟨63797707,88473600,by decide,by decide⟩ : ℚ) (⟨102081017,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12831_0_0v (by simp) n12831_0_0t2
private theorem n12831_0_0j3 : SpanFeatureComponent (atomOwner ⟨12831,by decide⟩) 144 (⟨63797707,88473600,by decide,by decide⟩ : ℚ) (⟨102081017,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12831_0_0v (by simp) n12831_0_0t3
private theorem n12831_0_0j5 : SpanFeatureComponent (atomOwner ⟨12831,by decide⟩) 144 (⟨63797707,88473600,by decide,by decide⟩ : ℚ) (⟨102081017,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12831_0_0v (by simp) n12831_0_0t5
private theorem n12831_0_0j6 : SpanFeatureComponent (atomOwner ⟨12831,by decide⟩) 144 (⟨63797707,88473600,by decide,by decide⟩ : ℚ) (⟨102081017,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12831_0_0v (fun _ => activeSpan144) n12831_0_0t6
private theorem n12831_0_0j7 : SpanFeatureComponent (atomOwner ⟨12831,by decide⟩) 144 (⟨63797707,88473600,by decide,by decide⟩ : ℚ) (⟨102081017,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12831_0_0v (by simp) n12831_0_0t7
private theorem n12831_0_0j8 : SpanFeatureComponent (atomOwner ⟨12831,by decide⟩) 144 (⟨63797707,88473600,by decide,by decide⟩ : ℚ) (⟨102081017,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12831_0_0v (by simp) n12831_0_0t8
private theorem n12831_0_0j9 : SpanFeatureComponent (atomOwner ⟨12831,by decide⟩) 144 (⟨63797707,88473600,by decide,by decide⟩ : ℚ) (⟨102081017,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12831_0_0v (by simp) n12831_0_0t9
private theorem n12831_0_0j4 : SpanFeatureComponent (atomOwner ⟨12831,by decide⟩) 144 (⟨63797707,88473600,by decide,by decide⟩ : ℚ) (⟨102081017,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12831_valid endpointValue12832_valid endpointPass12831_4
private theorem n12831_0_0j10 : SpanFeatureComponent (atomOwner ⟨12831,by decide⟩) 144 (⟨63797707,88473600,by decide,by decide⟩ : ℚ) (⟨102081017,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12831_valid endpointValue12832_valid endpointPass12831_10
theorem atomReplay12831 : Numerics.SpanFeatureBounds (atomOwner ⟨12831,by decide⟩) (atomSpan ⟨12831,by decide⟩) (atomLeft ⟨12831,by decide⟩) (atomRight ⟨12831,by decide⟩) := by
  have hs : atomSpan ⟨12831,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12831,by decide⟩ = (⟨63797707,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12831,by decide⟩ = (⟨102081017,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12831_0_0j0
  · exact n12831_0_0j1
  · exact n12831_0_0j2
  · exact n12831_0_0j3
  · exact n12831_0_0j4
  · exact n12831_0_0j5
  · exact n12831_0_0j6
  · exact n12831_0_0j7
  · exact n12831_0_0j8
  · exact n12831_0_0j9
  · exact n12831_0_0j10

theorem replayPart400 : CoversIndices AtomReplayed 12800 12832 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12800 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12800
  · intro h
    exact atomReplay12801
  · intro h
    exact atomReplay12802
  · intro h
    exact atomReplay12803
  · intro h
    exact atomReplay12804
  · intro h
    exact atomReplay12805
  · intro h
    exact atomReplay12806
  · intro h
    exact atomReplay12807
  · intro h
    exact atomReplay12808
  · intro h
    exact atomReplay12809
  · intro h
    exact atomReplay12810
  · intro h
    exact atomReplay12811
  · intro h
    exact atomReplay12812
  · intro h
    exact atomReplay12813
  · intro h
    exact atomReplay12814
  · intro h
    exact atomReplay12815
  · intro h
    exact atomReplay12816
  · intro h
    exact atomReplay12817
  · intro h
    exact atomReplay12818
  · intro h
    exact atomReplay12819
  · intro h
    exact atomReplay12820
  · intro h
    exact atomReplay12821
  · intro h
    exact atomReplay12822
  · intro h
    exact atomReplay12823
  · intro h
    exact atomReplay12824
  · intro h
    exact atomReplay12825
  · intro h
    exact atomReplay12826
  · intro h
    exact atomReplay12827
  · intro h
    exact atomReplay12828
  · intro h
    exact atomReplay12829
  · intro h
    exact atomReplay12830
  · intro h
    exact atomReplay12831
end Frankl.CertificateFeature
