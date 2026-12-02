import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part386
import Frankl.CertificateFeatureReplay.Part384
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12352_0_0j0 : SpanFeatureComponent (atomOwner ⟨12352,by decide⟩) 141 (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12352_0_0v (by simp) n12352_0_0t0
private theorem n12352_0_0j1 : SpanFeatureComponent (atomOwner ⟨12352,by decide⟩) 141 (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12352_0_0v (by simp) n12352_0_0t1
private theorem n12352_0_0j2 : SpanFeatureComponent (atomOwner ⟨12352,by decide⟩) 141 (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12352_0_0v (by simp) n12352_0_0t2
private theorem n12352_0_0j3 : SpanFeatureComponent (atomOwner ⟨12352,by decide⟩) 141 (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12352_0_0v (by simp) n12352_0_0t3
private theorem n12352_0_0j5 : SpanFeatureComponent (atomOwner ⟨12352,by decide⟩) 141 (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12352_0_0v (by simp) n12352_0_0t5
private theorem n12352_0_0j6 : SpanFeatureComponent (atomOwner ⟨12352,by decide⟩) 141 (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12352_0_0v (fun _ => activeSpan141) n12352_0_0t6
private theorem n12352_0_0j7 : SpanFeatureComponent (atomOwner ⟨12352,by decide⟩) 141 (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12352_0_0v (by simp) n12352_0_0t7
private theorem n12352_0_0j8 : SpanFeatureComponent (atomOwner ⟨12352,by decide⟩) 141 (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12352_0_0v (by simp) n12352_0_0t8
private theorem n12352_0_0j9 : SpanFeatureComponent (atomOwner ⟨12352,by decide⟩) 141 (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12352_0_0v (by simp) n12352_0_0t9
private theorem n12352_0_0j4 : SpanFeatureComponent (atomOwner ⟨12352,by decide⟩) 141 (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12352_valid endpointValue12353_valid endpointPass12352_4
private theorem n12352_0_0j10 : SpanFeatureComponent (atomOwner ⟨12352,by decide⟩) 141 (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12352_valid endpointValue12353_valid endpointPass12352_10
theorem atomReplay12352 : Numerics.SpanFeatureBounds (atomOwner ⟨12352,by decide⟩) (atomSpan ⟨12352,by decide⟩) (atomLeft ⟨12352,by decide⟩) (atomRight ⟨12352,by decide⟩) := by
  have hs : atomSpan ⟨12352,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12352,by decide⟩ = (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12352,by decide⟩ = (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12352_0_0j0
  · exact n12352_0_0j1
  · exact n12352_0_0j2
  · exact n12352_0_0j3
  · exact n12352_0_0j4
  · exact n12352_0_0j5
  · exact n12352_0_0j6
  · exact n12352_0_0j7
  · exact n12352_0_0j8
  · exact n12352_0_0j9
  · exact n12352_0_0j10
private theorem n12353_0_0j0 : SpanFeatureComponent (atomOwner ⟨12353,by decide⟩) 141 (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12353_0_0v (by simp) n12353_0_0t0
private theorem n12353_0_0j1 : SpanFeatureComponent (atomOwner ⟨12353,by decide⟩) 141 (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12353_0_0v (by simp) n12353_0_0t1
private theorem n12353_0_0j2 : SpanFeatureComponent (atomOwner ⟨12353,by decide⟩) 141 (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12353_0_0v (by simp) n12353_0_0t2
private theorem n12353_0_0j3 : SpanFeatureComponent (atomOwner ⟨12353,by decide⟩) 141 (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12353_0_0v (by simp) n12353_0_0t3
private theorem n12353_0_0j5 : SpanFeatureComponent (atomOwner ⟨12353,by decide⟩) 141 (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12353_0_0v (by simp) n12353_0_0t5
private theorem n12353_0_0j6 : SpanFeatureComponent (atomOwner ⟨12353,by decide⟩) 141 (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12353_0_0v (fun _ => activeSpan141) n12353_0_0t6
private theorem n12353_0_0j7 : SpanFeatureComponent (atomOwner ⟨12353,by decide⟩) 141 (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12353_0_0v (by simp) n12353_0_0t7
private theorem n12353_0_0j8 : SpanFeatureComponent (atomOwner ⟨12353,by decide⟩) 141 (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12353_0_0v (by simp) n12353_0_0t8
private theorem n12353_0_0j9 : SpanFeatureComponent (atomOwner ⟨12353,by decide⟩) 141 (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12353_0_0v (by simp) n12353_0_0t9
private theorem n12353_0_0j4 : SpanFeatureComponent (atomOwner ⟨12353,by decide⟩) 141 (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12353_valid endpointValue12354_valid endpointPass12353_4
private theorem n12353_0_0j10 : SpanFeatureComponent (atomOwner ⟨12353,by decide⟩) 141 (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12353_valid endpointValue12354_valid endpointPass12353_10
theorem atomReplay12353 : Numerics.SpanFeatureBounds (atomOwner ⟨12353,by decide⟩) (atomSpan ⟨12353,by decide⟩) (atomLeft ⟨12353,by decide⟩) (atomRight ⟨12353,by decide⟩) := by
  have hs : atomSpan ⟨12353,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12353,by decide⟩ = (⟨3996774307,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12353,by decide⟩ = (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12353_0_0j0
  · exact n12353_0_0j1
  · exact n12353_0_0j2
  · exact n12353_0_0j3
  · exact n12353_0_0j4
  · exact n12353_0_0j5
  · exact n12353_0_0j6
  · exact n12353_0_0j7
  · exact n12353_0_0j8
  · exact n12353_0_0j9
  · exact n12353_0_0j10
private theorem n12354_0_0j0 : SpanFeatureComponent (atomOwner ⟨12354,by decide⟩) 141 (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) (⟨18503983,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12354_0_0v (by simp) n12354_0_0t0
private theorem n12354_0_0j1 : SpanFeatureComponent (atomOwner ⟨12354,by decide⟩) 141 (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) (⟨18503983,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12354_0_0v (by simp) n12354_0_0t1
private theorem n12354_0_0j2 : SpanFeatureComponent (atomOwner ⟨12354,by decide⟩) 141 (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) (⟨18503983,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12354_0_0v (by simp) n12354_0_0t2
private theorem n12354_0_0j3 : SpanFeatureComponent (atomOwner ⟨12354,by decide⟩) 141 (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) (⟨18503983,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12354_0_0v (by simp) n12354_0_0t3
private theorem n12354_0_0j5 : SpanFeatureComponent (atomOwner ⟨12354,by decide⟩) 141 (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) (⟨18503983,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12354_0_0v (by simp) n12354_0_0t5
private theorem n12354_0_0j6 : SpanFeatureComponent (atomOwner ⟨12354,by decide⟩) 141 (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) (⟨18503983,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12354_0_0v (fun _ => activeSpan141) n12354_0_0t6
private theorem n12354_0_0j7 : SpanFeatureComponent (atomOwner ⟨12354,by decide⟩) 141 (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) (⟨18503983,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12354_0_0v (by simp) n12354_0_0t7
private theorem n12354_0_0j8 : SpanFeatureComponent (atomOwner ⟨12354,by decide⟩) 141 (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) (⟨18503983,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12354_0_0v (by simp) n12354_0_0t8
private theorem n12354_0_0j9 : SpanFeatureComponent (atomOwner ⟨12354,by decide⟩) 141 (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) (⟨18503983,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12354_0_0v (by simp) n12354_0_0t9
private theorem n12354_0_0j4 : SpanFeatureComponent (atomOwner ⟨12354,by decide⟩) 141 (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) (⟨18503983,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12354_valid endpointValue12355_valid endpointPass12354_4
private theorem n12354_0_0j10 : SpanFeatureComponent (atomOwner ⟨12354,by decide⟩) 141 (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) (⟨18503983,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12354_valid endpointValue12355_valid endpointPass12354_10
theorem atomReplay12354 : Numerics.SpanFeatureBounds (atomOwner ⟨12354,by decide⟩) (atomSpan ⟨12354,by decide⟩) (atomLeft ⟨12354,by decide⟩) (atomRight ⟨12354,by decide⟩) := by
  have hs : atomSpan ⟨12354,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12354,by decide⟩ = (⟨31974537997,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12354,by decide⟩ = (⟨18503983,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12354_0_0j0
  · exact n12354_0_0j1
  · exact n12354_0_0j2
  · exact n12354_0_0j3
  · exact n12354_0_0j4
  · exact n12354_0_0j5
  · exact n12354_0_0j6
  · exact n12354_0_0j7
  · exact n12354_0_0j8
  · exact n12354_0_0j9
  · exact n12354_0_0j10
private theorem n12355_0_0j0 : SpanFeatureComponent (atomOwner ⟨12355,by decide⟩) 141 (⟨18503983,26214400,by decide,by decide⟩ : ℚ) (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12355_0_0v (by simp) n12355_0_0t0
private theorem n12355_0_0j1 : SpanFeatureComponent (atomOwner ⟨12355,by decide⟩) 141 (⟨18503983,26214400,by decide,by decide⟩ : ℚ) (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12355_0_0v (by simp) n12355_0_0t1
private theorem n12355_0_0j2 : SpanFeatureComponent (atomOwner ⟨12355,by decide⟩) 141 (⟨18503983,26214400,by decide,by decide⟩ : ℚ) (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12355_0_0v (by simp) n12355_0_0t2
private theorem n12355_0_0j3 : SpanFeatureComponent (atomOwner ⟨12355,by decide⟩) 141 (⟨18503983,26214400,by decide,by decide⟩ : ℚ) (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12355_0_0v (by simp) n12355_0_0t3
private theorem n12355_0_0j5 : SpanFeatureComponent (atomOwner ⟨12355,by decide⟩) 141 (⟨18503983,26214400,by decide,by decide⟩ : ℚ) (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12355_0_0v (by simp) n12355_0_0t5
private theorem n12355_0_0j6 : SpanFeatureComponent (atomOwner ⟨12355,by decide⟩) 141 (⟨18503983,26214400,by decide,by decide⟩ : ℚ) (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12355_0_0v (fun _ => activeSpan141) n12355_0_0t6
private theorem n12355_0_0j7 : SpanFeatureComponent (atomOwner ⟨12355,by decide⟩) 141 (⟨18503983,26214400,by decide,by decide⟩ : ℚ) (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12355_0_0v (by simp) n12355_0_0t7
private theorem n12355_0_0j8 : SpanFeatureComponent (atomOwner ⟨12355,by decide⟩) 141 (⟨18503983,26214400,by decide,by decide⟩ : ℚ) (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12355_0_0v (by simp) n12355_0_0t8
private theorem n12355_0_0j9 : SpanFeatureComponent (atomOwner ⟨12355,by decide⟩) 141 (⟨18503983,26214400,by decide,by decide⟩ : ℚ) (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12355_0_0v (by simp) n12355_0_0t9
private theorem n12355_0_0j4 : SpanFeatureComponent (atomOwner ⟨12355,by decide⟩) 141 (⟨18503983,26214400,by decide,by decide⟩ : ℚ) (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12355_valid endpointValue12356_valid endpointPass12355_4
private theorem n12355_0_0j10 : SpanFeatureComponent (atomOwner ⟨12355,by decide⟩) 141 (⟨18503983,26214400,by decide,by decide⟩ : ℚ) (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12355_valid endpointValue12356_valid endpointPass12355_10
theorem atomReplay12355 : Numerics.SpanFeatureBounds (atomOwner ⟨12355,by decide⟩) (atomSpan ⟨12355,by decide⟩) (atomLeft ⟨12355,by decide⟩) (atomRight ⟨12355,by decide⟩) := by
  have hs : atomSpan ⟨12355,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12355,by decide⟩ = (⟨18503983,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12355,by decide⟩ = (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12355_0_0j0
  · exact n12355_0_0j1
  · exact n12355_0_0j2
  · exact n12355_0_0j3
  · exact n12355_0_0j4
  · exact n12355_0_0j5
  · exact n12355_0_0j6
  · exact n12355_0_0j7
  · exact n12355_0_0j8
  · exact n12355_0_0j9
  · exact n12355_0_0j10
private theorem n12356_0_0j0 : SpanFeatureComponent (atomOwner ⟨12356,by decide⟩) 141 (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12356_0_0v (by simp) n12356_0_0t0
private theorem n12356_0_0j1 : SpanFeatureComponent (atomOwner ⟨12356,by decide⟩) 141 (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12356_0_0v (by simp) n12356_0_0t1
private theorem n12356_0_0j2 : SpanFeatureComponent (atomOwner ⟨12356,by decide⟩) 141 (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12356_0_0v (by simp) n12356_0_0t2
private theorem n12356_0_0j3 : SpanFeatureComponent (atomOwner ⟨12356,by decide⟩) 141 (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12356_0_0v (by simp) n12356_0_0t3
private theorem n12356_0_0j5 : SpanFeatureComponent (atomOwner ⟨12356,by decide⟩) 141 (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12356_0_0v (by simp) n12356_0_0t5
private theorem n12356_0_0j6 : SpanFeatureComponent (atomOwner ⟨12356,by decide⟩) 141 (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12356_0_0v (fun _ => activeSpan141) n12356_0_0t6
private theorem n12356_0_0j7 : SpanFeatureComponent (atomOwner ⟨12356,by decide⟩) 141 (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12356_0_0v (by simp) n12356_0_0t7
private theorem n12356_0_0j8 : SpanFeatureComponent (atomOwner ⟨12356,by decide⟩) 141 (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12356_0_0v (by simp) n12356_0_0t8
private theorem n12356_0_0j9 : SpanFeatureComponent (atomOwner ⟨12356,by decide⟩) 141 (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12356_0_0v (by simp) n12356_0_0t9
private theorem n12356_0_0j4 : SpanFeatureComponent (atomOwner ⟨12356,by decide⟩) 141 (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12356_valid endpointValue12357_valid endpointPass12356_4
private theorem n12356_0_0j10 : SpanFeatureComponent (atomOwner ⟨12356,by decide⟩) 141 (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12356_valid endpointValue12357_valid endpointPass12356_10
theorem atomReplay12356 : Numerics.SpanFeatureBounds (atomOwner ⟨12356,by decide⟩) (atomSpan ⟨12356,by decide⟩) (atomLeft ⟨12356,by decide⟩) (atomRight ⟨12356,by decide⟩) := by
  have hs : atomSpan ⟨12356,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12356,by decide⟩ = (⟨31975228331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12356,by decide⟩ = (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12356_0_0j0
  · exact n12356_0_0j1
  · exact n12356_0_0j2
  · exact n12356_0_0j3
  · exact n12356_0_0j4
  · exact n12356_0_0j5
  · exact n12356_0_0j6
  · exact n12356_0_0j7
  · exact n12356_0_0j8
  · exact n12356_0_0j9
  · exact n12356_0_0j10
private theorem n12357_0_0j0 : SpanFeatureComponent (atomOwner ⟨12357,by decide⟩) 141 (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12357_0_0v (by simp) n12357_0_0t0
private theorem n12357_0_0j1 : SpanFeatureComponent (atomOwner ⟨12357,by decide⟩) 141 (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12357_0_0v (by simp) n12357_0_0t1
private theorem n12357_0_0j2 : SpanFeatureComponent (atomOwner ⟨12357,by decide⟩) 141 (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12357_0_0v (by simp) n12357_0_0t2
private theorem n12357_0_0j3 : SpanFeatureComponent (atomOwner ⟨12357,by decide⟩) 141 (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12357_0_0v (by simp) n12357_0_0t3
private theorem n12357_0_0j5 : SpanFeatureComponent (atomOwner ⟨12357,by decide⟩) 141 (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12357_0_0v (by simp) n12357_0_0t5
private theorem n12357_0_0j6 : SpanFeatureComponent (atomOwner ⟨12357,by decide⟩) 141 (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12357_0_0v (fun _ => activeSpan141) n12357_0_0t6
private theorem n12357_0_0j7 : SpanFeatureComponent (atomOwner ⟨12357,by decide⟩) 141 (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12357_0_0v (by simp) n12357_0_0t7
private theorem n12357_0_0j8 : SpanFeatureComponent (atomOwner ⟨12357,by decide⟩) 141 (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12357_0_0v (by simp) n12357_0_0t8
private theorem n12357_0_0j9 : SpanFeatureComponent (atomOwner ⟨12357,by decide⟩) 141 (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12357_0_0v (by simp) n12357_0_0t9
private theorem n12357_0_0j4 : SpanFeatureComponent (atomOwner ⟨12357,by decide⟩) 141 (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12357_valid endpointValue12358_valid endpointPass12357_4
private theorem n12357_0_0j10 : SpanFeatureComponent (atomOwner ⟨12357,by decide⟩) 141 (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12357_valid endpointValue12358_valid endpointPass12357_10
theorem atomReplay12357 : Numerics.SpanFeatureBounds (atomOwner ⟨12357,by decide⟩) (atomSpan ⟨12357,by decide⟩) (atomLeft ⟨12357,by decide⟩) (atomRight ⟨12357,by decide⟩) := by
  have hs : atomSpan ⟨12357,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12357,by decide⟩ = (⟨3996946889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12357,by decide⟩ = (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12357_0_0j0
  · exact n12357_0_0j1
  · exact n12357_0_0j2
  · exact n12357_0_0j3
  · exact n12357_0_0j4
  · exact n12357_0_0j5
  · exact n12357_0_0j6
  · exact n12357_0_0j7
  · exact n12357_0_0j8
  · exact n12357_0_0j9
  · exact n12357_0_0j10
private theorem n12358_0_0j0 : SpanFeatureComponent (atomOwner ⟨12358,by decide⟩) 141 (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) (⟨7806707,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12358_0_0v (by simp) n12358_0_0t0
private theorem n12358_0_0j1 : SpanFeatureComponent (atomOwner ⟨12358,by decide⟩) 141 (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) (⟨7806707,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12358_0_0v (by simp) n12358_0_0t1
private theorem n12358_0_0j2 : SpanFeatureComponent (atomOwner ⟨12358,by decide⟩) 141 (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) (⟨7806707,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12358_0_0v (by simp) n12358_0_0t2
private theorem n12358_0_0j3 : SpanFeatureComponent (atomOwner ⟨12358,by decide⟩) 141 (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) (⟨7806707,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12358_0_0v (by simp) n12358_0_0t3
private theorem n12358_0_0j5 : SpanFeatureComponent (atomOwner ⟨12358,by decide⟩) 141 (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) (⟨7806707,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12358_0_0v (by simp) n12358_0_0t5
private theorem n12358_0_0j6 : SpanFeatureComponent (atomOwner ⟨12358,by decide⟩) 141 (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) (⟨7806707,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12358_0_0v (fun _ => activeSpan141) n12358_0_0t6
private theorem n12358_0_0j7 : SpanFeatureComponent (atomOwner ⟨12358,by decide⟩) 141 (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) (⟨7806707,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12358_0_0v (by simp) n12358_0_0t7
private theorem n12358_0_0j8 : SpanFeatureComponent (atomOwner ⟨12358,by decide⟩) 141 (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) (⟨7806707,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12358_0_0v (by simp) n12358_0_0t8
private theorem n12358_0_0j9 : SpanFeatureComponent (atomOwner ⟨12358,by decide⟩) 141 (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) (⟨7806707,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12358_0_0v (by simp) n12358_0_0t9
private theorem n12358_0_0j4 : SpanFeatureComponent (atomOwner ⟨12358,by decide⟩) 141 (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) (⟨7806707,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12358_valid endpointValue12359_valid endpointPass12358_4
private theorem n12358_0_0j10 : SpanFeatureComponent (atomOwner ⟨12358,by decide⟩) 141 (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) (⟨7806707,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12358_valid endpointValue12359_valid endpointPass12358_10
theorem atomReplay12358 : Numerics.SpanFeatureBounds (atomOwner ⟨12358,by decide⟩) (atomSpan ⟨12358,by decide⟩) (atomLeft ⟨12358,by decide⟩) (atomRight ⟨12358,by decide⟩) := by
  have hs : atomSpan ⟨12358,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12358,by decide⟩ = (⟨1184293443,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12358,by decide⟩ = (⟨7806707,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12358_0_0j0
  · exact n12358_0_0j1
  · exact n12358_0_0j2
  · exact n12358_0_0j3
  · exact n12358_0_0j4
  · exact n12358_0_0j5
  · exact n12358_0_0j6
  · exact n12358_0_0j7
  · exact n12358_0_0j8
  · exact n12358_0_0j9
  · exact n12358_0_0j10
private theorem n12359_0_0j0 : SpanFeatureComponent (atomOwner ⟨12359,by decide⟩) 141 (⟨7806707,11059200,by decide,by decide⟩ : ℚ) (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12359_0_0v (by simp) n12359_0_0t0
private theorem n12359_0_0j1 : SpanFeatureComponent (atomOwner ⟨12359,by decide⟩) 141 (⟨7806707,11059200,by decide,by decide⟩ : ℚ) (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12359_0_0v (by simp) n12359_0_0t1
private theorem n12359_0_0j2 : SpanFeatureComponent (atomOwner ⟨12359,by decide⟩) 141 (⟨7806707,11059200,by decide,by decide⟩ : ℚ) (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12359_0_0v (by simp) n12359_0_0t2
private theorem n12359_0_0j3 : SpanFeatureComponent (atomOwner ⟨12359,by decide⟩) 141 (⟨7806707,11059200,by decide,by decide⟩ : ℚ) (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12359_0_0v (by simp) n12359_0_0t3
private theorem n12359_0_0j5 : SpanFeatureComponent (atomOwner ⟨12359,by decide⟩) 141 (⟨7806707,11059200,by decide,by decide⟩ : ℚ) (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12359_0_0v (by simp) n12359_0_0t5
private theorem n12359_0_0j6 : SpanFeatureComponent (atomOwner ⟨12359,by decide⟩) 141 (⟨7806707,11059200,by decide,by decide⟩ : ℚ) (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12359_0_0v (fun _ => activeSpan141) n12359_0_0t6
private theorem n12359_0_0j7 : SpanFeatureComponent (atomOwner ⟨12359,by decide⟩) 141 (⟨7806707,11059200,by decide,by decide⟩ : ℚ) (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12359_0_0v (by simp) n12359_0_0t7
private theorem n12359_0_0j8 : SpanFeatureComponent (atomOwner ⟨12359,by decide⟩) 141 (⟨7806707,11059200,by decide,by decide⟩ : ℚ) (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12359_0_0v (by simp) n12359_0_0t8
private theorem n12359_0_0j9 : SpanFeatureComponent (atomOwner ⟨12359,by decide⟩) 141 (⟨7806707,11059200,by decide,by decide⟩ : ℚ) (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12359_0_0v (by simp) n12359_0_0t9
private theorem n12359_0_0j4 : SpanFeatureComponent (atomOwner ⟨12359,by decide⟩) 141 (⟨7806707,11059200,by decide,by decide⟩ : ℚ) (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12359_valid endpointValue12360_valid endpointPass12359_4
private theorem n12359_0_0j10 : SpanFeatureComponent (atomOwner ⟨12359,by decide⟩) 141 (⟨7806707,11059200,by decide,by decide⟩ : ℚ) (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12359_valid endpointValue12360_valid endpointPass12359_10
theorem atomReplay12359 : Numerics.SpanFeatureBounds (atomOwner ⟨12359,by decide⟩) (atomSpan ⟨12359,by decide⟩) (atomLeft ⟨12359,by decide⟩) (atomRight ⟨12359,by decide⟩) := by
  have hs : atomSpan ⟨12359,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12359,by decide⟩ = (⟨7806707,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12359,by decide⟩ = (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12359_0_0j0
  · exact n12359_0_0j1
  · exact n12359_0_0j2
  · exact n12359_0_0j3
  · exact n12359_0_0j4
  · exact n12359_0_0j5
  · exact n12359_0_0j6
  · exact n12359_0_0j7
  · exact n12359_0_0j8
  · exact n12359_0_0j9
  · exact n12359_0_0j10
private theorem n12360_0_0j0 : SpanFeatureComponent (atomOwner ⟨12360,by decide⟩) 141 (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) (⟨148041541,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12360_0_0v (by simp) n12360_0_0t0
private theorem n12360_0_0j1 : SpanFeatureComponent (atomOwner ⟨12360,by decide⟩) 141 (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) (⟨148041541,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12360_0_0v (by simp) n12360_0_0t1
private theorem n12360_0_0j2 : SpanFeatureComponent (atomOwner ⟨12360,by decide⟩) 141 (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) (⟨148041541,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12360_0_0v (by simp) n12360_0_0t2
private theorem n12360_0_0j3 : SpanFeatureComponent (atomOwner ⟨12360,by decide⟩) 141 (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) (⟨148041541,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12360_0_0v (by simp) n12360_0_0t3
private theorem n12360_0_0j5 : SpanFeatureComponent (atomOwner ⟨12360,by decide⟩) 141 (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) (⟨148041541,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12360_0_0v (by simp) n12360_0_0t5
private theorem n12360_0_0j6 : SpanFeatureComponent (atomOwner ⟨12360,by decide⟩) 141 (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) (⟨148041541,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12360_0_0v (fun _ => activeSpan141) n12360_0_0t6
private theorem n12360_0_0j7 : SpanFeatureComponent (atomOwner ⟨12360,by decide⟩) 141 (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) (⟨148041541,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12360_0_0v (by simp) n12360_0_0t7
private theorem n12360_0_0j8 : SpanFeatureComponent (atomOwner ⟨12360,by decide⟩) 141 (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) (⟨148041541,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12360_0_0v (by simp) n12360_0_0t8
private theorem n12360_0_0j9 : SpanFeatureComponent (atomOwner ⟨12360,by decide⟩) 141 (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) (⟨148041541,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12360_0_0v (by simp) n12360_0_0t9
private theorem n12360_0_0j4 : SpanFeatureComponent (atomOwner ⟨12360,by decide⟩) 141 (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) (⟨148041541,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12360_valid endpointValue12361_valid endpointPass12360_4
private theorem n12360_0_0j10 : SpanFeatureComponent (atomOwner ⟨12360,by decide⟩) 141 (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) (⟨148041541,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12360_valid endpointValue12361_valid endpointPass12360_10
theorem atomReplay12360 : Numerics.SpanFeatureBounds (atomOwner ⟨12360,by decide⟩) (atomSpan ⟨12360,by decide⟩) (atomLeft ⟨12360,by decide⟩) (atomRight ⟨12360,by decide⟩) := by
  have hs : atomSpan ⟨12360,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12360,by decide⟩ = (⟨31976621839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12360,by decide⟩ = (⟨148041541,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12360_0_0j0
  · exact n12360_0_0j1
  · exact n12360_0_0j2
  · exact n12360_0_0j3
  · exact n12360_0_0j4
  · exact n12360_0_0j5
  · exact n12360_0_0j6
  · exact n12360_0_0j7
  · exact n12360_0_0j8
  · exact n12360_0_0j9
  · exact n12360_0_0j10
private theorem n12361_0_0j0 : SpanFeatureComponent (atomOwner ⟨12361,by decide⟩) 141 (⟨148041541,209715200,by decide,by decide⟩ : ℚ) (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12361_0_0v (by simp) n12361_0_0t0
private theorem n12361_0_0j1 : SpanFeatureComponent (atomOwner ⟨12361,by decide⟩) 141 (⟨148041541,209715200,by decide,by decide⟩ : ℚ) (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12361_0_0v (by simp) n12361_0_0t1
private theorem n12361_0_0j2 : SpanFeatureComponent (atomOwner ⟨12361,by decide⟩) 141 (⟨148041541,209715200,by decide,by decide⟩ : ℚ) (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12361_0_0v (by simp) n12361_0_0t2
private theorem n12361_0_0j3 : SpanFeatureComponent (atomOwner ⟨12361,by decide⟩) 141 (⟨148041541,209715200,by decide,by decide⟩ : ℚ) (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12361_0_0v (by simp) n12361_0_0t3
private theorem n12361_0_0j5 : SpanFeatureComponent (atomOwner ⟨12361,by decide⟩) 141 (⟨148041541,209715200,by decide,by decide⟩ : ℚ) (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12361_0_0v (by simp) n12361_0_0t5
private theorem n12361_0_0j6 : SpanFeatureComponent (atomOwner ⟨12361,by decide⟩) 141 (⟨148041541,209715200,by decide,by decide⟩ : ℚ) (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12361_0_0v (fun _ => activeSpan141) n12361_0_0t6
private theorem n12361_0_0j7 : SpanFeatureComponent (atomOwner ⟨12361,by decide⟩) 141 (⟨148041541,209715200,by decide,by decide⟩ : ℚ) (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12361_0_0v (by simp) n12361_0_0t7
private theorem n12361_0_0j8 : SpanFeatureComponent (atomOwner ⟨12361,by decide⟩) 141 (⟨148041541,209715200,by decide,by decide⟩ : ℚ) (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12361_0_0v (by simp) n12361_0_0t8
private theorem n12361_0_0j9 : SpanFeatureComponent (atomOwner ⟨12361,by decide⟩) 141 (⟨148041541,209715200,by decide,by decide⟩ : ℚ) (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12361_0_0v (by simp) n12361_0_0t9
private theorem n12361_0_0j4 : SpanFeatureComponent (atomOwner ⟨12361,by decide⟩) 141 (⟨148041541,209715200,by decide,by decide⟩ : ℚ) (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12361_valid endpointValue12362_valid endpointPass12361_4
private theorem n12361_0_0j10 : SpanFeatureComponent (atomOwner ⟨12361,by decide⟩) 141 (⟨148041541,209715200,by decide,by decide⟩ : ℚ) (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12361_valid endpointValue12362_valid endpointPass12361_10
theorem atomReplay12361 : Numerics.SpanFeatureBounds (atomOwner ⟨12361,by decide⟩) (atomSpan ⟨12361,by decide⟩) (atomLeft ⟨12361,by decide⟩) (atomRight ⟨12361,by decide⟩) := by
  have hs : atomSpan ⟨12361,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12361,by decide⟩ = (⟨148041541,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12361,by decide⟩ = (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12361_0_0j0
  · exact n12361_0_0j1
  · exact n12361_0_0j2
  · exact n12361_0_0j3
  · exact n12361_0_0j4
  · exact n12361_0_0j5
  · exact n12361_0_0j6
  · exact n12361_0_0j7
  · exact n12361_0_0j8
  · exact n12361_0_0j9
  · exact n12361_0_0j10
private theorem n12362_0_0j0 : SpanFeatureComponent (atomOwner ⟨12362,by decide⟩) 141 (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) (⟨499651219,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12362_0_0v (by simp) n12362_0_0t0
private theorem n12362_0_0j1 : SpanFeatureComponent (atomOwner ⟨12362,by decide⟩) 141 (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) (⟨499651219,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12362_0_0v (by simp) n12362_0_0t1
private theorem n12362_0_0j2 : SpanFeatureComponent (atomOwner ⟨12362,by decide⟩) 141 (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) (⟨499651219,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12362_0_0v (by simp) n12362_0_0t2
private theorem n12362_0_0j3 : SpanFeatureComponent (atomOwner ⟨12362,by decide⟩) 141 (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) (⟨499651219,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12362_0_0v (by simp) n12362_0_0t3
private theorem n12362_0_0j5 : SpanFeatureComponent (atomOwner ⟨12362,by decide⟩) 141 (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) (⟨499651219,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12362_0_0v (by simp) n12362_0_0t5
private theorem n12362_0_0j6 : SpanFeatureComponent (atomOwner ⟨12362,by decide⟩) 141 (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) (⟨499651219,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12362_0_0v (fun _ => activeSpan141) n12362_0_0t6
private theorem n12362_0_0j7 : SpanFeatureComponent (atomOwner ⟨12362,by decide⟩) 141 (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) (⟨499651219,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12362_0_0v (by simp) n12362_0_0t7
private theorem n12362_0_0j8 : SpanFeatureComponent (atomOwner ⟨12362,by decide⟩) 141 (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) (⟨499651219,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12362_0_0v (by simp) n12362_0_0t8
private theorem n12362_0_0j9 : SpanFeatureComponent (atomOwner ⟨12362,by decide⟩) 141 (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) (⟨499651219,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12362_0_0v (by simp) n12362_0_0t9
private theorem n12362_0_0j4 : SpanFeatureComponent (atomOwner ⟨12362,by decide⟩) 141 (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) (⟨499651219,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12362_valid endpointValue12363_valid endpointPass12362_4
private theorem n12362_0_0j10 : SpanFeatureComponent (atomOwner ⟨12362,by decide⟩) 141 (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) (⟨499651219,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12362_valid endpointValue12363_valid endpointPass12362_10
theorem atomReplay12362 : Numerics.SpanFeatureBounds (atomOwner ⟨12362,by decide⟩) (atomSpan ⟨12362,by decide⟩) (atomLeft ⟨12362,by decide⟩) (atomRight ⟨12362,by decide⟩) := by
  have hs : atomSpan ⟨12362,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12362,by decide⟩ = (⟨31977324917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12362,by decide⟩ = (⟨499651219,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12362_0_0j0
  · exact n12362_0_0j1
  · exact n12362_0_0j2
  · exact n12362_0_0j3
  · exact n12362_0_0j4
  · exact n12362_0_0j5
  · exact n12362_0_0j6
  · exact n12362_0_0j7
  · exact n12362_0_0j8
  · exact n12362_0_0j9
  · exact n12362_0_0j10
private theorem n12363_0_0j0 : SpanFeatureComponent (atomOwner ⟨12363,by decide⟩) 141 (⟨499651219,707788800,by decide,by decide⟩ : ℚ) (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12363_0_0v (by simp) n12363_0_0t0
private theorem n12363_0_0j1 : SpanFeatureComponent (atomOwner ⟨12363,by decide⟩) 141 (⟨499651219,707788800,by decide,by decide⟩ : ℚ) (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12363_0_0v (by simp) n12363_0_0t1
private theorem n12363_0_0j2 : SpanFeatureComponent (atomOwner ⟨12363,by decide⟩) 141 (⟨499651219,707788800,by decide,by decide⟩ : ℚ) (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12363_0_0v (by simp) n12363_0_0t2
private theorem n12363_0_0j3 : SpanFeatureComponent (atomOwner ⟨12363,by decide⟩) 141 (⟨499651219,707788800,by decide,by decide⟩ : ℚ) (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12363_0_0v (by simp) n12363_0_0t3
private theorem n12363_0_0j5 : SpanFeatureComponent (atomOwner ⟨12363,by decide⟩) 141 (⟨499651219,707788800,by decide,by decide⟩ : ℚ) (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12363_0_0v (by simp) n12363_0_0t5
private theorem n12363_0_0j6 : SpanFeatureComponent (atomOwner ⟨12363,by decide⟩) 141 (⟨499651219,707788800,by decide,by decide⟩ : ℚ) (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12363_0_0v (fun _ => activeSpan141) n12363_0_0t6
private theorem n12363_0_0j7 : SpanFeatureComponent (atomOwner ⟨12363,by decide⟩) 141 (⟨499651219,707788800,by decide,by decide⟩ : ℚ) (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12363_0_0v (by simp) n12363_0_0t7
private theorem n12363_0_0j8 : SpanFeatureComponent (atomOwner ⟨12363,by decide⟩) 141 (⟨499651219,707788800,by decide,by decide⟩ : ℚ) (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12363_0_0v (by simp) n12363_0_0t8
private theorem n12363_0_0j9 : SpanFeatureComponent (atomOwner ⟨12363,by decide⟩) 141 (⟨499651219,707788800,by decide,by decide⟩ : ℚ) (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12363_0_0v (by simp) n12363_0_0t9
private theorem n12363_0_0j4 : SpanFeatureComponent (atomOwner ⟨12363,by decide⟩) 141 (⟨499651219,707788800,by decide,by decide⟩ : ℚ) (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12363_valid endpointValue12364_valid endpointPass12363_4
private theorem n12363_0_0j10 : SpanFeatureComponent (atomOwner ⟨12363,by decide⟩) 141 (⟨499651219,707788800,by decide,by decide⟩ : ℚ) (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12363_valid endpointValue12364_valid endpointPass12363_10
theorem atomReplay12363 : Numerics.SpanFeatureBounds (atomOwner ⟨12363,by decide⟩) (atomSpan ⟨12363,by decide⟩) (atomLeft ⟨12363,by decide⟩) (atomRight ⟨12363,by decide⟩) := by
  have hs : atomSpan ⟨12363,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12363,by decide⟩ = (⟨499651219,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12363,by decide⟩ = (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12363_0_0j0
  · exact n12363_0_0j1
  · exact n12363_0_0j2
  · exact n12363_0_0j3
  · exact n12363_0_0j4
  · exact n12363_0_0j5
  · exact n12363_0_0j6
  · exact n12363_0_0j7
  · exact n12363_0_0j8
  · exact n12363_0_0j9
  · exact n12363_0_0j10
private theorem n12364_0_0j0 : SpanFeatureComponent (atomOwner ⟨12364,by decide⟩) 141 (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12364_0_0v (by simp) n12364_0_0t0
private theorem n12364_0_0j1 : SpanFeatureComponent (atomOwner ⟨12364,by decide⟩) 141 (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12364_0_0v (by simp) n12364_0_0t1
private theorem n12364_0_0j2 : SpanFeatureComponent (atomOwner ⟨12364,by decide⟩) 141 (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12364_0_0v (by simp) n12364_0_0t2
private theorem n12364_0_0j3 : SpanFeatureComponent (atomOwner ⟨12364,by decide⟩) 141 (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12364_0_0v (by simp) n12364_0_0t3
private theorem n12364_0_0j5 : SpanFeatureComponent (atomOwner ⟨12364,by decide⟩) 141 (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12364_0_0v (by simp) n12364_0_0t5
private theorem n12364_0_0j6 : SpanFeatureComponent (atomOwner ⟨12364,by decide⟩) 141 (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12364_0_0v (fun _ => activeSpan141) n12364_0_0t6
private theorem n12364_0_0j7 : SpanFeatureComponent (atomOwner ⟨12364,by decide⟩) 141 (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12364_0_0v (by simp) n12364_0_0t7
private theorem n12364_0_0j8 : SpanFeatureComponent (atomOwner ⟨12364,by decide⟩) 141 (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12364_0_0v (by simp) n12364_0_0t8
private theorem n12364_0_0j9 : SpanFeatureComponent (atomOwner ⟨12364,by decide⟩) 141 (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12364_0_0v (by simp) n12364_0_0t9
private theorem n12364_0_0j4 : SpanFeatureComponent (atomOwner ⟨12364,by decide⟩) 141 (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12364_valid endpointValue12365_valid endpointPass12364_4
private theorem n12364_0_0j10 : SpanFeatureComponent (atomOwner ⟨12364,by decide⟩) 141 (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12364_valid endpointValue12365_valid endpointPass12364_10
theorem atomReplay12364 : Numerics.SpanFeatureBounds (atomOwner ⟨12364,by decide⟩) (atomSpan ⟨12364,by decide⟩) (atomLeft ⟨12364,by decide⟩) (atomRight ⟨12364,by decide⟩) := by
  have hs : atomSpan ⟨12364,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12364,by decide⟩ = (⟨1184371561,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12364,by decide⟩ = (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12364_0_0j0
  · exact n12364_0_0j1
  · exact n12364_0_0j2
  · exact n12364_0_0j3
  · exact n12364_0_0j4
  · exact n12364_0_0j5
  · exact n12364_0_0j6
  · exact n12364_0_0j7
  · exact n12364_0_0j8
  · exact n12364_0_0j9
  · exact n12364_0_0j10
private theorem n12365_0_0j0 : SpanFeatureComponent (atomOwner ⟨12365,by decide⟩) 141 (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12365_0_0v (by simp) n12365_0_0t0
private theorem n12365_0_0j1 : SpanFeatureComponent (atomOwner ⟨12365,by decide⟩) 141 (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12365_0_0v (by simp) n12365_0_0t1
private theorem n12365_0_0j2 : SpanFeatureComponent (atomOwner ⟨12365,by decide⟩) 141 (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12365_0_0v (by simp) n12365_0_0t2
private theorem n12365_0_0j3 : SpanFeatureComponent (atomOwner ⟨12365,by decide⟩) 141 (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12365_0_0v (by simp) n12365_0_0t3
private theorem n12365_0_0j5 : SpanFeatureComponent (atomOwner ⟨12365,by decide⟩) 141 (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12365_0_0v (by simp) n12365_0_0t5
private theorem n12365_0_0j6 : SpanFeatureComponent (atomOwner ⟨12365,by decide⟩) 141 (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12365_0_0v (fun _ => activeSpan141) n12365_0_0t6
private theorem n12365_0_0j7 : SpanFeatureComponent (atomOwner ⟨12365,by decide⟩) 141 (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12365_0_0v (by simp) n12365_0_0t7
private theorem n12365_0_0j8 : SpanFeatureComponent (atomOwner ⟨12365,by decide⟩) 141 (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12365_0_0v (by simp) n12365_0_0t8
private theorem n12365_0_0j9 : SpanFeatureComponent (atomOwner ⟨12365,by decide⟩) 141 (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12365_0_0v (by simp) n12365_0_0t9
private theorem n12365_0_0j4 : SpanFeatureComponent (atomOwner ⟨12365,by decide⟩) 141 (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12365_valid endpointValue12366_valid endpointPass12365_4
private theorem n12365_0_0j10 : SpanFeatureComponent (atomOwner ⟨12365,by decide⟩) 141 (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12365_valid endpointValue12366_valid endpointPass12365_10
theorem atomReplay12365 : Numerics.SpanFeatureBounds (atomOwner ⟨12365,by decide⟩) (atomSpan ⟨12365,by decide⟩) (atomLeft ⟨12365,by decide⟩) (atomRight ⟨12365,by decide⟩) := by
  have hs : atomSpan ⟨12365,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12365,by decide⟩ = (⟨3997298413,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12365,by decide⟩ = (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12365_0_0j0
  · exact n12365_0_0j1
  · exact n12365_0_0j2
  · exact n12365_0_0j3
  · exact n12365_0_0j4
  · exact n12365_0_0j5
  · exact n12365_0_0j6
  · exact n12365_0_0j7
  · exact n12365_0_0j8
  · exact n12365_0_0j9
  · exact n12365_0_0j10
private theorem n12366_0_0j0 : SpanFeatureComponent (atomOwner ⟨12366,by decide⟩) 141 (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) (⟨2313303,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12366_0_0v (by simp) n12366_0_0t0
private theorem n12366_0_0j1 : SpanFeatureComponent (atomOwner ⟨12366,by decide⟩) 141 (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) (⟨2313303,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12366_0_0v (by simp) n12366_0_0t1
private theorem n12366_0_0j2 : SpanFeatureComponent (atomOwner ⟨12366,by decide⟩) 141 (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) (⟨2313303,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12366_0_0v (by simp) n12366_0_0t2
private theorem n12366_0_0j3 : SpanFeatureComponent (atomOwner ⟨12366,by decide⟩) 141 (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) (⟨2313303,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12366_0_0v (by simp) n12366_0_0t3
private theorem n12366_0_0j5 : SpanFeatureComponent (atomOwner ⟨12366,by decide⟩) 141 (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) (⟨2313303,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12366_0_0v (by simp) n12366_0_0t5
private theorem n12366_0_0j6 : SpanFeatureComponent (atomOwner ⟨12366,by decide⟩) 141 (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) (⟨2313303,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12366_0_0v (fun _ => activeSpan141) n12366_0_0t6
private theorem n12366_0_0j7 : SpanFeatureComponent (atomOwner ⟨12366,by decide⟩) 141 (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) (⟨2313303,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12366_0_0v (by simp) n12366_0_0t7
private theorem n12366_0_0j8 : SpanFeatureComponent (atomOwner ⟨12366,by decide⟩) 141 (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) (⟨2313303,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12366_0_0v (by simp) n12366_0_0t8
private theorem n12366_0_0j9 : SpanFeatureComponent (atomOwner ⟨12366,by decide⟩) 141 (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) (⟨2313303,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12366_0_0v (by simp) n12366_0_0t9
private theorem n12366_0_0j4 : SpanFeatureComponent (atomOwner ⟨12366,by decide⟩) 141 (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) (⟨2313303,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12366_valid endpointValue12367_valid endpointPass12366_4
private theorem n12366_0_0j10 : SpanFeatureComponent (atomOwner ⟨12366,by decide⟩) 141 (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) (⟨2313303,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12366_valid endpointValue12367_valid endpointPass12366_10
theorem atomReplay12366 : Numerics.SpanFeatureBounds (atomOwner ⟨12366,by decide⟩) (atomSpan ⟨12366,by decide⟩) (atomLeft ⟨12366,by decide⟩) (atomRight ⟨12366,by decide⟩) := by
  have hs : atomSpan ⟨12366,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12366,by decide⟩ = (⟨31978743481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12366,by decide⟩ = (⟨2313303,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12366_0_0j0
  · exact n12366_0_0j1
  · exact n12366_0_0j2
  · exact n12366_0_0j3
  · exact n12366_0_0j4
  · exact n12366_0_0j5
  · exact n12366_0_0j6
  · exact n12366_0_0j7
  · exact n12366_0_0j8
  · exact n12366_0_0j9
  · exact n12366_0_0j10
private theorem n12367_0_0j0 : SpanFeatureComponent (atomOwner ⟨12367,by decide⟩) 141 (⟨2313303,3276800,by decide,by decide⟩ : ℚ) (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12367_0_0v (by simp) n12367_0_0t0
private theorem n12367_0_0j1 : SpanFeatureComponent (atomOwner ⟨12367,by decide⟩) 141 (⟨2313303,3276800,by decide,by decide⟩ : ℚ) (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12367_0_0v (by simp) n12367_0_0t1
private theorem n12367_0_0j2 : SpanFeatureComponent (atomOwner ⟨12367,by decide⟩) 141 (⟨2313303,3276800,by decide,by decide⟩ : ℚ) (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12367_0_0v (by simp) n12367_0_0t2
private theorem n12367_0_0j3 : SpanFeatureComponent (atomOwner ⟨12367,by decide⟩) 141 (⟨2313303,3276800,by decide,by decide⟩ : ℚ) (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12367_0_0v (by simp) n12367_0_0t3
private theorem n12367_0_0j5 : SpanFeatureComponent (atomOwner ⟨12367,by decide⟩) 141 (⟨2313303,3276800,by decide,by decide⟩ : ℚ) (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12367_0_0v (by simp) n12367_0_0t5
private theorem n12367_0_0j6 : SpanFeatureComponent (atomOwner ⟨12367,by decide⟩) 141 (⟨2313303,3276800,by decide,by decide⟩ : ℚ) (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12367_0_0v (fun _ => activeSpan141) n12367_0_0t6
private theorem n12367_0_0j7 : SpanFeatureComponent (atomOwner ⟨12367,by decide⟩) 141 (⟨2313303,3276800,by decide,by decide⟩ : ℚ) (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12367_0_0v (by simp) n12367_0_0t7
private theorem n12367_0_0j8 : SpanFeatureComponent (atomOwner ⟨12367,by decide⟩) 141 (⟨2313303,3276800,by decide,by decide⟩ : ℚ) (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12367_0_0v (by simp) n12367_0_0t8
private theorem n12367_0_0j9 : SpanFeatureComponent (atomOwner ⟨12367,by decide⟩) 141 (⟨2313303,3276800,by decide,by decide⟩ : ℚ) (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12367_0_0v (by simp) n12367_0_0t9
private theorem n12367_0_0j4 : SpanFeatureComponent (atomOwner ⟨12367,by decide⟩) 141 (⟨2313303,3276800,by decide,by decide⟩ : ℚ) (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12367_valid endpointValue12368_valid endpointPass12367_4
private theorem n12367_0_0j10 : SpanFeatureComponent (atomOwner ⟨12367,by decide⟩) 141 (⟨2313303,3276800,by decide,by decide⟩ : ℚ) (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12367_valid endpointValue12368_valid endpointPass12367_10
theorem atomReplay12367 : Numerics.SpanFeatureBounds (atomOwner ⟨12367,by decide⟩) (atomSpan ⟨12367,by decide⟩) (atomLeft ⟨12367,by decide⟩) (atomRight ⟨12367,by decide⟩) := by
  have hs : atomSpan ⟨12367,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12367,by decide⟩ = (⟨2313303,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12367,by decide⟩ = (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12367_0_0j0
  · exact n12367_0_0j1
  · exact n12367_0_0j2
  · exact n12367_0_0j3
  · exact n12367_0_0j4
  · exact n12367_0_0j5
  · exact n12367_0_0j6
  · exact n12367_0_0j7
  · exact n12367_0_0j8
  · exact n12367_0_0j9
  · exact n12367_0_0j10
private theorem n12368_0_0j0 : SpanFeatureComponent (atomOwner ⟨12368,by decide⟩) 141 (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12368_0_0v (by simp) n12368_0_0t0
private theorem n12368_0_0j1 : SpanFeatureComponent (atomOwner ⟨12368,by decide⟩) 141 (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12368_0_0v (by simp) n12368_0_0t1
private theorem n12368_0_0j2 : SpanFeatureComponent (atomOwner ⟨12368,by decide⟩) 141 (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12368_0_0v (by simp) n12368_0_0t2
private theorem n12368_0_0j3 : SpanFeatureComponent (atomOwner ⟨12368,by decide⟩) 141 (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12368_0_0v (by simp) n12368_0_0t3
private theorem n12368_0_0j5 : SpanFeatureComponent (atomOwner ⟨12368,by decide⟩) 141 (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12368_0_0v (by simp) n12368_0_0t5
private theorem n12368_0_0j6 : SpanFeatureComponent (atomOwner ⟨12368,by decide⟩) 141 (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12368_0_0v (fun _ => activeSpan141) n12368_0_0t6
private theorem n12368_0_0j7 : SpanFeatureComponent (atomOwner ⟨12368,by decide⟩) 141 (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12368_0_0v (by simp) n12368_0_0t7
private theorem n12368_0_0j8 : SpanFeatureComponent (atomOwner ⟨12368,by decide⟩) 141 (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12368_0_0v (by simp) n12368_0_0t8
private theorem n12368_0_0j9 : SpanFeatureComponent (atomOwner ⟨12368,by decide⟩) 141 (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12368_0_0v (by simp) n12368_0_0t9
private theorem n12368_0_0j4 : SpanFeatureComponent (atomOwner ⟨12368,by decide⟩) 141 (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12368_valid endpointValue12369_valid endpointPass12368_4
private theorem n12368_0_0j10 : SpanFeatureComponent (atomOwner ⟨12368,by decide⟩) 141 (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12368_valid endpointValue12369_valid endpointPass12368_10
theorem atomReplay12368 : Numerics.SpanFeatureBounds (atomOwner ⟨12368,by decide⟩) (atomSpan ⟨12368,by decide⟩) (atomLeft ⟨12368,by decide⟩) (atomRight ⟨12368,by decide⟩) := by
  have hs : atomSpan ⟨12368,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12368,by decide⟩ = (⟨31979458871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12368,by decide⟩ = (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12368_0_0j0
  · exact n12368_0_0j1
  · exact n12368_0_0j2
  · exact n12368_0_0j3
  · exact n12368_0_0j4
  · exact n12368_0_0j5
  · exact n12368_0_0j6
  · exact n12368_0_0j7
  · exact n12368_0_0j8
  · exact n12368_0_0j9
  · exact n12368_0_0j10
private theorem n12369_0_0j0 : SpanFeatureComponent (atomOwner ⟨12369,by decide⟩) 141 (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12369_0_0v (by simp) n12369_0_0t0
private theorem n12369_0_0j1 : SpanFeatureComponent (atomOwner ⟨12369,by decide⟩) 141 (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12369_0_0v (by simp) n12369_0_0t1
private theorem n12369_0_0j2 : SpanFeatureComponent (atomOwner ⟨12369,by decide⟩) 141 (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12369_0_0v (by simp) n12369_0_0t2
private theorem n12369_0_0j3 : SpanFeatureComponent (atomOwner ⟨12369,by decide⟩) 141 (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12369_0_0v (by simp) n12369_0_0t3
private theorem n12369_0_0j5 : SpanFeatureComponent (atomOwner ⟨12369,by decide⟩) 141 (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12369_0_0v (by simp) n12369_0_0t5
private theorem n12369_0_0j6 : SpanFeatureComponent (atomOwner ⟨12369,by decide⟩) 141 (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12369_0_0v (fun _ => activeSpan141) n12369_0_0t6
private theorem n12369_0_0j7 : SpanFeatureComponent (atomOwner ⟨12369,by decide⟩) 141 (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12369_0_0v (by simp) n12369_0_0t7
private theorem n12369_0_0j8 : SpanFeatureComponent (atomOwner ⟨12369,by decide⟩) 141 (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12369_0_0v (by simp) n12369_0_0t8
private theorem n12369_0_0j9 : SpanFeatureComponent (atomOwner ⟨12369,by decide⟩) 141 (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12369_0_0v (by simp) n12369_0_0t9
private theorem n12369_0_0j4 : SpanFeatureComponent (atomOwner ⟨12369,by decide⟩) 141 (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12369_valid endpointValue12370_valid endpointPass12369_4
private theorem n12369_0_0j10 : SpanFeatureComponent (atomOwner ⟨12369,by decide⟩) 141 (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12369_valid endpointValue12370_valid endpointPass12369_10
theorem atomReplay12369 : Numerics.SpanFeatureBounds (atomOwner ⟨12369,by decide⟩) (atomSpan ⟨12369,by decide⟩) (atomLeft ⟨12369,by decide⟩) (atomRight ⟨12369,by decide⟩) := by
  have hs : atomSpan ⟨12369,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12369,by decide⟩ = (⟨3997477259,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12369,by decide⟩ = (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12369_0_0j0
  · exact n12369_0_0j1
  · exact n12369_0_0j2
  · exact n12369_0_0j3
  · exact n12369_0_0j4
  · exact n12369_0_0j5
  · exact n12369_0_0j6
  · exact n12369_0_0j7
  · exact n12369_0_0j8
  · exact n12369_0_0j9
  · exact n12369_0_0j10
private theorem n12370_0_0j0 : SpanFeatureComponent (atomOwner ⟨12370,by decide⟩) 141 (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) (⟨499695929,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12370_0_0v (by simp) n12370_0_0t0
private theorem n12370_0_0j1 : SpanFeatureComponent (atomOwner ⟨12370,by decide⟩) 141 (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) (⟨499695929,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12370_0_0v (by simp) n12370_0_0t1
private theorem n12370_0_0j2 : SpanFeatureComponent (atomOwner ⟨12370,by decide⟩) 141 (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) (⟨499695929,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12370_0_0v (by simp) n12370_0_0t2
private theorem n12370_0_0j3 : SpanFeatureComponent (atomOwner ⟨12370,by decide⟩) 141 (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) (⟨499695929,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12370_0_0v (by simp) n12370_0_0t3
private theorem n12370_0_0j5 : SpanFeatureComponent (atomOwner ⟨12370,by decide⟩) 141 (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) (⟨499695929,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12370_0_0v (by simp) n12370_0_0t5
private theorem n12370_0_0j6 : SpanFeatureComponent (atomOwner ⟨12370,by decide⟩) 141 (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) (⟨499695929,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12370_0_0v (fun _ => activeSpan141) n12370_0_0t6
private theorem n12370_0_0j7 : SpanFeatureComponent (atomOwner ⟨12370,by decide⟩) 141 (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) (⟨499695929,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12370_0_0v (by simp) n12370_0_0t7
private theorem n12370_0_0j8 : SpanFeatureComponent (atomOwner ⟨12370,by decide⟩) 141 (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) (⟨499695929,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12370_0_0v (by simp) n12370_0_0t8
private theorem n12370_0_0j9 : SpanFeatureComponent (atomOwner ⟨12370,by decide⟩) 141 (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) (⟨499695929,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12370_0_0v (by simp) n12370_0_0t9
private theorem n12370_0_0j4 : SpanFeatureComponent (atomOwner ⟨12370,by decide⟩) 141 (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) (⟨499695929,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12370_valid endpointValue12371_valid endpointPass12370_4
private theorem n12370_0_0j10 : SpanFeatureComponent (atomOwner ⟨12370,by decide⟩) 141 (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) (⟨499695929,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12370_valid endpointValue12371_valid endpointPass12370_10
theorem atomReplay12370 : Numerics.SpanFeatureBounds (atomOwner ⟨12370,by decide⟩) (atomSpan ⟨12370,by decide⟩) (atomLeft ⟨12370,by decide⟩) (atomRight ⟨12370,by decide⟩) := by
  have hs : atomSpan ⟨12370,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12370,by decide⟩ = (⟨1184451047,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12370,by decide⟩ = (⟨499695929,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12370_0_0j0
  · exact n12370_0_0j1
  · exact n12370_0_0j2
  · exact n12370_0_0j3
  · exact n12370_0_0j4
  · exact n12370_0_0j5
  · exact n12370_0_0j6
  · exact n12370_0_0j7
  · exact n12370_0_0j8
  · exact n12370_0_0j9
  · exact n12370_0_0j10
private theorem n12371_0_0j0 : SpanFeatureComponent (atomOwner ⟨12371,by decide⟩) 141 (⟨499695929,707788800,by decide,by decide⟩ : ℚ) (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12371_0_0v (by simp) n12371_0_0t0
private theorem n12371_0_0j1 : SpanFeatureComponent (atomOwner ⟨12371,by decide⟩) 141 (⟨499695929,707788800,by decide,by decide⟩ : ℚ) (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12371_0_0v (by simp) n12371_0_0t1
private theorem n12371_0_0j2 : SpanFeatureComponent (atomOwner ⟨12371,by decide⟩) 141 (⟨499695929,707788800,by decide,by decide⟩ : ℚ) (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12371_0_0v (by simp) n12371_0_0t2
private theorem n12371_0_0j3 : SpanFeatureComponent (atomOwner ⟨12371,by decide⟩) 141 (⟨499695929,707788800,by decide,by decide⟩ : ℚ) (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12371_0_0v (by simp) n12371_0_0t3
private theorem n12371_0_0j5 : SpanFeatureComponent (atomOwner ⟨12371,by decide⟩) 141 (⟨499695929,707788800,by decide,by decide⟩ : ℚ) (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12371_0_0v (by simp) n12371_0_0t5
private theorem n12371_0_0j6 : SpanFeatureComponent (atomOwner ⟨12371,by decide⟩) 141 (⟨499695929,707788800,by decide,by decide⟩ : ℚ) (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12371_0_0v (fun _ => activeSpan141) n12371_0_0t6
private theorem n12371_0_0j7 : SpanFeatureComponent (atomOwner ⟨12371,by decide⟩) 141 (⟨499695929,707788800,by decide,by decide⟩ : ℚ) (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12371_0_0v (by simp) n12371_0_0t7
private theorem n12371_0_0j8 : SpanFeatureComponent (atomOwner ⟨12371,by decide⟩) 141 (⟨499695929,707788800,by decide,by decide⟩ : ℚ) (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12371_0_0v (by simp) n12371_0_0t8
private theorem n12371_0_0j9 : SpanFeatureComponent (atomOwner ⟨12371,by decide⟩) 141 (⟨499695929,707788800,by decide,by decide⟩ : ℚ) (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12371_0_0v (by simp) n12371_0_0t9
private theorem n12371_0_0j4 : SpanFeatureComponent (atomOwner ⟨12371,by decide⟩) 141 (⟨499695929,707788800,by decide,by decide⟩ : ℚ) (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12371_valid endpointValue12372_valid endpointPass12371_4
private theorem n12371_0_0j10 : SpanFeatureComponent (atomOwner ⟨12371,by decide⟩) 141 (⟨499695929,707788800,by decide,by decide⟩ : ℚ) (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12371_valid endpointValue12372_valid endpointPass12371_10
theorem atomReplay12371 : Numerics.SpanFeatureBounds (atomOwner ⟨12371,by decide⟩) (atomSpan ⟨12371,by decide⟩) (atomLeft ⟨12371,by decide⟩) (atomRight ⟨12371,by decide⟩) := by
  have hs : atomSpan ⟨12371,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12371,by decide⟩ = (⟨499695929,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12371,by decide⟩ = (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12371_0_0j0
  · exact n12371_0_0j1
  · exact n12371_0_0j2
  · exact n12371_0_0j3
  · exact n12371_0_0j4
  · exact n12371_0_0j5
  · exact n12371_0_0j6
  · exact n12371_0_0j7
  · exact n12371_0_0j8
  · exact n12371_0_0j9
  · exact n12371_0_0j10
private theorem n12372_0_0j0 : SpanFeatureComponent (atomOwner ⟨12372,by decide⟩) 141 (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) (⟨148061411,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12372_0_0v (by simp) n12372_0_0t0
private theorem n12372_0_0j1 : SpanFeatureComponent (atomOwner ⟨12372,by decide⟩) 141 (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) (⟨148061411,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12372_0_0v (by simp) n12372_0_0t1
private theorem n12372_0_0j2 : SpanFeatureComponent (atomOwner ⟨12372,by decide⟩) 141 (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) (⟨148061411,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12372_0_0v (by simp) n12372_0_0t2
private theorem n12372_0_0j3 : SpanFeatureComponent (atomOwner ⟨12372,by decide⟩) 141 (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) (⟨148061411,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12372_0_0v (by simp) n12372_0_0t3
private theorem n12372_0_0j5 : SpanFeatureComponent (atomOwner ⟨12372,by decide⟩) 141 (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) (⟨148061411,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12372_0_0v (by simp) n12372_0_0t5
private theorem n12372_0_0j6 : SpanFeatureComponent (atomOwner ⟨12372,by decide⟩) 141 (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) (⟨148061411,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12372_0_0v (fun _ => activeSpan141) n12372_0_0t6
private theorem n12372_0_0j7 : SpanFeatureComponent (atomOwner ⟨12372,by decide⟩) 141 (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) (⟨148061411,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12372_0_0v (by simp) n12372_0_0t7
private theorem n12372_0_0j8 : SpanFeatureComponent (atomOwner ⟨12372,by decide⟩) 141 (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) (⟨148061411,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12372_0_0v (by simp) n12372_0_0t8
private theorem n12372_0_0j9 : SpanFeatureComponent (atomOwner ⟨12372,by decide⟩) 141 (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) (⟨148061411,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12372_0_0v (by simp) n12372_0_0t9
private theorem n12372_0_0j4 : SpanFeatureComponent (atomOwner ⟨12372,by decide⟩) 141 (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) (⟨148061411,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12372_valid endpointValue12373_valid endpointPass12372_4
private theorem n12372_0_0j10 : SpanFeatureComponent (atomOwner ⟨12372,by decide⟩) 141 (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) (⟨148061411,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12372_valid endpointValue12373_valid endpointPass12372_10
theorem atomReplay12372 : Numerics.SpanFeatureBounds (atomOwner ⟨12372,by decide⟩) (atomSpan ⟨12372,by decide⟩) (atomLeft ⟨12372,by decide⟩) (atomRight ⟨12372,by decide⟩) := by
  have hs : atomSpan ⟨12372,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12372,by decide⟩ = (⟨31980901627,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12372,by decide⟩ = (⟨148061411,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12372_0_0j0
  · exact n12372_0_0j1
  · exact n12372_0_0j2
  · exact n12372_0_0j3
  · exact n12372_0_0j4
  · exact n12372_0_0j5
  · exact n12372_0_0j6
  · exact n12372_0_0j7
  · exact n12372_0_0j8
  · exact n12372_0_0j9
  · exact n12372_0_0j10
private theorem n12373_0_0j0 : SpanFeatureComponent (atomOwner ⟨12373,by decide⟩) 141 (⟨148061411,209715200,by decide,by decide⟩ : ℚ) (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12373_0_0v (by simp) n12373_0_0t0
private theorem n12373_0_0j1 : SpanFeatureComponent (atomOwner ⟨12373,by decide⟩) 141 (⟨148061411,209715200,by decide,by decide⟩ : ℚ) (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12373_0_0v (by simp) n12373_0_0t1
private theorem n12373_0_0j2 : SpanFeatureComponent (atomOwner ⟨12373,by decide⟩) 141 (⟨148061411,209715200,by decide,by decide⟩ : ℚ) (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12373_0_0v (by simp) n12373_0_0t2
private theorem n12373_0_0j3 : SpanFeatureComponent (atomOwner ⟨12373,by decide⟩) 141 (⟨148061411,209715200,by decide,by decide⟩ : ℚ) (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12373_0_0v (by simp) n12373_0_0t3
private theorem n12373_0_0j5 : SpanFeatureComponent (atomOwner ⟨12373,by decide⟩) 141 (⟨148061411,209715200,by decide,by decide⟩ : ℚ) (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12373_0_0v (by simp) n12373_0_0t5
private theorem n12373_0_0j6 : SpanFeatureComponent (atomOwner ⟨12373,by decide⟩) 141 (⟨148061411,209715200,by decide,by decide⟩ : ℚ) (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12373_0_0v (fun _ => activeSpan141) n12373_0_0t6
private theorem n12373_0_0j7 : SpanFeatureComponent (atomOwner ⟨12373,by decide⟩) 141 (⟨148061411,209715200,by decide,by decide⟩ : ℚ) (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12373_0_0v (by simp) n12373_0_0t7
private theorem n12373_0_0j8 : SpanFeatureComponent (atomOwner ⟨12373,by decide⟩) 141 (⟨148061411,209715200,by decide,by decide⟩ : ℚ) (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12373_0_0v (by simp) n12373_0_0t8
private theorem n12373_0_0j9 : SpanFeatureComponent (atomOwner ⟨12373,by decide⟩) 141 (⟨148061411,209715200,by decide,by decide⟩ : ℚ) (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12373_0_0v (by simp) n12373_0_0t9
private theorem n12373_0_0j4 : SpanFeatureComponent (atomOwner ⟨12373,by decide⟩) 141 (⟨148061411,209715200,by decide,by decide⟩ : ℚ) (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12373_valid endpointValue12374_valid endpointPass12373_4
private theorem n12373_0_0j10 : SpanFeatureComponent (atomOwner ⟨12373,by decide⟩) 141 (⟨148061411,209715200,by decide,by decide⟩ : ℚ) (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12373_valid endpointValue12374_valid endpointPass12373_10
theorem atomReplay12373 : Numerics.SpanFeatureBounds (atomOwner ⟨12373,by decide⟩) (atomSpan ⟨12373,by decide⟩) (atomLeft ⟨12373,by decide⟩) (atomRight ⟨12373,by decide⟩) := by
  have hs : atomSpan ⟨12373,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12373,by decide⟩ = (⟨148061411,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12373,by decide⟩ = (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12373_0_0j0
  · exact n12373_0_0j1
  · exact n12373_0_0j2
  · exact n12373_0_0j3
  · exact n12373_0_0j4
  · exact n12373_0_0j5
  · exact n12373_0_0j6
  · exact n12373_0_0j7
  · exact n12373_0_0j8
  · exact n12373_0_0j9
  · exact n12373_0_0j10
private theorem n12374_0_0j0 : SpanFeatureComponent (atomOwner ⟨12374,by decide⟩) 141 (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) (⟨976013,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12374_0_0v (by simp) n12374_0_0t0
private theorem n12374_0_0j1 : SpanFeatureComponent (atomOwner ⟨12374,by decide⟩) 141 (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) (⟨976013,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12374_0_0v (by simp) n12374_0_0t1
private theorem n12374_0_0j2 : SpanFeatureComponent (atomOwner ⟨12374,by decide⟩) 141 (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) (⟨976013,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12374_0_0v (by simp) n12374_0_0t2
private theorem n12374_0_0j3 : SpanFeatureComponent (atomOwner ⟨12374,by decide⟩) 141 (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) (⟨976013,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12374_0_0v (by simp) n12374_0_0t3
private theorem n12374_0_0j5 : SpanFeatureComponent (atomOwner ⟨12374,by decide⟩) 141 (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) (⟨976013,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12374_0_0v (by simp) n12374_0_0t5
private theorem n12374_0_0j6 : SpanFeatureComponent (atomOwner ⟨12374,by decide⟩) 141 (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) (⟨976013,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12374_0_0v (fun _ => activeSpan141) n12374_0_0t6
private theorem n12374_0_0j7 : SpanFeatureComponent (atomOwner ⟨12374,by decide⟩) 141 (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) (⟨976013,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12374_0_0v (by simp) n12374_0_0t7
private theorem n12374_0_0j8 : SpanFeatureComponent (atomOwner ⟨12374,by decide⟩) 141 (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) (⟨976013,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12374_0_0v (by simp) n12374_0_0t8
private theorem n12374_0_0j9 : SpanFeatureComponent (atomOwner ⟨12374,by decide⟩) 141 (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) (⟨976013,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12374_0_0v (by simp) n12374_0_0t9
private theorem n12374_0_0j4 : SpanFeatureComponent (atomOwner ⟨12374,by decide⟩) 141 (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) (⟨976013,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12374_valid endpointValue12375_valid endpointPass12374_4
private theorem n12374_0_0j10 : SpanFeatureComponent (atomOwner ⟨12374,by decide⟩) 141 (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) (⟨976013,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12374_valid endpointValue12375_valid endpointPass12374_10
theorem atomReplay12374 : Numerics.SpanFeatureBounds (atomOwner ⟨12374,by decide⟩) (atomSpan ⟨12374,by decide⟩) (atomLeft ⟨12374,by decide⟩) (atomRight ⟨12374,by decide⟩) := by
  have hs : atomSpan ⟨12374,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12374,by decide⟩ = (⟨31981628897,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12374,by decide⟩ = (⟨976013,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12374_0_0j0
  · exact n12374_0_0j1
  · exact n12374_0_0j2
  · exact n12374_0_0j3
  · exact n12374_0_0j4
  · exact n12374_0_0j5
  · exact n12374_0_0j6
  · exact n12374_0_0j7
  · exact n12374_0_0j8
  · exact n12374_0_0j9
  · exact n12374_0_0j10
private theorem n12375_0_0j0 : SpanFeatureComponent (atomOwner ⟨12375,by decide⟩) 141 (⟨976013,1382400,by decide,by decide⟩ : ℚ) (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12375_0_0v (by simp) n12375_0_0t0
private theorem n12375_0_0j1 : SpanFeatureComponent (atomOwner ⟨12375,by decide⟩) 141 (⟨976013,1382400,by decide,by decide⟩ : ℚ) (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12375_0_0v (by simp) n12375_0_0t1
private theorem n12375_0_0j2 : SpanFeatureComponent (atomOwner ⟨12375,by decide⟩) 141 (⟨976013,1382400,by decide,by decide⟩ : ℚ) (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12375_0_0v (by simp) n12375_0_0t2
private theorem n12375_0_0j3 : SpanFeatureComponent (atomOwner ⟨12375,by decide⟩) 141 (⟨976013,1382400,by decide,by decide⟩ : ℚ) (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12375_0_0v (by simp) n12375_0_0t3
private theorem n12375_0_0j5 : SpanFeatureComponent (atomOwner ⟨12375,by decide⟩) 141 (⟨976013,1382400,by decide,by decide⟩ : ℚ) (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12375_0_0v (by simp) n12375_0_0t5
private theorem n12375_0_0j6 : SpanFeatureComponent (atomOwner ⟨12375,by decide⟩) 141 (⟨976013,1382400,by decide,by decide⟩ : ℚ) (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12375_0_0v (fun _ => activeSpan141) n12375_0_0t6
private theorem n12375_0_0j7 : SpanFeatureComponent (atomOwner ⟨12375,by decide⟩) 141 (⟨976013,1382400,by decide,by decide⟩ : ℚ) (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12375_0_0v (by simp) n12375_0_0t7
private theorem n12375_0_0j8 : SpanFeatureComponent (atomOwner ⟨12375,by decide⟩) 141 (⟨976013,1382400,by decide,by decide⟩ : ℚ) (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12375_0_0v (by simp) n12375_0_0t8
private theorem n12375_0_0j9 : SpanFeatureComponent (atomOwner ⟨12375,by decide⟩) 141 (⟨976013,1382400,by decide,by decide⟩ : ℚ) (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12375_0_0v (by simp) n12375_0_0t9
private theorem n12375_0_0j4 : SpanFeatureComponent (atomOwner ⟨12375,by decide⟩) 141 (⟨976013,1382400,by decide,by decide⟩ : ℚ) (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12375_valid endpointValue12376_valid endpointPass12375_4
private theorem n12375_0_0j10 : SpanFeatureComponent (atomOwner ⟨12375,by decide⟩) 141 (⟨976013,1382400,by decide,by decide⟩ : ℚ) (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12375_valid endpointValue12376_valid endpointPass12375_10
theorem atomReplay12375 : Numerics.SpanFeatureBounds (atomOwner ⟨12375,by decide⟩) (atomSpan ⟨12375,by decide⟩) (atomLeft ⟨12375,by decide⟩) (atomRight ⟨12375,by decide⟩) := by
  have hs : atomSpan ⟨12375,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12375,by decide⟩ = (⟨976013,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12375,by decide⟩ = (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12375_0_0j0
  · exact n12375_0_0j1
  · exact n12375_0_0j2
  · exact n12375_0_0j3
  · exact n12375_0_0j4
  · exact n12375_0_0j5
  · exact n12375_0_0j6
  · exact n12375_0_0j7
  · exact n12375_0_0j8
  · exact n12375_0_0j9
  · exact n12375_0_0j10
private theorem n12376_0_0j0 : SpanFeatureComponent (atomOwner ⟨12376,by decide⟩) 141 (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12376_0_0v (by simp) n12376_0_0t0
private theorem n12376_0_0j1 : SpanFeatureComponent (atomOwner ⟨12376,by decide⟩) 141 (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12376_0_0v (by simp) n12376_0_0t1
private theorem n12376_0_0j2 : SpanFeatureComponent (atomOwner ⟨12376,by decide⟩) 141 (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12376_0_0v (by simp) n12376_0_0t2
private theorem n12376_0_0j3 : SpanFeatureComponent (atomOwner ⟨12376,by decide⟩) 141 (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12376_0_0v (by simp) n12376_0_0t3
private theorem n12376_0_0j5 : SpanFeatureComponent (atomOwner ⟨12376,by decide⟩) 141 (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12376_0_0v (by simp) n12376_0_0t5
private theorem n12376_0_0j6 : SpanFeatureComponent (atomOwner ⟨12376,by decide⟩) 141 (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12376_0_0v (fun _ => activeSpan141) n12376_0_0t6
private theorem n12376_0_0j7 : SpanFeatureComponent (atomOwner ⟨12376,by decide⟩) 141 (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12376_0_0v (by simp) n12376_0_0t7
private theorem n12376_0_0j8 : SpanFeatureComponent (atomOwner ⟨12376,by decide⟩) 141 (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12376_0_0v (by simp) n12376_0_0t8
private theorem n12376_0_0j9 : SpanFeatureComponent (atomOwner ⟨12376,by decide⟩) 141 (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12376_0_0v (by simp) n12376_0_0t9
private theorem n12376_0_0j4 : SpanFeatureComponent (atomOwner ⟨12376,by decide⟩) 141 (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12376_valid endpointValue12377_valid endpointPass12376_4
private theorem n12376_0_0j10 : SpanFeatureComponent (atomOwner ⟨12376,by decide⟩) 141 (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12376_valid endpointValue12377_valid endpointPass12376_10
theorem atomReplay12376 : Numerics.SpanFeatureBounds (atomOwner ⟨12376,by decide⟩) (atomSpan ⟨12376,by decide⟩) (atomLeft ⟨12376,by decide⟩) (atomRight ⟨12376,by decide⟩) := by
  have hs : atomSpan ⟨12376,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12376,by decide⟩ = (⟨1184531853,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12376,by decide⟩ = (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12376_0_0j0
  · exact n12376_0_0j1
  · exact n12376_0_0j2
  · exact n12376_0_0j3
  · exact n12376_0_0j4
  · exact n12376_0_0j5
  · exact n12376_0_0j6
  · exact n12376_0_0j7
  · exact n12376_0_0j8
  · exact n12376_0_0j9
  · exact n12376_0_0j10
private theorem n12377_0_0j0 : SpanFeatureComponent (atomOwner ⟨12377,by decide⟩) 141 (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12377_0_0v (by simp) n12377_0_0t0
private theorem n12377_0_0j1 : SpanFeatureComponent (atomOwner ⟨12377,by decide⟩) 141 (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12377_0_0v (by simp) n12377_0_0t1
private theorem n12377_0_0j2 : SpanFeatureComponent (atomOwner ⟨12377,by decide⟩) 141 (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12377_0_0v (by simp) n12377_0_0t2
private theorem n12377_0_0j3 : SpanFeatureComponent (atomOwner ⟨12377,by decide⟩) 141 (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12377_0_0v (by simp) n12377_0_0t3
private theorem n12377_0_0j5 : SpanFeatureComponent (atomOwner ⟨12377,by decide⟩) 141 (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12377_0_0v (by simp) n12377_0_0t5
private theorem n12377_0_0j6 : SpanFeatureComponent (atomOwner ⟨12377,by decide⟩) 141 (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12377_0_0v (fun _ => activeSpan141) n12377_0_0t6
private theorem n12377_0_0j7 : SpanFeatureComponent (atomOwner ⟨12377,by decide⟩) 141 (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12377_0_0v (by simp) n12377_0_0t7
private theorem n12377_0_0j8 : SpanFeatureComponent (atomOwner ⟨12377,by decide⟩) 141 (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12377_0_0v (by simp) n12377_0_0t8
private theorem n12377_0_0j9 : SpanFeatureComponent (atomOwner ⟨12377,by decide⟩) 141 (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12377_0_0v (by simp) n12377_0_0t9
private theorem n12377_0_0j4 : SpanFeatureComponent (atomOwner ⟨12377,by decide⟩) 141 (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12377_valid endpointValue12378_valid endpointPass12377_4
private theorem n12377_0_0j10 : SpanFeatureComponent (atomOwner ⟨12377,by decide⟩) 141 (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12377_valid endpointValue12378_valid endpointPass12377_10
theorem atomReplay12377 : Numerics.SpanFeatureBounds (atomOwner ⟨12377,by decide⟩) (atomSpan ⟨12377,by decide⟩) (atomLeft ⟨12377,by decide⟩) (atomRight ⟨12377,by decide⟩) := by
  have hs : atomSpan ⟨12377,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12377,by decide⟩ = (⟨3997840879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12377,by decide⟩ = (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12377_0_0j0
  · exact n12377_0_0j1
  · exact n12377_0_0j2
  · exact n12377_0_0j3
  · exact n12377_0_0j4
  · exact n12377_0_0j5
  · exact n12377_0_0j6
  · exact n12377_0_0j7
  · exact n12377_0_0j8
  · exact n12377_0_0j9
  · exact n12377_0_0j10
private theorem n12378_0_0j0 : SpanFeatureComponent (atomOwner ⟨12378,by decide⟩) 141 (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) (⟨18508949,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12378_0_0v (by simp) n12378_0_0t0
private theorem n12378_0_0j1 : SpanFeatureComponent (atomOwner ⟨12378,by decide⟩) 141 (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) (⟨18508949,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12378_0_0v (by simp) n12378_0_0t1
private theorem n12378_0_0j2 : SpanFeatureComponent (atomOwner ⟨12378,by decide⟩) 141 (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) (⟨18508949,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12378_0_0v (by simp) n12378_0_0t2
private theorem n12378_0_0j3 : SpanFeatureComponent (atomOwner ⟨12378,by decide⟩) 141 (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) (⟨18508949,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12378_0_0v (by simp) n12378_0_0t3
private theorem n12378_0_0j5 : SpanFeatureComponent (atomOwner ⟨12378,by decide⟩) 141 (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) (⟨18508949,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12378_0_0v (by simp) n12378_0_0t5
private theorem n12378_0_0j6 : SpanFeatureComponent (atomOwner ⟨12378,by decide⟩) 141 (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) (⟨18508949,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12378_0_0v (fun _ => activeSpan141) n12378_0_0t6
private theorem n12378_0_0j7 : SpanFeatureComponent (atomOwner ⟨12378,by decide⟩) 141 (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) (⟨18508949,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12378_0_0v (by simp) n12378_0_0t7
private theorem n12378_0_0j8 : SpanFeatureComponent (atomOwner ⟨12378,by decide⟩) 141 (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) (⟨18508949,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12378_0_0v (by simp) n12378_0_0t8
private theorem n12378_0_0j9 : SpanFeatureComponent (atomOwner ⟨12378,by decide⟩) 141 (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) (⟨18508949,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12378_0_0v (by simp) n12378_0_0t9
private theorem n12378_0_0j4 : SpanFeatureComponent (atomOwner ⟨12378,by decide⟩) 141 (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) (⟨18508949,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12378_valid endpointValue12379_valid endpointPass12378_4
private theorem n12378_0_0j10 : SpanFeatureComponent (atomOwner ⟨12378,by decide⟩) 141 (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) (⟨18508949,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12378_valid endpointValue12379_valid endpointPass12378_10
theorem atomReplay12378 : Numerics.SpanFeatureBounds (atomOwner ⟨12378,by decide⟩) (atomSpan ⟨12378,by decide⟩) (atomLeft ⟨12378,by decide⟩) (atomRight ⟨12378,by decide⟩) := by
  have hs : atomSpan ⟨12378,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12378,by decide⟩ = (⟨31983094981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12378,by decide⟩ = (⟨18508949,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12378_0_0j0
  · exact n12378_0_0j1
  · exact n12378_0_0j2
  · exact n12378_0_0j3
  · exact n12378_0_0j4
  · exact n12378_0_0j5
  · exact n12378_0_0j6
  · exact n12378_0_0j7
  · exact n12378_0_0j8
  · exact n12378_0_0j9
  · exact n12378_0_0j10
private theorem n12379_0_0j0 : SpanFeatureComponent (atomOwner ⟨12379,by decide⟩) 141 (⟨18508949,26214400,by decide,by decide⟩ : ℚ) (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12379_0_0v (by simp) n12379_0_0t0
private theorem n12379_0_0j1 : SpanFeatureComponent (atomOwner ⟨12379,by decide⟩) 141 (⟨18508949,26214400,by decide,by decide⟩ : ℚ) (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12379_0_0v (by simp) n12379_0_0t1
private theorem n12379_0_0j2 : SpanFeatureComponent (atomOwner ⟨12379,by decide⟩) 141 (⟨18508949,26214400,by decide,by decide⟩ : ℚ) (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12379_0_0v (by simp) n12379_0_0t2
private theorem n12379_0_0j3 : SpanFeatureComponent (atomOwner ⟨12379,by decide⟩) 141 (⟨18508949,26214400,by decide,by decide⟩ : ℚ) (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12379_0_0v (by simp) n12379_0_0t3
private theorem n12379_0_0j5 : SpanFeatureComponent (atomOwner ⟨12379,by decide⟩) 141 (⟨18508949,26214400,by decide,by decide⟩ : ℚ) (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12379_0_0v (by simp) n12379_0_0t5
private theorem n12379_0_0j6 : SpanFeatureComponent (atomOwner ⟨12379,by decide⟩) 141 (⟨18508949,26214400,by decide,by decide⟩ : ℚ) (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12379_0_0v (fun _ => activeSpan141) n12379_0_0t6
private theorem n12379_0_0j7 : SpanFeatureComponent (atomOwner ⟨12379,by decide⟩) 141 (⟨18508949,26214400,by decide,by decide⟩ : ℚ) (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12379_0_0v (by simp) n12379_0_0t7
private theorem n12379_0_0j8 : SpanFeatureComponent (atomOwner ⟨12379,by decide⟩) 141 (⟨18508949,26214400,by decide,by decide⟩ : ℚ) (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12379_0_0v (by simp) n12379_0_0t8
private theorem n12379_0_0j9 : SpanFeatureComponent (atomOwner ⟨12379,by decide⟩) 141 (⟨18508949,26214400,by decide,by decide⟩ : ℚ) (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12379_0_0v (by simp) n12379_0_0t9
private theorem n12379_0_0j4 : SpanFeatureComponent (atomOwner ⟨12379,by decide⟩) 141 (⟨18508949,26214400,by decide,by decide⟩ : ℚ) (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12379_valid endpointValue12380_valid endpointPass12379_4
private theorem n12379_0_0j10 : SpanFeatureComponent (atomOwner ⟨12379,by decide⟩) 141 (⟨18508949,26214400,by decide,by decide⟩ : ℚ) (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12379_valid endpointValue12380_valid endpointPass12379_10
theorem atomReplay12379 : Numerics.SpanFeatureBounds (atomOwner ⟨12379,by decide⟩) (atomSpan ⟨12379,by decide⟩) (atomLeft ⟨12379,by decide⟩) (atomRight ⟨12379,by decide⟩) := by
  have hs : atomSpan ⟨12379,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12379,by decide⟩ = (⟨18508949,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12379,by decide⟩ = (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12379_0_0j0
  · exact n12379_0_0j1
  · exact n12379_0_0j2
  · exact n12379_0_0j3
  · exact n12379_0_0j4
  · exact n12379_0_0j5
  · exact n12379_0_0j6
  · exact n12379_0_0j7
  · exact n12379_0_0j8
  · exact n12379_0_0j9
  · exact n12379_0_0j10
private theorem n12380_0_0j0 : SpanFeatureComponent (atomOwner ⟨12380,by decide⟩) 141 (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12380_0_0v (by simp) n12380_0_0t0
private theorem n12380_0_0j1 : SpanFeatureComponent (atomOwner ⟨12380,by decide⟩) 141 (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12380_0_0v (by simp) n12380_0_0t1
private theorem n12380_0_0j2 : SpanFeatureComponent (atomOwner ⟨12380,by decide⟩) 141 (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12380_0_0v (by simp) n12380_0_0t2
private theorem n12380_0_0j3 : SpanFeatureComponent (atomOwner ⟨12380,by decide⟩) 141 (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12380_0_0v (by simp) n12380_0_0t3
private theorem n12380_0_0j5 : SpanFeatureComponent (atomOwner ⟨12380,by decide⟩) 141 (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12380_0_0v (by simp) n12380_0_0t5
private theorem n12380_0_0j6 : SpanFeatureComponent (atomOwner ⟨12380,by decide⟩) 141 (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12380_0_0v (fun _ => activeSpan141) n12380_0_0t6
private theorem n12380_0_0j7 : SpanFeatureComponent (atomOwner ⟨12380,by decide⟩) 141 (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12380_0_0v (by simp) n12380_0_0t7
private theorem n12380_0_0j8 : SpanFeatureComponent (atomOwner ⟨12380,by decide⟩) 141 (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12380_0_0v (by simp) n12380_0_0t8
private theorem n12380_0_0j9 : SpanFeatureComponent (atomOwner ⟨12380,by decide⟩) 141 (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12380_0_0v (by simp) n12380_0_0t9
private theorem n12380_0_0j4 : SpanFeatureComponent (atomOwner ⟨12380,by decide⟩) 141 (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12380_valid endpointValue12381_valid endpointPass12380_4
private theorem n12380_0_0j10 : SpanFeatureComponent (atomOwner ⟨12380,by decide⟩) 141 (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12380_valid endpointValue12381_valid endpointPass12380_10
theorem atomReplay12380 : Numerics.SpanFeatureBounds (atomOwner ⟨12380,by decide⟩) (atomSpan ⟨12380,by decide⟩) (atomLeft ⟨12380,by decide⟩) (atomRight ⟨12380,by decide⟩) := by
  have hs : atomSpan ⟨12380,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12380,by decide⟩ = (⟨31983833699,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12380,by decide⟩ = (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12380_0_0j0
  · exact n12380_0_0j1
  · exact n12380_0_0j2
  · exact n12380_0_0j3
  · exact n12380_0_0j4
  · exact n12380_0_0j5
  · exact n12380_0_0j6
  · exact n12380_0_0j7
  · exact n12380_0_0j8
  · exact n12380_0_0j9
  · exact n12380_0_0j10
private theorem n12381_0_0j0 : SpanFeatureComponent (atomOwner ⟨12381,by decide⟩) 141 (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12381_0_0v (by simp) n12381_0_0t0
private theorem n12381_0_0j1 : SpanFeatureComponent (atomOwner ⟨12381,by decide⟩) 141 (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12381_0_0v (by simp) n12381_0_0t1
private theorem n12381_0_0j2 : SpanFeatureComponent (atomOwner ⟨12381,by decide⟩) 141 (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12381_0_0v (by simp) n12381_0_0t2
private theorem n12381_0_0j3 : SpanFeatureComponent (atomOwner ⟨12381,by decide⟩) 141 (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12381_0_0v (by simp) n12381_0_0t3
private theorem n12381_0_0j5 : SpanFeatureComponent (atomOwner ⟨12381,by decide⟩) 141 (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12381_0_0v (by simp) n12381_0_0t5
private theorem n12381_0_0j6 : SpanFeatureComponent (atomOwner ⟨12381,by decide⟩) 141 (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12381_0_0v (fun _ => activeSpan141) n12381_0_0t6
private theorem n12381_0_0j7 : SpanFeatureComponent (atomOwner ⟨12381,by decide⟩) 141 (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12381_0_0v (by simp) n12381_0_0t7
private theorem n12381_0_0j8 : SpanFeatureComponent (atomOwner ⟨12381,by decide⟩) 141 (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12381_0_0v (by simp) n12381_0_0t8
private theorem n12381_0_0j9 : SpanFeatureComponent (atomOwner ⟨12381,by decide⟩) 141 (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12381_0_0v (by simp) n12381_0_0t9
private theorem n12381_0_0j4 : SpanFeatureComponent (atomOwner ⟨12381,by decide⟩) 141 (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12381_valid endpointValue12382_valid endpointPass12381_4
private theorem n12381_0_0j10 : SpanFeatureComponent (atomOwner ⟨12381,by decide⟩) 141 (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12381_valid endpointValue12382_valid endpointPass12381_10
theorem atomReplay12381 : Numerics.SpanFeatureBounds (atomOwner ⟨12381,by decide⟩) (atomSpan ⟨12381,by decide⟩) (atomLeft ⟨12381,by decide⟩) (atomRight ⟨12381,by decide⟩) := by
  have hs : atomSpan ⟨12381,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12381,by decide⟩ = (⟨3998025557,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12381,by decide⟩ = (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12381_0_0j0
  · exact n12381_0_0j1
  · exact n12381_0_0j2
  · exact n12381_0_0j3
  · exact n12381_0_0j4
  · exact n12381_0_0j5
  · exact n12381_0_0j6
  · exact n12381_0_0j7
  · exact n12381_0_0j8
  · exact n12381_0_0j9
  · exact n12381_0_0j10
private theorem n12382_0_0j0 : SpanFeatureComponent (atomOwner ⟨12382,by decide⟩) 141 (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) (⟨62470603,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12382_0_0v (by simp) n12382_0_0t0
private theorem n12382_0_0j1 : SpanFeatureComponent (atomOwner ⟨12382,by decide⟩) 141 (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) (⟨62470603,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12382_0_0v (by simp) n12382_0_0t1
private theorem n12382_0_0j2 : SpanFeatureComponent (atomOwner ⟨12382,by decide⟩) 141 (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) (⟨62470603,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12382_0_0v (by simp) n12382_0_0t2
private theorem n12382_0_0j3 : SpanFeatureComponent (atomOwner ⟨12382,by decide⟩) 141 (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) (⟨62470603,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12382_0_0v (by simp) n12382_0_0t3
private theorem n12382_0_0j5 : SpanFeatureComponent (atomOwner ⟨12382,by decide⟩) 141 (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) (⟨62470603,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12382_0_0v (by simp) n12382_0_0t5
private theorem n12382_0_0j6 : SpanFeatureComponent (atomOwner ⟨12382,by decide⟩) 141 (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) (⟨62470603,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12382_0_0v (fun _ => activeSpan141) n12382_0_0t6
private theorem n12382_0_0j7 : SpanFeatureComponent (atomOwner ⟨12382,by decide⟩) 141 (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) (⟨62470603,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12382_0_0v (by simp) n12382_0_0t7
private theorem n12382_0_0j8 : SpanFeatureComponent (atomOwner ⟨12382,by decide⟩) 141 (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) (⟨62470603,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12382_0_0v (by simp) n12382_0_0t8
private theorem n12382_0_0j9 : SpanFeatureComponent (atomOwner ⟨12382,by decide⟩) 141 (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) (⟨62470603,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12382_0_0v (by simp) n12382_0_0t9
private theorem n12382_0_0j4 : SpanFeatureComponent (atomOwner ⟨12382,by decide⟩) 141 (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) (⟨62470603,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12382_valid endpointValue12383_valid endpointPass12382_4
private theorem n12382_0_0j10 : SpanFeatureComponent (atomOwner ⟨12382,by decide⟩) 141 (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) (⟨62470603,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12382_valid endpointValue12383_valid endpointPass12382_10
theorem atomReplay12382 : Numerics.SpanFeatureBounds (atomOwner ⟨12382,by decide⟩) (atomSpan ⟨12382,by decide⟩) (atomLeft ⟨12382,by decide⟩) (atomRight ⟨12382,by decide⟩) := by
  have hs : atomSpan ⟨12382,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12382,by decide⟩ = (⟨1184613931,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12382,by decide⟩ = (⟨62470603,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12382_0_0j0
  · exact n12382_0_0j1
  · exact n12382_0_0j2
  · exact n12382_0_0j3
  · exact n12382_0_0j4
  · exact n12382_0_0j5
  · exact n12382_0_0j6
  · exact n12382_0_0j7
  · exact n12382_0_0j8
  · exact n12382_0_0j9
  · exact n12382_0_0j10
private theorem n12383_0_0j0 : SpanFeatureComponent (atomOwner ⟨12383,by decide⟩) 141 (⟨62470603,88473600,by decide,by decide⟩ : ℚ) (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12383_0_0v (by simp) n12383_0_0t0
private theorem n12383_0_0j1 : SpanFeatureComponent (atomOwner ⟨12383,by decide⟩) 141 (⟨62470603,88473600,by decide,by decide⟩ : ℚ) (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12383_0_0v (by simp) n12383_0_0t1
private theorem n12383_0_0j2 : SpanFeatureComponent (atomOwner ⟨12383,by decide⟩) 141 (⟨62470603,88473600,by decide,by decide⟩ : ℚ) (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12383_0_0v (by simp) n12383_0_0t2
private theorem n12383_0_0j3 : SpanFeatureComponent (atomOwner ⟨12383,by decide⟩) 141 (⟨62470603,88473600,by decide,by decide⟩ : ℚ) (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12383_0_0v (by simp) n12383_0_0t3
private theorem n12383_0_0j5 : SpanFeatureComponent (atomOwner ⟨12383,by decide⟩) 141 (⟨62470603,88473600,by decide,by decide⟩ : ℚ) (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12383_0_0v (by simp) n12383_0_0t5
private theorem n12383_0_0j6 : SpanFeatureComponent (atomOwner ⟨12383,by decide⟩) 141 (⟨62470603,88473600,by decide,by decide⟩ : ℚ) (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12383_0_0v (fun _ => activeSpan141) n12383_0_0t6
private theorem n12383_0_0j7 : SpanFeatureComponent (atomOwner ⟨12383,by decide⟩) 141 (⟨62470603,88473600,by decide,by decide⟩ : ℚ) (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12383_0_0v (by simp) n12383_0_0t7
private theorem n12383_0_0j8 : SpanFeatureComponent (atomOwner ⟨12383,by decide⟩) 141 (⟨62470603,88473600,by decide,by decide⟩ : ℚ) (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12383_0_0v (by simp) n12383_0_0t8
private theorem n12383_0_0j9 : SpanFeatureComponent (atomOwner ⟨12383,by decide⟩) 141 (⟨62470603,88473600,by decide,by decide⟩ : ℚ) (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12383_0_0v (by simp) n12383_0_0t9
private theorem n12383_0_0j4 : SpanFeatureComponent (atomOwner ⟨12383,by decide⟩) 141 (⟨62470603,88473600,by decide,by decide⟩ : ℚ) (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12383_valid endpointValue12384_valid endpointPass12383_4
private theorem n12383_0_0j10 : SpanFeatureComponent (atomOwner ⟨12383,by decide⟩) 141 (⟨62470603,88473600,by decide,by decide⟩ : ℚ) (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12383_valid endpointValue12384_valid endpointPass12383_10
theorem atomReplay12383 : Numerics.SpanFeatureBounds (atomOwner ⟨12383,by decide⟩) (atomSpan ⟨12383,by decide⟩) (atomLeft ⟨12383,by decide⟩) (atomRight ⟨12383,by decide⟩) := by
  have hs : atomSpan ⟨12383,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12383,by decide⟩ = (⟨62470603,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12383,by decide⟩ = (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12383_0_0j0
  · exact n12383_0_0j1
  · exact n12383_0_0j2
  · exact n12383_0_0j3
  · exact n12383_0_0j4
  · exact n12383_0_0j5
  · exact n12383_0_0j6
  · exact n12383_0_0j7
  · exact n12383_0_0j8
  · exact n12383_0_0j9
  · exact n12383_0_0j10

theorem replayPart386 : CoversIndices AtomReplayed 12352 12384 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12352 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12352
  · intro h
    exact atomReplay12353
  · intro h
    exact atomReplay12354
  · intro h
    exact atomReplay12355
  · intro h
    exact atomReplay12356
  · intro h
    exact atomReplay12357
  · intro h
    exact atomReplay12358
  · intro h
    exact atomReplay12359
  · intro h
    exact atomReplay12360
  · intro h
    exact atomReplay12361
  · intro h
    exact atomReplay12362
  · intro h
    exact atomReplay12363
  · intro h
    exact atomReplay12364
  · intro h
    exact atomReplay12365
  · intro h
    exact atomReplay12366
  · intro h
    exact atomReplay12367
  · intro h
    exact atomReplay12368
  · intro h
    exact atomReplay12369
  · intro h
    exact atomReplay12370
  · intro h
    exact atomReplay12371
  · intro h
    exact atomReplay12372
  · intro h
    exact atomReplay12373
  · intro h
    exact atomReplay12374
  · intro h
    exact atomReplay12375
  · intro h
    exact atomReplay12376
  · intro h
    exact atomReplay12377
  · intro h
    exact atomReplay12378
  · intro h
    exact atomReplay12379
  · intro h
    exact atomReplay12380
  · intro h
    exact atomReplay12381
  · intro h
    exact atomReplay12382
  · intro h
    exact atomReplay12383
end Frankl.CertificateFeature
