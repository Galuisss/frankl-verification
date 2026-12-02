import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part384
import Frankl.CertificateFeatureReplay.Part382
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12288_0_0j0 : SpanFeatureComponent (atomOwner ⟨12288,by decide⟩) 141 (⟨499238081,707788800,by decide,by decide⟩ : ℚ) (⟨147924627,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12288_0_0v (by simp) n12288_0_0t0
private theorem n12288_0_0j1 : SpanFeatureComponent (atomOwner ⟨12288,by decide⟩) 141 (⟨499238081,707788800,by decide,by decide⟩ : ℚ) (⟨147924627,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12288_0_0v (by simp) n12288_0_0t1
private theorem n12288_0_0j2 : SpanFeatureComponent (atomOwner ⟨12288,by decide⟩) 141 (⟨499238081,707788800,by decide,by decide⟩ : ℚ) (⟨147924627,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12288_0_0v (by simp) n12288_0_0t2
private theorem n12288_0_0j3 : SpanFeatureComponent (atomOwner ⟨12288,by decide⟩) 141 (⟨499238081,707788800,by decide,by decide⟩ : ℚ) (⟨147924627,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12288_0_0v (by simp) n12288_0_0t3
private theorem n12288_0_0j5 : SpanFeatureComponent (atomOwner ⟨12288,by decide⟩) 141 (⟨499238081,707788800,by decide,by decide⟩ : ℚ) (⟨147924627,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12288_0_0v (by simp) n12288_0_0t5
private theorem n12288_0_0j6 : SpanFeatureComponent (atomOwner ⟨12288,by decide⟩) 141 (⟨499238081,707788800,by decide,by decide⟩ : ℚ) (⟨147924627,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12288_0_0v (fun _ => activeSpan141) n12288_0_0t6
private theorem n12288_0_0j7 : SpanFeatureComponent (atomOwner ⟨12288,by decide⟩) 141 (⟨499238081,707788800,by decide,by decide⟩ : ℚ) (⟨147924627,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12288_0_0v (by simp) n12288_0_0t7
private theorem n12288_0_0j8 : SpanFeatureComponent (atomOwner ⟨12288,by decide⟩) 141 (⟨499238081,707788800,by decide,by decide⟩ : ℚ) (⟨147924627,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12288_0_0v (by simp) n12288_0_0t8
private theorem n12288_0_0j9 : SpanFeatureComponent (atomOwner ⟨12288,by decide⟩) 141 (⟨499238081,707788800,by decide,by decide⟩ : ℚ) (⟨147924627,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12288_0_0v (by simp) n12288_0_0t9
private theorem n12288_0_0j4 : SpanFeatureComponent (atomOwner ⟨12288,by decide⟩) 141 (⟨499238081,707788800,by decide,by decide⟩ : ℚ) (⟨147924627,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12288_valid endpointValue12289_valid endpointPass12288_4
private theorem n12288_0_0j10 : SpanFeatureComponent (atomOwner ⟨12288,by decide⟩) 141 (⟨499238081,707788800,by decide,by decide⟩ : ℚ) (⟨147924627,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12288_valid endpointValue12289_valid endpointPass12288_10
theorem atomReplay12288 : Numerics.SpanFeatureBounds (atomOwner ⟨12288,by decide⟩) (atomSpan ⟨12288,by decide⟩) (atomLeft ⟨12288,by decide⟩) (atomRight ⟨12288,by decide⟩) := by
  have hs : atomSpan ⟨12288,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12288,by decide⟩ = (⟨499238081,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12288,by decide⟩ = (⟨147924627,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12288_0_0j0
  · exact n12288_0_0j1
  · exact n12288_0_0j2
  · exact n12288_0_0j3
  · exact n12288_0_0j4
  · exact n12288_0_0j5
  · exact n12288_0_0j6
  · exact n12288_0_0j7
  · exact n12288_0_0j8
  · exact n12288_0_0j9
  · exact n12288_0_0j10
private theorem n12289_0_0j0 : SpanFeatureComponent (atomOwner ⟨12289,by decide⟩) 141 (⟨147924627,209715200,by decide,by decide⟩ : ℚ) (⟨3809,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12289_0_0v (by simp) n12289_0_0t0
private theorem n12289_0_0j1 : SpanFeatureComponent (atomOwner ⟨12289,by decide⟩) 141 (⟨147924627,209715200,by decide,by decide⟩ : ℚ) (⟨3809,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12289_0_0v (by simp) n12289_0_0t1
private theorem n12289_0_0j2 : SpanFeatureComponent (atomOwner ⟨12289,by decide⟩) 141 (⟨147924627,209715200,by decide,by decide⟩ : ℚ) (⟨3809,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12289_0_0v (by simp) n12289_0_0t2
private theorem n12289_0_0j3 : SpanFeatureComponent (atomOwner ⟨12289,by decide⟩) 141 (⟨147924627,209715200,by decide,by decide⟩ : ℚ) (⟨3809,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12289_0_0v (by simp) n12289_0_0t3
private theorem n12289_0_0j5 : SpanFeatureComponent (atomOwner ⟨12289,by decide⟩) 141 (⟨147924627,209715200,by decide,by decide⟩ : ℚ) (⟨3809,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12289_0_0v (by simp) n12289_0_0t5
private theorem n12289_0_0j6 : SpanFeatureComponent (atomOwner ⟨12289,by decide⟩) 141 (⟨147924627,209715200,by decide,by decide⟩ : ℚ) (⟨3809,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12289_0_0v (fun _ => activeSpan141) n12289_0_0t6
private theorem n12289_0_0j7 : SpanFeatureComponent (atomOwner ⟨12289,by decide⟩) 141 (⟨147924627,209715200,by decide,by decide⟩ : ℚ) (⟨3809,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12289_0_0v (by simp) n12289_0_0t7
private theorem n12289_0_0j8 : SpanFeatureComponent (atomOwner ⟨12289,by decide⟩) 141 (⟨147924627,209715200,by decide,by decide⟩ : ℚ) (⟨3809,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12289_0_0v (by simp) n12289_0_0t8
private theorem n12289_0_0j9 : SpanFeatureComponent (atomOwner ⟨12289,by decide⟩) 141 (⟨147924627,209715200,by decide,by decide⟩ : ℚ) (⟨3809,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12289_0_0v (by simp) n12289_0_0t9
private theorem n12289_0_0j4 : SpanFeatureComponent (atomOwner ⟨12289,by decide⟩) 141 (⟨147924627,209715200,by decide,by decide⟩ : ℚ) (⟨3809,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12289_valid endpointValue12290_valid endpointPass12289_4
private theorem n12289_0_0j10 : SpanFeatureComponent (atomOwner ⟨12289,by decide⟩) 141 (⟨147924627,209715200,by decide,by decide⟩ : ℚ) (⟨3809,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12289_valid endpointValue12290_valid endpointPass12289_10
theorem atomReplay12289 : Numerics.SpanFeatureBounds (atomOwner ⟨12289,by decide⟩) (atomSpan ⟨12289,by decide⟩) (atomLeft ⟨12289,by decide⟩) (atomRight ⟨12289,by decide⟩) := by
  have hs : atomSpan ⟨12289,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12289,by decide⟩ = (⟨147924627,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12289,by decide⟩ = (⟨3809,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12289_0_0j0
  · exact n12289_0_0j1
  · exact n12289_0_0j2
  · exact n12289_0_0j3
  · exact n12289_0_0j4
  · exact n12289_0_0j5
  · exact n12289_0_0j6
  · exact n12289_0_0j7
  · exact n12289_0_0j8
  · exact n12289_0_0j9
  · exact n12289_0_0j10
private theorem n12290_0_0j0 : SpanFeatureComponent (atomOwner ⟨12290,by decide⟩) 141 (⟨3809,5400,by decide,by decide⟩ : ℚ) (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12290_0_0v (by simp) n12290_0_0t0
private theorem n12290_0_0j1 : SpanFeatureComponent (atomOwner ⟨12290,by decide⟩) 141 (⟨3809,5400,by decide,by decide⟩ : ℚ) (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12290_0_0v (by simp) n12290_0_0t1
private theorem n12290_0_0j2 : SpanFeatureComponent (atomOwner ⟨12290,by decide⟩) 141 (⟨3809,5400,by decide,by decide⟩ : ℚ) (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12290_0_0v (by simp) n12290_0_0t2
private theorem n12290_0_0j3 : SpanFeatureComponent (atomOwner ⟨12290,by decide⟩) 141 (⟨3809,5400,by decide,by decide⟩ : ℚ) (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12290_0_0v (by simp) n12290_0_0t3
private theorem n12290_0_0j5 : SpanFeatureComponent (atomOwner ⟨12290,by decide⟩) 141 (⟨3809,5400,by decide,by decide⟩ : ℚ) (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12290_0_0v (by simp) n12290_0_0t5
private theorem n12290_0_0j6 : SpanFeatureComponent (atomOwner ⟨12290,by decide⟩) 141 (⟨3809,5400,by decide,by decide⟩ : ℚ) (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12290_0_0v (fun _ => activeSpan141) n12290_0_0t6
private theorem n12290_0_0j7 : SpanFeatureComponent (atomOwner ⟨12290,by decide⟩) 141 (⟨3809,5400,by decide,by decide⟩ : ℚ) (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12290_0_0v (by simp) n12290_0_0t7
private theorem n12290_0_0j8 : SpanFeatureComponent (atomOwner ⟨12290,by decide⟩) 141 (⟨3809,5400,by decide,by decide⟩ : ℚ) (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12290_0_0v (by simp) n12290_0_0t8
private theorem n12290_0_0j9 : SpanFeatureComponent (atomOwner ⟨12290,by decide⟩) 141 (⟨3809,5400,by decide,by decide⟩ : ℚ) (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12290_0_0v (by simp) n12290_0_0t9
private theorem n12290_0_0j4 : SpanFeatureComponent (atomOwner ⟨12290,by decide⟩) 141 (⟨3809,5400,by decide,by decide⟩ : ℚ) (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12290_valid endpointValue12291_valid endpointPass12290_4
private theorem n12290_0_0j10 : SpanFeatureComponent (atomOwner ⟨12290,by decide⟩) 141 (⟨3809,5400,by decide,by decide⟩ : ℚ) (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12290_valid endpointValue12291_valid endpointPass12290_10
theorem atomReplay12290 : Numerics.SpanFeatureBounds (atomOwner ⟨12290,by decide⟩) (atomSpan ⟨12290,by decide⟩) (atomLeft ⟨12290,by decide⟩) (atomRight ⟨12290,by decide⟩) := by
  have hs : atomSpan ⟨12290,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12290,by decide⟩ = (⟨3809,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12290,by decide⟩ = (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12290_0_0j0
  · exact n12290_0_0j1
  · exact n12290_0_0j2
  · exact n12290_0_0j3
  · exact n12290_0_0j4
  · exact n12290_0_0j5
  · exact n12290_0_0j6
  · exact n12290_0_0j7
  · exact n12290_0_0j8
  · exact n12290_0_0j9
  · exact n12290_0_0j10
private theorem n12291_0_0j0 : SpanFeatureComponent (atomOwner ⟨12291,by decide⟩) 141 (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) (⟨18491437,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12291_0_0v (by simp) n12291_0_0t0
private theorem n12291_0_0j1 : SpanFeatureComponent (atomOwner ⟨12291,by decide⟩) 141 (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) (⟨18491437,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12291_0_0v (by simp) n12291_0_0t1
private theorem n12291_0_0j2 : SpanFeatureComponent (atomOwner ⟨12291,by decide⟩) 141 (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) (⟨18491437,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12291_0_0v (by simp) n12291_0_0t2
private theorem n12291_0_0j3 : SpanFeatureComponent (atomOwner ⟨12291,by decide⟩) 141 (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) (⟨18491437,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12291_0_0v (by simp) n12291_0_0t3
private theorem n12291_0_0j5 : SpanFeatureComponent (atomOwner ⟨12291,by decide⟩) 141 (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) (⟨18491437,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12291_0_0v (by simp) n12291_0_0t5
private theorem n12291_0_0j6 : SpanFeatureComponent (atomOwner ⟨12291,by decide⟩) 141 (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) (⟨18491437,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12291_0_0v (fun _ => activeSpan141) n12291_0_0t6
private theorem n12291_0_0j7 : SpanFeatureComponent (atomOwner ⟨12291,by decide⟩) 141 (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) (⟨18491437,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12291_0_0v (by simp) n12291_0_0t7
private theorem n12291_0_0j8 : SpanFeatureComponent (atomOwner ⟨12291,by decide⟩) 141 (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) (⟨18491437,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12291_0_0v (by simp) n12291_0_0t8
private theorem n12291_0_0j9 : SpanFeatureComponent (atomOwner ⟨12291,by decide⟩) 141 (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) (⟨18491437,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12291_0_0v (by simp) n12291_0_0t9
private theorem n12291_0_0j4 : SpanFeatureComponent (atomOwner ⟨12291,by decide⟩) 141 (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) (⟨18491437,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12291_valid endpointValue12292_valid endpointPass12291_4
private theorem n12291_0_0j10 : SpanFeatureComponent (atomOwner ⟨12291,by decide⟩) 141 (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) (⟨18491437,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12291_valid endpointValue12292_valid endpointPass12291_10
theorem atomReplay12291 : Numerics.SpanFeatureBounds (atomOwner ⟨12291,by decide⟩) (atomSpan ⟨12291,by decide⟩) (atomLeft ⟨12291,by decide⟩) (atomRight ⟨12291,by decide⟩) := by
  have hs : atomSpan ⟨12291,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12291,by decide⟩ = (⟨3994087807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12291,by decide⟩ = (⟨18491437,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12291_0_0j0
  · exact n12291_0_0j1
  · exact n12291_0_0j2
  · exact n12291_0_0j3
  · exact n12291_0_0j4
  · exact n12291_0_0j5
  · exact n12291_0_0j6
  · exact n12291_0_0j7
  · exact n12291_0_0j8
  · exact n12291_0_0j9
  · exact n12291_0_0j10
private theorem n12292_0_0j0 : SpanFeatureComponent (atomOwner ⟨12292,by decide⟩) 141 (⟨18491437,26214400,by decide,by decide⟩ : ℚ) (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12292_0_0v (by simp) n12292_0_0t0
private theorem n12292_0_0j1 : SpanFeatureComponent (atomOwner ⟨12292,by decide⟩) 141 (⟨18491437,26214400,by decide,by decide⟩ : ℚ) (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12292_0_0v (by simp) n12292_0_0t1
private theorem n12292_0_0j2 : SpanFeatureComponent (atomOwner ⟨12292,by decide⟩) 141 (⟨18491437,26214400,by decide,by decide⟩ : ℚ) (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12292_0_0v (by simp) n12292_0_0t2
private theorem n12292_0_0j3 : SpanFeatureComponent (atomOwner ⟨12292,by decide⟩) 141 (⟨18491437,26214400,by decide,by decide⟩ : ℚ) (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12292_0_0v (by simp) n12292_0_0t3
private theorem n12292_0_0j5 : SpanFeatureComponent (atomOwner ⟨12292,by decide⟩) 141 (⟨18491437,26214400,by decide,by decide⟩ : ℚ) (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12292_0_0v (by simp) n12292_0_0t5
private theorem n12292_0_0j6 : SpanFeatureComponent (atomOwner ⟨12292,by decide⟩) 141 (⟨18491437,26214400,by decide,by decide⟩ : ℚ) (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12292_0_0v (fun _ => activeSpan141) n12292_0_0t6
private theorem n12292_0_0j7 : SpanFeatureComponent (atomOwner ⟨12292,by decide⟩) 141 (⟨18491437,26214400,by decide,by decide⟩ : ℚ) (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12292_0_0v (by simp) n12292_0_0t7
private theorem n12292_0_0j8 : SpanFeatureComponent (atomOwner ⟨12292,by decide⟩) 141 (⟨18491437,26214400,by decide,by decide⟩ : ℚ) (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12292_0_0v (by simp) n12292_0_0t8
private theorem n12292_0_0j9 : SpanFeatureComponent (atomOwner ⟨12292,by decide⟩) 141 (⟨18491437,26214400,by decide,by decide⟩ : ℚ) (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12292_0_0v (by simp) n12292_0_0t9
private theorem n12292_0_0j4 : SpanFeatureComponent (atomOwner ⟨12292,by decide⟩) 141 (⟨18491437,26214400,by decide,by decide⟩ : ℚ) (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12292_valid endpointValue12293_valid endpointPass12292_4
private theorem n12292_0_0j10 : SpanFeatureComponent (atomOwner ⟨12292,by decide⟩) 141 (⟨18491437,26214400,by decide,by decide⟩ : ℚ) (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12292_valid endpointValue12293_valid endpointPass12292_10
theorem atomReplay12292 : Numerics.SpanFeatureBounds (atomOwner ⟨12292,by decide⟩) (atomSpan ⟨12292,by decide⟩) (atomLeft ⟨12292,by decide⟩) (atomRight ⟨12292,by decide⟩) := by
  have hs : atomSpan ⟨12292,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12292,by decide⟩ = (⟨18491437,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12292,by decide⟩ = (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12292_0_0j0
  · exact n12292_0_0j1
  · exact n12292_0_0j2
  · exact n12292_0_0j3
  · exact n12292_0_0j4
  · exact n12292_0_0j5
  · exact n12292_0_0j6
  · exact n12292_0_0j7
  · exact n12292_0_0j8
  · exact n12292_0_0j9
  · exact n12292_0_0j10
private theorem n12293_0_0j0 : SpanFeatureComponent (atomOwner ⟨12293,by decide⟩) 141 (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) (⟨62410591,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12293_0_0v (by simp) n12293_0_0t0
private theorem n12293_0_0j1 : SpanFeatureComponent (atomOwner ⟨12293,by decide⟩) 141 (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) (⟨62410591,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12293_0_0v (by simp) n12293_0_0t1
private theorem n12293_0_0j2 : SpanFeatureComponent (atomOwner ⟨12293,by decide⟩) 141 (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) (⟨62410591,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12293_0_0v (by simp) n12293_0_0t2
private theorem n12293_0_0j3 : SpanFeatureComponent (atomOwner ⟨12293,by decide⟩) 141 (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) (⟨62410591,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12293_0_0v (by simp) n12293_0_0t3
private theorem n12293_0_0j5 : SpanFeatureComponent (atomOwner ⟨12293,by decide⟩) 141 (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) (⟨62410591,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12293_0_0v (by simp) n12293_0_0t5
private theorem n12293_0_0j6 : SpanFeatureComponent (atomOwner ⟨12293,by decide⟩) 141 (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) (⟨62410591,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12293_0_0v (fun _ => activeSpan141) n12293_0_0t6
private theorem n12293_0_0j7 : SpanFeatureComponent (atomOwner ⟨12293,by decide⟩) 141 (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) (⟨62410591,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12293_0_0v (by simp) n12293_0_0t7
private theorem n12293_0_0j8 : SpanFeatureComponent (atomOwner ⟨12293,by decide⟩) 141 (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) (⟨62410591,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12293_0_0v (by simp) n12293_0_0t8
private theorem n12293_0_0j9 : SpanFeatureComponent (atomOwner ⟨12293,by decide⟩) 141 (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) (⟨62410591,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12293_0_0v (by simp) n12293_0_0t9
private theorem n12293_0_0j4 : SpanFeatureComponent (atomOwner ⟨12293,by decide⟩) 141 (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) (⟨62410591,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12293_valid endpointValue12294_valid endpointPass12293_4
private theorem n12293_0_0j10 : SpanFeatureComponent (atomOwner ⟨12293,by decide⟩) 141 (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) (⟨62410591,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12293_valid endpointValue12294_valid endpointPass12293_10
theorem atomReplay12293 : Numerics.SpanFeatureBounds (atomOwner ⟨12293,by decide⟩) (atomSpan ⟨12293,by decide⟩) (atomLeft ⟨12293,by decide⟩) (atomRight ⟨12293,by decide⟩) := by
  have hs : atomSpan ⟨12293,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12293,by decide⟩ = (⟨3994213733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12293,by decide⟩ = (⟨62410591,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12293_0_0j0
  · exact n12293_0_0j1
  · exact n12293_0_0j2
  · exact n12293_0_0j3
  · exact n12293_0_0j4
  · exact n12293_0_0j5
  · exact n12293_0_0j6
  · exact n12293_0_0j7
  · exact n12293_0_0j8
  · exact n12293_0_0j9
  · exact n12293_0_0j10
private theorem n12294_0_0j0 : SpanFeatureComponent (atomOwner ⟨12294,by decide⟩) 141 (⟨62410591,88473600,by decide,by decide⟩ : ℚ) (⟨147938617,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12294_0_0v (by simp) n12294_0_0t0
private theorem n12294_0_0j1 : SpanFeatureComponent (atomOwner ⟨12294,by decide⟩) 141 (⟨62410591,88473600,by decide,by decide⟩ : ℚ) (⟨147938617,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12294_0_0v (by simp) n12294_0_0t1
private theorem n12294_0_0j2 : SpanFeatureComponent (atomOwner ⟨12294,by decide⟩) 141 (⟨62410591,88473600,by decide,by decide⟩ : ℚ) (⟨147938617,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12294_0_0v (by simp) n12294_0_0t2
private theorem n12294_0_0j3 : SpanFeatureComponent (atomOwner ⟨12294,by decide⟩) 141 (⟨62410591,88473600,by decide,by decide⟩ : ℚ) (⟨147938617,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12294_0_0v (by simp) n12294_0_0t3
private theorem n12294_0_0j5 : SpanFeatureComponent (atomOwner ⟨12294,by decide⟩) 141 (⟨62410591,88473600,by decide,by decide⟩ : ℚ) (⟨147938617,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12294_0_0v (by simp) n12294_0_0t5
private theorem n12294_0_0j6 : SpanFeatureComponent (atomOwner ⟨12294,by decide⟩) 141 (⟨62410591,88473600,by decide,by decide⟩ : ℚ) (⟨147938617,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12294_0_0v (fun _ => activeSpan141) n12294_0_0t6
private theorem n12294_0_0j7 : SpanFeatureComponent (atomOwner ⟨12294,by decide⟩) 141 (⟨62410591,88473600,by decide,by decide⟩ : ℚ) (⟨147938617,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12294_0_0v (by simp) n12294_0_0t7
private theorem n12294_0_0j8 : SpanFeatureComponent (atomOwner ⟨12294,by decide⟩) 141 (⟨62410591,88473600,by decide,by decide⟩ : ℚ) (⟨147938617,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12294_0_0v (by simp) n12294_0_0t8
private theorem n12294_0_0j9 : SpanFeatureComponent (atomOwner ⟨12294,by decide⟩) 141 (⟨62410591,88473600,by decide,by decide⟩ : ℚ) (⟨147938617,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12294_0_0v (by simp) n12294_0_0t9
private theorem n12294_0_0j4 : SpanFeatureComponent (atomOwner ⟨12294,by decide⟩) 141 (⟨62410591,88473600,by decide,by decide⟩ : ℚ) (⟨147938617,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12294_valid endpointValue12295_valid endpointPass12294_4
private theorem n12294_0_0j10 : SpanFeatureComponent (atomOwner ⟨12294,by decide⟩) 141 (⟨62410591,88473600,by decide,by decide⟩ : ℚ) (⟨147938617,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12294_valid endpointValue12295_valid endpointPass12294_10
theorem atomReplay12294 : Numerics.SpanFeatureBounds (atomOwner ⟨12294,by decide⟩) (atomSpan ⟨12294,by decide⟩) (atomLeft ⟨12294,by decide⟩) (atomRight ⟨12294,by decide⟩) := by
  have hs : atomSpan ⟨12294,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12294,by decide⟩ = (⟨62410591,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12294,by decide⟩ = (⟨147938617,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12294_0_0j0
  · exact n12294_0_0j1
  · exact n12294_0_0j2
  · exact n12294_0_0j3
  · exact n12294_0_0j4
  · exact n12294_0_0j5
  · exact n12294_0_0j6
  · exact n12294_0_0j7
  · exact n12294_0_0j8
  · exact n12294_0_0j9
  · exact n12294_0_0j10
private theorem n12295_0_0j0 : SpanFeatureComponent (atomOwner ⟨12295,by decide⟩) 141 (⟨147938617,209715200,by decide,by decide⟩ : ℚ) (⟨499301029,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12295_0_0v (by simp) n12295_0_0t0
private theorem n12295_0_0j1 : SpanFeatureComponent (atomOwner ⟨12295,by decide⟩) 141 (⟨147938617,209715200,by decide,by decide⟩ : ℚ) (⟨499301029,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12295_0_0v (by simp) n12295_0_0t1
private theorem n12295_0_0j2 : SpanFeatureComponent (atomOwner ⟨12295,by decide⟩) 141 (⟨147938617,209715200,by decide,by decide⟩ : ℚ) (⟨499301029,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12295_0_0v (by simp) n12295_0_0t2
private theorem n12295_0_0j3 : SpanFeatureComponent (atomOwner ⟨12295,by decide⟩) 141 (⟨147938617,209715200,by decide,by decide⟩ : ℚ) (⟨499301029,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12295_0_0v (by simp) n12295_0_0t3
private theorem n12295_0_0j5 : SpanFeatureComponent (atomOwner ⟨12295,by decide⟩) 141 (⟨147938617,209715200,by decide,by decide⟩ : ℚ) (⟨499301029,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12295_0_0v (by simp) n12295_0_0t5
private theorem n12295_0_0j6 : SpanFeatureComponent (atomOwner ⟨12295,by decide⟩) 141 (⟨147938617,209715200,by decide,by decide⟩ : ℚ) (⟨499301029,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12295_0_0v (fun _ => activeSpan141) n12295_0_0t6
private theorem n12295_0_0j7 : SpanFeatureComponent (atomOwner ⟨12295,by decide⟩) 141 (⟨147938617,209715200,by decide,by decide⟩ : ℚ) (⟨499301029,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12295_0_0v (by simp) n12295_0_0t7
private theorem n12295_0_0j8 : SpanFeatureComponent (atomOwner ⟨12295,by decide⟩) 141 (⟨147938617,209715200,by decide,by decide⟩ : ℚ) (⟨499301029,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12295_0_0v (by simp) n12295_0_0t8
private theorem n12295_0_0j9 : SpanFeatureComponent (atomOwner ⟨12295,by decide⟩) 141 (⟨147938617,209715200,by decide,by decide⟩ : ℚ) (⟨499301029,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12295_0_0v (by simp) n12295_0_0t9
private theorem n12295_0_0j4 : SpanFeatureComponent (atomOwner ⟨12295,by decide⟩) 141 (⟨147938617,209715200,by decide,by decide⟩ : ℚ) (⟨499301029,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12295_valid endpointValue12296_valid endpointPass12295_4
private theorem n12295_0_0j10 : SpanFeatureComponent (atomOwner ⟨12295,by decide⟩) 141 (⟨147938617,209715200,by decide,by decide⟩ : ℚ) (⟨499301029,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12295_valid endpointValue12296_valid endpointPass12295_10
theorem atomReplay12295 : Numerics.SpanFeatureBounds (atomOwner ⟨12295,by decide⟩) (atomSpan ⟨12295,by decide⟩) (atomLeft ⟨12295,by decide⟩) (atomRight ⟨12295,by decide⟩) := by
  have hs : atomSpan ⟨12295,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12295,by decide⟩ = (⟨147938617,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12295,by decide⟩ = (⟨499301029,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12295_0_0j0
  · exact n12295_0_0j1
  · exact n12295_0_0j2
  · exact n12295_0_0j3
  · exact n12295_0_0j4
  · exact n12295_0_0j5
  · exact n12295_0_0j6
  · exact n12295_0_0j7
  · exact n12295_0_0j8
  · exact n12295_0_0j9
  · exact n12295_0_0j10
private theorem n12296_0_0j0 : SpanFeatureComponent (atomOwner ⟨12296,by decide⟩) 141 (⟨499301029,707788800,by decide,by decide⟩ : ℚ) (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12296_0_0v (by simp) n12296_0_0t0
private theorem n12296_0_0j1 : SpanFeatureComponent (atomOwner ⟨12296,by decide⟩) 141 (⟨499301029,707788800,by decide,by decide⟩ : ℚ) (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12296_0_0v (by simp) n12296_0_0t1
private theorem n12296_0_0j2 : SpanFeatureComponent (atomOwner ⟨12296,by decide⟩) 141 (⟨499301029,707788800,by decide,by decide⟩ : ℚ) (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12296_0_0v (by simp) n12296_0_0t2
private theorem n12296_0_0j3 : SpanFeatureComponent (atomOwner ⟨12296,by decide⟩) 141 (⟨499301029,707788800,by decide,by decide⟩ : ℚ) (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12296_0_0v (by simp) n12296_0_0t3
private theorem n12296_0_0j5 : SpanFeatureComponent (atomOwner ⟨12296,by decide⟩) 141 (⟨499301029,707788800,by decide,by decide⟩ : ℚ) (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12296_0_0v (by simp) n12296_0_0t5
private theorem n12296_0_0j6 : SpanFeatureComponent (atomOwner ⟨12296,by decide⟩) 141 (⟨499301029,707788800,by decide,by decide⟩ : ℚ) (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12296_0_0v (fun _ => activeSpan141) n12296_0_0t6
private theorem n12296_0_0j7 : SpanFeatureComponent (atomOwner ⟨12296,by decide⟩) 141 (⟨499301029,707788800,by decide,by decide⟩ : ℚ) (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12296_0_0v (by simp) n12296_0_0t7
private theorem n12296_0_0j8 : SpanFeatureComponent (atomOwner ⟨12296,by decide⟩) 141 (⟨499301029,707788800,by decide,by decide⟩ : ℚ) (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12296_0_0v (by simp) n12296_0_0t8
private theorem n12296_0_0j9 : SpanFeatureComponent (atomOwner ⟨12296,by decide⟩) 141 (⟨499301029,707788800,by decide,by decide⟩ : ℚ) (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12296_0_0v (by simp) n12296_0_0t9
private theorem n12296_0_0j4 : SpanFeatureComponent (atomOwner ⟨12296,by decide⟩) 141 (⟨499301029,707788800,by decide,by decide⟩ : ℚ) (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12296_valid endpointValue12297_valid endpointPass12296_4
private theorem n12296_0_0j10 : SpanFeatureComponent (atomOwner ⟨12296,by decide⟩) 141 (⟨499301029,707788800,by decide,by decide⟩ : ℚ) (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12296_valid endpointValue12297_valid endpointPass12296_10
theorem atomReplay12296 : Numerics.SpanFeatureBounds (atomOwner ⟨12296,by decide⟩) (atomSpan ⟨12296,by decide⟩) (atomLeft ⟨12296,by decide⟩) (atomRight ⟨12296,by decide⟩) := by
  have hs : atomSpan ⟨12296,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12296,by decide⟩ = (⟨499301029,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12296,by decide⟩ = (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12296_0_0j0
  · exact n12296_0_0j1
  · exact n12296_0_0j2
  · exact n12296_0_0j3
  · exact n12296_0_0j4
  · exact n12296_0_0j5
  · exact n12296_0_0j6
  · exact n12296_0_0j7
  · exact n12296_0_0j8
  · exact n12296_0_0j9
  · exact n12296_0_0j10
private theorem n12297_0_0j0 : SpanFeatureComponent (atomOwner ⟨12297,by decide⟩) 141 (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) (⟨288957,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12297_0_0v (by simp) n12297_0_0t0
private theorem n12297_0_0j1 : SpanFeatureComponent (atomOwner ⟨12297,by decide⟩) 141 (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) (⟨288957,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12297_0_0v (by simp) n12297_0_0t1
private theorem n12297_0_0j2 : SpanFeatureComponent (atomOwner ⟨12297,by decide⟩) 141 (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) (⟨288957,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12297_0_0v (by simp) n12297_0_0t2
private theorem n12297_0_0j3 : SpanFeatureComponent (atomOwner ⟨12297,by decide⟩) 141 (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) (⟨288957,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12297_0_0v (by simp) n12297_0_0t3
private theorem n12297_0_0j5 : SpanFeatureComponent (atomOwner ⟨12297,by decide⟩) 141 (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) (⟨288957,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12297_0_0v (by simp) n12297_0_0t5
private theorem n12297_0_0j6 : SpanFeatureComponent (atomOwner ⟨12297,by decide⟩) 141 (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) (⟨288957,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12297_0_0v (fun _ => activeSpan141) n12297_0_0t6
private theorem n12297_0_0j7 : SpanFeatureComponent (atomOwner ⟨12297,by decide⟩) 141 (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) (⟨288957,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12297_0_0v (by simp) n12297_0_0t7
private theorem n12297_0_0j8 : SpanFeatureComponent (atomOwner ⟨12297,by decide⟩) 141 (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) (⟨288957,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12297_0_0v (by simp) n12297_0_0t8
private theorem n12297_0_0j9 : SpanFeatureComponent (atomOwner ⟨12297,by decide⟩) 141 (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) (⟨288957,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12297_0_0v (by simp) n12297_0_0t9
private theorem n12297_0_0j4 : SpanFeatureComponent (atomOwner ⟨12297,by decide⟩) 141 (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) (⟨288957,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12297_valid endpointValue12298_valid endpointPass12297_4
private theorem n12297_0_0j10 : SpanFeatureComponent (atomOwner ⟨12297,by decide⟩) 141 (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) (⟨288957,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12297_valid endpointValue12298_valid endpointPass12297_10
theorem atomReplay12297 : Numerics.SpanFeatureBounds (atomOwner ⟨12297,by decide⟩) (atomSpan ⟨12297,by decide⟩) (atomLeft ⟨12297,by decide⟩) (atomRight ⟨12297,by decide⟩) := by
  have hs : atomSpan ⟨12297,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12297,by decide⟩ = (⟨3994474537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12297,by decide⟩ = (⟨288957,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12297_0_0j0
  · exact n12297_0_0j1
  · exact n12297_0_0j2
  · exact n12297_0_0j3
  · exact n12297_0_0j4
  · exact n12297_0_0j5
  · exact n12297_0_0j6
  · exact n12297_0_0j7
  · exact n12297_0_0j8
  · exact n12297_0_0j9
  · exact n12297_0_0j10
private theorem n12298_0_0j0 : SpanFeatureComponent (atomOwner ⟨12298,by decide⟩) 141 (⟨288957,409600,by decide,by decide⟩ : ℚ) (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12298_0_0v (by simp) n12298_0_0t0
private theorem n12298_0_0j1 : SpanFeatureComponent (atomOwner ⟨12298,by decide⟩) 141 (⟨288957,409600,by decide,by decide⟩ : ℚ) (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12298_0_0v (by simp) n12298_0_0t1
private theorem n12298_0_0j2 : SpanFeatureComponent (atomOwner ⟨12298,by decide⟩) 141 (⟨288957,409600,by decide,by decide⟩ : ℚ) (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12298_0_0v (by simp) n12298_0_0t2
private theorem n12298_0_0j3 : SpanFeatureComponent (atomOwner ⟨12298,by decide⟩) 141 (⟨288957,409600,by decide,by decide⟩ : ℚ) (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12298_0_0v (by simp) n12298_0_0t3
private theorem n12298_0_0j5 : SpanFeatureComponent (atomOwner ⟨12298,by decide⟩) 141 (⟨288957,409600,by decide,by decide⟩ : ℚ) (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12298_0_0v (by simp) n12298_0_0t5
private theorem n12298_0_0j6 : SpanFeatureComponent (atomOwner ⟨12298,by decide⟩) 141 (⟨288957,409600,by decide,by decide⟩ : ℚ) (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12298_0_0v (fun _ => activeSpan141) n12298_0_0t6
private theorem n12298_0_0j7 : SpanFeatureComponent (atomOwner ⟨12298,by decide⟩) 141 (⟨288957,409600,by decide,by decide⟩ : ℚ) (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12298_0_0v (by simp) n12298_0_0t7
private theorem n12298_0_0j8 : SpanFeatureComponent (atomOwner ⟨12298,by decide⟩) 141 (⟨288957,409600,by decide,by decide⟩ : ℚ) (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12298_0_0v (by simp) n12298_0_0t8
private theorem n12298_0_0j9 : SpanFeatureComponent (atomOwner ⟨12298,by decide⟩) 141 (⟨288957,409600,by decide,by decide⟩ : ℚ) (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12298_0_0v (by simp) n12298_0_0t9
private theorem n12298_0_0j4 : SpanFeatureComponent (atomOwner ⟨12298,by decide⟩) 141 (⟨288957,409600,by decide,by decide⟩ : ℚ) (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12298_valid endpointValue12299_valid endpointPass12298_4
private theorem n12298_0_0j10 : SpanFeatureComponent (atomOwner ⟨12298,by decide⟩) 141 (⟨288957,409600,by decide,by decide⟩ : ℚ) (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12298_valid endpointValue12299_valid endpointPass12298_10
theorem atomReplay12298 : Numerics.SpanFeatureBounds (atomOwner ⟨12298,by decide⟩) (atomSpan ⟨12298,by decide⟩) (atomLeft ⟨12298,by decide⟩) (atomRight ⟨12298,by decide⟩) := by
  have hs : atomSpan ⟨12298,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12298,by decide⟩ = (⟨288957,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12298,by decide⟩ = (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12298_0_0j0
  · exact n12298_0_0j1
  · exact n12298_0_0j2
  · exact n12298_0_0j3
  · exact n12298_0_0j4
  · exact n12298_0_0j5
  · exact n12298_0_0j6
  · exact n12298_0_0j7
  · exact n12298_0_0j8
  · exact n12298_0_0j9
  · exact n12298_0_0j10
private theorem n12299_0_0j0 : SpanFeatureComponent (atomOwner ⟨12299,by decide⟩) 141 (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) (⟨499334723,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12299_0_0v (by simp) n12299_0_0t0
private theorem n12299_0_0j1 : SpanFeatureComponent (atomOwner ⟨12299,by decide⟩) 141 (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) (⟨499334723,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12299_0_0v (by simp) n12299_0_0t1
private theorem n12299_0_0j2 : SpanFeatureComponent (atomOwner ⟨12299,by decide⟩) 141 (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) (⟨499334723,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12299_0_0v (by simp) n12299_0_0t2
private theorem n12299_0_0j3 : SpanFeatureComponent (atomOwner ⟨12299,by decide⟩) 141 (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) (⟨499334723,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12299_0_0v (by simp) n12299_0_0t3
private theorem n12299_0_0j5 : SpanFeatureComponent (atomOwner ⟨12299,by decide⟩) 141 (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) (⟨499334723,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12299_0_0v (by simp) n12299_0_0t5
private theorem n12299_0_0j6 : SpanFeatureComponent (atomOwner ⟨12299,by decide⟩) 141 (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) (⟨499334723,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12299_0_0v (fun _ => activeSpan141) n12299_0_0t6
private theorem n12299_0_0j7 : SpanFeatureComponent (atomOwner ⟨12299,by decide⟩) 141 (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) (⟨499334723,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12299_0_0v (by simp) n12299_0_0t7
private theorem n12299_0_0j8 : SpanFeatureComponent (atomOwner ⟨12299,by decide⟩) 141 (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) (⟨499334723,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12299_0_0v (by simp) n12299_0_0t8
private theorem n12299_0_0j9 : SpanFeatureComponent (atomOwner ⟨12299,by decide⟩) 141 (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) (⟨499334723,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12299_0_0v (by simp) n12299_0_0t9
private theorem n12299_0_0j4 : SpanFeatureComponent (atomOwner ⟨12299,by decide⟩) 141 (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) (⟨499334723,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12299_valid endpointValue12300_valid endpointPass12299_4
private theorem n12299_0_0j10 : SpanFeatureComponent (atomOwner ⟨12299,by decide⟩) 141 (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) (⟨499334723,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12299_valid endpointValue12300_valid endpointPass12299_10
theorem atomReplay12299 : Numerics.SpanFeatureBounds (atomOwner ⟨12299,by decide⟩) (atomSpan ⟨12299,by decide⟩) (atomLeft ⟨12299,by decide⟩) (atomRight ⟨12299,by decide⟩) := by
  have hs : atomSpan ⟨12299,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12299,by decide⟩ = (⟨3994609319,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12299,by decide⟩ = (⟨499334723,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12299_0_0j0
  · exact n12299_0_0j1
  · exact n12299_0_0j2
  · exact n12299_0_0j3
  · exact n12299_0_0j4
  · exact n12299_0_0j5
  · exact n12299_0_0j6
  · exact n12299_0_0j7
  · exact n12299_0_0j8
  · exact n12299_0_0j9
  · exact n12299_0_0j10
private theorem n12300_0_0j0 : SpanFeatureComponent (atomOwner ⟨12300,by decide⟩) 141 (⟨499334723,707788800,by decide,by decide⟩ : ℚ) (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12300_0_0v (by simp) n12300_0_0t0
private theorem n12300_0_0j1 : SpanFeatureComponent (atomOwner ⟨12300,by decide⟩) 141 (⟨499334723,707788800,by decide,by decide⟩ : ℚ) (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12300_0_0v (by simp) n12300_0_0t1
private theorem n12300_0_0j2 : SpanFeatureComponent (atomOwner ⟨12300,by decide⟩) 141 (⟨499334723,707788800,by decide,by decide⟩ : ℚ) (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12300_0_0v (by simp) n12300_0_0t2
private theorem n12300_0_0j3 : SpanFeatureComponent (atomOwner ⟨12300,by decide⟩) 141 (⟨499334723,707788800,by decide,by decide⟩ : ℚ) (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12300_0_0v (by simp) n12300_0_0t3
private theorem n12300_0_0j5 : SpanFeatureComponent (atomOwner ⟨12300,by decide⟩) 141 (⟨499334723,707788800,by decide,by decide⟩ : ℚ) (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12300_0_0v (by simp) n12300_0_0t5
private theorem n12300_0_0j6 : SpanFeatureComponent (atomOwner ⟨12300,by decide⟩) 141 (⟨499334723,707788800,by decide,by decide⟩ : ℚ) (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12300_0_0v (fun _ => activeSpan141) n12300_0_0t6
private theorem n12300_0_0j7 : SpanFeatureComponent (atomOwner ⟨12300,by decide⟩) 141 (⟨499334723,707788800,by decide,by decide⟩ : ℚ) (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12300_0_0v (by simp) n12300_0_0t7
private theorem n12300_0_0j8 : SpanFeatureComponent (atomOwner ⟨12300,by decide⟩) 141 (⟨499334723,707788800,by decide,by decide⟩ : ℚ) (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12300_0_0v (by simp) n12300_0_0t8
private theorem n12300_0_0j9 : SpanFeatureComponent (atomOwner ⟨12300,by decide⟩) 141 (⟨499334723,707788800,by decide,by decide⟩ : ℚ) (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12300_0_0v (by simp) n12300_0_0t9
private theorem n12300_0_0j4 : SpanFeatureComponent (atomOwner ⟨12300,by decide⟩) 141 (⟨499334723,707788800,by decide,by decide⟩ : ℚ) (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12300_valid endpointValue12301_valid endpointPass12300_4
private theorem n12300_0_0j10 : SpanFeatureComponent (atomOwner ⟨12300,by decide⟩) 141 (⟨499334723,707788800,by decide,by decide⟩ : ℚ) (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12300_valid endpointValue12301_valid endpointPass12300_10
theorem atomReplay12300 : Numerics.SpanFeatureBounds (atomOwner ⟨12300,by decide⟩) (atomSpan ⟨12300,by decide⟩) (atomLeft ⟨12300,by decide⟩) (atomRight ⟨12300,by decide⟩) := by
  have hs : atomSpan ⟨12300,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12300,by decide⟩ = (⟨499334723,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12300,by decide⟩ = (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12300_0_0j0
  · exact n12300_0_0j1
  · exact n12300_0_0j2
  · exact n12300_0_0j3
  · exact n12300_0_0j4
  · exact n12300_0_0j5
  · exact n12300_0_0j6
  · exact n12300_0_0j7
  · exact n12300_0_0j8
  · exact n12300_0_0j9
  · exact n12300_0_0j10
private theorem n12301_0_0j0 : SpanFeatureComponent (atomOwner ⟨12301,by decide⟩) 141 (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) (⟨147953591,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12301_0_0v (by simp) n12301_0_0t0
private theorem n12301_0_0j1 : SpanFeatureComponent (atomOwner ⟨12301,by decide⟩) 141 (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) (⟨147953591,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12301_0_0v (by simp) n12301_0_0t1
private theorem n12301_0_0j2 : SpanFeatureComponent (atomOwner ⟨12301,by decide⟩) 141 (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) (⟨147953591,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12301_0_0v (by simp) n12301_0_0t2
private theorem n12301_0_0j3 : SpanFeatureComponent (atomOwner ⟨12301,by decide⟩) 141 (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) (⟨147953591,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12301_0_0v (by simp) n12301_0_0t3
private theorem n12301_0_0j5 : SpanFeatureComponent (atomOwner ⟨12301,by decide⟩) 141 (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) (⟨147953591,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12301_0_0v (by simp) n12301_0_0t5
private theorem n12301_0_0j6 : SpanFeatureComponent (atomOwner ⟨12301,by decide⟩) 141 (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) (⟨147953591,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12301_0_0v (fun _ => activeSpan141) n12301_0_0t6
private theorem n12301_0_0j7 : SpanFeatureComponent (atomOwner ⟨12301,by decide⟩) 141 (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) (⟨147953591,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12301_0_0v (by simp) n12301_0_0t7
private theorem n12301_0_0j8 : SpanFeatureComponent (atomOwner ⟨12301,by decide⟩) 141 (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) (⟨147953591,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12301_0_0v (by simp) n12301_0_0t8
private theorem n12301_0_0j9 : SpanFeatureComponent (atomOwner ⟨12301,by decide⟩) 141 (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) (⟨147953591,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12301_0_0v (by simp) n12301_0_0t9
private theorem n12301_0_0j4 : SpanFeatureComponent (atomOwner ⟨12301,by decide⟩) 141 (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) (⟨147953591,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12301_valid endpointValue12302_valid endpointPass12301_4
private theorem n12301_0_0j10 : SpanFeatureComponent (atomOwner ⟨12301,by decide⟩) 141 (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) (⟨147953591,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12301_valid endpointValue12302_valid endpointPass12301_10
theorem atomReplay12301 : Numerics.SpanFeatureBounds (atomOwner ⟨12301,by decide⟩) (atomSpan ⟨12301,by decide⟩) (atomLeft ⟨12301,by decide⟩) (atomRight ⟨12301,by decide⟩) := by
  have hs : atomSpan ⟨12301,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12301,by decide⟩ = (⟨31957698259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12301,by decide⟩ = (⟨147953591,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12301_0_0j0
  · exact n12301_0_0j1
  · exact n12301_0_0j2
  · exact n12301_0_0j3
  · exact n12301_0_0j4
  · exact n12301_0_0j5
  · exact n12301_0_0j6
  · exact n12301_0_0j7
  · exact n12301_0_0j8
  · exact n12301_0_0j9
  · exact n12301_0_0j10
private theorem n12302_0_0j0 : SpanFeatureComponent (atomOwner ⟨12302,by decide⟩) 141 (⟨147953591,209715200,by decide,by decide⟩ : ℚ) (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12302_0_0v (by simp) n12302_0_0t0
private theorem n12302_0_0j1 : SpanFeatureComponent (atomOwner ⟨12302,by decide⟩) 141 (⟨147953591,209715200,by decide,by decide⟩ : ℚ) (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12302_0_0v (by simp) n12302_0_0t1
private theorem n12302_0_0j2 : SpanFeatureComponent (atomOwner ⟨12302,by decide⟩) 141 (⟨147953591,209715200,by decide,by decide⟩ : ℚ) (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12302_0_0v (by simp) n12302_0_0t2
private theorem n12302_0_0j3 : SpanFeatureComponent (atomOwner ⟨12302,by decide⟩) 141 (⟨147953591,209715200,by decide,by decide⟩ : ℚ) (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12302_0_0v (by simp) n12302_0_0t3
private theorem n12302_0_0j5 : SpanFeatureComponent (atomOwner ⟨12302,by decide⟩) 141 (⟨147953591,209715200,by decide,by decide⟩ : ℚ) (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12302_0_0v (by simp) n12302_0_0t5
private theorem n12302_0_0j6 : SpanFeatureComponent (atomOwner ⟨12302,by decide⟩) 141 (⟨147953591,209715200,by decide,by decide⟩ : ℚ) (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12302_0_0v (fun _ => activeSpan141) n12302_0_0t6
private theorem n12302_0_0j7 : SpanFeatureComponent (atomOwner ⟨12302,by decide⟩) 141 (⟨147953591,209715200,by decide,by decide⟩ : ℚ) (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12302_0_0v (by simp) n12302_0_0t7
private theorem n12302_0_0j8 : SpanFeatureComponent (atomOwner ⟨12302,by decide⟩) 141 (⟨147953591,209715200,by decide,by decide⟩ : ℚ) (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12302_0_0v (by simp) n12302_0_0t8
private theorem n12302_0_0j9 : SpanFeatureComponent (atomOwner ⟨12302,by decide⟩) 141 (⟨147953591,209715200,by decide,by decide⟩ : ℚ) (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12302_0_0v (by simp) n12302_0_0t9
private theorem n12302_0_0j4 : SpanFeatureComponent (atomOwner ⟨12302,by decide⟩) 141 (⟨147953591,209715200,by decide,by decide⟩ : ℚ) (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12302_valid endpointValue12303_valid endpointPass12302_4
private theorem n12302_0_0j10 : SpanFeatureComponent (atomOwner ⟨12302,by decide⟩) 141 (⟨147953591,209715200,by decide,by decide⟩ : ℚ) (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12302_valid endpointValue12303_valid endpointPass12302_10
theorem atomReplay12302 : Numerics.SpanFeatureBounds (atomOwner ⟨12302,by decide⟩) (atomSpan ⟨12302,by decide⟩) (atomLeft ⟨12302,by decide⟩) (atomRight ⟨12302,by decide⟩) := by
  have hs : atomSpan ⟨12302,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12302,by decide⟩ = (⟨147953591,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12302,by decide⟩ = (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12302_0_0j0
  · exact n12302_0_0j1
  · exact n12302_0_0j2
  · exact n12302_0_0j3
  · exact n12302_0_0j4
  · exact n12302_0_0j5
  · exact n12302_0_0j6
  · exact n12302_0_0j7
  · exact n12302_0_0j8
  · exact n12302_0_0j9
  · exact n12302_0_0j10
private theorem n12303_0_0j0 : SpanFeatureComponent (atomOwner ⟨12303,by decide⟩) 141 (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) (⟨62419013,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12303_0_0v (by simp) n12303_0_0t0
private theorem n12303_0_0j1 : SpanFeatureComponent (atomOwner ⟨12303,by decide⟩) 141 (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) (⟨62419013,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12303_0_0v (by simp) n12303_0_0t1
private theorem n12303_0_0j2 : SpanFeatureComponent (atomOwner ⟨12303,by decide⟩) 141 (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) (⟨62419013,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12303_0_0v (by simp) n12303_0_0t2
private theorem n12303_0_0j3 : SpanFeatureComponent (atomOwner ⟨12303,by decide⟩) 141 (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) (⟨62419013,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12303_0_0v (by simp) n12303_0_0t3
private theorem n12303_0_0j5 : SpanFeatureComponent (atomOwner ⟨12303,by decide⟩) 141 (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) (⟨62419013,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12303_0_0v (by simp) n12303_0_0t5
private theorem n12303_0_0j6 : SpanFeatureComponent (atomOwner ⟨12303,by decide⟩) 141 (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) (⟨62419013,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12303_0_0v (fun _ => activeSpan141) n12303_0_0t6
private theorem n12303_0_0j7 : SpanFeatureComponent (atomOwner ⟨12303,by decide⟩) 141 (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) (⟨62419013,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12303_0_0v (by simp) n12303_0_0t7
private theorem n12303_0_0j8 : SpanFeatureComponent (atomOwner ⟨12303,by decide⟩) 141 (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) (⟨62419013,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12303_0_0v (by simp) n12303_0_0t8
private theorem n12303_0_0j9 : SpanFeatureComponent (atomOwner ⟨12303,by decide⟩) 141 (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) (⟨62419013,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12303_0_0v (by simp) n12303_0_0t9
private theorem n12303_0_0j4 : SpanFeatureComponent (atomOwner ⟨12303,by decide⟩) 141 (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) (⟨62419013,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12303_valid endpointValue12304_valid endpointPass12303_4
private theorem n12303_0_0j10 : SpanFeatureComponent (atomOwner ⟨12303,by decide⟩) 141 (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) (⟨62419013,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12303_valid endpointValue12304_valid endpointPass12303_10
theorem atomReplay12303 : Numerics.SpanFeatureBounds (atomOwner ⟨12303,by decide⟩) (atomSpan ⟨12303,by decide⟩) (atomLeft ⟨12303,by decide⟩) (atomRight ⟨12303,by decide⟩) := by
  have hs : atomSpan ⟨12303,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12303,by decide⟩ = (⟨31958254457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12303,by decide⟩ = (⟨62419013,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12303_0_0j0
  · exact n12303_0_0j1
  · exact n12303_0_0j2
  · exact n12303_0_0j3
  · exact n12303_0_0j4
  · exact n12303_0_0j5
  · exact n12303_0_0j6
  · exact n12303_0_0j7
  · exact n12303_0_0j8
  · exact n12303_0_0j9
  · exact n12303_0_0j10
private theorem n12304_0_0j0 : SpanFeatureComponent (atomOwner ⟨12304,by decide⟩) 141 (⟨62419013,88473600,by decide,by decide⟩ : ℚ) (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12304_0_0v (by simp) n12304_0_0t0
private theorem n12304_0_0j1 : SpanFeatureComponent (atomOwner ⟨12304,by decide⟩) 141 (⟨62419013,88473600,by decide,by decide⟩ : ℚ) (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12304_0_0v (by simp) n12304_0_0t1
private theorem n12304_0_0j2 : SpanFeatureComponent (atomOwner ⟨12304,by decide⟩) 141 (⟨62419013,88473600,by decide,by decide⟩ : ℚ) (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12304_0_0v (by simp) n12304_0_0t2
private theorem n12304_0_0j3 : SpanFeatureComponent (atomOwner ⟨12304,by decide⟩) 141 (⟨62419013,88473600,by decide,by decide⟩ : ℚ) (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12304_0_0v (by simp) n12304_0_0t3
private theorem n12304_0_0j5 : SpanFeatureComponent (atomOwner ⟨12304,by decide⟩) 141 (⟨62419013,88473600,by decide,by decide⟩ : ℚ) (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12304_0_0v (by simp) n12304_0_0t5
private theorem n12304_0_0j6 : SpanFeatureComponent (atomOwner ⟨12304,by decide⟩) 141 (⟨62419013,88473600,by decide,by decide⟩ : ℚ) (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12304_0_0v (fun _ => activeSpan141) n12304_0_0t6
private theorem n12304_0_0j7 : SpanFeatureComponent (atomOwner ⟨12304,by decide⟩) 141 (⟨62419013,88473600,by decide,by decide⟩ : ℚ) (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12304_0_0v (by simp) n12304_0_0t7
private theorem n12304_0_0j8 : SpanFeatureComponent (atomOwner ⟨12304,by decide⟩) 141 (⟨62419013,88473600,by decide,by decide⟩ : ℚ) (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12304_0_0v (by simp) n12304_0_0t8
private theorem n12304_0_0j9 : SpanFeatureComponent (atomOwner ⟨12304,by decide⟩) 141 (⟨62419013,88473600,by decide,by decide⟩ : ℚ) (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12304_0_0v (by simp) n12304_0_0t9
private theorem n12304_0_0j4 : SpanFeatureComponent (atomOwner ⟨12304,by decide⟩) 141 (⟨62419013,88473600,by decide,by decide⟩ : ℚ) (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12304_valid endpointValue12305_valid endpointPass12304_4
private theorem n12304_0_0j10 : SpanFeatureComponent (atomOwner ⟨12304,by decide⟩) 141 (⟨62419013,88473600,by decide,by decide⟩ : ℚ) (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12304_valid endpointValue12305_valid endpointPass12304_10
theorem atomReplay12304 : Numerics.SpanFeatureBounds (atomOwner ⟨12304,by decide⟩) (atomSpan ⟨12304,by decide⟩) (atomLeft ⟨12304,by decide⟩) (atomRight ⟨12304,by decide⟩) := by
  have hs : atomSpan ⟨12304,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12304,by decide⟩ = (⟨62419013,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12304,by decide⟩ = (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12304_0_0j0
  · exact n12304_0_0j1
  · exact n12304_0_0j2
  · exact n12304_0_0j3
  · exact n12304_0_0j4
  · exact n12304_0_0j5
  · exact n12304_0_0j6
  · exact n12304_0_0j7
  · exact n12304_0_0j8
  · exact n12304_0_0j9
  · exact n12304_0_0j10
private theorem n12305_0_0j0 : SpanFeatureComponent (atomOwner ⟨12305,by decide⟩) 141 (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12305_0_0v (by simp) n12305_0_0t0
private theorem n12305_0_0j1 : SpanFeatureComponent (atomOwner ⟨12305,by decide⟩) 141 (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12305_0_0v (by simp) n12305_0_0t1
private theorem n12305_0_0j2 : SpanFeatureComponent (atomOwner ⟨12305,by decide⟩) 141 (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12305_0_0v (by simp) n12305_0_0t2
private theorem n12305_0_0j3 : SpanFeatureComponent (atomOwner ⟨12305,by decide⟩) 141 (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12305_0_0v (by simp) n12305_0_0t3
private theorem n12305_0_0j5 : SpanFeatureComponent (atomOwner ⟨12305,by decide⟩) 141 (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12305_0_0v (by simp) n12305_0_0t5
private theorem n12305_0_0j6 : SpanFeatureComponent (atomOwner ⟨12305,by decide⟩) 141 (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12305_0_0v (fun _ => activeSpan141) n12305_0_0t6
private theorem n12305_0_0j7 : SpanFeatureComponent (atomOwner ⟨12305,by decide⟩) 141 (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12305_0_0v (by simp) n12305_0_0t7
private theorem n12305_0_0j8 : SpanFeatureComponent (atomOwner ⟨12305,by decide⟩) 141 (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12305_0_0v (by simp) n12305_0_0t8
private theorem n12305_0_0j9 : SpanFeatureComponent (atomOwner ⟨12305,by decide⟩) 141 (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12305_0_0v (by simp) n12305_0_0t9
private theorem n12305_0_0j4 : SpanFeatureComponent (atomOwner ⟨12305,by decide⟩) 141 (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12305_valid endpointValue12306_valid endpointPass12305_4
private theorem n12305_0_0j10 : SpanFeatureComponent (atomOwner ⟨12305,by decide⟩) 141 (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12305_valid endpointValue12306_valid endpointPass12305_10
theorem atomReplay12305 : Numerics.SpanFeatureBounds (atomOwner ⟨12305,by decide⟩) (atomSpan ⟨12305,by decide⟩) (atomLeft ⟨12305,by decide⟩) (atomRight ⟨12305,by decide⟩) := by
  have hs : atomSpan ⟨12305,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12305,by decide⟩ = (⟨1183659861,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12305,by decide⟩ = (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12305_0_0j0
  · exact n12305_0_0j1
  · exact n12305_0_0j2
  · exact n12305_0_0j3
  · exact n12305_0_0j4
  · exact n12305_0_0j5
  · exact n12305_0_0j6
  · exact n12305_0_0j7
  · exact n12305_0_0j8
  · exact n12305_0_0j9
  · exact n12305_0_0j10
private theorem n12306_0_0j0 : SpanFeatureComponent (atomOwner ⟨12306,by decide⟩) 141 (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) (⟨18495179,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12306_0_0v (by simp) n12306_0_0t0
private theorem n12306_0_0j1 : SpanFeatureComponent (atomOwner ⟨12306,by decide⟩) 141 (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) (⟨18495179,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12306_0_0v (by simp) n12306_0_0t1
private theorem n12306_0_0j2 : SpanFeatureComponent (atomOwner ⟨12306,by decide⟩) 141 (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) (⟨18495179,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12306_0_0v (by simp) n12306_0_0t2
private theorem n12306_0_0j3 : SpanFeatureComponent (atomOwner ⟨12306,by decide⟩) 141 (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) (⟨18495179,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12306_0_0v (by simp) n12306_0_0t3
private theorem n12306_0_0j5 : SpanFeatureComponent (atomOwner ⟨12306,by decide⟩) 141 (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) (⟨18495179,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12306_0_0v (by simp) n12306_0_0t5
private theorem n12306_0_0j6 : SpanFeatureComponent (atomOwner ⟨12306,by decide⟩) 141 (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) (⟨18495179,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12306_0_0v (fun _ => activeSpan141) n12306_0_0t6
private theorem n12306_0_0j7 : SpanFeatureComponent (atomOwner ⟨12306,by decide⟩) 141 (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) (⟨18495179,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12306_0_0v (by simp) n12306_0_0t7
private theorem n12306_0_0j8 : SpanFeatureComponent (atomOwner ⟨12306,by decide⟩) 141 (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) (⟨18495179,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12306_0_0v (by simp) n12306_0_0t8
private theorem n12306_0_0j9 : SpanFeatureComponent (atomOwner ⟨12306,by decide⟩) 141 (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) (⟨18495179,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12306_0_0v (by simp) n12306_0_0t9
private theorem n12306_0_0j4 : SpanFeatureComponent (atomOwner ⟨12306,by decide⟩) 141 (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) (⟨18495179,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12306_valid endpointValue12307_valid endpointPass12306_4
private theorem n12306_0_0j10 : SpanFeatureComponent (atomOwner ⟨12306,by decide⟩) 141 (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) (⟨18495179,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12306_valid endpointValue12307_valid endpointPass12306_10
theorem atomReplay12306 : Numerics.SpanFeatureBounds (atomOwner ⟨12306,by decide⟩) (atomSpan ⟨12306,by decide⟩) (atomLeft ⟨12306,by decide⟩) (atomRight ⟨12306,by decide⟩) := by
  have hs : atomSpan ⟨12306,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12306,by decide⟩ = (⟨3994887403,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12306,by decide⟩ = (⟨18495179,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12306_0_0j0
  · exact n12306_0_0j1
  · exact n12306_0_0j2
  · exact n12306_0_0j3
  · exact n12306_0_0j4
  · exact n12306_0_0j5
  · exact n12306_0_0j6
  · exact n12306_0_0j7
  · exact n12306_0_0j8
  · exact n12306_0_0j9
  · exact n12306_0_0j10
private theorem n12307_0_0j0 : SpanFeatureComponent (atomOwner ⟨12307,by decide⟩) 141 (⟨18495179,26214400,by decide,by decide⟩ : ℚ) (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12307_0_0v (by simp) n12307_0_0t0
private theorem n12307_0_0j1 : SpanFeatureComponent (atomOwner ⟨12307,by decide⟩) 141 (⟨18495179,26214400,by decide,by decide⟩ : ℚ) (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12307_0_0v (by simp) n12307_0_0t1
private theorem n12307_0_0j2 : SpanFeatureComponent (atomOwner ⟨12307,by decide⟩) 141 (⟨18495179,26214400,by decide,by decide⟩ : ℚ) (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12307_0_0v (by simp) n12307_0_0t2
private theorem n12307_0_0j3 : SpanFeatureComponent (atomOwner ⟨12307,by decide⟩) 141 (⟨18495179,26214400,by decide,by decide⟩ : ℚ) (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12307_0_0v (by simp) n12307_0_0t3
private theorem n12307_0_0j5 : SpanFeatureComponent (atomOwner ⟨12307,by decide⟩) 141 (⟨18495179,26214400,by decide,by decide⟩ : ℚ) (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12307_0_0v (by simp) n12307_0_0t5
private theorem n12307_0_0j6 : SpanFeatureComponent (atomOwner ⟨12307,by decide⟩) 141 (⟨18495179,26214400,by decide,by decide⟩ : ℚ) (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12307_0_0v (fun _ => activeSpan141) n12307_0_0t6
private theorem n12307_0_0j7 : SpanFeatureComponent (atomOwner ⟨12307,by decide⟩) 141 (⟨18495179,26214400,by decide,by decide⟩ : ℚ) (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12307_0_0v (by simp) n12307_0_0t7
private theorem n12307_0_0j8 : SpanFeatureComponent (atomOwner ⟨12307,by decide⟩) 141 (⟨18495179,26214400,by decide,by decide⟩ : ℚ) (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12307_0_0v (by simp) n12307_0_0t8
private theorem n12307_0_0j9 : SpanFeatureComponent (atomOwner ⟨12307,by decide⟩) 141 (⟨18495179,26214400,by decide,by decide⟩ : ℚ) (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12307_0_0v (by simp) n12307_0_0t9
private theorem n12307_0_0j4 : SpanFeatureComponent (atomOwner ⟨12307,by decide⟩) 141 (⟨18495179,26214400,by decide,by decide⟩ : ℚ) (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12307_valid endpointValue12308_valid endpointPass12307_4
private theorem n12307_0_0j10 : SpanFeatureComponent (atomOwner ⟨12307,by decide⟩) 141 (⟨18495179,26214400,by decide,by decide⟩ : ℚ) (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12307_valid endpointValue12308_valid endpointPass12307_10
theorem atomReplay12307 : Numerics.SpanFeatureBounds (atomOwner ⟨12307,by decide⟩) (atomSpan ⟨12307,by decide⟩) (atomLeft ⟨12307,by decide⟩) (atomRight ⟨12307,by decide⟩) := by
  have hs : atomSpan ⟨12307,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12307,by decide⟩ = (⟨18495179,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12307,by decide⟩ = (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12307_0_0j0
  · exact n12307_0_0j1
  · exact n12307_0_0j2
  · exact n12307_0_0j3
  · exact n12307_0_0j4
  · exact n12307_0_0j5
  · exact n12307_0_0j6
  · exact n12307_0_0j7
  · exact n12307_0_0j8
  · exact n12307_0_0j9
  · exact n12307_0_0j10
private theorem n12308_0_0j0 : SpanFeatureComponent (atomOwner ⟨12308,by decide⟩) 141 (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12308_0_0v (by simp) n12308_0_0t0
private theorem n12308_0_0j1 : SpanFeatureComponent (atomOwner ⟨12308,by decide⟩) 141 (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12308_0_0v (by simp) n12308_0_0t1
private theorem n12308_0_0j2 : SpanFeatureComponent (atomOwner ⟨12308,by decide⟩) 141 (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12308_0_0v (by simp) n12308_0_0t2
private theorem n12308_0_0j3 : SpanFeatureComponent (atomOwner ⟨12308,by decide⟩) 141 (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12308_0_0v (by simp) n12308_0_0t3
private theorem n12308_0_0j5 : SpanFeatureComponent (atomOwner ⟨12308,by decide⟩) 141 (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12308_0_0v (by simp) n12308_0_0t5
private theorem n12308_0_0j6 : SpanFeatureComponent (atomOwner ⟨12308,by decide⟩) 141 (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12308_0_0v (fun _ => activeSpan141) n12308_0_0t6
private theorem n12308_0_0j7 : SpanFeatureComponent (atomOwner ⟨12308,by decide⟩) 141 (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12308_0_0v (by simp) n12308_0_0t7
private theorem n12308_0_0j8 : SpanFeatureComponent (atomOwner ⟨12308,by decide⟩) 141 (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12308_0_0v (by simp) n12308_0_0t8
private theorem n12308_0_0j9 : SpanFeatureComponent (atomOwner ⟨12308,by decide⟩) 141 (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12308_0_0v (by simp) n12308_0_0t9
private theorem n12308_0_0j4 : SpanFeatureComponent (atomOwner ⟨12308,by decide⟩) 141 (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12308_valid endpointValue12309_valid endpointPass12308_4
private theorem n12308_0_0j10 : SpanFeatureComponent (atomOwner ⟨12308,by decide⟩) 141 (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12308_valid endpointValue12309_valid endpointPass12308_10
theorem atomReplay12308 : Numerics.SpanFeatureBounds (atomOwner ⟨12308,by decide⟩) (atomSpan ⟨12308,by decide⟩) (atomLeft ⟨12308,by decide⟩) (atomRight ⟨12308,by decide⟩) := by
  have hs : atomSpan ⟨12308,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12308,by decide⟩ = (⟨31959956411,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12308,by decide⟩ = (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12308_0_0j0
  · exact n12308_0_0j1
  · exact n12308_0_0j2
  · exact n12308_0_0j3
  · exact n12308_0_0j4
  · exact n12308_0_0j5
  · exact n12308_0_0j6
  · exact n12308_0_0j7
  · exact n12308_0_0j8
  · exact n12308_0_0j9
  · exact n12308_0_0j10
private theorem n12309_0_0j0 : SpanFeatureComponent (atomOwner ⟨12309,by decide⟩) 141 (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12309_0_0v (by simp) n12309_0_0t0
private theorem n12309_0_0j1 : SpanFeatureComponent (atomOwner ⟨12309,by decide⟩) 141 (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12309_0_0v (by simp) n12309_0_0t1
private theorem n12309_0_0j2 : SpanFeatureComponent (atomOwner ⟨12309,by decide⟩) 141 (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12309_0_0v (by simp) n12309_0_0t2
private theorem n12309_0_0j3 : SpanFeatureComponent (atomOwner ⟨12309,by decide⟩) 141 (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12309_0_0v (by simp) n12309_0_0t3
private theorem n12309_0_0j5 : SpanFeatureComponent (atomOwner ⟨12309,by decide⟩) 141 (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12309_0_0v (by simp) n12309_0_0t5
private theorem n12309_0_0j6 : SpanFeatureComponent (atomOwner ⟨12309,by decide⟩) 141 (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12309_0_0v (fun _ => activeSpan141) n12309_0_0t6
private theorem n12309_0_0j7 : SpanFeatureComponent (atomOwner ⟨12309,by decide⟩) 141 (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12309_0_0v (by simp) n12309_0_0t7
private theorem n12309_0_0j8 : SpanFeatureComponent (atomOwner ⟨12309,by decide⟩) 141 (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12309_0_0v (by simp) n12309_0_0t8
private theorem n12309_0_0j9 : SpanFeatureComponent (atomOwner ⟨12309,by decide⟩) 141 (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12309_0_0v (by simp) n12309_0_0t9
private theorem n12309_0_0j4 : SpanFeatureComponent (atomOwner ⟨12309,by decide⟩) 141 (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12309_valid endpointValue12310_valid endpointPass12309_4
private theorem n12309_0_0j10 : SpanFeatureComponent (atomOwner ⟨12309,by decide⟩) 141 (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12309_valid endpointValue12310_valid endpointPass12309_10
theorem atomReplay12309 : Numerics.SpanFeatureBounds (atomOwner ⟨12309,by decide⟩) (atomSpan ⟨12309,by decide⟩) (atomLeft ⟨12309,by decide⟩) (atomRight ⟨12309,by decide⟩) := by
  have hs : atomSpan ⟨12309,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12309,by decide⟩ = (⟨3995030609,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12309,by decide⟩ = (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12309_0_0j0
  · exact n12309_0_0j1
  · exact n12309_0_0j2
  · exact n12309_0_0j3
  · exact n12309_0_0j4
  · exact n12309_0_0j5
  · exact n12309_0_0j6
  · exact n12309_0_0j7
  · exact n12309_0_0j8
  · exact n12309_0_0j9
  · exact n12309_0_0j10
private theorem n12310_0_0j0 : SpanFeatureComponent (atomOwner ⟨12310,by decide⟩) 141 (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) (⟨975367,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12310_0_0v (by simp) n12310_0_0t0
private theorem n12310_0_0j1 : SpanFeatureComponent (atomOwner ⟨12310,by decide⟩) 141 (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) (⟨975367,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12310_0_0v (by simp) n12310_0_0t1
private theorem n12310_0_0j2 : SpanFeatureComponent (atomOwner ⟨12310,by decide⟩) 141 (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) (⟨975367,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12310_0_0v (by simp) n12310_0_0t2
private theorem n12310_0_0j3 : SpanFeatureComponent (atomOwner ⟨12310,by decide⟩) 141 (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) (⟨975367,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12310_0_0v (by simp) n12310_0_0t3
private theorem n12310_0_0j5 : SpanFeatureComponent (atomOwner ⟨12310,by decide⟩) 141 (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) (⟨975367,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12310_0_0v (by simp) n12310_0_0t5
private theorem n12310_0_0j6 : SpanFeatureComponent (atomOwner ⟨12310,by decide⟩) 141 (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) (⟨975367,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12310_0_0v (fun _ => activeSpan141) n12310_0_0t6
private theorem n12310_0_0j7 : SpanFeatureComponent (atomOwner ⟨12310,by decide⟩) 141 (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) (⟨975367,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12310_0_0v (by simp) n12310_0_0t7
private theorem n12310_0_0j8 : SpanFeatureComponent (atomOwner ⟨12310,by decide⟩) 141 (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) (⟨975367,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12310_0_0v (by simp) n12310_0_0t8
private theorem n12310_0_0j9 : SpanFeatureComponent (atomOwner ⟨12310,by decide⟩) 141 (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) (⟨975367,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12310_0_0v (by simp) n12310_0_0t9
private theorem n12310_0_0j4 : SpanFeatureComponent (atomOwner ⟨12310,by decide⟩) 141 (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) (⟨975367,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12310_valid endpointValue12311_valid endpointPass12310_4
private theorem n12310_0_0j10 : SpanFeatureComponent (atomOwner ⟨12310,by decide⟩) 141 (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) (⟨975367,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12310_valid endpointValue12311_valid endpointPass12310_10
theorem atomReplay12310 : Numerics.SpanFeatureBounds (atomOwner ⟨12310,by decide⟩) (atomSpan ⟨12310,by decide⟩) (atomLeft ⟨12310,by decide⟩) (atomRight ⟨12310,by decide⟩) := by
  have hs : atomSpan ⟨12310,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12310,by decide⟩ = (⟨1183723507,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12310,by decide⟩ = (⟨975367,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12310_0_0j0
  · exact n12310_0_0j1
  · exact n12310_0_0j2
  · exact n12310_0_0j3
  · exact n12310_0_0j4
  · exact n12310_0_0j5
  · exact n12310_0_0j6
  · exact n12310_0_0j7
  · exact n12310_0_0j8
  · exact n12310_0_0j9
  · exact n12310_0_0j10
private theorem n12311_0_0j0 : SpanFeatureComponent (atomOwner ⟨12311,by decide⟩) 141 (⟨975367,1382400,by decide,by decide⟩ : ℚ) (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12311_0_0v (by simp) n12311_0_0t0
private theorem n12311_0_0j1 : SpanFeatureComponent (atomOwner ⟨12311,by decide⟩) 141 (⟨975367,1382400,by decide,by decide⟩ : ℚ) (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12311_0_0v (by simp) n12311_0_0t1
private theorem n12311_0_0j2 : SpanFeatureComponent (atomOwner ⟨12311,by decide⟩) 141 (⟨975367,1382400,by decide,by decide⟩ : ℚ) (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12311_0_0v (by simp) n12311_0_0t2
private theorem n12311_0_0j3 : SpanFeatureComponent (atomOwner ⟨12311,by decide⟩) 141 (⟨975367,1382400,by decide,by decide⟩ : ℚ) (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12311_0_0v (by simp) n12311_0_0t3
private theorem n12311_0_0j5 : SpanFeatureComponent (atomOwner ⟨12311,by decide⟩) 141 (⟨975367,1382400,by decide,by decide⟩ : ℚ) (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12311_0_0v (by simp) n12311_0_0t5
private theorem n12311_0_0j6 : SpanFeatureComponent (atomOwner ⟨12311,by decide⟩) 141 (⟨975367,1382400,by decide,by decide⟩ : ℚ) (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12311_0_0v (fun _ => activeSpan141) n12311_0_0t6
private theorem n12311_0_0j7 : SpanFeatureComponent (atomOwner ⟨12311,by decide⟩) 141 (⟨975367,1382400,by decide,by decide⟩ : ℚ) (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12311_0_0v (by simp) n12311_0_0t7
private theorem n12311_0_0j8 : SpanFeatureComponent (atomOwner ⟨12311,by decide⟩) 141 (⟨975367,1382400,by decide,by decide⟩ : ℚ) (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12311_0_0v (by simp) n12311_0_0t8
private theorem n12311_0_0j9 : SpanFeatureComponent (atomOwner ⟨12311,by decide⟩) 141 (⟨975367,1382400,by decide,by decide⟩ : ℚ) (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12311_0_0v (by simp) n12311_0_0t9
private theorem n12311_0_0j4 : SpanFeatureComponent (atomOwner ⟨12311,by decide⟩) 141 (⟨975367,1382400,by decide,by decide⟩ : ℚ) (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12311_valid endpointValue12312_valid endpointPass12311_4
private theorem n12311_0_0j10 : SpanFeatureComponent (atomOwner ⟨12311,by decide⟩) 141 (⟨975367,1382400,by decide,by decide⟩ : ℚ) (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12311_valid endpointValue12312_valid endpointPass12311_10
theorem atomReplay12311 : Numerics.SpanFeatureBounds (atomOwner ⟨12311,by decide⟩) (atomSpan ⟨12311,by decide⟩) (atomLeft ⟨12311,by decide⟩) (atomRight ⟨12311,by decide⟩) := by
  have hs : atomSpan ⟨12311,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12311,by decide⟩ = (⟨975367,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12311,by decide⟩ = (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12311_0_0j0
  · exact n12311_0_0j1
  · exact n12311_0_0j2
  · exact n12311_0_0j3
  · exact n12311_0_0j4
  · exact n12311_0_0j5
  · exact n12311_0_0j6
  · exact n12311_0_0j7
  · exact n12311_0_0j8
  · exact n12311_0_0j9
  · exact n12311_0_0j10
private theorem n12312_0_0j0 : SpanFeatureComponent (atomOwner ⟨12312,by decide⟩) 141 (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) (⟨147969501,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12312_0_0v (by simp) n12312_0_0t0
private theorem n12312_0_0j1 : SpanFeatureComponent (atomOwner ⟨12312,by decide⟩) 141 (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) (⟨147969501,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12312_0_0v (by simp) n12312_0_0t1
private theorem n12312_0_0j2 : SpanFeatureComponent (atomOwner ⟨12312,by decide⟩) 141 (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) (⟨147969501,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12312_0_0v (by simp) n12312_0_0t2
private theorem n12312_0_0j3 : SpanFeatureComponent (atomOwner ⟨12312,by decide⟩) 141 (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) (⟨147969501,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12312_0_0v (by simp) n12312_0_0t3
private theorem n12312_0_0j5 : SpanFeatureComponent (atomOwner ⟨12312,by decide⟩) 141 (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) (⟨147969501,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12312_0_0v (by simp) n12312_0_0t5
private theorem n12312_0_0j6 : SpanFeatureComponent (atomOwner ⟨12312,by decide⟩) 141 (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) (⟨147969501,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12312_0_0v (fun _ => activeSpan141) n12312_0_0t6
private theorem n12312_0_0j7 : SpanFeatureComponent (atomOwner ⟨12312,by decide⟩) 141 (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) (⟨147969501,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12312_0_0v (by simp) n12312_0_0t7
private theorem n12312_0_0j8 : SpanFeatureComponent (atomOwner ⟨12312,by decide⟩) 141 (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) (⟨147969501,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12312_0_0v (by simp) n12312_0_0t8
private theorem n12312_0_0j9 : SpanFeatureComponent (atomOwner ⟨12312,by decide⟩) 141 (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) (⟨147969501,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12312_0_0v (by simp) n12312_0_0t9
private theorem n12312_0_0j4 : SpanFeatureComponent (atomOwner ⟨12312,by decide⟩) 141 (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) (⟨147969501,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12312_valid endpointValue12313_valid endpointPass12312_4
private theorem n12312_0_0j10 : SpanFeatureComponent (atomOwner ⟨12312,by decide⟩) 141 (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) (⟨147969501,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12312_valid endpointValue12313_valid endpointPass12312_10
theorem atomReplay12312 : Numerics.SpanFeatureBounds (atomOwner ⟨12312,by decide⟩) (atomSpan ⟨12312,by decide⟩) (atomLeft ⟨12312,by decide⟩) (atomRight ⟨12312,by decide⟩) := by
  have hs : atomSpan ⟨12312,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12312,by decide⟩ = (⟨31961118367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12312,by decide⟩ = (⟨147969501,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12312_0_0j0
  · exact n12312_0_0j1
  · exact n12312_0_0j2
  · exact n12312_0_0j3
  · exact n12312_0_0j4
  · exact n12312_0_0j5
  · exact n12312_0_0j6
  · exact n12312_0_0j7
  · exact n12312_0_0j8
  · exact n12312_0_0j9
  · exact n12312_0_0j10
private theorem n12313_0_0j0 : SpanFeatureComponent (atomOwner ⟨12313,by decide⟩) 141 (⟨147969501,209715200,by decide,by decide⟩ : ℚ) (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12313_0_0v (by simp) n12313_0_0t0
private theorem n12313_0_0j1 : SpanFeatureComponent (atomOwner ⟨12313,by decide⟩) 141 (⟨147969501,209715200,by decide,by decide⟩ : ℚ) (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12313_0_0v (by simp) n12313_0_0t1
private theorem n12313_0_0j2 : SpanFeatureComponent (atomOwner ⟨12313,by decide⟩) 141 (⟨147969501,209715200,by decide,by decide⟩ : ℚ) (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12313_0_0v (by simp) n12313_0_0t2
private theorem n12313_0_0j3 : SpanFeatureComponent (atomOwner ⟨12313,by decide⟩) 141 (⟨147969501,209715200,by decide,by decide⟩ : ℚ) (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12313_0_0v (by simp) n12313_0_0t3
private theorem n12313_0_0j5 : SpanFeatureComponent (atomOwner ⟨12313,by decide⟩) 141 (⟨147969501,209715200,by decide,by decide⟩ : ℚ) (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12313_0_0v (by simp) n12313_0_0t5
private theorem n12313_0_0j6 : SpanFeatureComponent (atomOwner ⟨12313,by decide⟩) 141 (⟨147969501,209715200,by decide,by decide⟩ : ℚ) (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12313_0_0v (fun _ => activeSpan141) n12313_0_0t6
private theorem n12313_0_0j7 : SpanFeatureComponent (atomOwner ⟨12313,by decide⟩) 141 (⟨147969501,209715200,by decide,by decide⟩ : ℚ) (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12313_0_0v (by simp) n12313_0_0t7
private theorem n12313_0_0j8 : SpanFeatureComponent (atomOwner ⟨12313,by decide⟩) 141 (⟨147969501,209715200,by decide,by decide⟩ : ℚ) (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12313_0_0v (by simp) n12313_0_0t8
private theorem n12313_0_0j9 : SpanFeatureComponent (atomOwner ⟨12313,by decide⟩) 141 (⟨147969501,209715200,by decide,by decide⟩ : ℚ) (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12313_0_0v (by simp) n12313_0_0t9
private theorem n12313_0_0j4 : SpanFeatureComponent (atomOwner ⟨12313,by decide⟩) 141 (⟨147969501,209715200,by decide,by decide⟩ : ℚ) (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12313_valid endpointValue12314_valid endpointPass12313_4
private theorem n12313_0_0j10 : SpanFeatureComponent (atomOwner ⟨12313,by decide⟩) 141 (⟨147969501,209715200,by decide,by decide⟩ : ℚ) (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12313_valid endpointValue12314_valid endpointPass12313_10
theorem atomReplay12313 : Numerics.SpanFeatureBounds (atomOwner ⟨12313,by decide⟩) (atomSpan ⟨12313,by decide⟩) (atomLeft ⟨12313,by decide⟩) (atomRight ⟨12313,by decide⟩) := by
  have hs : atomSpan ⟨12313,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12313,by decide⟩ = (⟨147969501,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12313,by decide⟩ = (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12313_0_0j0
  · exact n12313_0_0j1
  · exact n12313_0_0j2
  · exact n12313_0_0j3
  · exact n12313_0_0j4
  · exact n12313_0_0j5
  · exact n12313_0_0j6
  · exact n12313_0_0j7
  · exact n12313_0_0j8
  · exact n12313_0_0j9
  · exact n12313_0_0j10
private theorem n12314_0_0j0 : SpanFeatureComponent (atomOwner ⟨12314,by decide⟩) 141 (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) (⟨499406311,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12314_0_0v (by simp) n12314_0_0t0
private theorem n12314_0_0j1 : SpanFeatureComponent (atomOwner ⟨12314,by decide⟩) 141 (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) (⟨499406311,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12314_0_0v (by simp) n12314_0_0t1
private theorem n12314_0_0j2 : SpanFeatureComponent (atomOwner ⟨12314,by decide⟩) 141 (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) (⟨499406311,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12314_0_0v (by simp) n12314_0_0t2
private theorem n12314_0_0j3 : SpanFeatureComponent (atomOwner ⟨12314,by decide⟩) 141 (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) (⟨499406311,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12314_0_0v (by simp) n12314_0_0t3
private theorem n12314_0_0j5 : SpanFeatureComponent (atomOwner ⟨12314,by decide⟩) 141 (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) (⟨499406311,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12314_0_0v (by simp) n12314_0_0t5
private theorem n12314_0_0j6 : SpanFeatureComponent (atomOwner ⟨12314,by decide⟩) 141 (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) (⟨499406311,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12314_0_0v (fun _ => activeSpan141) n12314_0_0t6
private theorem n12314_0_0j7 : SpanFeatureComponent (atomOwner ⟨12314,by decide⟩) 141 (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) (⟨499406311,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12314_0_0v (by simp) n12314_0_0t7
private theorem n12314_0_0j8 : SpanFeatureComponent (atomOwner ⟨12314,by decide⟩) 141 (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) (⟨499406311,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12314_0_0v (by simp) n12314_0_0t8
private theorem n12314_0_0j9 : SpanFeatureComponent (atomOwner ⟨12314,by decide⟩) 141 (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) (⟨499406311,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12314_0_0v (by simp) n12314_0_0t9
private theorem n12314_0_0j4 : SpanFeatureComponent (atomOwner ⟨12314,by decide⟩) 141 (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) (⟨499406311,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12314_valid endpointValue12315_valid endpointPass12314_4
private theorem n12314_0_0j10 : SpanFeatureComponent (atomOwner ⟨12314,by decide⟩) 141 (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) (⟨499406311,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12314_valid endpointValue12315_valid endpointPass12314_10
theorem atomReplay12314 : Numerics.SpanFeatureBounds (atomOwner ⟨12314,by decide⟩) (atomSpan ⟨12314,by decide⟩) (atomLeft ⟨12314,by decide⟩) (atomRight ⟨12314,by decide⟩) := by
  have hs : atomSpan ⟨12314,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12314,by decide⟩ = (⟨31961707397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12314,by decide⟩ = (⟨499406311,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12314_0_0j0
  · exact n12314_0_0j1
  · exact n12314_0_0j2
  · exact n12314_0_0j3
  · exact n12314_0_0j4
  · exact n12314_0_0j5
  · exact n12314_0_0j6
  · exact n12314_0_0j7
  · exact n12314_0_0j8
  · exact n12314_0_0j9
  · exact n12314_0_0j10
private theorem n12315_0_0j0 : SpanFeatureComponent (atomOwner ⟨12315,by decide⟩) 141 (⟨499406311,707788800,by decide,by decide⟩ : ℚ) (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12315_0_0v (by simp) n12315_0_0t0
private theorem n12315_0_0j1 : SpanFeatureComponent (atomOwner ⟨12315,by decide⟩) 141 (⟨499406311,707788800,by decide,by decide⟩ : ℚ) (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12315_0_0v (by simp) n12315_0_0t1
private theorem n12315_0_0j2 : SpanFeatureComponent (atomOwner ⟨12315,by decide⟩) 141 (⟨499406311,707788800,by decide,by decide⟩ : ℚ) (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12315_0_0v (by simp) n12315_0_0t2
private theorem n12315_0_0j3 : SpanFeatureComponent (atomOwner ⟨12315,by decide⟩) 141 (⟨499406311,707788800,by decide,by decide⟩ : ℚ) (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12315_0_0v (by simp) n12315_0_0t3
private theorem n12315_0_0j5 : SpanFeatureComponent (atomOwner ⟨12315,by decide⟩) 141 (⟨499406311,707788800,by decide,by decide⟩ : ℚ) (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12315_0_0v (by simp) n12315_0_0t5
private theorem n12315_0_0j6 : SpanFeatureComponent (atomOwner ⟨12315,by decide⟩) 141 (⟨499406311,707788800,by decide,by decide⟩ : ℚ) (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12315_0_0v (fun _ => activeSpan141) n12315_0_0t6
private theorem n12315_0_0j7 : SpanFeatureComponent (atomOwner ⟨12315,by decide⟩) 141 (⟨499406311,707788800,by decide,by decide⟩ : ℚ) (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12315_0_0v (by simp) n12315_0_0t7
private theorem n12315_0_0j8 : SpanFeatureComponent (atomOwner ⟨12315,by decide⟩) 141 (⟨499406311,707788800,by decide,by decide⟩ : ℚ) (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12315_0_0v (by simp) n12315_0_0t8
private theorem n12315_0_0j9 : SpanFeatureComponent (atomOwner ⟨12315,by decide⟩) 141 (⟨499406311,707788800,by decide,by decide⟩ : ℚ) (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12315_0_0v (by simp) n12315_0_0t9
private theorem n12315_0_0j4 : SpanFeatureComponent (atomOwner ⟨12315,by decide⟩) 141 (⟨499406311,707788800,by decide,by decide⟩ : ℚ) (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12315_valid endpointValue12316_valid endpointPass12315_4
private theorem n12315_0_0j10 : SpanFeatureComponent (atomOwner ⟨12315,by decide⟩) 141 (⟨499406311,707788800,by decide,by decide⟩ : ℚ) (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12315_valid endpointValue12316_valid endpointPass12315_10
theorem atomReplay12315 : Numerics.SpanFeatureBounds (atomOwner ⟨12315,by decide⟩) (atomSpan ⟨12315,by decide⟩) (atomLeft ⟨12315,by decide⟩) (atomRight ⟨12315,by decide⟩) := by
  have hs : atomSpan ⟨12315,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12315,by decide⟩ = (⟨499406311,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12315,by decide⟩ = (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12315_0_0j0
  · exact n12315_0_0j1
  · exact n12315_0_0j2
  · exact n12315_0_0j3
  · exact n12315_0_0j4
  · exact n12315_0_0j5
  · exact n12315_0_0j6
  · exact n12315_0_0j7
  · exact n12315_0_0j8
  · exact n12315_0_0j9
  · exact n12315_0_0j10
private theorem n12316_0_0j0 : SpanFeatureComponent (atomOwner ⟨12316,by decide⟩) 141 (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12316_0_0v (by simp) n12316_0_0t0
private theorem n12316_0_0j1 : SpanFeatureComponent (atomOwner ⟨12316,by decide⟩) 141 (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12316_0_0v (by simp) n12316_0_0t1
private theorem n12316_0_0j2 : SpanFeatureComponent (atomOwner ⟨12316,by decide⟩) 141 (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12316_0_0v (by simp) n12316_0_0t2
private theorem n12316_0_0j3 : SpanFeatureComponent (atomOwner ⟨12316,by decide⟩) 141 (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12316_0_0v (by simp) n12316_0_0t3
private theorem n12316_0_0j5 : SpanFeatureComponent (atomOwner ⟨12316,by decide⟩) 141 (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12316_0_0v (by simp) n12316_0_0t5
private theorem n12316_0_0j6 : SpanFeatureComponent (atomOwner ⟨12316,by decide⟩) 141 (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12316_0_0v (fun _ => activeSpan141) n12316_0_0t6
private theorem n12316_0_0j7 : SpanFeatureComponent (atomOwner ⟨12316,by decide⟩) 141 (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12316_0_0v (by simp) n12316_0_0t7
private theorem n12316_0_0j8 : SpanFeatureComponent (atomOwner ⟨12316,by decide⟩) 141 (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12316_0_0v (by simp) n12316_0_0t8
private theorem n12316_0_0j9 : SpanFeatureComponent (atomOwner ⟨12316,by decide⟩) 141 (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12316_0_0v (by simp) n12316_0_0t9
private theorem n12316_0_0j4 : SpanFeatureComponent (atomOwner ⟨12316,by decide⟩) 141 (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12316_valid endpointValue12317_valid endpointPass12316_4
private theorem n12316_0_0j10 : SpanFeatureComponent (atomOwner ⟨12316,by decide⟩) 141 (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12316_valid endpointValue12317_valid endpointPass12316_10
theorem atomReplay12316 : Numerics.SpanFeatureBounds (atomOwner ⟨12316,by decide⟩) (atomSpan ⟨12316,by decide⟩) (atomLeft ⟨12316,by decide⟩) (atomRight ⟨12316,by decide⟩) := by
  have hs : atomSpan ⟨12316,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12316,by decide⟩ = (⟨1183788953,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12316,by decide⟩ = (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12316_0_0j0
  · exact n12316_0_0j1
  · exact n12316_0_0j2
  · exact n12316_0_0j3
  · exact n12316_0_0j4
  · exact n12316_0_0j5
  · exact n12316_0_0j6
  · exact n12316_0_0j7
  · exact n12316_0_0j8
  · exact n12316_0_0j9
  · exact n12316_0_0j10
private theorem n12317_0_0j0 : SpanFeatureComponent (atomOwner ⟨12317,by decide⟩) 141 (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12317_0_0v (by simp) n12317_0_0t0
private theorem n12317_0_0j1 : SpanFeatureComponent (atomOwner ⟨12317,by decide⟩) 141 (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12317_0_0v (by simp) n12317_0_0t1
private theorem n12317_0_0j2 : SpanFeatureComponent (atomOwner ⟨12317,by decide⟩) 141 (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12317_0_0v (by simp) n12317_0_0t2
private theorem n12317_0_0j3 : SpanFeatureComponent (atomOwner ⟨12317,by decide⟩) 141 (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12317_0_0v (by simp) n12317_0_0t3
private theorem n12317_0_0j5 : SpanFeatureComponent (atomOwner ⟨12317,by decide⟩) 141 (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12317_0_0v (by simp) n12317_0_0t5
private theorem n12317_0_0j6 : SpanFeatureComponent (atomOwner ⟨12317,by decide⟩) 141 (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12317_0_0v (fun _ => activeSpan141) n12317_0_0t6
private theorem n12317_0_0j7 : SpanFeatureComponent (atomOwner ⟨12317,by decide⟩) 141 (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12317_0_0v (by simp) n12317_0_0t7
private theorem n12317_0_0j8 : SpanFeatureComponent (atomOwner ⟨12317,by decide⟩) 141 (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12317_0_0v (by simp) n12317_0_0t8
private theorem n12317_0_0j9 : SpanFeatureComponent (atomOwner ⟨12317,by decide⟩) 141 (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12317_0_0v (by simp) n12317_0_0t9
private theorem n12317_0_0j4 : SpanFeatureComponent (atomOwner ⟨12317,by decide⟩) 141 (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12317_valid endpointValue12318_valid endpointPass12317_4
private theorem n12317_0_0j10 : SpanFeatureComponent (atomOwner ⟨12317,by decide⟩) 141 (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12317_valid endpointValue12318_valid endpointPass12317_10
theorem atomReplay12317 : Numerics.SpanFeatureBounds (atomOwner ⟨12317,by decide⟩) (atomSpan ⟨12317,by decide⟩) (atomLeft ⟨12317,by decide⟩) (atomRight ⟨12317,by decide⟩) := by
  have hs : atomSpan ⟨12317,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12317,by decide⟩ = (⟨3995325109,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12317,by decide⟩ = (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12317_0_0j0
  · exact n12317_0_0j1
  · exact n12317_0_0j2
  · exact n12317_0_0j3
  · exact n12317_0_0j4
  · exact n12317_0_0j5
  · exact n12317_0_0j6
  · exact n12317_0_0j7
  · exact n12317_0_0j8
  · exact n12317_0_0j9
  · exact n12317_0_0j10
private theorem n12318_0_0j0 : SpanFeatureComponent (atomOwner ⟨12318,by decide⟩) 141 (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) (⟨2312153,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12318_0_0v (by simp) n12318_0_0t0
private theorem n12318_0_0j1 : SpanFeatureComponent (atomOwner ⟨12318,by decide⟩) 141 (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) (⟨2312153,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12318_0_0v (by simp) n12318_0_0t1
private theorem n12318_0_0j2 : SpanFeatureComponent (atomOwner ⟨12318,by decide⟩) 141 (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) (⟨2312153,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12318_0_0v (by simp) n12318_0_0t2
private theorem n12318_0_0j3 : SpanFeatureComponent (atomOwner ⟨12318,by decide⟩) 141 (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) (⟨2312153,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12318_0_0v (by simp) n12318_0_0t3
private theorem n12318_0_0j5 : SpanFeatureComponent (atomOwner ⟨12318,by decide⟩) 141 (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) (⟨2312153,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12318_0_0v (by simp) n12318_0_0t5
private theorem n12318_0_0j6 : SpanFeatureComponent (atomOwner ⟨12318,by decide⟩) 141 (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) (⟨2312153,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12318_0_0v (fun _ => activeSpan141) n12318_0_0t6
private theorem n12318_0_0j7 : SpanFeatureComponent (atomOwner ⟨12318,by decide⟩) 141 (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) (⟨2312153,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12318_0_0v (by simp) n12318_0_0t7
private theorem n12318_0_0j8 : SpanFeatureComponent (atomOwner ⟨12318,by decide⟩) 141 (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) (⟨2312153,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12318_0_0v (by simp) n12318_0_0t8
private theorem n12318_0_0j9 : SpanFeatureComponent (atomOwner ⟨12318,by decide⟩) 141 (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) (⟨2312153,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12318_0_0v (by simp) n12318_0_0t9
private theorem n12318_0_0j4 : SpanFeatureComponent (atomOwner ⟨12318,by decide⟩) 141 (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) (⟨2312153,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12318_valid endpointValue12319_valid endpointPass12318_4
private theorem n12318_0_0j10 : SpanFeatureComponent (atomOwner ⟨12318,by decide⟩) 141 (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) (⟨2312153,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12318_valid endpointValue12319_valid endpointPass12318_10
theorem atomReplay12318 : Numerics.SpanFeatureBounds (atomOwner ⟨12318,by decide⟩) (atomSpan ⟨12318,by decide⟩) (atomLeft ⟨12318,by decide⟩) (atomRight ⟨12318,by decide⟩) := by
  have hs : atomSpan ⟨12318,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12318,by decide⟩ = (⟨31962901321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12318,by decide⟩ = (⟨2312153,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12318_0_0j0
  · exact n12318_0_0j1
  · exact n12318_0_0j2
  · exact n12318_0_0j3
  · exact n12318_0_0j4
  · exact n12318_0_0j5
  · exact n12318_0_0j6
  · exact n12318_0_0j7
  · exact n12318_0_0j8
  · exact n12318_0_0j9
  · exact n12318_0_0j10
private theorem n12319_0_0j0 : SpanFeatureComponent (atomOwner ⟨12319,by decide⟩) 141 (⟨2312153,3276800,by decide,by decide⟩ : ℚ) (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12319_0_0v (by simp) n12319_0_0t0
private theorem n12319_0_0j1 : SpanFeatureComponent (atomOwner ⟨12319,by decide⟩) 141 (⟨2312153,3276800,by decide,by decide⟩ : ℚ) (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12319_0_0v (by simp) n12319_0_0t1
private theorem n12319_0_0j2 : SpanFeatureComponent (atomOwner ⟨12319,by decide⟩) 141 (⟨2312153,3276800,by decide,by decide⟩ : ℚ) (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12319_0_0v (by simp) n12319_0_0t2
private theorem n12319_0_0j3 : SpanFeatureComponent (atomOwner ⟨12319,by decide⟩) 141 (⟨2312153,3276800,by decide,by decide⟩ : ℚ) (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12319_0_0v (by simp) n12319_0_0t3
private theorem n12319_0_0j5 : SpanFeatureComponent (atomOwner ⟨12319,by decide⟩) 141 (⟨2312153,3276800,by decide,by decide⟩ : ℚ) (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12319_0_0v (by simp) n12319_0_0t5
private theorem n12319_0_0j6 : SpanFeatureComponent (atomOwner ⟨12319,by decide⟩) 141 (⟨2312153,3276800,by decide,by decide⟩ : ℚ) (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12319_0_0v (fun _ => activeSpan141) n12319_0_0t6
private theorem n12319_0_0j7 : SpanFeatureComponent (atomOwner ⟨12319,by decide⟩) 141 (⟨2312153,3276800,by decide,by decide⟩ : ℚ) (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12319_0_0v (by simp) n12319_0_0t7
private theorem n12319_0_0j8 : SpanFeatureComponent (atomOwner ⟨12319,by decide⟩) 141 (⟨2312153,3276800,by decide,by decide⟩ : ℚ) (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12319_0_0v (by simp) n12319_0_0t8
private theorem n12319_0_0j9 : SpanFeatureComponent (atomOwner ⟨12319,by decide⟩) 141 (⟨2312153,3276800,by decide,by decide⟩ : ℚ) (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12319_0_0v (by simp) n12319_0_0t9
private theorem n12319_0_0j4 : SpanFeatureComponent (atomOwner ⟨12319,by decide⟩) 141 (⟨2312153,3276800,by decide,by decide⟩ : ℚ) (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12319_valid endpointValue12320_valid endpointPass12319_4
private theorem n12319_0_0j10 : SpanFeatureComponent (atomOwner ⟨12319,by decide⟩) 141 (⟨2312153,3276800,by decide,by decide⟩ : ℚ) (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12319_valid endpointValue12320_valid endpointPass12319_10
theorem atomReplay12319 : Numerics.SpanFeatureBounds (atomOwner ⟨12319,by decide⟩) (atomSpan ⟨12319,by decide⟩) (atomLeft ⟨12319,by decide⟩) (atomRight ⟨12319,by decide⟩) := by
  have hs : atomSpan ⟨12319,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12319,by decide⟩ = (⟨2312153,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12319,by decide⟩ = (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12319_0_0j0
  · exact n12319_0_0j1
  · exact n12319_0_0j2
  · exact n12319_0_0j3
  · exact n12319_0_0j4
  · exact n12319_0_0j5
  · exact n12319_0_0j6
  · exact n12319_0_0j7
  · exact n12319_0_0j8
  · exact n12319_0_0j9
  · exact n12319_0_0j10

theorem replayPart384 : CoversIndices AtomReplayed 12288 12320 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12288 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12288
  · intro h
    exact atomReplay12289
  · intro h
    exact atomReplay12290
  · intro h
    exact atomReplay12291
  · intro h
    exact atomReplay12292
  · intro h
    exact atomReplay12293
  · intro h
    exact atomReplay12294
  · intro h
    exact atomReplay12295
  · intro h
    exact atomReplay12296
  · intro h
    exact atomReplay12297
  · intro h
    exact atomReplay12298
  · intro h
    exact atomReplay12299
  · intro h
    exact atomReplay12300
  · intro h
    exact atomReplay12301
  · intro h
    exact atomReplay12302
  · intro h
    exact atomReplay12303
  · intro h
    exact atomReplay12304
  · intro h
    exact atomReplay12305
  · intro h
    exact atomReplay12306
  · intro h
    exact atomReplay12307
  · intro h
    exact atomReplay12308
  · intro h
    exact atomReplay12309
  · intro h
    exact atomReplay12310
  · intro h
    exact atomReplay12311
  · intro h
    exact atomReplay12312
  · intro h
    exact atomReplay12313
  · intro h
    exact atomReplay12314
  · intro h
    exact atomReplay12315
  · intro h
    exact atomReplay12316
  · intro h
    exact atomReplay12317
  · intro h
    exact atomReplay12318
  · intro h
    exact atomReplay12319
end Frankl.CertificateFeature
