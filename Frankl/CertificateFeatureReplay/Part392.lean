import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part392
import Frankl.CertificateFeatureReplay.Part390
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12544_0_0j0 : SpanFeatureComponent (atomOwner ⟨12544,by decide⟩) 141 (⟨2324519,3276800,by decide,by decide⟩ : ℚ) (⟨502114841,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12544_0_0v (by simp) n12544_0_0t0
private theorem n12544_0_0j1 : SpanFeatureComponent (atomOwner ⟨12544,by decide⟩) 141 (⟨2324519,3276800,by decide,by decide⟩ : ℚ) (⟨502114841,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12544_0_0v (by simp) n12544_0_0t1
private theorem n12544_0_0j2 : SpanFeatureComponent (atomOwner ⟨12544,by decide⟩) 141 (⟨2324519,3276800,by decide,by decide⟩ : ℚ) (⟨502114841,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12544_0_0v (by simp) n12544_0_0t2
private theorem n12544_0_0j3 : SpanFeatureComponent (atomOwner ⟨12544,by decide⟩) 141 (⟨2324519,3276800,by decide,by decide⟩ : ℚ) (⟨502114841,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12544_0_0v (by simp) n12544_0_0t3
private theorem n12544_0_0j5 : SpanFeatureComponent (atomOwner ⟨12544,by decide⟩) 141 (⟨2324519,3276800,by decide,by decide⟩ : ℚ) (⟨502114841,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12544_0_0v (by simp) n12544_0_0t5
private theorem n12544_0_0j6 : SpanFeatureComponent (atomOwner ⟨12544,by decide⟩) 141 (⟨2324519,3276800,by decide,by decide⟩ : ℚ) (⟨502114841,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12544_0_0v (fun _ => activeSpan141) n12544_0_0t6
private theorem n12544_0_0j7 : SpanFeatureComponent (atomOwner ⟨12544,by decide⟩) 141 (⟨2324519,3276800,by decide,by decide⟩ : ℚ) (⟨502114841,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12544_0_0v (by simp) n12544_0_0t7
private theorem n12544_0_0j8 : SpanFeatureComponent (atomOwner ⟨12544,by decide⟩) 141 (⟨2324519,3276800,by decide,by decide⟩ : ℚ) (⟨502114841,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12544_0_0v (by simp) n12544_0_0t8
private theorem n12544_0_0j9 : SpanFeatureComponent (atomOwner ⟨12544,by decide⟩) 141 (⟨2324519,3276800,by decide,by decide⟩ : ℚ) (⟨502114841,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12544_0_0v (by simp) n12544_0_0t9
private theorem n12544_0_0j4 : SpanFeatureComponent (atomOwner ⟨12544,by decide⟩) 141 (⟨2324519,3276800,by decide,by decide⟩ : ℚ) (⟨502114841,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12544_valid endpointValue12545_valid endpointPass12544_4
private theorem n12544_0_0j10 : SpanFeatureComponent (atomOwner ⟨12544,by decide⟩) 141 (⟨2324519,3276800,by decide,by decide⟩ : ℚ) (⟨502114841,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12544_valid endpointValue12545_valid endpointPass12544_10
theorem atomReplay12544 : Numerics.SpanFeatureBounds (atomOwner ⟨12544,by decide⟩) (atomSpan ⟨12544,by decide⟩) (atomLeft ⟨12544,by decide⟩) (atomRight ⟨12544,by decide⟩) := by
  have hs : atomSpan ⟨12544,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12544,by decide⟩ = (⟨2324519,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12544,by decide⟩ = (⟨502114841,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12544_0_0j0
  · exact n12544_0_0j1
  · exact n12544_0_0j2
  · exact n12544_0_0j3
  · exact n12544_0_0j4
  · exact n12544_0_0j5
  · exact n12544_0_0j6
  · exact n12544_0_0j7
  · exact n12544_0_0j8
  · exact n12544_0_0j9
  · exact n12544_0_0j10
private theorem n12545_0_0j0 : SpanFeatureComponent (atomOwner ⟨12545,by decide⟩) 141 (⟨502114841,707788800,by decide,by decide⟩ : ℚ) (⟨980729,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12545_0_0v (by simp) n12545_0_0t0
private theorem n12545_0_0j1 : SpanFeatureComponent (atomOwner ⟨12545,by decide⟩) 141 (⟨502114841,707788800,by decide,by decide⟩ : ℚ) (⟨980729,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12545_0_0v (by simp) n12545_0_0t1
private theorem n12545_0_0j2 : SpanFeatureComponent (atomOwner ⟨12545,by decide⟩) 141 (⟨502114841,707788800,by decide,by decide⟩ : ℚ) (⟨980729,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12545_0_0v (by simp) n12545_0_0t2
private theorem n12545_0_0j3 : SpanFeatureComponent (atomOwner ⟨12545,by decide⟩) 141 (⟨502114841,707788800,by decide,by decide⟩ : ℚ) (⟨980729,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12545_0_0v (by simp) n12545_0_0t3
private theorem n12545_0_0j5 : SpanFeatureComponent (atomOwner ⟨12545,by decide⟩) 141 (⟨502114841,707788800,by decide,by decide⟩ : ℚ) (⟨980729,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12545_0_0v (by simp) n12545_0_0t5
private theorem n12545_0_0j6 : SpanFeatureComponent (atomOwner ⟨12545,by decide⟩) 141 (⟨502114841,707788800,by decide,by decide⟩ : ℚ) (⟨980729,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12545_0_0v (fun _ => activeSpan141) n12545_0_0t6
private theorem n12545_0_0j7 : SpanFeatureComponent (atomOwner ⟨12545,by decide⟩) 141 (⟨502114841,707788800,by decide,by decide⟩ : ℚ) (⟨980729,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12545_0_0v (by simp) n12545_0_0t7
private theorem n12545_0_0j8 : SpanFeatureComponent (atomOwner ⟨12545,by decide⟩) 141 (⟨502114841,707788800,by decide,by decide⟩ : ℚ) (⟨980729,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12545_0_0v (by simp) n12545_0_0t8
private theorem n12545_0_0j9 : SpanFeatureComponent (atomOwner ⟨12545,by decide⟩) 141 (⟨502114841,707788800,by decide,by decide⟩ : ℚ) (⟨980729,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12545_0_0v (by simp) n12545_0_0t9
private theorem n12545_0_0j4 : SpanFeatureComponent (atomOwner ⟨12545,by decide⟩) 141 (⟨502114841,707788800,by decide,by decide⟩ : ℚ) (⟨980729,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12545_valid endpointValue12546_valid endpointPass12545_4
private theorem n12545_0_0j10 : SpanFeatureComponent (atomOwner ⟨12545,by decide⟩) 141 (⟨502114841,707788800,by decide,by decide⟩ : ℚ) (⟨980729,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12545_valid endpointValue12546_valid endpointPass12545_10
theorem atomReplay12545 : Numerics.SpanFeatureBounds (atomOwner ⟨12545,by decide⟩) (atomSpan ⟨12545,by decide⟩) (atomLeft ⟨12545,by decide⟩) (atomRight ⟨12545,by decide⟩) := by
  have hs : atomSpan ⟨12545,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12545,by decide⟩ = (⟨502114841,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12545,by decide⟩ = (⟨980729,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12545_0_0j0
  · exact n12545_0_0j1
  · exact n12545_0_0j2
  · exact n12545_0_0j3
  · exact n12545_0_0j4
  · exact n12545_0_0j5
  · exact n12545_0_0j6
  · exact n12545_0_0j7
  · exact n12545_0_0j8
  · exact n12545_0_0j9
  · exact n12545_0_0j10
private theorem n12546_0_0j0 : SpanFeatureComponent (atomOwner ⟨12546,by decide⟩) 141 (⟨980729,1382400,by decide,by decide⟩ : ℚ) (⟨18598197,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12546_0_0v (by simp) n12546_0_0t0
private theorem n12546_0_0j1 : SpanFeatureComponent (atomOwner ⟨12546,by decide⟩) 141 (⟨980729,1382400,by decide,by decide⟩ : ℚ) (⟨18598197,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12546_0_0v (by simp) n12546_0_0t1
private theorem n12546_0_0j2 : SpanFeatureComponent (atomOwner ⟨12546,by decide⟩) 141 (⟨980729,1382400,by decide,by decide⟩ : ℚ) (⟨18598197,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12546_0_0v (by simp) n12546_0_0t2
private theorem n12546_0_0j3 : SpanFeatureComponent (atomOwner ⟨12546,by decide⟩) 141 (⟨980729,1382400,by decide,by decide⟩ : ℚ) (⟨18598197,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12546_0_0v (by simp) n12546_0_0t3
private theorem n12546_0_0j5 : SpanFeatureComponent (atomOwner ⟨12546,by decide⟩) 141 (⟨980729,1382400,by decide,by decide⟩ : ℚ) (⟨18598197,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12546_0_0v (by simp) n12546_0_0t5
private theorem n12546_0_0j6 : SpanFeatureComponent (atomOwner ⟨12546,by decide⟩) 141 (⟨980729,1382400,by decide,by decide⟩ : ℚ) (⟨18598197,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12546_0_0v (fun _ => activeSpan141) n12546_0_0t6
private theorem n12546_0_0j7 : SpanFeatureComponent (atomOwner ⟨12546,by decide⟩) 141 (⟨980729,1382400,by decide,by decide⟩ : ℚ) (⟨18598197,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12546_0_0v (by simp) n12546_0_0t7
private theorem n12546_0_0j8 : SpanFeatureComponent (atomOwner ⟨12546,by decide⟩) 141 (⟨980729,1382400,by decide,by decide⟩ : ℚ) (⟨18598197,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12546_0_0v (by simp) n12546_0_0t8
private theorem n12546_0_0j9 : SpanFeatureComponent (atomOwner ⟨12546,by decide⟩) 141 (⟨980729,1382400,by decide,by decide⟩ : ℚ) (⟨18598197,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12546_0_0v (by simp) n12546_0_0t9
private theorem n12546_0_0j4 : SpanFeatureComponent (atomOwner ⟨12546,by decide⟩) 141 (⟨980729,1382400,by decide,by decide⟩ : ℚ) (⟨18598197,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12546_valid endpointValue12547_valid endpointPass12546_4
private theorem n12546_0_0j10 : SpanFeatureComponent (atomOwner ⟨12546,by decide⟩) 141 (⟨980729,1382400,by decide,by decide⟩ : ℚ) (⟨18598197,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12546_valid endpointValue12547_valid endpointPass12546_10
theorem atomReplay12546 : Numerics.SpanFeatureBounds (atomOwner ⟨12546,by decide⟩) (atomSpan ⟨12546,by decide⟩) (atomLeft ⟨12546,by decide⟩) (atomRight ⟨12546,by decide⟩) := by
  have hs : atomSpan ⟨12546,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12546,by decide⟩ = (⟨980729,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12546,by decide⟩ = (⟨18598197,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12546_0_0j0
  · exact n12546_0_0j1
  · exact n12546_0_0j2
  · exact n12546_0_0j3
  · exact n12546_0_0j4
  · exact n12546_0_0j5
  · exact n12546_0_0j6
  · exact n12546_0_0j7
  · exact n12546_0_0j8
  · exact n12546_0_0j9
  · exact n12546_0_0j10
private theorem n12547_0_0j0 : SpanFeatureComponent (atomOwner ⟨12547,by decide⟩) 141 (⟨18598197,26214400,by decide,by decide⟩ : ℚ) (⟨62771131,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12547_0_0v (by simp) n12547_0_0t0
private theorem n12547_0_0j1 : SpanFeatureComponent (atomOwner ⟨12547,by decide⟩) 141 (⟨18598197,26214400,by decide,by decide⟩ : ℚ) (⟨62771131,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12547_0_0v (by simp) n12547_0_0t1
private theorem n12547_0_0j2 : SpanFeatureComponent (atomOwner ⟨12547,by decide⟩) 141 (⟨18598197,26214400,by decide,by decide⟩ : ℚ) (⟨62771131,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12547_0_0v (by simp) n12547_0_0t2
private theorem n12547_0_0j3 : SpanFeatureComponent (atomOwner ⟨12547,by decide⟩) 141 (⟨18598197,26214400,by decide,by decide⟩ : ℚ) (⟨62771131,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12547_0_0v (by simp) n12547_0_0t3
private theorem n12547_0_0j5 : SpanFeatureComponent (atomOwner ⟨12547,by decide⟩) 141 (⟨18598197,26214400,by decide,by decide⟩ : ℚ) (⟨62771131,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12547_0_0v (by simp) n12547_0_0t5
private theorem n12547_0_0j6 : SpanFeatureComponent (atomOwner ⟨12547,by decide⟩) 141 (⟨18598197,26214400,by decide,by decide⟩ : ℚ) (⟨62771131,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12547_0_0v (fun _ => activeSpan141) n12547_0_0t6
private theorem n12547_0_0j7 : SpanFeatureComponent (atomOwner ⟨12547,by decide⟩) 141 (⟨18598197,26214400,by decide,by decide⟩ : ℚ) (⟨62771131,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12547_0_0v (by simp) n12547_0_0t7
private theorem n12547_0_0j8 : SpanFeatureComponent (atomOwner ⟨12547,by decide⟩) 141 (⟨18598197,26214400,by decide,by decide⟩ : ℚ) (⟨62771131,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12547_0_0v (by simp) n12547_0_0t8
private theorem n12547_0_0j9 : SpanFeatureComponent (atomOwner ⟨12547,by decide⟩) 141 (⟨18598197,26214400,by decide,by decide⟩ : ℚ) (⟨62771131,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12547_0_0v (by simp) n12547_0_0t9
private theorem n12547_0_0j4 : SpanFeatureComponent (atomOwner ⟨12547,by decide⟩) 141 (⟨18598197,26214400,by decide,by decide⟩ : ℚ) (⟨62771131,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12547_valid endpointValue12548_valid endpointPass12547_4
private theorem n12547_0_0j10 : SpanFeatureComponent (atomOwner ⟨12547,by decide⟩) 141 (⟨18598197,26214400,by decide,by decide⟩ : ℚ) (⟨62771131,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12547_valid endpointValue12548_valid endpointPass12547_10
theorem atomReplay12547 : Numerics.SpanFeatureBounds (atomOwner ⟨12547,by decide⟩) (atomSpan ⟨12547,by decide⟩) (atomLeft ⟨12547,by decide⟩) (atomRight ⟨12547,by decide⟩) := by
  have hs : atomSpan ⟨12547,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12547,by decide⟩ = (⟨18598197,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12547,by decide⟩ = (⟨62771131,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12547_0_0j0
  · exact n12547_0_0j1
  · exact n12547_0_0j2
  · exact n12547_0_0j3
  · exact n12547_0_0j4
  · exact n12547_0_0j5
  · exact n12547_0_0j6
  · exact n12547_0_0j7
  · exact n12547_0_0j8
  · exact n12547_0_0j9
  · exact n12547_0_0j10
private theorem n12548_0_0j0 : SpanFeatureComponent (atomOwner ⟨12548,by decide⟩) 141 (⟨62771131,88473600,by decide,by decide⟩ : ℚ) (⟨502186429,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12548_0_0v (by simp) n12548_0_0t0
private theorem n12548_0_0j1 : SpanFeatureComponent (atomOwner ⟨12548,by decide⟩) 141 (⟨62771131,88473600,by decide,by decide⟩ : ℚ) (⟨502186429,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12548_0_0v (by simp) n12548_0_0t1
private theorem n12548_0_0j2 : SpanFeatureComponent (atomOwner ⟨12548,by decide⟩) 141 (⟨62771131,88473600,by decide,by decide⟩ : ℚ) (⟨502186429,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12548_0_0v (by simp) n12548_0_0t2
private theorem n12548_0_0j3 : SpanFeatureComponent (atomOwner ⟨12548,by decide⟩) 141 (⟨62771131,88473600,by decide,by decide⟩ : ℚ) (⟨502186429,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12548_0_0v (by simp) n12548_0_0t3
private theorem n12548_0_0j5 : SpanFeatureComponent (atomOwner ⟨12548,by decide⟩) 141 (⟨62771131,88473600,by decide,by decide⟩ : ℚ) (⟨502186429,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12548_0_0v (by simp) n12548_0_0t5
private theorem n12548_0_0j6 : SpanFeatureComponent (atomOwner ⟨12548,by decide⟩) 141 (⟨62771131,88473600,by decide,by decide⟩ : ℚ) (⟨502186429,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12548_0_0v (fun _ => activeSpan141) n12548_0_0t6
private theorem n12548_0_0j7 : SpanFeatureComponent (atomOwner ⟨12548,by decide⟩) 141 (⟨62771131,88473600,by decide,by decide⟩ : ℚ) (⟨502186429,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12548_0_0v (by simp) n12548_0_0t7
private theorem n12548_0_0j8 : SpanFeatureComponent (atomOwner ⟨12548,by decide⟩) 141 (⟨62771131,88473600,by decide,by decide⟩ : ℚ) (⟨502186429,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12548_0_0v (by simp) n12548_0_0t8
private theorem n12548_0_0j9 : SpanFeatureComponent (atomOwner ⟨12548,by decide⟩) 141 (⟨62771131,88473600,by decide,by decide⟩ : ℚ) (⟨502186429,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12548_0_0v (by simp) n12548_0_0t9
private theorem n12548_0_0j4 : SpanFeatureComponent (atomOwner ⟨12548,by decide⟩) 141 (⟨62771131,88473600,by decide,by decide⟩ : ℚ) (⟨502186429,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12548_valid endpointValue12549_valid endpointPass12548_4
private theorem n12548_0_0j10 : SpanFeatureComponent (atomOwner ⟨12548,by decide⟩) 141 (⟨62771131,88473600,by decide,by decide⟩ : ℚ) (⟨502186429,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12548_valid endpointValue12549_valid endpointPass12548_10
theorem atomReplay12548 : Numerics.SpanFeatureBounds (atomOwner ⟨12548,by decide⟩) (atomSpan ⟨12548,by decide⟩) (atomLeft ⟨12548,by decide⟩) (atomRight ⟨12548,by decide⟩) := by
  have hs : atomSpan ⟨12548,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12548,by decide⟩ = (⟨62771131,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12548,by decide⟩ = (⟨502186429,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12548_0_0j0
  · exact n12548_0_0j1
  · exact n12548_0_0j2
  · exact n12548_0_0j3
  · exact n12548_0_0j4
  · exact n12548_0_0j5
  · exact n12548_0_0j6
  · exact n12548_0_0j7
  · exact n12548_0_0j8
  · exact n12548_0_0j9
  · exact n12548_0_0j10
private theorem n12549_0_0j0 : SpanFeatureComponent (atomOwner ⟨12549,by decide⟩) 141 (⟨502186429,707788800,by decide,by decide⟩ : ℚ) (⟨290627,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12549_0_0v (by simp) n12549_0_0t0
private theorem n12549_0_0j1 : SpanFeatureComponent (atomOwner ⟨12549,by decide⟩) 141 (⟨502186429,707788800,by decide,by decide⟩ : ℚ) (⟨290627,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12549_0_0v (by simp) n12549_0_0t1
private theorem n12549_0_0j2 : SpanFeatureComponent (atomOwner ⟨12549,by decide⟩) 141 (⟨502186429,707788800,by decide,by decide⟩ : ℚ) (⟨290627,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12549_0_0v (by simp) n12549_0_0t2
private theorem n12549_0_0j3 : SpanFeatureComponent (atomOwner ⟨12549,by decide⟩) 141 (⟨502186429,707788800,by decide,by decide⟩ : ℚ) (⟨290627,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12549_0_0v (by simp) n12549_0_0t3
private theorem n12549_0_0j5 : SpanFeatureComponent (atomOwner ⟨12549,by decide⟩) 141 (⟨502186429,707788800,by decide,by decide⟩ : ℚ) (⟨290627,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12549_0_0v (by simp) n12549_0_0t5
private theorem n12549_0_0j6 : SpanFeatureComponent (atomOwner ⟨12549,by decide⟩) 141 (⟨502186429,707788800,by decide,by decide⟩ : ℚ) (⟨290627,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12549_0_0v (fun _ => activeSpan141) n12549_0_0t6
private theorem n12549_0_0j7 : SpanFeatureComponent (atomOwner ⟨12549,by decide⟩) 141 (⟨502186429,707788800,by decide,by decide⟩ : ℚ) (⟨290627,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12549_0_0v (by simp) n12549_0_0t7
private theorem n12549_0_0j8 : SpanFeatureComponent (atomOwner ⟨12549,by decide⟩) 141 (⟨502186429,707788800,by decide,by decide⟩ : ℚ) (⟨290627,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12549_0_0v (by simp) n12549_0_0t8
private theorem n12549_0_0j9 : SpanFeatureComponent (atomOwner ⟨12549,by decide⟩) 141 (⟨502186429,707788800,by decide,by decide⟩ : ℚ) (⟨290627,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12549_0_0v (by simp) n12549_0_0t9
private theorem n12549_0_0j4 : SpanFeatureComponent (atomOwner ⟨12549,by decide⟩) 141 (⟨502186429,707788800,by decide,by decide⟩ : ℚ) (⟨290627,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12549_valid endpointValue12550_valid endpointPass12549_4
private theorem n12549_0_0j10 : SpanFeatureComponent (atomOwner ⟨12549,by decide⟩) 141 (⟨502186429,707788800,by decide,by decide⟩ : ℚ) (⟨290627,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12549_valid endpointValue12550_valid endpointPass12549_10
theorem atomReplay12549 : Numerics.SpanFeatureBounds (atomOwner ⟨12549,by decide⟩) (atomSpan ⟨12549,by decide⟩) (atomLeft ⟨12549,by decide⟩) (atomRight ⟨12549,by decide⟩) := by
  have hs : atomSpan ⟨12549,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12549,by decide⟩ = (⟨502186429,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12549,by decide⟩ = (⟨290627,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12549_0_0j0
  · exact n12549_0_0j1
  · exact n12549_0_0j2
  · exact n12549_0_0j3
  · exact n12549_0_0j4
  · exact n12549_0_0j5
  · exact n12549_0_0j6
  · exact n12549_0_0j7
  · exact n12549_0_0j8
  · exact n12549_0_0j9
  · exact n12549_0_0j10
private theorem n12550_0_0j0 : SpanFeatureComponent (atomOwner ⟨12550,by decide⟩) 141 (⟨290627,409600,by decide,by decide⟩ : ℚ) (⟨502220123,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12550_0_0v (by simp) n12550_0_0t0
private theorem n12550_0_0j1 : SpanFeatureComponent (atomOwner ⟨12550,by decide⟩) 141 (⟨290627,409600,by decide,by decide⟩ : ℚ) (⟨502220123,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12550_0_0v (by simp) n12550_0_0t1
private theorem n12550_0_0j2 : SpanFeatureComponent (atomOwner ⟨12550,by decide⟩) 141 (⟨290627,409600,by decide,by decide⟩ : ℚ) (⟨502220123,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12550_0_0v (by simp) n12550_0_0t2
private theorem n12550_0_0j3 : SpanFeatureComponent (atomOwner ⟨12550,by decide⟩) 141 (⟨290627,409600,by decide,by decide⟩ : ℚ) (⟨502220123,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12550_0_0v (by simp) n12550_0_0t3
private theorem n12550_0_0j5 : SpanFeatureComponent (atomOwner ⟨12550,by decide⟩) 141 (⟨290627,409600,by decide,by decide⟩ : ℚ) (⟨502220123,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12550_0_0v (by simp) n12550_0_0t5
private theorem n12550_0_0j6 : SpanFeatureComponent (atomOwner ⟨12550,by decide⟩) 141 (⟨290627,409600,by decide,by decide⟩ : ℚ) (⟨502220123,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12550_0_0v (fun _ => activeSpan141) n12550_0_0t6
private theorem n12550_0_0j7 : SpanFeatureComponent (atomOwner ⟨12550,by decide⟩) 141 (⟨290627,409600,by decide,by decide⟩ : ℚ) (⟨502220123,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12550_0_0v (by simp) n12550_0_0t7
private theorem n12550_0_0j8 : SpanFeatureComponent (atomOwner ⟨12550,by decide⟩) 141 (⟨290627,409600,by decide,by decide⟩ : ℚ) (⟨502220123,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12550_0_0v (by simp) n12550_0_0t8
private theorem n12550_0_0j9 : SpanFeatureComponent (atomOwner ⟨12550,by decide⟩) 141 (⟨290627,409600,by decide,by decide⟩ : ℚ) (⟨502220123,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12550_0_0v (by simp) n12550_0_0t9
private theorem n12550_0_0j4 : SpanFeatureComponent (atomOwner ⟨12550,by decide⟩) 141 (⟨290627,409600,by decide,by decide⟩ : ℚ) (⟨502220123,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12550_valid endpointValue12551_valid endpointPass12550_4
private theorem n12550_0_0j10 : SpanFeatureComponent (atomOwner ⟨12550,by decide⟩) 141 (⟨290627,409600,by decide,by decide⟩ : ℚ) (⟨502220123,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12550_valid endpointValue12551_valid endpointPass12550_10
theorem atomReplay12550 : Numerics.SpanFeatureBounds (atomOwner ⟨12550,by decide⟩) (atomSpan ⟨12550,by decide⟩) (atomLeft ⟨12550,by decide⟩) (atomRight ⟨12550,by decide⟩) := by
  have hs : atomSpan ⟨12550,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12550,by decide⟩ = (⟨290627,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12550,by decide⟩ = (⟨502220123,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12550_0_0j0
  · exact n12550_0_0j1
  · exact n12550_0_0j2
  · exact n12550_0_0j3
  · exact n12550_0_0j4
  · exact n12550_0_0j5
  · exact n12550_0_0j6
  · exact n12550_0_0j7
  · exact n12550_0_0j8
  · exact n12550_0_0j9
  · exact n12550_0_0j10
private theorem n12551_0_0j0 : SpanFeatureComponent (atomOwner ⟨12551,by decide⟩) 141 (⟨502220123,707788800,by decide,by decide⟩ : ℚ) (⟨62779553,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12551_0_0v (by simp) n12551_0_0t0
private theorem n12551_0_0j1 : SpanFeatureComponent (atomOwner ⟨12551,by decide⟩) 141 (⟨502220123,707788800,by decide,by decide⟩ : ℚ) (⟨62779553,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12551_0_0v (by simp) n12551_0_0t1
private theorem n12551_0_0j2 : SpanFeatureComponent (atomOwner ⟨12551,by decide⟩) 141 (⟨502220123,707788800,by decide,by decide⟩ : ℚ) (⟨62779553,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12551_0_0v (by simp) n12551_0_0t2
private theorem n12551_0_0j3 : SpanFeatureComponent (atomOwner ⟨12551,by decide⟩) 141 (⟨502220123,707788800,by decide,by decide⟩ : ℚ) (⟨62779553,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12551_0_0v (by simp) n12551_0_0t3
private theorem n12551_0_0j5 : SpanFeatureComponent (atomOwner ⟨12551,by decide⟩) 141 (⟨502220123,707788800,by decide,by decide⟩ : ℚ) (⟨62779553,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12551_0_0v (by simp) n12551_0_0t5
private theorem n12551_0_0j6 : SpanFeatureComponent (atomOwner ⟨12551,by decide⟩) 141 (⟨502220123,707788800,by decide,by decide⟩ : ℚ) (⟨62779553,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12551_0_0v (fun _ => activeSpan141) n12551_0_0t6
private theorem n12551_0_0j7 : SpanFeatureComponent (atomOwner ⟨12551,by decide⟩) 141 (⟨502220123,707788800,by decide,by decide⟩ : ℚ) (⟨62779553,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12551_0_0v (by simp) n12551_0_0t7
private theorem n12551_0_0j8 : SpanFeatureComponent (atomOwner ⟨12551,by decide⟩) 141 (⟨502220123,707788800,by decide,by decide⟩ : ℚ) (⟨62779553,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12551_0_0v (by simp) n12551_0_0t8
private theorem n12551_0_0j9 : SpanFeatureComponent (atomOwner ⟨12551,by decide⟩) 141 (⟨502220123,707788800,by decide,by decide⟩ : ℚ) (⟨62779553,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12551_0_0v (by simp) n12551_0_0t9
private theorem n12551_0_0j4 : SpanFeatureComponent (atomOwner ⟨12551,by decide⟩) 141 (⟨502220123,707788800,by decide,by decide⟩ : ℚ) (⟨62779553,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12551_valid endpointValue12552_valid endpointPass12551_4
private theorem n12551_0_0j10 : SpanFeatureComponent (atomOwner ⟨12551,by decide⟩) 141 (⟨502220123,707788800,by decide,by decide⟩ : ℚ) (⟨62779553,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12551_valid endpointValue12552_valid endpointPass12551_10
theorem atomReplay12551 : Numerics.SpanFeatureBounds (atomOwner ⟨12551,by decide⟩) (atomSpan ⟨12551,by decide⟩) (atomLeft ⟨12551,by decide⟩) (atomRight ⟨12551,by decide⟩) := by
  have hs : atomSpan ⟨12551,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12551,by decide⟩ = (⟨502220123,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12551,by decide⟩ = (⟨62779553,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12551_0_0j0
  · exact n12551_0_0j1
  · exact n12551_0_0j2
  · exact n12551_0_0j3
  · exact n12551_0_0j4
  · exact n12551_0_0j5
  · exact n12551_0_0j6
  · exact n12551_0_0j7
  · exact n12551_0_0j8
  · exact n12551_0_0j9
  · exact n12551_0_0j10
private theorem n12552_0_0j0 : SpanFeatureComponent (atomOwner ⟨12552,by decide⟩) 141 (⟨62779553,88473600,by decide,by decide⟩ : ℚ) (⟨18601939,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12552_0_0v (by simp) n12552_0_0t0
private theorem n12552_0_0j1 : SpanFeatureComponent (atomOwner ⟨12552,by decide⟩) 141 (⟨62779553,88473600,by decide,by decide⟩ : ℚ) (⟨18601939,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12552_0_0v (by simp) n12552_0_0t1
private theorem n12552_0_0j2 : SpanFeatureComponent (atomOwner ⟨12552,by decide⟩) 141 (⟨62779553,88473600,by decide,by decide⟩ : ℚ) (⟨18601939,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12552_0_0v (by simp) n12552_0_0t2
private theorem n12552_0_0j3 : SpanFeatureComponent (atomOwner ⟨12552,by decide⟩) 141 (⟨62779553,88473600,by decide,by decide⟩ : ℚ) (⟨18601939,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12552_0_0v (by simp) n12552_0_0t3
private theorem n12552_0_0j5 : SpanFeatureComponent (atomOwner ⟨12552,by decide⟩) 141 (⟨62779553,88473600,by decide,by decide⟩ : ℚ) (⟨18601939,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12552_0_0v (by simp) n12552_0_0t5
private theorem n12552_0_0j6 : SpanFeatureComponent (atomOwner ⟨12552,by decide⟩) 141 (⟨62779553,88473600,by decide,by decide⟩ : ℚ) (⟨18601939,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12552_0_0v (fun _ => activeSpan141) n12552_0_0t6
private theorem n12552_0_0j7 : SpanFeatureComponent (atomOwner ⟨12552,by decide⟩) 141 (⟨62779553,88473600,by decide,by decide⟩ : ℚ) (⟨18601939,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12552_0_0v (by simp) n12552_0_0t7
private theorem n12552_0_0j8 : SpanFeatureComponent (atomOwner ⟨12552,by decide⟩) 141 (⟨62779553,88473600,by decide,by decide⟩ : ℚ) (⟨18601939,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12552_0_0v (by simp) n12552_0_0t8
private theorem n12552_0_0j9 : SpanFeatureComponent (atomOwner ⟨12552,by decide⟩) 141 (⟨62779553,88473600,by decide,by decide⟩ : ℚ) (⟨18601939,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12552_0_0v (by simp) n12552_0_0t9
private theorem n12552_0_0j4 : SpanFeatureComponent (atomOwner ⟨12552,by decide⟩) 141 (⟨62779553,88473600,by decide,by decide⟩ : ℚ) (⟨18601939,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12552_valid endpointValue12553_valid endpointPass12552_4
private theorem n12552_0_0j10 : SpanFeatureComponent (atomOwner ⟨12552,by decide⟩) 141 (⟨62779553,88473600,by decide,by decide⟩ : ℚ) (⟨18601939,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12552_valid endpointValue12553_valid endpointPass12552_10
theorem atomReplay12552 : Numerics.SpanFeatureBounds (atomOwner ⟨12552,by decide⟩) (atomSpan ⟨12552,by decide⟩) (atomLeft ⟨12552,by decide⟩) (atomRight ⟨12552,by decide⟩) := by
  have hs : atomSpan ⟨12552,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12552,by decide⟩ = (⟨62779553,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12552,by decide⟩ = (⟨18601939,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12552_0_0j0
  · exact n12552_0_0j1
  · exact n12552_0_0j2
  · exact n12552_0_0j3
  · exact n12552_0_0j4
  · exact n12552_0_0j5
  · exact n12552_0_0j6
  · exact n12552_0_0j7
  · exact n12552_0_0j8
  · exact n12552_0_0j9
  · exact n12552_0_0j10
private theorem n12553_0_0j0 : SpanFeatureComponent (atomOwner ⟨12553,by decide⟩) 141 (⟨18601939,26214400,by decide,by decide⟩ : ℚ) (⟨479,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12553_0_0v (by simp) n12553_0_0t0
private theorem n12553_0_0j1 : SpanFeatureComponent (atomOwner ⟨12553,by decide⟩) 141 (⟨18601939,26214400,by decide,by decide⟩ : ℚ) (⟨479,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12553_0_0v (by simp) n12553_0_0t1
private theorem n12553_0_0j2 : SpanFeatureComponent (atomOwner ⟨12553,by decide⟩) 141 (⟨18601939,26214400,by decide,by decide⟩ : ℚ) (⟨479,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12553_0_0v (by simp) n12553_0_0t2
private theorem n12553_0_0j3 : SpanFeatureComponent (atomOwner ⟨12553,by decide⟩) 141 (⟨18601939,26214400,by decide,by decide⟩ : ℚ) (⟨479,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12553_0_0v (by simp) n12553_0_0t3
private theorem n12553_0_0j5 : SpanFeatureComponent (atomOwner ⟨12553,by decide⟩) 141 (⟨18601939,26214400,by decide,by decide⟩ : ℚ) (⟨479,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12553_0_0v (by simp) n12553_0_0t5
private theorem n12553_0_0j6 : SpanFeatureComponent (atomOwner ⟨12553,by decide⟩) 141 (⟨18601939,26214400,by decide,by decide⟩ : ℚ) (⟨479,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12553_0_0v (fun _ => activeSpan141) n12553_0_0t6
private theorem n12553_0_0j7 : SpanFeatureComponent (atomOwner ⟨12553,by decide⟩) 141 (⟨18601939,26214400,by decide,by decide⟩ : ℚ) (⟨479,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12553_0_0v (by simp) n12553_0_0t7
private theorem n12553_0_0j8 : SpanFeatureComponent (atomOwner ⟨12553,by decide⟩) 141 (⟨18601939,26214400,by decide,by decide⟩ : ℚ) (⟨479,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12553_0_0v (by simp) n12553_0_0t8
private theorem n12553_0_0j9 : SpanFeatureComponent (atomOwner ⟨12553,by decide⟩) 141 (⟨18601939,26214400,by decide,by decide⟩ : ℚ) (⟨479,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12553_0_0v (by simp) n12553_0_0t9
private theorem n12553_0_0j4 : SpanFeatureComponent (atomOwner ⟨12553,by decide⟩) 141 (⟨18601939,26214400,by decide,by decide⟩ : ℚ) (⟨479,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12553_valid endpointValue12554_valid endpointPass12553_4
private theorem n12553_0_0j10 : SpanFeatureComponent (atomOwner ⟨12553,by decide⟩) 141 (⟨18601939,26214400,by decide,by decide⟩ : ℚ) (⟨479,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12553_valid endpointValue12554_valid endpointPass12553_10
theorem atomReplay12553 : Numerics.SpanFeatureBounds (atomOwner ⟨12553,by decide⟩) (atomSpan ⟨12553,by decide⟩) (atomLeft ⟨12553,by decide⟩) (atomRight ⟨12553,by decide⟩) := by
  have hs : atomSpan ⟨12553,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12553,by decide⟩ = (⟨18601939,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12553,by decide⟩ = (⟨479,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12553_0_0j0
  · exact n12553_0_0j1
  · exact n12553_0_0j2
  · exact n12553_0_0j3
  · exact n12553_0_0j4
  · exact n12553_0_0j5
  · exact n12553_0_0j6
  · exact n12553_0_0j7
  · exact n12553_0_0j8
  · exact n12553_0_0j9
  · exact n12553_0_0j10
private theorem n12554_0_0j0 : SpanFeatureComponent (atomOwner ⟨12554,by decide⟩) 141 (⟨479,675,by decide,by decide⟩ : ℚ) (⟨2325453,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12554_0_0v (by simp) n12554_0_0t0
private theorem n12554_0_0j1 : SpanFeatureComponent (atomOwner ⟨12554,by decide⟩) 141 (⟨479,675,by decide,by decide⟩ : ℚ) (⟨2325453,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12554_0_0v (by simp) n12554_0_0t1
private theorem n12554_0_0j2 : SpanFeatureComponent (atomOwner ⟨12554,by decide⟩) 141 (⟨479,675,by decide,by decide⟩ : ℚ) (⟨2325453,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12554_0_0v (by simp) n12554_0_0t2
private theorem n12554_0_0j3 : SpanFeatureComponent (atomOwner ⟨12554,by decide⟩) 141 (⟨479,675,by decide,by decide⟩ : ℚ) (⟨2325453,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12554_0_0v (by simp) n12554_0_0t3
private theorem n12554_0_0j5 : SpanFeatureComponent (atomOwner ⟨12554,by decide⟩) 141 (⟨479,675,by decide,by decide⟩ : ℚ) (⟨2325453,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12554_0_0v (by simp) n12554_0_0t5
private theorem n12554_0_0j6 : SpanFeatureComponent (atomOwner ⟨12554,by decide⟩) 141 (⟨479,675,by decide,by decide⟩ : ℚ) (⟨2325453,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12554_0_0v (fun _ => activeSpan141) n12554_0_0t6
private theorem n12554_0_0j7 : SpanFeatureComponent (atomOwner ⟨12554,by decide⟩) 141 (⟨479,675,by decide,by decide⟩ : ℚ) (⟨2325453,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12554_0_0v (by simp) n12554_0_0t7
private theorem n12554_0_0j8 : SpanFeatureComponent (atomOwner ⟨12554,by decide⟩) 141 (⟨479,675,by decide,by decide⟩ : ℚ) (⟨2325453,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12554_0_0v (by simp) n12554_0_0t8
private theorem n12554_0_0j9 : SpanFeatureComponent (atomOwner ⟨12554,by decide⟩) 141 (⟨479,675,by decide,by decide⟩ : ℚ) (⟨2325453,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12554_0_0v (by simp) n12554_0_0t9
private theorem n12554_0_0j4 : SpanFeatureComponent (atomOwner ⟨12554,by decide⟩) 141 (⟨479,675,by decide,by decide⟩ : ℚ) (⟨2325453,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12554_valid endpointValue12555_valid endpointPass12554_4
private theorem n12554_0_0j10 : SpanFeatureComponent (atomOwner ⟨12554,by decide⟩) 141 (⟨479,675,by decide,by decide⟩ : ℚ) (⟨2325453,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12554_valid endpointValue12555_valid endpointPass12554_10
theorem atomReplay12554 : Numerics.SpanFeatureBounds (atomOwner ⟨12554,by decide⟩) (atomSpan ⟨12554,by decide⟩) (atomLeft ⟨12554,by decide⟩) (atomRight ⟨12554,by decide⟩) := by
  have hs : atomSpan ⟨12554,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12554,by decide⟩ = (⟨479,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12554,by decide⟩ = (⟨2325453,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12554_0_0j0
  · exact n12554_0_0j1
  · exact n12554_0_0j2
  · exact n12554_0_0j3
  · exact n12554_0_0j4
  · exact n12554_0_0j5
  · exact n12554_0_0j6
  · exact n12554_0_0j7
  · exact n12554_0_0j8
  · exact n12554_0_0j9
  · exact n12554_0_0j10
private theorem n12555_0_0j0 : SpanFeatureComponent (atomOwner ⟨12555,by decide⟩) 141 (⟨2325453,3276800,by decide,by decide⟩ : ℚ) (⟨7848847,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12555_0_0v (by simp) n12555_0_0t0
private theorem n12555_0_0j1 : SpanFeatureComponent (atomOwner ⟨12555,by decide⟩) 141 (⟨2325453,3276800,by decide,by decide⟩ : ℚ) (⟨7848847,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12555_0_0v (by simp) n12555_0_0t1
private theorem n12555_0_0j2 : SpanFeatureComponent (atomOwner ⟨12555,by decide⟩) 141 (⟨2325453,3276800,by decide,by decide⟩ : ℚ) (⟨7848847,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12555_0_0v (by simp) n12555_0_0t2
private theorem n12555_0_0j3 : SpanFeatureComponent (atomOwner ⟨12555,by decide⟩) 141 (⟨2325453,3276800,by decide,by decide⟩ : ℚ) (⟨7848847,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12555_0_0v (by simp) n12555_0_0t3
private theorem n12555_0_0j5 : SpanFeatureComponent (atomOwner ⟨12555,by decide⟩) 141 (⟨2325453,3276800,by decide,by decide⟩ : ℚ) (⟨7848847,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12555_0_0v (by simp) n12555_0_0t5
private theorem n12555_0_0j6 : SpanFeatureComponent (atomOwner ⟨12555,by decide⟩) 141 (⟨2325453,3276800,by decide,by decide⟩ : ℚ) (⟨7848847,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12555_0_0v (fun _ => activeSpan141) n12555_0_0t6
private theorem n12555_0_0j7 : SpanFeatureComponent (atomOwner ⟨12555,by decide⟩) 141 (⟨2325453,3276800,by decide,by decide⟩ : ℚ) (⟨7848847,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12555_0_0v (by simp) n12555_0_0t7
private theorem n12555_0_0j8 : SpanFeatureComponent (atomOwner ⟨12555,by decide⟩) 141 (⟨2325453,3276800,by decide,by decide⟩ : ℚ) (⟨7848847,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12555_0_0v (by simp) n12555_0_0t8
private theorem n12555_0_0j9 : SpanFeatureComponent (atomOwner ⟨12555,by decide⟩) 141 (⟨2325453,3276800,by decide,by decide⟩ : ℚ) (⟨7848847,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12555_0_0v (by simp) n12555_0_0t9
private theorem n12555_0_0j4 : SpanFeatureComponent (atomOwner ⟨12555,by decide⟩) 141 (⟨2325453,3276800,by decide,by decide⟩ : ℚ) (⟨7848847,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12555_valid endpointValue12556_valid endpointPass12555_4
private theorem n12555_0_0j10 : SpanFeatureComponent (atomOwner ⟨12555,by decide⟩) 141 (⟨2325453,3276800,by decide,by decide⟩ : ℚ) (⟨7848847,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12555_valid endpointValue12556_valid endpointPass12555_10
theorem atomReplay12555 : Numerics.SpanFeatureBounds (atomOwner ⟨12555,by decide⟩) (atomSpan ⟨12555,by decide⟩) (atomLeft ⟨12555,by decide⟩) (atomRight ⟨12555,by decide⟩) := by
  have hs : atomSpan ⟨12555,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12555,by decide⟩ = (⟨2325453,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12555,by decide⟩ = (⟨7848847,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12555_0_0j0
  · exact n12555_0_0j1
  · exact n12555_0_0j2
  · exact n12555_0_0j3
  · exact n12555_0_0j4
  · exact n12555_0_0j5
  · exact n12555_0_0j6
  · exact n12555_0_0j7
  · exact n12555_0_0j8
  · exact n12555_0_0j9
  · exact n12555_0_0j10
private theorem n12556_0_0j0 : SpanFeatureComponent (atomOwner ⟨12556,by decide⟩) 141 (⟨7848847,11059200,by decide,by decide⟩ : ℚ) (⟨62794117,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12556_0_0v (by simp) n12556_0_0t0
private theorem n12556_0_0j1 : SpanFeatureComponent (atomOwner ⟨12556,by decide⟩) 141 (⟨7848847,11059200,by decide,by decide⟩ : ℚ) (⟨62794117,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12556_0_0v (by simp) n12556_0_0t1
private theorem n12556_0_0j2 : SpanFeatureComponent (atomOwner ⟨12556,by decide⟩) 141 (⟨7848847,11059200,by decide,by decide⟩ : ℚ) (⟨62794117,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12556_0_0v (by simp) n12556_0_0t2
private theorem n12556_0_0j3 : SpanFeatureComponent (atomOwner ⟨12556,by decide⟩) 141 (⟨7848847,11059200,by decide,by decide⟩ : ℚ) (⟨62794117,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12556_0_0v (by simp) n12556_0_0t3
private theorem n12556_0_0j5 : SpanFeatureComponent (atomOwner ⟨12556,by decide⟩) 141 (⟨7848847,11059200,by decide,by decide⟩ : ℚ) (⟨62794117,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12556_0_0v (by simp) n12556_0_0t5
private theorem n12556_0_0j6 : SpanFeatureComponent (atomOwner ⟨12556,by decide⟩) 141 (⟨7848847,11059200,by decide,by decide⟩ : ℚ) (⟨62794117,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12556_0_0v (fun _ => activeSpan141) n12556_0_0t6
private theorem n12556_0_0j7 : SpanFeatureComponent (atomOwner ⟨12556,by decide⟩) 141 (⟨7848847,11059200,by decide,by decide⟩ : ℚ) (⟨62794117,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12556_0_0v (by simp) n12556_0_0t7
private theorem n12556_0_0j8 : SpanFeatureComponent (atomOwner ⟨12556,by decide⟩) 141 (⟨7848847,11059200,by decide,by decide⟩ : ℚ) (⟨62794117,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12556_0_0v (by simp) n12556_0_0t8
private theorem n12556_0_0j9 : SpanFeatureComponent (atomOwner ⟨12556,by decide⟩) 141 (⟨7848847,11059200,by decide,by decide⟩ : ℚ) (⟨62794117,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12556_0_0v (by simp) n12556_0_0t9
private theorem n12556_0_0j4 : SpanFeatureComponent (atomOwner ⟨12556,by decide⟩) 141 (⟨7848847,11059200,by decide,by decide⟩ : ℚ) (⟨62794117,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12556_valid endpointValue12557_valid endpointPass12556_4
private theorem n12556_0_0j10 : SpanFeatureComponent (atomOwner ⟨12556,by decide⟩) 141 (⟨7848847,11059200,by decide,by decide⟩ : ℚ) (⟨62794117,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12556_valid endpointValue12557_valid endpointPass12556_10
theorem atomReplay12556 : Numerics.SpanFeatureBounds (atomOwner ⟨12556,by decide⟩) (atomSpan ⟨12556,by decide⟩) (atomLeft ⟨12556,by decide⟩) (atomRight ⟨12556,by decide⟩) := by
  have hs : atomSpan ⟨12556,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12556,by decide⟩ = (⟨7848847,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12556,by decide⟩ = (⟨62794117,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12556_0_0j0
  · exact n12556_0_0j1
  · exact n12556_0_0j2
  · exact n12556_0_0j3
  · exact n12556_0_0j4
  · exact n12556_0_0j5
  · exact n12556_0_0j6
  · exact n12556_0_0j7
  · exact n12556_0_0j8
  · exact n12556_0_0j9
  · exact n12556_0_0j10
private theorem n12557_0_0j0 : SpanFeatureComponent (atomOwner ⟨12557,by decide⟩) 141 (⟨62794117,88473600,by decide,by decide⟩ : ℚ) (⟨36341,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12557_0_0v (by simp) n12557_0_0t0
private theorem n12557_0_0j1 : SpanFeatureComponent (atomOwner ⟨12557,by decide⟩) 141 (⟨62794117,88473600,by decide,by decide⟩ : ℚ) (⟨36341,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12557_0_0v (by simp) n12557_0_0t1
private theorem n12557_0_0j2 : SpanFeatureComponent (atomOwner ⟨12557,by decide⟩) 141 (⟨62794117,88473600,by decide,by decide⟩ : ℚ) (⟨36341,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12557_0_0v (by simp) n12557_0_0t2
private theorem n12557_0_0j3 : SpanFeatureComponent (atomOwner ⟨12557,by decide⟩) 141 (⟨62794117,88473600,by decide,by decide⟩ : ℚ) (⟨36341,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12557_0_0v (by simp) n12557_0_0t3
private theorem n12557_0_0j5 : SpanFeatureComponent (atomOwner ⟨12557,by decide⟩) 141 (⟨62794117,88473600,by decide,by decide⟩ : ℚ) (⟨36341,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12557_0_0v (by simp) n12557_0_0t5
private theorem n12557_0_0j6 : SpanFeatureComponent (atomOwner ⟨12557,by decide⟩) 141 (⟨62794117,88473600,by decide,by decide⟩ : ℚ) (⟨36341,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12557_0_0v (fun _ => activeSpan141) n12557_0_0t6
private theorem n12557_0_0j7 : SpanFeatureComponent (atomOwner ⟨12557,by decide⟩) 141 (⟨62794117,88473600,by decide,by decide⟩ : ℚ) (⟨36341,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12557_0_0v (by simp) n12557_0_0t7
private theorem n12557_0_0j8 : SpanFeatureComponent (atomOwner ⟨12557,by decide⟩) 141 (⟨62794117,88473600,by decide,by decide⟩ : ℚ) (⟨36341,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12557_0_0v (by simp) n12557_0_0t8
private theorem n12557_0_0j9 : SpanFeatureComponent (atomOwner ⟨12557,by decide⟩) 141 (⟨62794117,88473600,by decide,by decide⟩ : ℚ) (⟨36341,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12557_0_0v (by simp) n12557_0_0t9
private theorem n12557_0_0j4 : SpanFeatureComponent (atomOwner ⟨12557,by decide⟩) 141 (⟨62794117,88473600,by decide,by decide⟩ : ℚ) (⟨36341,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12557_valid endpointValue12558_valid endpointPass12557_4
private theorem n12557_0_0j10 : SpanFeatureComponent (atomOwner ⟨12557,by decide⟩) 141 (⟨62794117,88473600,by decide,by decide⟩ : ℚ) (⟨36341,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12557_valid endpointValue12558_valid endpointPass12557_10
theorem atomReplay12557 : Numerics.SpanFeatureBounds (atomOwner ⟨12557,by decide⟩) (atomSpan ⟨12557,by decide⟩) (atomLeft ⟨12557,by decide⟩) (atomRight ⟨12557,by decide⟩) := by
  have hs : atomSpan ⟨12557,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12557,by decide⟩ = (⟨62794117,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12557,by decide⟩ = (⟨36341,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12557_0_0j0
  · exact n12557_0_0j1
  · exact n12557_0_0j2
  · exact n12557_0_0j3
  · exact n12557_0_0j4
  · exact n12557_0_0j5
  · exact n12557_0_0j6
  · exact n12557_0_0j7
  · exact n12557_0_0j8
  · exact n12557_0_0j9
  · exact n12557_0_0j10
private theorem n12558_0_0j0 : SpanFeatureComponent (atomOwner ⟨12558,by decide⟩) 141 (⟨36341,51200,by decide,by decide⟩ : ℚ) (⟨62800163,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12558_0_0v (by simp) n12558_0_0t0
private theorem n12558_0_0j1 : SpanFeatureComponent (atomOwner ⟨12558,by decide⟩) 141 (⟨36341,51200,by decide,by decide⟩ : ℚ) (⟨62800163,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12558_0_0v (by simp) n12558_0_0t1
private theorem n12558_0_0j2 : SpanFeatureComponent (atomOwner ⟨12558,by decide⟩) 141 (⟨36341,51200,by decide,by decide⟩ : ℚ) (⟨62800163,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12558_0_0v (by simp) n12558_0_0t2
private theorem n12558_0_0j3 : SpanFeatureComponent (atomOwner ⟨12558,by decide⟩) 141 (⟨36341,51200,by decide,by decide⟩ : ℚ) (⟨62800163,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12558_0_0v (by simp) n12558_0_0t3
private theorem n12558_0_0j5 : SpanFeatureComponent (atomOwner ⟨12558,by decide⟩) 141 (⟨36341,51200,by decide,by decide⟩ : ℚ) (⟨62800163,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12558_0_0v (by simp) n12558_0_0t5
private theorem n12558_0_0j6 : SpanFeatureComponent (atomOwner ⟨12558,by decide⟩) 141 (⟨36341,51200,by decide,by decide⟩ : ℚ) (⟨62800163,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12558_0_0v (fun _ => activeSpan141) n12558_0_0t6
private theorem n12558_0_0j7 : SpanFeatureComponent (atomOwner ⟨12558,by decide⟩) 141 (⟨36341,51200,by decide,by decide⟩ : ℚ) (⟨62800163,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12558_0_0v (by simp) n12558_0_0t7
private theorem n12558_0_0j8 : SpanFeatureComponent (atomOwner ⟨12558,by decide⟩) 141 (⟨36341,51200,by decide,by decide⟩ : ℚ) (⟨62800163,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12558_0_0v (by simp) n12558_0_0t8
private theorem n12558_0_0j9 : SpanFeatureComponent (atomOwner ⟨12558,by decide⟩) 141 (⟨36341,51200,by decide,by decide⟩ : ℚ) (⟨62800163,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12558_0_0v (by simp) n12558_0_0t9
private theorem n12558_0_0j4 : SpanFeatureComponent (atomOwner ⟨12558,by decide⟩) 141 (⟨36341,51200,by decide,by decide⟩ : ℚ) (⟨62800163,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12558_valid endpointValue12559_valid endpointPass12558_4
private theorem n12558_0_0j10 : SpanFeatureComponent (atomOwner ⟨12558,by decide⟩) 141 (⟨36341,51200,by decide,by decide⟩ : ℚ) (⟨62800163,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12558_valid endpointValue12559_valid endpointPass12558_10
theorem atomReplay12558 : Numerics.SpanFeatureBounds (atomOwner ⟨12558,by decide⟩) (atomSpan ⟨12558,by decide⟩) (atomLeft ⟨12558,by decide⟩) (atomRight ⟨12558,by decide⟩) := by
  have hs : atomSpan ⟨12558,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12558,by decide⟩ = (⟨36341,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12558,by decide⟩ = (⟨62800163,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12558_0_0j0
  · exact n12558_0_0j1
  · exact n12558_0_0j2
  · exact n12558_0_0j3
  · exact n12558_0_0j4
  · exact n12558_0_0j5
  · exact n12558_0_0j6
  · exact n12558_0_0j7
  · exact n12558_0_0j8
  · exact n12558_0_0j9
  · exact n12558_0_0j10
private theorem n12559_0_0j0 : SpanFeatureComponent (atomOwner ⟨12559,by decide⟩) 141 (⟨62800163,88473600,by decide,by decide⟩ : ℚ) (⟨7850357,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12559_0_0v (by simp) n12559_0_0t0
private theorem n12559_0_0j1 : SpanFeatureComponent (atomOwner ⟨12559,by decide⟩) 141 (⟨62800163,88473600,by decide,by decide⟩ : ℚ) (⟨7850357,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12559_0_0v (by simp) n12559_0_0t1
private theorem n12559_0_0j2 : SpanFeatureComponent (atomOwner ⟨12559,by decide⟩) 141 (⟨62800163,88473600,by decide,by decide⟩ : ℚ) (⟨7850357,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12559_0_0v (by simp) n12559_0_0t2
private theorem n12559_0_0j3 : SpanFeatureComponent (atomOwner ⟨12559,by decide⟩) 141 (⟨62800163,88473600,by decide,by decide⟩ : ℚ) (⟨7850357,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12559_0_0v (by simp) n12559_0_0t3
private theorem n12559_0_0j5 : SpanFeatureComponent (atomOwner ⟨12559,by decide⟩) 141 (⟨62800163,88473600,by decide,by decide⟩ : ℚ) (⟨7850357,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12559_0_0v (by simp) n12559_0_0t5
private theorem n12559_0_0j6 : SpanFeatureComponent (atomOwner ⟨12559,by decide⟩) 141 (⟨62800163,88473600,by decide,by decide⟩ : ℚ) (⟨7850357,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12559_0_0v (fun _ => activeSpan141) n12559_0_0t6
private theorem n12559_0_0j7 : SpanFeatureComponent (atomOwner ⟨12559,by decide⟩) 141 (⟨62800163,88473600,by decide,by decide⟩ : ℚ) (⟨7850357,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12559_0_0v (by simp) n12559_0_0t7
private theorem n12559_0_0j8 : SpanFeatureComponent (atomOwner ⟨12559,by decide⟩) 141 (⟨62800163,88473600,by decide,by decide⟩ : ℚ) (⟨7850357,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12559_0_0v (by simp) n12559_0_0t8
private theorem n12559_0_0j9 : SpanFeatureComponent (atomOwner ⟨12559,by decide⟩) 141 (⟨62800163,88473600,by decide,by decide⟩ : ℚ) (⟨7850357,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12559_0_0v (by simp) n12559_0_0t9
private theorem n12559_0_0j4 : SpanFeatureComponent (atomOwner ⟨12559,by decide⟩) 141 (⟨62800163,88473600,by decide,by decide⟩ : ℚ) (⟨7850357,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12559_valid endpointValue12560_valid endpointPass12559_4
private theorem n12559_0_0j10 : SpanFeatureComponent (atomOwner ⟨12559,by decide⟩) 141 (⟨62800163,88473600,by decide,by decide⟩ : ℚ) (⟨7850357,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12559_valid endpointValue12560_valid endpointPass12559_10
theorem atomReplay12559 : Numerics.SpanFeatureBounds (atomOwner ⟨12559,by decide⟩) (atomSpan ⟨12559,by decide⟩) (atomLeft ⟨12559,by decide⟩) (atomRight ⟨12559,by decide⟩) := by
  have hs : atomSpan ⟨12559,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12559,by decide⟩ = (⟨62800163,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12559,by decide⟩ = (⟨7850357,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12559_0_0j0
  · exact n12559_0_0j1
  · exact n12559_0_0j2
  · exact n12559_0_0j3
  · exact n12559_0_0j4
  · exact n12559_0_0j5
  · exact n12559_0_0j6
  · exact n12559_0_0j7
  · exact n12559_0_0j8
  · exact n12559_0_0j9
  · exact n12559_0_0j10
private theorem n12560_0_0j0 : SpanFeatureComponent (atomOwner ⟨12560,by decide⟩) 141 (⟨7850357,11059200,by decide,by decide⟩ : ℚ) (⟨2326123,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12560_0_0v (by simp) n12560_0_0t0
private theorem n12560_0_0j1 : SpanFeatureComponent (atomOwner ⟨12560,by decide⟩) 141 (⟨7850357,11059200,by decide,by decide⟩ : ℚ) (⟨2326123,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12560_0_0v (by simp) n12560_0_0t1
private theorem n12560_0_0j2 : SpanFeatureComponent (atomOwner ⟨12560,by decide⟩) 141 (⟨7850357,11059200,by decide,by decide⟩ : ℚ) (⟨2326123,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12560_0_0v (by simp) n12560_0_0t2
private theorem n12560_0_0j3 : SpanFeatureComponent (atomOwner ⟨12560,by decide⟩) 141 (⟨7850357,11059200,by decide,by decide⟩ : ℚ) (⟨2326123,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12560_0_0v (by simp) n12560_0_0t3
private theorem n12560_0_0j5 : SpanFeatureComponent (atomOwner ⟨12560,by decide⟩) 141 (⟨7850357,11059200,by decide,by decide⟩ : ℚ) (⟨2326123,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12560_0_0v (by simp) n12560_0_0t5
private theorem n12560_0_0j6 : SpanFeatureComponent (atomOwner ⟨12560,by decide⟩) 141 (⟨7850357,11059200,by decide,by decide⟩ : ℚ) (⟨2326123,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12560_0_0v (fun _ => activeSpan141) n12560_0_0t6
private theorem n12560_0_0j7 : SpanFeatureComponent (atomOwner ⟨12560,by decide⟩) 141 (⟨7850357,11059200,by decide,by decide⟩ : ℚ) (⟨2326123,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12560_0_0v (by simp) n12560_0_0t7
private theorem n12560_0_0j8 : SpanFeatureComponent (atomOwner ⟨12560,by decide⟩) 141 (⟨7850357,11059200,by decide,by decide⟩ : ℚ) (⟨2326123,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12560_0_0v (by simp) n12560_0_0t8
private theorem n12560_0_0j9 : SpanFeatureComponent (atomOwner ⟨12560,by decide⟩) 141 (⟨7850357,11059200,by decide,by decide⟩ : ℚ) (⟨2326123,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12560_0_0v (by simp) n12560_0_0t9
private theorem n12560_0_0j4 : SpanFeatureComponent (atomOwner ⟨12560,by decide⟩) 141 (⟨7850357,11059200,by decide,by decide⟩ : ℚ) (⟨2326123,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12560_valid endpointValue12561_valid endpointPass12560_4
private theorem n12560_0_0j10 : SpanFeatureComponent (atomOwner ⟨12560,by decide⟩) 141 (⟨7850357,11059200,by decide,by decide⟩ : ℚ) (⟨2326123,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12560_valid endpointValue12561_valid endpointPass12560_10
theorem atomReplay12560 : Numerics.SpanFeatureBounds (atomOwner ⟨12560,by decide⟩) (atomSpan ⟨12560,by decide⟩) (atomLeft ⟨12560,by decide⟩) (atomRight ⟨12560,by decide⟩) := by
  have hs : atomSpan ⟨12560,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12560,by decide⟩ = (⟨7850357,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12560,by decide⟩ = (⟨2326123,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12560_0_0j0
  · exact n12560_0_0j1
  · exact n12560_0_0j2
  · exact n12560_0_0j3
  · exact n12560_0_0j4
  · exact n12560_0_0j5
  · exact n12560_0_0j6
  · exact n12560_0_0j7
  · exact n12560_0_0j8
  · exact n12560_0_0j9
  · exact n12560_0_0j10
private theorem n12561_0_0j0 : SpanFeatureComponent (atomOwner ⟨12561,by decide⟩) 141 (⟨2326123,3276800,by decide,by decide⟩ : ℚ) (⟨122671,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12561_0_0v (by simp) n12561_0_0t0
private theorem n12561_0_0j1 : SpanFeatureComponent (atomOwner ⟨12561,by decide⟩) 141 (⟨2326123,3276800,by decide,by decide⟩ : ℚ) (⟨122671,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12561_0_0v (by simp) n12561_0_0t1
private theorem n12561_0_0j2 : SpanFeatureComponent (atomOwner ⟨12561,by decide⟩) 141 (⟨2326123,3276800,by decide,by decide⟩ : ℚ) (⟨122671,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12561_0_0v (by simp) n12561_0_0t2
private theorem n12561_0_0j3 : SpanFeatureComponent (atomOwner ⟨12561,by decide⟩) 141 (⟨2326123,3276800,by decide,by decide⟩ : ℚ) (⟨122671,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12561_0_0v (by simp) n12561_0_0t3
private theorem n12561_0_0j5 : SpanFeatureComponent (atomOwner ⟨12561,by decide⟩) 141 (⟨2326123,3276800,by decide,by decide⟩ : ℚ) (⟨122671,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12561_0_0v (by simp) n12561_0_0t5
private theorem n12561_0_0j6 : SpanFeatureComponent (atomOwner ⟨12561,by decide⟩) 141 (⟨2326123,3276800,by decide,by decide⟩ : ℚ) (⟨122671,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12561_0_0v (fun _ => activeSpan141) n12561_0_0t6
private theorem n12561_0_0j7 : SpanFeatureComponent (atomOwner ⟨12561,by decide⟩) 141 (⟨2326123,3276800,by decide,by decide⟩ : ℚ) (⟨122671,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12561_0_0v (by simp) n12561_0_0t7
private theorem n12561_0_0j8 : SpanFeatureComponent (atomOwner ⟨12561,by decide⟩) 141 (⟨2326123,3276800,by decide,by decide⟩ : ℚ) (⟨122671,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12561_0_0v (by simp) n12561_0_0t8
private theorem n12561_0_0j9 : SpanFeatureComponent (atomOwner ⟨12561,by decide⟩) 141 (⟨2326123,3276800,by decide,by decide⟩ : ℚ) (⟨122671,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12561_0_0v (by simp) n12561_0_0t9
private theorem n12561_0_0j4 : SpanFeatureComponent (atomOwner ⟨12561,by decide⟩) 141 (⟨2326123,3276800,by decide,by decide⟩ : ℚ) (⟨122671,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12561_valid endpointValue12562_valid endpointPass12561_4
private theorem n12561_0_0j10 : SpanFeatureComponent (atomOwner ⟨12561,by decide⟩) 141 (⟨2326123,3276800,by decide,by decide⟩ : ℚ) (⟨122671,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12561_valid endpointValue12562_valid endpointPass12561_10
theorem atomReplay12561 : Numerics.SpanFeatureBounds (atomOwner ⟨12561,by decide⟩) (atomSpan ⟨12561,by decide⟩) (atomLeft ⟨12561,by decide⟩) (atomRight ⟨12561,by decide⟩) := by
  have hs : atomSpan ⟨12561,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12561,by decide⟩ = (⟨2326123,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12561,by decide⟩ = (⟨122671,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12561_0_0j0
  · exact n12561_0_0j1
  · exact n12561_0_0j2
  · exact n12561_0_0j3
  · exact n12561_0_0j4
  · exact n12561_0_0j5
  · exact n12561_0_0j6
  · exact n12561_0_0j7
  · exact n12561_0_0j8
  · exact n12561_0_0j9
  · exact n12561_0_0j10
private theorem n12562_0_0j0 : SpanFeatureComponent (atomOwner ⟨12562,by decide⟩) 141 (⟨122671,172800,by decide,by decide⟩ : ℚ) (⟨290793,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12562_0_0v (by simp) n12562_0_0t0
private theorem n12562_0_0j1 : SpanFeatureComponent (atomOwner ⟨12562,by decide⟩) 141 (⟨122671,172800,by decide,by decide⟩ : ℚ) (⟨290793,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12562_0_0v (by simp) n12562_0_0t1
private theorem n12562_0_0j2 : SpanFeatureComponent (atomOwner ⟨12562,by decide⟩) 141 (⟨122671,172800,by decide,by decide⟩ : ℚ) (⟨290793,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12562_0_0v (by simp) n12562_0_0t2
private theorem n12562_0_0j3 : SpanFeatureComponent (atomOwner ⟨12562,by decide⟩) 141 (⟨122671,172800,by decide,by decide⟩ : ℚ) (⟨290793,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12562_0_0v (by simp) n12562_0_0t3
private theorem n12562_0_0j5 : SpanFeatureComponent (atomOwner ⟨12562,by decide⟩) 141 (⟨122671,172800,by decide,by decide⟩ : ℚ) (⟨290793,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12562_0_0v (by simp) n12562_0_0t5
private theorem n12562_0_0j6 : SpanFeatureComponent (atomOwner ⟨12562,by decide⟩) 141 (⟨122671,172800,by decide,by decide⟩ : ℚ) (⟨290793,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12562_0_0v (fun _ => activeSpan141) n12562_0_0t6
private theorem n12562_0_0j7 : SpanFeatureComponent (atomOwner ⟨12562,by decide⟩) 141 (⟨122671,172800,by decide,by decide⟩ : ℚ) (⟨290793,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12562_0_0v (by simp) n12562_0_0t7
private theorem n12562_0_0j8 : SpanFeatureComponent (atomOwner ⟨12562,by decide⟩) 141 (⟨122671,172800,by decide,by decide⟩ : ℚ) (⟨290793,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12562_0_0v (by simp) n12562_0_0t8
private theorem n12562_0_0j9 : SpanFeatureComponent (atomOwner ⟨12562,by decide⟩) 141 (⟨122671,172800,by decide,by decide⟩ : ℚ) (⟨290793,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12562_0_0v (by simp) n12562_0_0t9
private theorem n12562_0_0j4 : SpanFeatureComponent (atomOwner ⟨12562,by decide⟩) 141 (⟨122671,172800,by decide,by decide⟩ : ℚ) (⟨290793,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12562_valid endpointValue12563_valid endpointPass12562_4
private theorem n12562_0_0j10 : SpanFeatureComponent (atomOwner ⟨12562,by decide⟩) 141 (⟨122671,172800,by decide,by decide⟩ : ℚ) (⟨290793,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12562_valid endpointValue12563_valid endpointPass12562_10
theorem atomReplay12562 : Numerics.SpanFeatureBounds (atomOwner ⟨12562,by decide⟩) (atomSpan ⟨12562,by decide⟩) (atomLeft ⟨12562,by decide⟩) (atomRight ⟨12562,by decide⟩) := by
  have hs : atomSpan ⟨12562,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12562,by decide⟩ = (⟨122671,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12562,by decide⟩ = (⟨290793,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12562_0_0j0
  · exact n12562_0_0j1
  · exact n12562_0_0j2
  · exact n12562_0_0j3
  · exact n12562_0_0j4
  · exact n12562_0_0j5
  · exact n12562_0_0j6
  · exact n12562_0_0j7
  · exact n12562_0_0j8
  · exact n12562_0_0j9
  · exact n12562_0_0j10
private theorem n12563_0_0j0 : SpanFeatureComponent (atomOwner ⟨12563,by decide⟩) 141 (⟨290793,409600,by decide,by decide⟩ : ℚ) (⟨981469,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12563_0_0v (by simp) n12563_0_0t0
private theorem n12563_0_0j1 : SpanFeatureComponent (atomOwner ⟨12563,by decide⟩) 141 (⟨290793,409600,by decide,by decide⟩ : ℚ) (⟨981469,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12563_0_0v (by simp) n12563_0_0t1
private theorem n12563_0_0j2 : SpanFeatureComponent (atomOwner ⟨12563,by decide⟩) 141 (⟨290793,409600,by decide,by decide⟩ : ℚ) (⟨981469,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12563_0_0v (by simp) n12563_0_0t2
private theorem n12563_0_0j3 : SpanFeatureComponent (atomOwner ⟨12563,by decide⟩) 141 (⟨290793,409600,by decide,by decide⟩ : ℚ) (⟨981469,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12563_0_0v (by simp) n12563_0_0t3
private theorem n12563_0_0j5 : SpanFeatureComponent (atomOwner ⟨12563,by decide⟩) 141 (⟨290793,409600,by decide,by decide⟩ : ℚ) (⟨981469,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12563_0_0v (by simp) n12563_0_0t5
private theorem n12563_0_0j6 : SpanFeatureComponent (atomOwner ⟨12563,by decide⟩) 141 (⟨290793,409600,by decide,by decide⟩ : ℚ) (⟨981469,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12563_0_0v (fun _ => activeSpan141) n12563_0_0t6
private theorem n12563_0_0j7 : SpanFeatureComponent (atomOwner ⟨12563,by decide⟩) 141 (⟨290793,409600,by decide,by decide⟩ : ℚ) (⟨981469,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12563_0_0v (by simp) n12563_0_0t7
private theorem n12563_0_0j8 : SpanFeatureComponent (atomOwner ⟨12563,by decide⟩) 141 (⟨290793,409600,by decide,by decide⟩ : ℚ) (⟨981469,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12563_0_0v (by simp) n12563_0_0t8
private theorem n12563_0_0j9 : SpanFeatureComponent (atomOwner ⟨12563,by decide⟩) 141 (⟨290793,409600,by decide,by decide⟩ : ℚ) (⟨981469,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12563_0_0v (by simp) n12563_0_0t9
private theorem n12563_0_0j4 : SpanFeatureComponent (atomOwner ⟨12563,by decide⟩) 141 (⟨290793,409600,by decide,by decide⟩ : ℚ) (⟨981469,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12563_valid endpointValue12564_valid endpointPass12563_4
private theorem n12563_0_0j10 : SpanFeatureComponent (atomOwner ⟨12563,by decide⟩) 141 (⟨290793,409600,by decide,by decide⟩ : ℚ) (⟨981469,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12563_valid endpointValue12564_valid endpointPass12563_10
theorem atomReplay12563 : Numerics.SpanFeatureBounds (atomOwner ⟨12563,by decide⟩) (atomSpan ⟨12563,by decide⟩) (atomLeft ⟨12563,by decide⟩) (atomRight ⟨12563,by decide⟩) := by
  have hs : atomSpan ⟨12563,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12563,by decide⟩ = (⟨290793,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12563,by decide⟩ = (⟨981469,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12563_0_0j0
  · exact n12563_0_0j1
  · exact n12563_0_0j2
  · exact n12563_0_0j3
  · exact n12563_0_0j4
  · exact n12563_0_0j5
  · exact n12563_0_0j6
  · exact n12563_0_0j7
  · exact n12563_0_0j8
  · exact n12563_0_0j9
  · exact n12563_0_0j10
private theorem n12564_0_0j0 : SpanFeatureComponent (atomOwner ⟨12564,by decide⟩) 141 (⟨981469,1382400,by decide,by decide⟩ : ℚ) (⟨71,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12564_0_0v (by simp) n12564_0_0t0
private theorem n12564_0_0j1 : SpanFeatureComponent (atomOwner ⟨12564,by decide⟩) 141 (⟨981469,1382400,by decide,by decide⟩ : ℚ) (⟨71,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12564_0_0v (by simp) n12564_0_0t1
private theorem n12564_0_0j2 : SpanFeatureComponent (atomOwner ⟨12564,by decide⟩) 141 (⟨981469,1382400,by decide,by decide⟩ : ℚ) (⟨71,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12564_0_0v (by simp) n12564_0_0t2
private theorem n12564_0_0j3 : SpanFeatureComponent (atomOwner ⟨12564,by decide⟩) 141 (⟨981469,1382400,by decide,by decide⟩ : ℚ) (⟨71,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12564_0_0v (by simp) n12564_0_0t3
private theorem n12564_0_0j5 : SpanFeatureComponent (atomOwner ⟨12564,by decide⟩) 141 (⟨981469,1382400,by decide,by decide⟩ : ℚ) (⟨71,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12564_0_0v (by simp) n12564_0_0t5
private theorem n12564_0_0j6 : SpanFeatureComponent (atomOwner ⟨12564,by decide⟩) 141 (⟨981469,1382400,by decide,by decide⟩ : ℚ) (⟨71,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12564_0_0v (fun _ => activeSpan141) n12564_0_0t6
private theorem n12564_0_0j7 : SpanFeatureComponent (atomOwner ⟨12564,by decide⟩) 141 (⟨981469,1382400,by decide,by decide⟩ : ℚ) (⟨71,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12564_0_0v (by simp) n12564_0_0t7
private theorem n12564_0_0j8 : SpanFeatureComponent (atomOwner ⟨12564,by decide⟩) 141 (⟨981469,1382400,by decide,by decide⟩ : ℚ) (⟨71,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12564_0_0v (by simp) n12564_0_0t8
private theorem n12564_0_0j9 : SpanFeatureComponent (atomOwner ⟨12564,by decide⟩) 141 (⟨981469,1382400,by decide,by decide⟩ : ℚ) (⟨71,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12564_0_0v (by simp) n12564_0_0t9
private theorem n12564_0_0j4 : SpanFeatureComponent (atomOwner ⟨12564,by decide⟩) 141 (⟨981469,1382400,by decide,by decide⟩ : ℚ) (⟨71,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12564_valid endpointValue12565_valid endpointPass12564_4
private theorem n12564_0_0j10 : SpanFeatureComponent (atomOwner ⟨12564,by decide⟩) 141 (⟨981469,1382400,by decide,by decide⟩ : ℚ) (⟨71,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12564_valid endpointValue12565_valid endpointPass12564_10
theorem atomReplay12564 : Numerics.SpanFeatureBounds (atomOwner ⟨12564,by decide⟩) (atomSpan ⟨12564,by decide⟩) (atomLeft ⟨12564,by decide⟩) (atomRight ⟨12564,by decide⟩) := by
  have hs : atomSpan ⟨12564,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12564,by decide⟩ = (⟨981469,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12564,by decide⟩ = (⟨71,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12564_0_0j0
  · exact n12564_0_0j1
  · exact n12564_0_0j2
  · exact n12564_0_0j3
  · exact n12564_0_0j4
  · exact n12564_0_0j5
  · exact n12564_0_0j6
  · exact n12564_0_0j7
  · exact n12564_0_0j8
  · exact n12564_0_0j9
  · exact n12564_0_0j10
private theorem n12565_0_0j0 : SpanFeatureComponent (atomOwner ⟨12565,by decide⟩) 142 (⟨71,100,by decide,by decide⟩ : ℚ) (⟨981539,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12565_0_0v (by simp) n12565_0_0t0
private theorem n12565_0_0j1 : SpanFeatureComponent (atomOwner ⟨12565,by decide⟩) 142 (⟨71,100,by decide,by decide⟩ : ℚ) (⟨981539,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12565_0_0v (by simp) n12565_0_0t1
private theorem n12565_0_0j2 : SpanFeatureComponent (atomOwner ⟨12565,by decide⟩) 142 (⟨71,100,by decide,by decide⟩ : ℚ) (⟨981539,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12565_0_0v (by simp) n12565_0_0t2
private theorem n12565_0_0j3 : SpanFeatureComponent (atomOwner ⟨12565,by decide⟩) 142 (⟨71,100,by decide,by decide⟩ : ℚ) (⟨981539,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12565_0_0v (by simp) n12565_0_0t3
private theorem n12565_0_0j5 : SpanFeatureComponent (atomOwner ⟨12565,by decide⟩) 142 (⟨71,100,by decide,by decide⟩ : ℚ) (⟨981539,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12565_0_0v (by simp) n12565_0_0t5
private theorem n12565_0_0j6 : SpanFeatureComponent (atomOwner ⟨12565,by decide⟩) 142 (⟨71,100,by decide,by decide⟩ : ℚ) (⟨981539,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12565_0_0v (fun _ => activeSpan142) n12565_0_0t6
private theorem n12565_0_0j7 : SpanFeatureComponent (atomOwner ⟨12565,by decide⟩) 142 (⟨71,100,by decide,by decide⟩ : ℚ) (⟨981539,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12565_0_0v (by simp) n12565_0_0t7
private theorem n12565_0_0j8 : SpanFeatureComponent (atomOwner ⟨12565,by decide⟩) 142 (⟨71,100,by decide,by decide⟩ : ℚ) (⟨981539,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12565_0_0v (by simp) n12565_0_0t8
private theorem n12565_0_0j9 : SpanFeatureComponent (atomOwner ⟨12565,by decide⟩) 142 (⟨71,100,by decide,by decide⟩ : ℚ) (⟨981539,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12565_0_0v (by simp) n12565_0_0t9
private theorem n12565_0_0j4 : SpanFeatureComponent (atomOwner ⟨12565,by decide⟩) 142 (⟨71,100,by decide,by decide⟩ : ℚ) (⟨981539,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12565_valid endpointValue12566_valid endpointPass12565_4
private theorem n12565_0_0j10 : SpanFeatureComponent (atomOwner ⟨12565,by decide⟩) 142 (⟨71,100,by decide,by decide⟩ : ℚ) (⟨981539,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12565_valid endpointValue12566_valid endpointPass12565_10
theorem atomReplay12565 : Numerics.SpanFeatureBounds (atomOwner ⟨12565,by decide⟩) (atomSpan ⟨12565,by decide⟩) (atomLeft ⟨12565,by decide⟩) (atomRight ⟨12565,by decide⟩) := by
  have hs : atomSpan ⟨12565,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12565,by decide⟩ = (⟨71,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12565,by decide⟩ = (⟨981539,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12565_0_0j0
  · exact n12565_0_0j1
  · exact n12565_0_0j2
  · exact n12565_0_0j3
  · exact n12565_0_0j4
  · exact n12565_0_0j5
  · exact n12565_0_0j6
  · exact n12565_0_0j7
  · exact n12565_0_0j8
  · exact n12565_0_0j9
  · exact n12565_0_0j10
private theorem n12566_0_0j0 : SpanFeatureComponent (atomOwner ⟨12566,by decide⟩) 142 (⟨981539,1382400,by decide,by decide⟩ : ℚ) (⟨290839,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12566_0_0v (by simp) n12566_0_0t0
private theorem n12566_0_0j1 : SpanFeatureComponent (atomOwner ⟨12566,by decide⟩) 142 (⟨981539,1382400,by decide,by decide⟩ : ℚ) (⟨290839,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12566_0_0v (by simp) n12566_0_0t1
private theorem n12566_0_0j2 : SpanFeatureComponent (atomOwner ⟨12566,by decide⟩) 142 (⟨981539,1382400,by decide,by decide⟩ : ℚ) (⟨290839,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12566_0_0v (by simp) n12566_0_0t2
private theorem n12566_0_0j3 : SpanFeatureComponent (atomOwner ⟨12566,by decide⟩) 142 (⟨981539,1382400,by decide,by decide⟩ : ℚ) (⟨290839,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12566_0_0v (by simp) n12566_0_0t3
private theorem n12566_0_0j5 : SpanFeatureComponent (atomOwner ⟨12566,by decide⟩) 142 (⟨981539,1382400,by decide,by decide⟩ : ℚ) (⟨290839,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12566_0_0v (by simp) n12566_0_0t5
private theorem n12566_0_0j6 : SpanFeatureComponent (atomOwner ⟨12566,by decide⟩) 142 (⟨981539,1382400,by decide,by decide⟩ : ℚ) (⟨290839,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12566_0_0v (fun _ => activeSpan142) n12566_0_0t6
private theorem n12566_0_0j7 : SpanFeatureComponent (atomOwner ⟨12566,by decide⟩) 142 (⟨981539,1382400,by decide,by decide⟩ : ℚ) (⟨290839,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12566_0_0v (by simp) n12566_0_0t7
private theorem n12566_0_0j8 : SpanFeatureComponent (atomOwner ⟨12566,by decide⟩) 142 (⟨981539,1382400,by decide,by decide⟩ : ℚ) (⟨290839,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12566_0_0v (by simp) n12566_0_0t8
private theorem n12566_0_0j9 : SpanFeatureComponent (atomOwner ⟨12566,by decide⟩) 142 (⟨981539,1382400,by decide,by decide⟩ : ℚ) (⟨290839,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12566_0_0v (by simp) n12566_0_0t9
private theorem n12566_0_0j4 : SpanFeatureComponent (atomOwner ⟨12566,by decide⟩) 142 (⟨981539,1382400,by decide,by decide⟩ : ℚ) (⟨290839,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12566_valid endpointValue12567_valid endpointPass12566_4
private theorem n12566_0_0j10 : SpanFeatureComponent (atomOwner ⟨12566,by decide⟩) 142 (⟨981539,1382400,by decide,by decide⟩ : ℚ) (⟨290839,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12566_valid endpointValue12567_valid endpointPass12566_10
theorem atomReplay12566 : Numerics.SpanFeatureBounds (atomOwner ⟨12566,by decide⟩) (atomSpan ⟨12566,by decide⟩) (atomLeft ⟨12566,by decide⟩) (atomRight ⟨12566,by decide⟩) := by
  have hs : atomSpan ⟨12566,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12566,by decide⟩ = (⟨981539,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12566,by decide⟩ = (⟨290839,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12566_0_0j0
  · exact n12566_0_0j1
  · exact n12566_0_0j2
  · exact n12566_0_0j3
  · exact n12566_0_0j4
  · exact n12566_0_0j5
  · exact n12566_0_0j6
  · exact n12566_0_0j7
  · exact n12566_0_0j8
  · exact n12566_0_0j9
  · exact n12566_0_0j10
private theorem n12567_0_0j0 : SpanFeatureComponent (atomOwner ⟨12567,by decide⟩) 142 (⟨290839,409600,by decide,by decide⟩ : ℚ) (⟨24541,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12567_0_0v (by simp) n12567_0_0t0
private theorem n12567_0_0j1 : SpanFeatureComponent (atomOwner ⟨12567,by decide⟩) 142 (⟨290839,409600,by decide,by decide⟩ : ℚ) (⟨24541,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12567_0_0v (by simp) n12567_0_0t1
private theorem n12567_0_0j2 : SpanFeatureComponent (atomOwner ⟨12567,by decide⟩) 142 (⟨290839,409600,by decide,by decide⟩ : ℚ) (⟨24541,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12567_0_0v (by simp) n12567_0_0t2
private theorem n12567_0_0j3 : SpanFeatureComponent (atomOwner ⟨12567,by decide⟩) 142 (⟨290839,409600,by decide,by decide⟩ : ℚ) (⟨24541,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12567_0_0v (by simp) n12567_0_0t3
private theorem n12567_0_0j5 : SpanFeatureComponent (atomOwner ⟨12567,by decide⟩) 142 (⟨290839,409600,by decide,by decide⟩ : ℚ) (⟨24541,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12567_0_0v (by simp) n12567_0_0t5
private theorem n12567_0_0j6 : SpanFeatureComponent (atomOwner ⟨12567,by decide⟩) 142 (⟨290839,409600,by decide,by decide⟩ : ℚ) (⟨24541,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12567_0_0v (fun _ => activeSpan142) n12567_0_0t6
private theorem n12567_0_0j7 : SpanFeatureComponent (atomOwner ⟨12567,by decide⟩) 142 (⟨290839,409600,by decide,by decide⟩ : ℚ) (⟨24541,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12567_0_0v (by simp) n12567_0_0t7
private theorem n12567_0_0j8 : SpanFeatureComponent (atomOwner ⟨12567,by decide⟩) 142 (⟨290839,409600,by decide,by decide⟩ : ℚ) (⟨24541,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12567_0_0v (by simp) n12567_0_0t8
private theorem n12567_0_0j9 : SpanFeatureComponent (atomOwner ⟨12567,by decide⟩) 142 (⟨290839,409600,by decide,by decide⟩ : ℚ) (⟨24541,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12567_0_0v (by simp) n12567_0_0t9
private theorem n12567_0_0j4 : SpanFeatureComponent (atomOwner ⟨12567,by decide⟩) 142 (⟨290839,409600,by decide,by decide⟩ : ℚ) (⟨24541,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12567_valid endpointValue12568_valid endpointPass12567_4
private theorem n12567_0_0j10 : SpanFeatureComponent (atomOwner ⟨12567,by decide⟩) 142 (⟨290839,409600,by decide,by decide⟩ : ℚ) (⟨24541,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12567_valid endpointValue12568_valid endpointPass12567_10
theorem atomReplay12567 : Numerics.SpanFeatureBounds (atomOwner ⟨12567,by decide⟩) (atomSpan ⟨12567,by decide⟩) (atomLeft ⟨12567,by decide⟩) (atomRight ⟨12567,by decide⟩) := by
  have hs : atomSpan ⟨12567,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12567,by decide⟩ = (⟨290839,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12567,by decide⟩ = (⟨24541,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12567_0_0j0
  · exact n12567_0_0j1
  · exact n12567_0_0j2
  · exact n12567_0_0j3
  · exact n12567_0_0j4
  · exact n12567_0_0j5
  · exact n12567_0_0j6
  · exact n12567_0_0j7
  · exact n12567_0_0j8
  · exact n12567_0_0j9
  · exact n12567_0_0j10
private theorem n12568_0_0j0 : SpanFeatureComponent (atomOwner ⟨12568,by decide⟩) 142 (⟨24541,34560,by decide,by decide⟩ : ℚ) (⟨2326933,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12568_0_0v (by simp) n12568_0_0t0
private theorem n12568_0_0j1 : SpanFeatureComponent (atomOwner ⟨12568,by decide⟩) 142 (⟨24541,34560,by decide,by decide⟩ : ℚ) (⟨2326933,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12568_0_0v (by simp) n12568_0_0t1
private theorem n12568_0_0j2 : SpanFeatureComponent (atomOwner ⟨12568,by decide⟩) 142 (⟨24541,34560,by decide,by decide⟩ : ℚ) (⟨2326933,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12568_0_0v (by simp) n12568_0_0t2
private theorem n12568_0_0j3 : SpanFeatureComponent (atomOwner ⟨12568,by decide⟩) 142 (⟨24541,34560,by decide,by decide⟩ : ℚ) (⟨2326933,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12568_0_0v (by simp) n12568_0_0t3
private theorem n12568_0_0j5 : SpanFeatureComponent (atomOwner ⟨12568,by decide⟩) 142 (⟨24541,34560,by decide,by decide⟩ : ℚ) (⟨2326933,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12568_0_0v (by simp) n12568_0_0t5
private theorem n12568_0_0j6 : SpanFeatureComponent (atomOwner ⟨12568,by decide⟩) 142 (⟨24541,34560,by decide,by decide⟩ : ℚ) (⟨2326933,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12568_0_0v (fun _ => activeSpan142) n12568_0_0t6
private theorem n12568_0_0j7 : SpanFeatureComponent (atomOwner ⟨12568,by decide⟩) 142 (⟨24541,34560,by decide,by decide⟩ : ℚ) (⟨2326933,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12568_0_0v (by simp) n12568_0_0t7
private theorem n12568_0_0j8 : SpanFeatureComponent (atomOwner ⟨12568,by decide⟩) 142 (⟨24541,34560,by decide,by decide⟩ : ℚ) (⟨2326933,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12568_0_0v (by simp) n12568_0_0t8
private theorem n12568_0_0j9 : SpanFeatureComponent (atomOwner ⟨12568,by decide⟩) 142 (⟨24541,34560,by decide,by decide⟩ : ℚ) (⟨2326933,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12568_0_0v (by simp) n12568_0_0t9
private theorem n12568_0_0j4 : SpanFeatureComponent (atomOwner ⟨12568,by decide⟩) 142 (⟨24541,34560,by decide,by decide⟩ : ℚ) (⟨2326933,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12568_valid endpointValue12569_valid endpointPass12568_4
private theorem n12568_0_0j10 : SpanFeatureComponent (atomOwner ⟨12568,by decide⟩) 142 (⟨24541,34560,by decide,by decide⟩ : ℚ) (⟨2326933,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12568_valid endpointValue12569_valid endpointPass12568_10
theorem atomReplay12568 : Numerics.SpanFeatureBounds (atomOwner ⟨12568,by decide⟩) (atomSpan ⟨12568,by decide⟩) (atomLeft ⟨12568,by decide⟩) (atomRight ⟨12568,by decide⟩) := by
  have hs : atomSpan ⟨12568,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12568,by decide⟩ = (⟨24541,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12568,by decide⟩ = (⟨2326933,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12568_0_0j0
  · exact n12568_0_0j1
  · exact n12568_0_0j2
  · exact n12568_0_0j3
  · exact n12568_0_0j4
  · exact n12568_0_0j5
  · exact n12568_0_0j6
  · exact n12568_0_0j7
  · exact n12568_0_0j8
  · exact n12568_0_0j9
  · exact n12568_0_0j10
private theorem n12569_0_0j0 : SpanFeatureComponent (atomOwner ⟨12569,by decide⟩) 142 (⟨2326933,3276800,by decide,by decide⟩ : ℚ) (⟨7853707,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12569_0_0v (by simp) n12569_0_0t0
private theorem n12569_0_0j1 : SpanFeatureComponent (atomOwner ⟨12569,by decide⟩) 142 (⟨2326933,3276800,by decide,by decide⟩ : ℚ) (⟨7853707,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12569_0_0v (by simp) n12569_0_0t1
private theorem n12569_0_0j2 : SpanFeatureComponent (atomOwner ⟨12569,by decide⟩) 142 (⟨2326933,3276800,by decide,by decide⟩ : ℚ) (⟨7853707,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12569_0_0v (by simp) n12569_0_0t2
private theorem n12569_0_0j3 : SpanFeatureComponent (atomOwner ⟨12569,by decide⟩) 142 (⟨2326933,3276800,by decide,by decide⟩ : ℚ) (⟨7853707,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12569_0_0v (by simp) n12569_0_0t3
private theorem n12569_0_0j5 : SpanFeatureComponent (atomOwner ⟨12569,by decide⟩) 142 (⟨2326933,3276800,by decide,by decide⟩ : ℚ) (⟨7853707,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12569_0_0v (by simp) n12569_0_0t5
private theorem n12569_0_0j6 : SpanFeatureComponent (atomOwner ⟨12569,by decide⟩) 142 (⟨2326933,3276800,by decide,by decide⟩ : ℚ) (⟨7853707,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12569_0_0v (fun _ => activeSpan142) n12569_0_0t6
private theorem n12569_0_0j7 : SpanFeatureComponent (atomOwner ⟨12569,by decide⟩) 142 (⟨2326933,3276800,by decide,by decide⟩ : ℚ) (⟨7853707,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12569_0_0v (by simp) n12569_0_0t7
private theorem n12569_0_0j8 : SpanFeatureComponent (atomOwner ⟨12569,by decide⟩) 142 (⟨2326933,3276800,by decide,by decide⟩ : ℚ) (⟨7853707,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12569_0_0v (by simp) n12569_0_0t8
private theorem n12569_0_0j9 : SpanFeatureComponent (atomOwner ⟨12569,by decide⟩) 142 (⟨2326933,3276800,by decide,by decide⟩ : ℚ) (⟨7853707,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12569_0_0v (by simp) n12569_0_0t9
private theorem n12569_0_0j4 : SpanFeatureComponent (atomOwner ⟨12569,by decide⟩) 142 (⟨2326933,3276800,by decide,by decide⟩ : ℚ) (⟨7853707,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12569_valid endpointValue12570_valid endpointPass12569_4
private theorem n12569_0_0j10 : SpanFeatureComponent (atomOwner ⟨12569,by decide⟩) 142 (⟨2326933,3276800,by decide,by decide⟩ : ℚ) (⟨7853707,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12569_valid endpointValue12570_valid endpointPass12569_10
theorem atomReplay12569 : Numerics.SpanFeatureBounds (atomOwner ⟨12569,by decide⟩) (atomSpan ⟨12569,by decide⟩) (atomLeft ⟨12569,by decide⟩) (atomRight ⟨12569,by decide⟩) := by
  have hs : atomSpan ⟨12569,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12569,by decide⟩ = (⟨2326933,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12569,by decide⟩ = (⟨7853707,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12569_0_0j0
  · exact n12569_0_0j1
  · exact n12569_0_0j2
  · exact n12569_0_0j3
  · exact n12569_0_0j4
  · exact n12569_0_0j5
  · exact n12569_0_0j6
  · exact n12569_0_0j7
  · exact n12569_0_0j8
  · exact n12569_0_0j9
  · exact n12569_0_0j10
private theorem n12570_0_0j0 : SpanFeatureComponent (atomOwner ⟨12570,by decide⟩) 142 (⟨7853707,11059200,by decide,by decide⟩ : ℚ) (⟨62832349,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12570_0_0v (by simp) n12570_0_0t0
private theorem n12570_0_0j1 : SpanFeatureComponent (atomOwner ⟨12570,by decide⟩) 142 (⟨7853707,11059200,by decide,by decide⟩ : ℚ) (⟨62832349,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12570_0_0v (by simp) n12570_0_0t1
private theorem n12570_0_0j2 : SpanFeatureComponent (atomOwner ⟨12570,by decide⟩) 142 (⟨7853707,11059200,by decide,by decide⟩ : ℚ) (⟨62832349,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12570_0_0v (by simp) n12570_0_0t2
private theorem n12570_0_0j3 : SpanFeatureComponent (atomOwner ⟨12570,by decide⟩) 142 (⟨7853707,11059200,by decide,by decide⟩ : ℚ) (⟨62832349,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12570_0_0v (by simp) n12570_0_0t3
private theorem n12570_0_0j5 : SpanFeatureComponent (atomOwner ⟨12570,by decide⟩) 142 (⟨7853707,11059200,by decide,by decide⟩ : ℚ) (⟨62832349,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12570_0_0v (by simp) n12570_0_0t5
private theorem n12570_0_0j6 : SpanFeatureComponent (atomOwner ⟨12570,by decide⟩) 142 (⟨7853707,11059200,by decide,by decide⟩ : ℚ) (⟨62832349,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12570_0_0v (fun _ => activeSpan142) n12570_0_0t6
private theorem n12570_0_0j7 : SpanFeatureComponent (atomOwner ⟨12570,by decide⟩) 142 (⟨7853707,11059200,by decide,by decide⟩ : ℚ) (⟨62832349,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12570_0_0v (by simp) n12570_0_0t7
private theorem n12570_0_0j8 : SpanFeatureComponent (atomOwner ⟨12570,by decide⟩) 142 (⟨7853707,11059200,by decide,by decide⟩ : ℚ) (⟨62832349,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12570_0_0v (by simp) n12570_0_0t8
private theorem n12570_0_0j9 : SpanFeatureComponent (atomOwner ⟨12570,by decide⟩) 142 (⟨7853707,11059200,by decide,by decide⟩ : ℚ) (⟨62832349,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12570_0_0v (by simp) n12570_0_0t9
private theorem n12570_0_0j4 : SpanFeatureComponent (atomOwner ⟨12570,by decide⟩) 142 (⟨7853707,11059200,by decide,by decide⟩ : ℚ) (⟨62832349,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12570_valid endpointValue12571_valid endpointPass12570_4
private theorem n12570_0_0j10 : SpanFeatureComponent (atomOwner ⟨12570,by decide⟩) 142 (⟨7853707,11059200,by decide,by decide⟩ : ℚ) (⟨62832349,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12570_valid endpointValue12571_valid endpointPass12570_10
theorem atomReplay12570 : Numerics.SpanFeatureBounds (atomOwner ⟨12570,by decide⟩) (atomSpan ⟨12570,by decide⟩) (atomLeft ⟨12570,by decide⟩) (atomRight ⟨12570,by decide⟩) := by
  have hs : atomSpan ⟨12570,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12570,by decide⟩ = (⟨7853707,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12570,by decide⟩ = (⟨62832349,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12570_0_0j0
  · exact n12570_0_0j1
  · exact n12570_0_0j2
  · exact n12570_0_0j3
  · exact n12570_0_0j4
  · exact n12570_0_0j5
  · exact n12570_0_0j6
  · exact n12570_0_0j7
  · exact n12570_0_0j8
  · exact n12570_0_0j9
  · exact n12570_0_0j10
private theorem n12571_0_0j0 : SpanFeatureComponent (atomOwner ⟨12571,by decide⟩) 142 (⟨62832349,88473600,by decide,by decide⟩ : ℚ) (⟨36363,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12571_0_0v (by simp) n12571_0_0t0
private theorem n12571_0_0j1 : SpanFeatureComponent (atomOwner ⟨12571,by decide⟩) 142 (⟨62832349,88473600,by decide,by decide⟩ : ℚ) (⟨36363,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12571_0_0v (by simp) n12571_0_0t1
private theorem n12571_0_0j2 : SpanFeatureComponent (atomOwner ⟨12571,by decide⟩) 142 (⟨62832349,88473600,by decide,by decide⟩ : ℚ) (⟨36363,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12571_0_0v (by simp) n12571_0_0t2
private theorem n12571_0_0j3 : SpanFeatureComponent (atomOwner ⟨12571,by decide⟩) 142 (⟨62832349,88473600,by decide,by decide⟩ : ℚ) (⟨36363,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12571_0_0v (by simp) n12571_0_0t3
private theorem n12571_0_0j5 : SpanFeatureComponent (atomOwner ⟨12571,by decide⟩) 142 (⟨62832349,88473600,by decide,by decide⟩ : ℚ) (⟨36363,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12571_0_0v (by simp) n12571_0_0t5
private theorem n12571_0_0j6 : SpanFeatureComponent (atomOwner ⟨12571,by decide⟩) 142 (⟨62832349,88473600,by decide,by decide⟩ : ℚ) (⟨36363,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12571_0_0v (fun _ => activeSpan142) n12571_0_0t6
private theorem n12571_0_0j7 : SpanFeatureComponent (atomOwner ⟨12571,by decide⟩) 142 (⟨62832349,88473600,by decide,by decide⟩ : ℚ) (⟨36363,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12571_0_0v (by simp) n12571_0_0t7
private theorem n12571_0_0j8 : SpanFeatureComponent (atomOwner ⟨12571,by decide⟩) 142 (⟨62832349,88473600,by decide,by decide⟩ : ℚ) (⟨36363,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12571_0_0v (by simp) n12571_0_0t8
private theorem n12571_0_0j9 : SpanFeatureComponent (atomOwner ⟨12571,by decide⟩) 142 (⟨62832349,88473600,by decide,by decide⟩ : ℚ) (⟨36363,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12571_0_0v (by simp) n12571_0_0t9
private theorem n12571_0_0j4 : SpanFeatureComponent (atomOwner ⟨12571,by decide⟩) 142 (⟨62832349,88473600,by decide,by decide⟩ : ℚ) (⟨36363,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12571_valid endpointValue12572_valid endpointPass12571_4
private theorem n12571_0_0j10 : SpanFeatureComponent (atomOwner ⟨12571,by decide⟩) 142 (⟨62832349,88473600,by decide,by decide⟩ : ℚ) (⟨36363,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12571_valid endpointValue12572_valid endpointPass12571_10
theorem atomReplay12571 : Numerics.SpanFeatureBounds (atomOwner ⟨12571,by decide⟩) (atomSpan ⟨12571,by decide⟩) (atomLeft ⟨12571,by decide⟩) (atomRight ⟨12571,by decide⟩) := by
  have hs : atomSpan ⟨12571,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12571,by decide⟩ = (⟨62832349,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12571,by decide⟩ = (⟨36363,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12571_0_0j0
  · exact n12571_0_0j1
  · exact n12571_0_0j2
  · exact n12571_0_0j3
  · exact n12571_0_0j4
  · exact n12571_0_0j5
  · exact n12571_0_0j6
  · exact n12571_0_0j7
  · exact n12571_0_0j8
  · exact n12571_0_0j9
  · exact n12571_0_0j10
private theorem n12572_0_0j0 : SpanFeatureComponent (atomOwner ⟨12572,by decide⟩) 142 (⟨36363,51200,by decide,by decide⟩ : ℚ) (⟨12567679,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12572_0_0v (by simp) n12572_0_0t0
private theorem n12572_0_0j1 : SpanFeatureComponent (atomOwner ⟨12572,by decide⟩) 142 (⟨36363,51200,by decide,by decide⟩ : ℚ) (⟨12567679,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12572_0_0v (by simp) n12572_0_0t1
private theorem n12572_0_0j2 : SpanFeatureComponent (atomOwner ⟨12572,by decide⟩) 142 (⟨36363,51200,by decide,by decide⟩ : ℚ) (⟨12567679,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12572_0_0v (by simp) n12572_0_0t2
private theorem n12572_0_0j3 : SpanFeatureComponent (atomOwner ⟨12572,by decide⟩) 142 (⟨36363,51200,by decide,by decide⟩ : ℚ) (⟨12567679,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12572_0_0v (by simp) n12572_0_0t3
private theorem n12572_0_0j5 : SpanFeatureComponent (atomOwner ⟨12572,by decide⟩) 142 (⟨36363,51200,by decide,by decide⟩ : ℚ) (⟨12567679,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12572_0_0v (by simp) n12572_0_0t5
private theorem n12572_0_0j6 : SpanFeatureComponent (atomOwner ⟨12572,by decide⟩) 142 (⟨36363,51200,by decide,by decide⟩ : ℚ) (⟨12567679,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12572_0_0v (fun _ => activeSpan142) n12572_0_0t6
private theorem n12572_0_0j7 : SpanFeatureComponent (atomOwner ⟨12572,by decide⟩) 142 (⟨36363,51200,by decide,by decide⟩ : ℚ) (⟨12567679,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12572_0_0v (by simp) n12572_0_0t7
private theorem n12572_0_0j8 : SpanFeatureComponent (atomOwner ⟨12572,by decide⟩) 142 (⟨36363,51200,by decide,by decide⟩ : ℚ) (⟨12567679,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12572_0_0v (by simp) n12572_0_0t8
private theorem n12572_0_0j9 : SpanFeatureComponent (atomOwner ⟨12572,by decide⟩) 142 (⟨36363,51200,by decide,by decide⟩ : ℚ) (⟨12567679,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12572_0_0v (by simp) n12572_0_0t9
private theorem n12572_0_0j4 : SpanFeatureComponent (atomOwner ⟨12572,by decide⟩) 142 (⟨36363,51200,by decide,by decide⟩ : ℚ) (⟨12567679,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12572_valid endpointValue12573_valid endpointPass12572_4
private theorem n12572_0_0j10 : SpanFeatureComponent (atomOwner ⟨12572,by decide⟩) 142 (⟨36363,51200,by decide,by decide⟩ : ℚ) (⟨12567679,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12572_valid endpointValue12573_valid endpointPass12572_10
theorem atomReplay12572 : Numerics.SpanFeatureBounds (atomOwner ⟨12572,by decide⟩) (atomSpan ⟨12572,by decide⟩) (atomLeft ⟨12572,by decide⟩) (atomRight ⟨12572,by decide⟩) := by
  have hs : atomSpan ⟨12572,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12572,by decide⟩ = (⟨36363,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12572,by decide⟩ = (⟨12567679,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12572_0_0j0
  · exact n12572_0_0j1
  · exact n12572_0_0j2
  · exact n12572_0_0j3
  · exact n12572_0_0j4
  · exact n12572_0_0j5
  · exact n12572_0_0j6
  · exact n12572_0_0j7
  · exact n12572_0_0j8
  · exact n12572_0_0j9
  · exact n12572_0_0j10
private theorem n12573_0_0j0 : SpanFeatureComponent (atomOwner ⟨12573,by decide⟩) 142 (⟨12567679,17694720,by decide,by decide⟩ : ℚ) (⟨7855217,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12573_0_0v (by simp) n12573_0_0t0
private theorem n12573_0_0j1 : SpanFeatureComponent (atomOwner ⟨12573,by decide⟩) 142 (⟨12567679,17694720,by decide,by decide⟩ : ℚ) (⟨7855217,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12573_0_0v (by simp) n12573_0_0t1
private theorem n12573_0_0j2 : SpanFeatureComponent (atomOwner ⟨12573,by decide⟩) 142 (⟨12567679,17694720,by decide,by decide⟩ : ℚ) (⟨7855217,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12573_0_0v (by simp) n12573_0_0t2
private theorem n12573_0_0j3 : SpanFeatureComponent (atomOwner ⟨12573,by decide⟩) 142 (⟨12567679,17694720,by decide,by decide⟩ : ℚ) (⟨7855217,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12573_0_0v (by simp) n12573_0_0t3
private theorem n12573_0_0j5 : SpanFeatureComponent (atomOwner ⟨12573,by decide⟩) 142 (⟨12567679,17694720,by decide,by decide⟩ : ℚ) (⟨7855217,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12573_0_0v (by simp) n12573_0_0t5
private theorem n12573_0_0j6 : SpanFeatureComponent (atomOwner ⟨12573,by decide⟩) 142 (⟨12567679,17694720,by decide,by decide⟩ : ℚ) (⟨7855217,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12573_0_0v (fun _ => activeSpan142) n12573_0_0t6
private theorem n12573_0_0j7 : SpanFeatureComponent (atomOwner ⟨12573,by decide⟩) 142 (⟨12567679,17694720,by decide,by decide⟩ : ℚ) (⟨7855217,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12573_0_0v (by simp) n12573_0_0t7
private theorem n12573_0_0j8 : SpanFeatureComponent (atomOwner ⟨12573,by decide⟩) 142 (⟨12567679,17694720,by decide,by decide⟩ : ℚ) (⟨7855217,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12573_0_0v (by simp) n12573_0_0t8
private theorem n12573_0_0j9 : SpanFeatureComponent (atomOwner ⟨12573,by decide⟩) 142 (⟨12567679,17694720,by decide,by decide⟩ : ℚ) (⟨7855217,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12573_0_0v (by simp) n12573_0_0t9
private theorem n12573_0_0j4 : SpanFeatureComponent (atomOwner ⟨12573,by decide⟩) 142 (⟨12567679,17694720,by decide,by decide⟩ : ℚ) (⟨7855217,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12573_valid endpointValue12574_valid endpointPass12573_4
private theorem n12573_0_0j10 : SpanFeatureComponent (atomOwner ⟨12573,by decide⟩) 142 (⟨12567679,17694720,by decide,by decide⟩ : ℚ) (⟨7855217,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12573_valid endpointValue12574_valid endpointPass12573_10
theorem atomReplay12573 : Numerics.SpanFeatureBounds (atomOwner ⟨12573,by decide⟩) (atomSpan ⟨12573,by decide⟩) (atomLeft ⟨12573,by decide⟩) (atomRight ⟨12573,by decide⟩) := by
  have hs : atomSpan ⟨12573,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12573,by decide⟩ = (⟨12567679,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12573,by decide⟩ = (⟨7855217,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12573_0_0j0
  · exact n12573_0_0j1
  · exact n12573_0_0j2
  · exact n12573_0_0j3
  · exact n12573_0_0j4
  · exact n12573_0_0j5
  · exact n12573_0_0j6
  · exact n12573_0_0j7
  · exact n12573_0_0j8
  · exact n12573_0_0j9
  · exact n12573_0_0j10
private theorem n12574_0_0j0 : SpanFeatureComponent (atomOwner ⟨12574,by decide⟩) 142 (⟨7855217,11059200,by decide,by decide⟩ : ℚ) (⟨2327603,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12574_0_0v (by simp) n12574_0_0t0
private theorem n12574_0_0j1 : SpanFeatureComponent (atomOwner ⟨12574,by decide⟩) 142 (⟨7855217,11059200,by decide,by decide⟩ : ℚ) (⟨2327603,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12574_0_0v (by simp) n12574_0_0t1
private theorem n12574_0_0j2 : SpanFeatureComponent (atomOwner ⟨12574,by decide⟩) 142 (⟨7855217,11059200,by decide,by decide⟩ : ℚ) (⟨2327603,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12574_0_0v (by simp) n12574_0_0t2
private theorem n12574_0_0j3 : SpanFeatureComponent (atomOwner ⟨12574,by decide⟩) 142 (⟨7855217,11059200,by decide,by decide⟩ : ℚ) (⟨2327603,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12574_0_0v (by simp) n12574_0_0t3
private theorem n12574_0_0j5 : SpanFeatureComponent (atomOwner ⟨12574,by decide⟩) 142 (⟨7855217,11059200,by decide,by decide⟩ : ℚ) (⟨2327603,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12574_0_0v (by simp) n12574_0_0t5
private theorem n12574_0_0j6 : SpanFeatureComponent (atomOwner ⟨12574,by decide⟩) 142 (⟨7855217,11059200,by decide,by decide⟩ : ℚ) (⟨2327603,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12574_0_0v (fun _ => activeSpan142) n12574_0_0t6
private theorem n12574_0_0j7 : SpanFeatureComponent (atomOwner ⟨12574,by decide⟩) 142 (⟨7855217,11059200,by decide,by decide⟩ : ℚ) (⟨2327603,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12574_0_0v (by simp) n12574_0_0t7
private theorem n12574_0_0j8 : SpanFeatureComponent (atomOwner ⟨12574,by decide⟩) 142 (⟨7855217,11059200,by decide,by decide⟩ : ℚ) (⟨2327603,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12574_0_0v (by simp) n12574_0_0t8
private theorem n12574_0_0j9 : SpanFeatureComponent (atomOwner ⟨12574,by decide⟩) 142 (⟨7855217,11059200,by decide,by decide⟩ : ℚ) (⟨2327603,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12574_0_0v (by simp) n12574_0_0t9
private theorem n12574_0_0j4 : SpanFeatureComponent (atomOwner ⟨12574,by decide⟩) 142 (⟨7855217,11059200,by decide,by decide⟩ : ℚ) (⟨2327603,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12574_valid endpointValue12575_valid endpointPass12574_4
private theorem n12574_0_0j10 : SpanFeatureComponent (atomOwner ⟨12574,by decide⟩) 142 (⟨7855217,11059200,by decide,by decide⟩ : ℚ) (⟨2327603,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12574_valid endpointValue12575_valid endpointPass12574_10
theorem atomReplay12574 : Numerics.SpanFeatureBounds (atomOwner ⟨12574,by decide⟩) (atomSpan ⟨12574,by decide⟩) (atomLeft ⟨12574,by decide⟩) (atomRight ⟨12574,by decide⟩) := by
  have hs : atomSpan ⟨12574,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12574,by decide⟩ = (⟨7855217,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12574,by decide⟩ = (⟨2327603,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12574_0_0j0
  · exact n12574_0_0j1
  · exact n12574_0_0j2
  · exact n12574_0_0j3
  · exact n12574_0_0j4
  · exact n12574_0_0j5
  · exact n12574_0_0j6
  · exact n12574_0_0j7
  · exact n12574_0_0j8
  · exact n12574_0_0j9
  · exact n12574_0_0j10
private theorem n12575_0_0j0 : SpanFeatureComponent (atomOwner ⟨12575,by decide⟩) 142 (⟨2327603,3276800,by decide,by decide⟩ : ℚ) (⟨959,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12575_0_0v (by simp) n12575_0_0t0
private theorem n12575_0_0j1 : SpanFeatureComponent (atomOwner ⟨12575,by decide⟩) 142 (⟨2327603,3276800,by decide,by decide⟩ : ℚ) (⟨959,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12575_0_0v (by simp) n12575_0_0t1
private theorem n12575_0_0j2 : SpanFeatureComponent (atomOwner ⟨12575,by decide⟩) 142 (⟨2327603,3276800,by decide,by decide⟩ : ℚ) (⟨959,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12575_0_0v (by simp) n12575_0_0t2
private theorem n12575_0_0j3 : SpanFeatureComponent (atomOwner ⟨12575,by decide⟩) 142 (⟨2327603,3276800,by decide,by decide⟩ : ℚ) (⟨959,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12575_0_0v (by simp) n12575_0_0t3
private theorem n12575_0_0j5 : SpanFeatureComponent (atomOwner ⟨12575,by decide⟩) 142 (⟨2327603,3276800,by decide,by decide⟩ : ℚ) (⟨959,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12575_0_0v (by simp) n12575_0_0t5
private theorem n12575_0_0j6 : SpanFeatureComponent (atomOwner ⟨12575,by decide⟩) 142 (⟨2327603,3276800,by decide,by decide⟩ : ℚ) (⟨959,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12575_0_0v (fun _ => activeSpan142) n12575_0_0t6
private theorem n12575_0_0j7 : SpanFeatureComponent (atomOwner ⟨12575,by decide⟩) 142 (⟨2327603,3276800,by decide,by decide⟩ : ℚ) (⟨959,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12575_0_0v (by simp) n12575_0_0t7
private theorem n12575_0_0j8 : SpanFeatureComponent (atomOwner ⟨12575,by decide⟩) 142 (⟨2327603,3276800,by decide,by decide⟩ : ℚ) (⟨959,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12575_0_0v (by simp) n12575_0_0t8
private theorem n12575_0_0j9 : SpanFeatureComponent (atomOwner ⟨12575,by decide⟩) 142 (⟨2327603,3276800,by decide,by decide⟩ : ℚ) (⟨959,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12575_0_0v (by simp) n12575_0_0t9
private theorem n12575_0_0j4 : SpanFeatureComponent (atomOwner ⟨12575,by decide⟩) 142 (⟨2327603,3276800,by decide,by decide⟩ : ℚ) (⟨959,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12575_valid endpointValue12576_valid endpointPass12575_4
private theorem n12575_0_0j10 : SpanFeatureComponent (atomOwner ⟨12575,by decide⟩) 142 (⟨2327603,3276800,by decide,by decide⟩ : ℚ) (⟨959,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12575_valid endpointValue12576_valid endpointPass12575_10
theorem atomReplay12575 : Numerics.SpanFeatureBounds (atomOwner ⟨12575,by decide⟩) (atomSpan ⟨12575,by decide⟩) (atomLeft ⟨12575,by decide⟩) (atomRight ⟨12575,by decide⟩) := by
  have hs : atomSpan ⟨12575,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12575,by decide⟩ = (⟨2327603,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12575,by decide⟩ = (⟨959,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12575_0_0j0
  · exact n12575_0_0j1
  · exact n12575_0_0j2
  · exact n12575_0_0j3
  · exact n12575_0_0j4
  · exact n12575_0_0j5
  · exact n12575_0_0j6
  · exact n12575_0_0j7
  · exact n12575_0_0j8
  · exact n12575_0_0j9
  · exact n12575_0_0j10

theorem replayPart392 : CoversIndices AtomReplayed 12544 12576 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12544 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12544
  · intro h
    exact atomReplay12545
  · intro h
    exact atomReplay12546
  · intro h
    exact atomReplay12547
  · intro h
    exact atomReplay12548
  · intro h
    exact atomReplay12549
  · intro h
    exact atomReplay12550
  · intro h
    exact atomReplay12551
  · intro h
    exact atomReplay12552
  · intro h
    exact atomReplay12553
  · intro h
    exact atomReplay12554
  · intro h
    exact atomReplay12555
  · intro h
    exact atomReplay12556
  · intro h
    exact atomReplay12557
  · intro h
    exact atomReplay12558
  · intro h
    exact atomReplay12559
  · intro h
    exact atomReplay12560
  · intro h
    exact atomReplay12561
  · intro h
    exact atomReplay12562
  · intro h
    exact atomReplay12563
  · intro h
    exact atomReplay12564
  · intro h
    exact atomReplay12565
  · intro h
    exact atomReplay12566
  · intro h
    exact atomReplay12567
  · intro h
    exact atomReplay12568
  · intro h
    exact atomReplay12569
  · intro h
    exact atomReplay12570
  · intro h
    exact atomReplay12571
  · intro h
    exact atomReplay12572
  · intro h
    exact atomReplay12573
  · intro h
    exact atomReplay12574
  · intro h
    exact atomReplay12575
end Frankl.CertificateFeature
