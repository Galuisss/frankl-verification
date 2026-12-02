import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part394
import Frankl.CertificateFeatureReplay.Part392
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12608_0_0j0 : SpanFeatureComponent (atomOwner ⟨12608,by decide⟩) 142 (⟨466201,655360,by decide,by decide⟩ : ℚ) (⟨503522117,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12608_0_0v (by simp) n12608_0_0t0
private theorem n12608_0_0j1 : SpanFeatureComponent (atomOwner ⟨12608,by decide⟩) 142 (⟨466201,655360,by decide,by decide⟩ : ℚ) (⟨503522117,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12608_0_0v (by simp) n12608_0_0t1
private theorem n12608_0_0j2 : SpanFeatureComponent (atomOwner ⟨12608,by decide⟩) 142 (⟨466201,655360,by decide,by decide⟩ : ℚ) (⟨503522117,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12608_0_0v (by simp) n12608_0_0t2
private theorem n12608_0_0j3 : SpanFeatureComponent (atomOwner ⟨12608,by decide⟩) 142 (⟨466201,655360,by decide,by decide⟩ : ℚ) (⟨503522117,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12608_0_0v (by simp) n12608_0_0t3
private theorem n12608_0_0j5 : SpanFeatureComponent (atomOwner ⟨12608,by decide⟩) 142 (⟨466201,655360,by decide,by decide⟩ : ℚ) (⟨503522117,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12608_0_0v (by simp) n12608_0_0t5
private theorem n12608_0_0j6 : SpanFeatureComponent (atomOwner ⟨12608,by decide⟩) 142 (⟨466201,655360,by decide,by decide⟩ : ℚ) (⟨503522117,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12608_0_0v (fun _ => activeSpan142) n12608_0_0t6
private theorem n12608_0_0j7 : SpanFeatureComponent (atomOwner ⟨12608,by decide⟩) 142 (⟨466201,655360,by decide,by decide⟩ : ℚ) (⟨503522117,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12608_0_0v (by simp) n12608_0_0t7
private theorem n12608_0_0j8 : SpanFeatureComponent (atomOwner ⟨12608,by decide⟩) 142 (⟨466201,655360,by decide,by decide⟩ : ℚ) (⟨503522117,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12608_0_0v (by simp) n12608_0_0t8
private theorem n12608_0_0j9 : SpanFeatureComponent (atomOwner ⟨12608,by decide⟩) 142 (⟨466201,655360,by decide,by decide⟩ : ℚ) (⟨503522117,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12608_0_0v (by simp) n12608_0_0t9
private theorem n12608_0_0j4 : SpanFeatureComponent (atomOwner ⟨12608,by decide⟩) 142 (⟨466201,655360,by decide,by decide⟩ : ℚ) (⟨503522117,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12608_valid endpointValue12609_valid endpointPass12608_4
private theorem n12608_0_0j10 : SpanFeatureComponent (atomOwner ⟨12608,by decide⟩) 142 (⟨466201,655360,by decide,by decide⟩ : ℚ) (⟨503522117,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12608_valid endpointValue12609_valid endpointPass12608_10
theorem atomReplay12608 : Numerics.SpanFeatureBounds (atomOwner ⟨12608,by decide⟩) (atomSpan ⟨12608,by decide⟩) (atomLeft ⟨12608,by decide⟩) (atomRight ⟨12608,by decide⟩) := by
  have hs : atomSpan ⟨12608,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12608,by decide⟩ = (⟨466201,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12608,by decide⟩ = (⟨503522117,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12608_0_0j0
  · exact n12608_0_0j1
  · exact n12608_0_0j2
  · exact n12608_0_0j3
  · exact n12608_0_0j4
  · exact n12608_0_0j5
  · exact n12608_0_0j6
  · exact n12608_0_0j7
  · exact n12608_0_0j8
  · exact n12608_0_0j9
  · exact n12608_0_0j10
private theorem n12609_0_0j0 : SpanFeatureComponent (atomOwner ⟨12609,by decide⟩) 142 (⟨503522117,707788800,by decide,by decide⟩ : ℚ) (⟨7867927,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12609_0_0v (by simp) n12609_0_0t0
private theorem n12609_0_0j1 : SpanFeatureComponent (atomOwner ⟨12609,by decide⟩) 142 (⟨503522117,707788800,by decide,by decide⟩ : ℚ) (⟨7867927,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12609_0_0v (by simp) n12609_0_0t1
private theorem n12609_0_0j2 : SpanFeatureComponent (atomOwner ⟨12609,by decide⟩) 142 (⟨503522117,707788800,by decide,by decide⟩ : ℚ) (⟨7867927,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12609_0_0v (by simp) n12609_0_0t2
private theorem n12609_0_0j3 : SpanFeatureComponent (atomOwner ⟨12609,by decide⟩) 142 (⟨503522117,707788800,by decide,by decide⟩ : ℚ) (⟨7867927,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12609_0_0v (by simp) n12609_0_0t3
private theorem n12609_0_0j5 : SpanFeatureComponent (atomOwner ⟨12609,by decide⟩) 142 (⟨503522117,707788800,by decide,by decide⟩ : ℚ) (⟨7867927,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12609_0_0v (by simp) n12609_0_0t5
private theorem n12609_0_0j6 : SpanFeatureComponent (atomOwner ⟨12609,by decide⟩) 142 (⟨503522117,707788800,by decide,by decide⟩ : ℚ) (⟨7867927,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12609_0_0v (fun _ => activeSpan142) n12609_0_0t6
private theorem n12609_0_0j7 : SpanFeatureComponent (atomOwner ⟨12609,by decide⟩) 142 (⟨503522117,707788800,by decide,by decide⟩ : ℚ) (⟨7867927,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12609_0_0v (by simp) n12609_0_0t7
private theorem n12609_0_0j8 : SpanFeatureComponent (atomOwner ⟨12609,by decide⟩) 142 (⟨503522117,707788800,by decide,by decide⟩ : ℚ) (⟨7867927,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12609_0_0v (by simp) n12609_0_0t8
private theorem n12609_0_0j9 : SpanFeatureComponent (atomOwner ⟨12609,by decide⟩) 142 (⟨503522117,707788800,by decide,by decide⟩ : ℚ) (⟨7867927,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12609_0_0v (by simp) n12609_0_0t9
private theorem n12609_0_0j4 : SpanFeatureComponent (atomOwner ⟨12609,by decide⟩) 142 (⟨503522117,707788800,by decide,by decide⟩ : ℚ) (⟨7867927,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12609_valid endpointValue12610_valid endpointPass12609_4
private theorem n12609_0_0j10 : SpanFeatureComponent (atomOwner ⟨12609,by decide⟩) 142 (⟨503522117,707788800,by decide,by decide⟩ : ℚ) (⟨7867927,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12609_valid endpointValue12610_valid endpointPass12609_10
theorem atomReplay12609 : Numerics.SpanFeatureBounds (atomOwner ⟨12609,by decide⟩) (atomSpan ⟨12609,by decide⟩) (atomLeft ⟨12609,by decide⟩) (atomRight ⟨12609,by decide⟩) := by
  have hs : atomSpan ⟨12609,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12609,by decide⟩ = (⟨503522117,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12609,by decide⟩ = (⟨7867927,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12609_0_0j0
  · exact n12609_0_0j1
  · exact n12609_0_0j2
  · exact n12609_0_0j3
  · exact n12609_0_0j4
  · exact n12609_0_0j5
  · exact n12609_0_0j6
  · exact n12609_0_0j7
  · exact n12609_0_0j8
  · exact n12609_0_0j9
  · exact n12609_0_0j10
private theorem n12610_0_0j0 : SpanFeatureComponent (atomOwner ⟨12610,by decide⟩) 142 (⟨7867927,11059200,by decide,by decide⟩ : ℚ) (⟨18650841,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12610_0_0v (by simp) n12610_0_0t0
private theorem n12610_0_0j1 : SpanFeatureComponent (atomOwner ⟨12610,by decide⟩) 142 (⟨7867927,11059200,by decide,by decide⟩ : ℚ) (⟨18650841,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12610_0_0v (by simp) n12610_0_0t1
private theorem n12610_0_0j2 : SpanFeatureComponent (atomOwner ⟨12610,by decide⟩) 142 (⟨7867927,11059200,by decide,by decide⟩ : ℚ) (⟨18650841,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12610_0_0v (by simp) n12610_0_0t2
private theorem n12610_0_0j3 : SpanFeatureComponent (atomOwner ⟨12610,by decide⟩) 142 (⟨7867927,11059200,by decide,by decide⟩ : ℚ) (⟨18650841,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12610_0_0v (by simp) n12610_0_0t3
private theorem n12610_0_0j5 : SpanFeatureComponent (atomOwner ⟨12610,by decide⟩) 142 (⟨7867927,11059200,by decide,by decide⟩ : ℚ) (⟨18650841,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12610_0_0v (by simp) n12610_0_0t5
private theorem n12610_0_0j6 : SpanFeatureComponent (atomOwner ⟨12610,by decide⟩) 142 (⟨7867927,11059200,by decide,by decide⟩ : ℚ) (⟨18650841,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12610_0_0v (fun _ => activeSpan142) n12610_0_0t6
private theorem n12610_0_0j7 : SpanFeatureComponent (atomOwner ⟨12610,by decide⟩) 142 (⟨7867927,11059200,by decide,by decide⟩ : ℚ) (⟨18650841,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12610_0_0v (by simp) n12610_0_0t7
private theorem n12610_0_0j8 : SpanFeatureComponent (atomOwner ⟨12610,by decide⟩) 142 (⟨7867927,11059200,by decide,by decide⟩ : ℚ) (⟨18650841,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12610_0_0v (by simp) n12610_0_0t8
private theorem n12610_0_0j9 : SpanFeatureComponent (atomOwner ⟨12610,by decide⟩) 142 (⟨7867927,11059200,by decide,by decide⟩ : ℚ) (⟨18650841,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12610_0_0v (by simp) n12610_0_0t9
private theorem n12610_0_0j4 : SpanFeatureComponent (atomOwner ⟨12610,by decide⟩) 142 (⟨7867927,11059200,by decide,by decide⟩ : ℚ) (⟨18650841,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12610_valid endpointValue12611_valid endpointPass12610_4
private theorem n12610_0_0j10 : SpanFeatureComponent (atomOwner ⟨12610,by decide⟩) 142 (⟨7867927,11059200,by decide,by decide⟩ : ℚ) (⟨18650841,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12610_valid endpointValue12611_valid endpointPass12610_10
theorem atomReplay12610 : Numerics.SpanFeatureBounds (atomOwner ⟨12610,by decide⟩) (atomSpan ⟨12610,by decide⟩) (atomLeft ⟨12610,by decide⟩) (atomRight ⟨12610,by decide⟩) := by
  have hs : atomSpan ⟨12610,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12610,by decide⟩ = (⟨7867927,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12610,by decide⟩ = (⟨18650841,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12610_0_0j0
  · exact n12610_0_0j1
  · exact n12610_0_0j2
  · exact n12610_0_0j3
  · exact n12610_0_0j4
  · exact n12610_0_0j5
  · exact n12610_0_0j6
  · exact n12610_0_0j7
  · exact n12610_0_0j8
  · exact n12610_0_0j9
  · exact n12610_0_0j10
private theorem n12611_0_0j0 : SpanFeatureComponent (atomOwner ⟨12611,by decide⟩) 142 (⟨18650841,26214400,by decide,by decide⟩ : ℚ) (⟨62949781,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12611_0_0v (by simp) n12611_0_0t0
private theorem n12611_0_0j1 : SpanFeatureComponent (atomOwner ⟨12611,by decide⟩) 142 (⟨18650841,26214400,by decide,by decide⟩ : ℚ) (⟨62949781,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12611_0_0v (by simp) n12611_0_0t1
private theorem n12611_0_0j2 : SpanFeatureComponent (atomOwner ⟨12611,by decide⟩) 142 (⟨18650841,26214400,by decide,by decide⟩ : ℚ) (⟨62949781,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12611_0_0v (by simp) n12611_0_0t2
private theorem n12611_0_0j3 : SpanFeatureComponent (atomOwner ⟨12611,by decide⟩) 142 (⟨18650841,26214400,by decide,by decide⟩ : ℚ) (⟨62949781,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12611_0_0v (by simp) n12611_0_0t3
private theorem n12611_0_0j5 : SpanFeatureComponent (atomOwner ⟨12611,by decide⟩) 142 (⟨18650841,26214400,by decide,by decide⟩ : ℚ) (⟨62949781,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12611_0_0v (by simp) n12611_0_0t5
private theorem n12611_0_0j6 : SpanFeatureComponent (atomOwner ⟨12611,by decide⟩) 142 (⟨18650841,26214400,by decide,by decide⟩ : ℚ) (⟨62949781,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12611_0_0v (fun _ => activeSpan142) n12611_0_0t6
private theorem n12611_0_0j7 : SpanFeatureComponent (atomOwner ⟨12611,by decide⟩) 142 (⟨18650841,26214400,by decide,by decide⟩ : ℚ) (⟨62949781,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12611_0_0v (by simp) n12611_0_0t7
private theorem n12611_0_0j8 : SpanFeatureComponent (atomOwner ⟨12611,by decide⟩) 142 (⟨18650841,26214400,by decide,by decide⟩ : ℚ) (⟨62949781,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12611_0_0v (by simp) n12611_0_0t8
private theorem n12611_0_0j9 : SpanFeatureComponent (atomOwner ⟨12611,by decide⟩) 142 (⟨18650841,26214400,by decide,by decide⟩ : ℚ) (⟨62949781,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12611_0_0v (by simp) n12611_0_0t9
private theorem n12611_0_0j4 : SpanFeatureComponent (atomOwner ⟨12611,by decide⟩) 142 (⟨18650841,26214400,by decide,by decide⟩ : ℚ) (⟨62949781,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12611_valid endpointValue12612_valid endpointPass12611_4
private theorem n12611_0_0j10 : SpanFeatureComponent (atomOwner ⟨12611,by decide⟩) 142 (⟨18650841,26214400,by decide,by decide⟩ : ℚ) (⟨62949781,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12611_valid endpointValue12612_valid endpointPass12611_10
theorem atomReplay12611 : Numerics.SpanFeatureBounds (atomOwner ⟨12611,by decide⟩) (atomSpan ⟨12611,by decide⟩) (atomLeft ⟨12611,by decide⟩) (atomRight ⟨12611,by decide⟩) := by
  have hs : atomSpan ⟨12611,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12611,by decide⟩ = (⟨18650841,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12611,by decide⟩ = (⟨62949781,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12611_0_0j0
  · exact n12611_0_0j1
  · exact n12611_0_0j2
  · exact n12611_0_0j3
  · exact n12611_0_0j4
  · exact n12611_0_0j5
  · exact n12611_0_0j6
  · exact n12611_0_0j7
  · exact n12611_0_0j8
  · exact n12611_0_0j9
  · exact n12611_0_0j10
private theorem n12612_0_0j0 : SpanFeatureComponent (atomOwner ⟨12612,by decide⟩) 142 (⟨62949781,88473600,by decide,by decide⟩ : ℚ) (⟨100724789,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12612_0_0v (by simp) n12612_0_0t0
private theorem n12612_0_0j1 : SpanFeatureComponent (atomOwner ⟨12612,by decide⟩) 142 (⟨62949781,88473600,by decide,by decide⟩ : ℚ) (⟨100724789,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12612_0_0v (by simp) n12612_0_0t1
private theorem n12612_0_0j2 : SpanFeatureComponent (atomOwner ⟨12612,by decide⟩) 142 (⟨62949781,88473600,by decide,by decide⟩ : ℚ) (⟨100724789,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12612_0_0v (by simp) n12612_0_0t2
private theorem n12612_0_0j3 : SpanFeatureComponent (atomOwner ⟨12612,by decide⟩) 142 (⟨62949781,88473600,by decide,by decide⟩ : ℚ) (⟨100724789,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12612_0_0v (by simp) n12612_0_0t3
private theorem n12612_0_0j5 : SpanFeatureComponent (atomOwner ⟨12612,by decide⟩) 142 (⟨62949781,88473600,by decide,by decide⟩ : ℚ) (⟨100724789,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12612_0_0v (by simp) n12612_0_0t5
private theorem n12612_0_0j6 : SpanFeatureComponent (atomOwner ⟨12612,by decide⟩) 142 (⟨62949781,88473600,by decide,by decide⟩ : ℚ) (⟨100724789,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12612_0_0v (fun _ => activeSpan142) n12612_0_0t6
private theorem n12612_0_0j7 : SpanFeatureComponent (atomOwner ⟨12612,by decide⟩) 142 (⟨62949781,88473600,by decide,by decide⟩ : ℚ) (⟨100724789,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12612_0_0v (by simp) n12612_0_0t7
private theorem n12612_0_0j8 : SpanFeatureComponent (atomOwner ⟨12612,by decide⟩) 142 (⟨62949781,88473600,by decide,by decide⟩ : ℚ) (⟨100724789,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12612_0_0v (by simp) n12612_0_0t8
private theorem n12612_0_0j9 : SpanFeatureComponent (atomOwner ⟨12612,by decide⟩) 142 (⟨62949781,88473600,by decide,by decide⟩ : ℚ) (⟨100724789,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12612_0_0v (by simp) n12612_0_0t9
private theorem n12612_0_0j4 : SpanFeatureComponent (atomOwner ⟨12612,by decide⟩) 142 (⟨62949781,88473600,by decide,by decide⟩ : ℚ) (⟨100724789,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12612_valid endpointValue12613_valid endpointPass12612_4
private theorem n12612_0_0j10 : SpanFeatureComponent (atomOwner ⟨12612,by decide⟩) 142 (⟨62949781,88473600,by decide,by decide⟩ : ℚ) (⟨100724789,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12612_valid endpointValue12613_valid endpointPass12612_10
theorem atomReplay12612 : Numerics.SpanFeatureBounds (atomOwner ⟨12612,by decide⟩) (atomSpan ⟨12612,by decide⟩) (atomLeft ⟨12612,by decide⟩) (atomRight ⟨12612,by decide⟩) := by
  have hs : atomSpan ⟨12612,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12612,by decide⟩ = (⟨62949781,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12612,by decide⟩ = (⟨100724789,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12612_0_0j0
  · exact n12612_0_0j1
  · exact n12612_0_0j2
  · exact n12612_0_0j3
  · exact n12612_0_0j4
  · exact n12612_0_0j5
  · exact n12612_0_0j6
  · exact n12612_0_0j7
  · exact n12612_0_0j8
  · exact n12612_0_0j9
  · exact n12612_0_0j10
private theorem n12613_0_0j0 : SpanFeatureComponent (atomOwner ⟨12613,by decide⟩) 142 (⟨100724789,141557760,by decide,by decide⟩ : ℚ) (⟨36433,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12613_0_0v (by simp) n12613_0_0t0
private theorem n12613_0_0j1 : SpanFeatureComponent (atomOwner ⟨12613,by decide⟩) 142 (⟨100724789,141557760,by decide,by decide⟩ : ℚ) (⟨36433,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12613_0_0v (by simp) n12613_0_0t1
private theorem n12613_0_0j2 : SpanFeatureComponent (atomOwner ⟨12613,by decide⟩) 142 (⟨100724789,141557760,by decide,by decide⟩ : ℚ) (⟨36433,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12613_0_0v (by simp) n12613_0_0t2
private theorem n12613_0_0j3 : SpanFeatureComponent (atomOwner ⟨12613,by decide⟩) 142 (⟨100724789,141557760,by decide,by decide⟩ : ℚ) (⟨36433,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12613_0_0v (by simp) n12613_0_0t3
private theorem n12613_0_0j5 : SpanFeatureComponent (atomOwner ⟨12613,by decide⟩) 142 (⟨100724789,141557760,by decide,by decide⟩ : ℚ) (⟨36433,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12613_0_0v (by simp) n12613_0_0t5
private theorem n12613_0_0j6 : SpanFeatureComponent (atomOwner ⟨12613,by decide⟩) 142 (⟨100724789,141557760,by decide,by decide⟩ : ℚ) (⟨36433,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12613_0_0v (fun _ => activeSpan142) n12613_0_0t6
private theorem n12613_0_0j7 : SpanFeatureComponent (atomOwner ⟨12613,by decide⟩) 142 (⟨100724789,141557760,by decide,by decide⟩ : ℚ) (⟨36433,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12613_0_0v (by simp) n12613_0_0t7
private theorem n12613_0_0j8 : SpanFeatureComponent (atomOwner ⟨12613,by decide⟩) 142 (⟨100724789,141557760,by decide,by decide⟩ : ℚ) (⟨36433,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12613_0_0v (by simp) n12613_0_0t8
private theorem n12613_0_0j9 : SpanFeatureComponent (atomOwner ⟨12613,by decide⟩) 142 (⟨100724789,141557760,by decide,by decide⟩ : ℚ) (⟨36433,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12613_0_0v (by simp) n12613_0_0t9
private theorem n12613_0_0j4 : SpanFeatureComponent (atomOwner ⟨12613,by decide⟩) 142 (⟨100724789,141557760,by decide,by decide⟩ : ℚ) (⟨36433,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12613_valid endpointValue12614_valid endpointPass12613_4
private theorem n12613_0_0j10 : SpanFeatureComponent (atomOwner ⟨12613,by decide⟩) 142 (⟨100724789,141557760,by decide,by decide⟩ : ℚ) (⟨36433,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12613_valid endpointValue12614_valid endpointPass12613_10
theorem atomReplay12613 : Numerics.SpanFeatureBounds (atomOwner ⟨12613,by decide⟩) (atomSpan ⟨12613,by decide⟩) (atomLeft ⟨12613,by decide⟩) (atomRight ⟨12613,by decide⟩) := by
  have hs : atomSpan ⟨12613,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12613,by decide⟩ = (⟨100724789,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12613,by decide⟩ = (⟨36433,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12613_0_0j0
  · exact n12613_0_0j1
  · exact n12613_0_0j2
  · exact n12613_0_0j3
  · exact n12613_0_0j4
  · exact n12613_0_0j5
  · exact n12613_0_0j6
  · exact n12613_0_0j7
  · exact n12613_0_0j8
  · exact n12613_0_0j9
  · exact n12613_0_0j10
private theorem n12614_0_0j0 : SpanFeatureComponent (atomOwner ⟨12614,by decide⟩) 142 (⟨36433,51200,by decide,by decide⟩ : ℚ) (⟨503675783,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12614_0_0v (by simp) n12614_0_0t0
private theorem n12614_0_0j1 : SpanFeatureComponent (atomOwner ⟨12614,by decide⟩) 142 (⟨36433,51200,by decide,by decide⟩ : ℚ) (⟨503675783,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12614_0_0v (by simp) n12614_0_0t1
private theorem n12614_0_0j2 : SpanFeatureComponent (atomOwner ⟨12614,by decide⟩) 142 (⟨36433,51200,by decide,by decide⟩ : ℚ) (⟨503675783,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12614_0_0v (by simp) n12614_0_0t2
private theorem n12614_0_0j3 : SpanFeatureComponent (atomOwner ⟨12614,by decide⟩) 142 (⟨36433,51200,by decide,by decide⟩ : ℚ) (⟨503675783,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12614_0_0v (by simp) n12614_0_0t3
private theorem n12614_0_0j5 : SpanFeatureComponent (atomOwner ⟨12614,by decide⟩) 142 (⟨36433,51200,by decide,by decide⟩ : ℚ) (⟨503675783,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12614_0_0v (by simp) n12614_0_0t5
private theorem n12614_0_0j6 : SpanFeatureComponent (atomOwner ⟨12614,by decide⟩) 142 (⟨36433,51200,by decide,by decide⟩ : ℚ) (⟨503675783,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12614_0_0v (fun _ => activeSpan142) n12614_0_0t6
private theorem n12614_0_0j7 : SpanFeatureComponent (atomOwner ⟨12614,by decide⟩) 142 (⟨36433,51200,by decide,by decide⟩ : ℚ) (⟨503675783,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12614_0_0v (by simp) n12614_0_0t7
private theorem n12614_0_0j8 : SpanFeatureComponent (atomOwner ⟨12614,by decide⟩) 142 (⟨36433,51200,by decide,by decide⟩ : ℚ) (⟨503675783,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12614_0_0v (by simp) n12614_0_0t8
private theorem n12614_0_0j9 : SpanFeatureComponent (atomOwner ⟨12614,by decide⟩) 142 (⟨36433,51200,by decide,by decide⟩ : ℚ) (⟨503675783,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12614_0_0v (by simp) n12614_0_0t9
private theorem n12614_0_0j4 : SpanFeatureComponent (atomOwner ⟨12614,by decide⟩) 142 (⟨36433,51200,by decide,by decide⟩ : ℚ) (⟨503675783,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12614_valid endpointValue12615_valid endpointPass12614_4
private theorem n12614_0_0j10 : SpanFeatureComponent (atomOwner ⟨12614,by decide⟩) 142 (⟨36433,51200,by decide,by decide⟩ : ℚ) (⟨503675783,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12614_valid endpointValue12615_valid endpointPass12614_10
theorem atomReplay12614 : Numerics.SpanFeatureBounds (atomOwner ⟨12614,by decide⟩) (atomSpan ⟨12614,by decide⟩) (atomLeft ⟨12614,by decide⟩) (atomRight ⟨12614,by decide⟩) := by
  have hs : atomSpan ⟨12614,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12614,by decide⟩ = (⟨36433,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12614,by decide⟩ = (⟨503675783,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12614_0_0j0
  · exact n12614_0_0j1
  · exact n12614_0_0j2
  · exact n12614_0_0j3
  · exact n12614_0_0j4
  · exact n12614_0_0j5
  · exact n12614_0_0j6
  · exact n12614_0_0j7
  · exact n12614_0_0j8
  · exact n12614_0_0j9
  · exact n12614_0_0j10
private theorem n12615_0_0j0 : SpanFeatureComponent (atomOwner ⟨12615,by decide⟩) 142 (⟨503675783,707788800,by decide,by decide⟩ : ℚ) (⟨62962739,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12615_0_0v (by simp) n12615_0_0t0
private theorem n12615_0_0j1 : SpanFeatureComponent (atomOwner ⟨12615,by decide⟩) 142 (⟨503675783,707788800,by decide,by decide⟩ : ℚ) (⟨62962739,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12615_0_0v (by simp) n12615_0_0t1
private theorem n12615_0_0j2 : SpanFeatureComponent (atomOwner ⟨12615,by decide⟩) 142 (⟨503675783,707788800,by decide,by decide⟩ : ℚ) (⟨62962739,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12615_0_0v (by simp) n12615_0_0t2
private theorem n12615_0_0j3 : SpanFeatureComponent (atomOwner ⟨12615,by decide⟩) 142 (⟨503675783,707788800,by decide,by decide⟩ : ℚ) (⟨62962739,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12615_0_0v (by simp) n12615_0_0t3
private theorem n12615_0_0j5 : SpanFeatureComponent (atomOwner ⟨12615,by decide⟩) 142 (⟨503675783,707788800,by decide,by decide⟩ : ℚ) (⟨62962739,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12615_0_0v (by simp) n12615_0_0t5
private theorem n12615_0_0j6 : SpanFeatureComponent (atomOwner ⟨12615,by decide⟩) 142 (⟨503675783,707788800,by decide,by decide⟩ : ℚ) (⟨62962739,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12615_0_0v (fun _ => activeSpan142) n12615_0_0t6
private theorem n12615_0_0j7 : SpanFeatureComponent (atomOwner ⟨12615,by decide⟩) 142 (⟨503675783,707788800,by decide,by decide⟩ : ℚ) (⟨62962739,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12615_0_0v (by simp) n12615_0_0t7
private theorem n12615_0_0j8 : SpanFeatureComponent (atomOwner ⟨12615,by decide⟩) 142 (⟨503675783,707788800,by decide,by decide⟩ : ℚ) (⟨62962739,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12615_0_0v (by simp) n12615_0_0t8
private theorem n12615_0_0j9 : SpanFeatureComponent (atomOwner ⟨12615,by decide⟩) 142 (⟨503675783,707788800,by decide,by decide⟩ : ℚ) (⟨62962739,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12615_0_0v (by simp) n12615_0_0t9
private theorem n12615_0_0j4 : SpanFeatureComponent (atomOwner ⟨12615,by decide⟩) 142 (⟨503675783,707788800,by decide,by decide⟩ : ℚ) (⟨62962739,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12615_valid endpointValue12616_valid endpointPass12615_4
private theorem n12615_0_0j10 : SpanFeatureComponent (atomOwner ⟨12615,by decide⟩) 142 (⟨503675783,707788800,by decide,by decide⟩ : ℚ) (⟨62962739,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12615_valid endpointValue12616_valid endpointPass12615_10
theorem atomReplay12615 : Numerics.SpanFeatureBounds (atomOwner ⟨12615,by decide⟩) (atomSpan ⟨12615,by decide⟩) (atomLeft ⟨12615,by decide⟩) (atomRight ⟨12615,by decide⟩) := by
  have hs : atomSpan ⟨12615,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12615,by decide⟩ = (⟨503675783,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12615,by decide⟩ = (⟨62962739,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12615_0_0j0
  · exact n12615_0_0j1
  · exact n12615_0_0j2
  · exact n12615_0_0j3
  · exact n12615_0_0j4
  · exact n12615_0_0j5
  · exact n12615_0_0j6
  · exact n12615_0_0j7
  · exact n12615_0_0j8
  · exact n12615_0_0j9
  · exact n12615_0_0j10
private theorem n12616_0_0j0 : SpanFeatureComponent (atomOwner ⟨12616,by decide⟩) 142 (⟨62962739,88473600,by decide,by decide⟩ : ℚ) (⟨18656599,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12616_0_0v (by simp) n12616_0_0t0
private theorem n12616_0_0j1 : SpanFeatureComponent (atomOwner ⟨12616,by decide⟩) 142 (⟨62962739,88473600,by decide,by decide⟩ : ℚ) (⟨18656599,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12616_0_0v (by simp) n12616_0_0t1
private theorem n12616_0_0j2 : SpanFeatureComponent (atomOwner ⟨12616,by decide⟩) 142 (⟨62962739,88473600,by decide,by decide⟩ : ℚ) (⟨18656599,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12616_0_0v (by simp) n12616_0_0t2
private theorem n12616_0_0j3 : SpanFeatureComponent (atomOwner ⟨12616,by decide⟩) 142 (⟨62962739,88473600,by decide,by decide⟩ : ℚ) (⟨18656599,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12616_0_0v (by simp) n12616_0_0t3
private theorem n12616_0_0j5 : SpanFeatureComponent (atomOwner ⟨12616,by decide⟩) 142 (⟨62962739,88473600,by decide,by decide⟩ : ℚ) (⟨18656599,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12616_0_0v (by simp) n12616_0_0t5
private theorem n12616_0_0j6 : SpanFeatureComponent (atomOwner ⟨12616,by decide⟩) 142 (⟨62962739,88473600,by decide,by decide⟩ : ℚ) (⟨18656599,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12616_0_0v (fun _ => activeSpan142) n12616_0_0t6
private theorem n12616_0_0j7 : SpanFeatureComponent (atomOwner ⟨12616,by decide⟩) 142 (⟨62962739,88473600,by decide,by decide⟩ : ℚ) (⟨18656599,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12616_0_0v (by simp) n12616_0_0t7
private theorem n12616_0_0j8 : SpanFeatureComponent (atomOwner ⟨12616,by decide⟩) 142 (⟨62962739,88473600,by decide,by decide⟩ : ℚ) (⟨18656599,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12616_0_0v (by simp) n12616_0_0t8
private theorem n12616_0_0j9 : SpanFeatureComponent (atomOwner ⟨12616,by decide⟩) 142 (⟨62962739,88473600,by decide,by decide⟩ : ℚ) (⟨18656599,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12616_0_0v (by simp) n12616_0_0t9
private theorem n12616_0_0j4 : SpanFeatureComponent (atomOwner ⟨12616,by decide⟩) 142 (⟨62962739,88473600,by decide,by decide⟩ : ℚ) (⟨18656599,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12616_valid endpointValue12617_valid endpointPass12616_4
private theorem n12616_0_0j10 : SpanFeatureComponent (atomOwner ⟨12616,by decide⟩) 142 (⟨62962739,88473600,by decide,by decide⟩ : ℚ) (⟨18656599,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12616_valid endpointValue12617_valid endpointPass12616_10
theorem atomReplay12616 : Numerics.SpanFeatureBounds (atomOwner ⟨12616,by decide⟩) (atomSpan ⟨12616,by decide⟩) (atomLeft ⟨12616,by decide⟩) (atomRight ⟨12616,by decide⟩) := by
  have hs : atomSpan ⟨12616,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12616,by decide⟩ = (⟨62962739,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12616,by decide⟩ = (⟨18656599,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12616_0_0j0
  · exact n12616_0_0j1
  · exact n12616_0_0j2
  · exact n12616_0_0j3
  · exact n12616_0_0j4
  · exact n12616_0_0j5
  · exact n12616_0_0j6
  · exact n12616_0_0j7
  · exact n12616_0_0j8
  · exact n12616_0_0j9
  · exact n12616_0_0j10
private theorem n12617_0_0j0 : SpanFeatureComponent (atomOwner ⟨12617,by decide⟩) 142 (⟨18656599,26214400,by decide,by decide⟩ : ℚ) (⟨1574233,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12617_0_0v (by simp) n12617_0_0t0
private theorem n12617_0_0j1 : SpanFeatureComponent (atomOwner ⟨12617,by decide⟩) 142 (⟨18656599,26214400,by decide,by decide⟩ : ℚ) (⟨1574233,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12617_0_0v (by simp) n12617_0_0t1
private theorem n12617_0_0j2 : SpanFeatureComponent (atomOwner ⟨12617,by decide⟩) 142 (⟨18656599,26214400,by decide,by decide⟩ : ℚ) (⟨1574233,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12617_0_0v (by simp) n12617_0_0t2
private theorem n12617_0_0j3 : SpanFeatureComponent (atomOwner ⟨12617,by decide⟩) 142 (⟨18656599,26214400,by decide,by decide⟩ : ℚ) (⟨1574233,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12617_0_0v (by simp) n12617_0_0t3
private theorem n12617_0_0j5 : SpanFeatureComponent (atomOwner ⟨12617,by decide⟩) 142 (⟨18656599,26214400,by decide,by decide⟩ : ℚ) (⟨1574233,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12617_0_0v (by simp) n12617_0_0t5
private theorem n12617_0_0j6 : SpanFeatureComponent (atomOwner ⟨12617,by decide⟩) 142 (⟨18656599,26214400,by decide,by decide⟩ : ℚ) (⟨1574233,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12617_0_0v (fun _ => activeSpan142) n12617_0_0t6
private theorem n12617_0_0j7 : SpanFeatureComponent (atomOwner ⟨12617,by decide⟩) 142 (⟨18656599,26214400,by decide,by decide⟩ : ℚ) (⟨1574233,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12617_0_0v (by simp) n12617_0_0t7
private theorem n12617_0_0j8 : SpanFeatureComponent (atomOwner ⟨12617,by decide⟩) 142 (⟨18656599,26214400,by decide,by decide⟩ : ℚ) (⟨1574233,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12617_0_0v (by simp) n12617_0_0t8
private theorem n12617_0_0j9 : SpanFeatureComponent (atomOwner ⟨12617,by decide⟩) 142 (⟨18656599,26214400,by decide,by decide⟩ : ℚ) (⟨1574233,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12617_0_0v (by simp) n12617_0_0t9
private theorem n12617_0_0j4 : SpanFeatureComponent (atomOwner ⟨12617,by decide⟩) 142 (⟨18656599,26214400,by decide,by decide⟩ : ℚ) (⟨1574233,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12617_valid endpointValue12618_valid endpointPass12617_4
private theorem n12617_0_0j10 : SpanFeatureComponent (atomOwner ⟨12617,by decide⟩) 142 (⟨18656599,26214400,by decide,by decide⟩ : ℚ) (⟨1574233,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12617_valid endpointValue12618_valid endpointPass12617_10
theorem atomReplay12617 : Numerics.SpanFeatureBounds (atomOwner ⟨12617,by decide⟩) (atomSpan ⟨12617,by decide⟩) (atomLeft ⟨12617,by decide⟩) (atomRight ⟨12617,by decide⟩) := by
  have hs : atomSpan ⟨12617,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12617,by decide⟩ = (⟨18656599,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12617,by decide⟩ = (⟨1574233,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12617_0_0j0
  · exact n12617_0_0j1
  · exact n12617_0_0j2
  · exact n12617_0_0j3
  · exact n12617_0_0j4
  · exact n12617_0_0j5
  · exact n12617_0_0j6
  · exact n12617_0_0j7
  · exact n12617_0_0j8
  · exact n12617_0_0j9
  · exact n12617_0_0j10
private theorem n12618_0_0j0 : SpanFeatureComponent (atomOwner ⟨12618,by decide⟩) 142 (⟨1574233,2211840,by decide,by decide⟩ : ℚ) (⟨503781067,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12618_0_0v (by simp) n12618_0_0t0
private theorem n12618_0_0j1 : SpanFeatureComponent (atomOwner ⟨12618,by decide⟩) 142 (⟨1574233,2211840,by decide,by decide⟩ : ℚ) (⟨503781067,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12618_0_0v (by simp) n12618_0_0t1
private theorem n12618_0_0j2 : SpanFeatureComponent (atomOwner ⟨12618,by decide⟩) 142 (⟨1574233,2211840,by decide,by decide⟩ : ℚ) (⟨503781067,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12618_0_0v (by simp) n12618_0_0t2
private theorem n12618_0_0j3 : SpanFeatureComponent (atomOwner ⟨12618,by decide⟩) 142 (⟨1574233,2211840,by decide,by decide⟩ : ℚ) (⟨503781067,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12618_0_0v (by simp) n12618_0_0t3
private theorem n12618_0_0j5 : SpanFeatureComponent (atomOwner ⟨12618,by decide⟩) 142 (⟨1574233,2211840,by decide,by decide⟩ : ℚ) (⟨503781067,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12618_0_0v (by simp) n12618_0_0t5
private theorem n12618_0_0j6 : SpanFeatureComponent (atomOwner ⟨12618,by decide⟩) 142 (⟨1574233,2211840,by decide,by decide⟩ : ℚ) (⟨503781067,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12618_0_0v (fun _ => activeSpan142) n12618_0_0t6
private theorem n12618_0_0j7 : SpanFeatureComponent (atomOwner ⟨12618,by decide⟩) 142 (⟨1574233,2211840,by decide,by decide⟩ : ℚ) (⟨503781067,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12618_0_0v (by simp) n12618_0_0t7
private theorem n12618_0_0j8 : SpanFeatureComponent (atomOwner ⟨12618,by decide⟩) 142 (⟨1574233,2211840,by decide,by decide⟩ : ℚ) (⟨503781067,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12618_0_0v (by simp) n12618_0_0t8
private theorem n12618_0_0j9 : SpanFeatureComponent (atomOwner ⟨12618,by decide⟩) 142 (⟨1574233,2211840,by decide,by decide⟩ : ℚ) (⟨503781067,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12618_0_0v (by simp) n12618_0_0t9
private theorem n12618_0_0j4 : SpanFeatureComponent (atomOwner ⟨12618,by decide⟩) 142 (⟨1574233,2211840,by decide,by decide⟩ : ℚ) (⟨503781067,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12618_valid endpointValue12619_valid endpointPass12618_4
private theorem n12618_0_0j10 : SpanFeatureComponent (atomOwner ⟨12618,by decide⟩) 142 (⟨1574233,2211840,by decide,by decide⟩ : ℚ) (⟨503781067,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12618_valid endpointValue12619_valid endpointPass12618_10
theorem atomReplay12618 : Numerics.SpanFeatureBounds (atomOwner ⟨12618,by decide⟩) (atomSpan ⟨12618,by decide⟩) (atomLeft ⟨12618,by decide⟩) (atomRight ⟨12618,by decide⟩) := by
  have hs : atomSpan ⟨12618,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12618,by decide⟩ = (⟨1574233,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12618,by decide⟩ = (⟨503781067,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12618_0_0j0
  · exact n12618_0_0j1
  · exact n12618_0_0j2
  · exact n12618_0_0j3
  · exact n12618_0_0j4
  · exact n12618_0_0j5
  · exact n12618_0_0j6
  · exact n12618_0_0j7
  · exact n12618_0_0j8
  · exact n12618_0_0j9
  · exact n12618_0_0j10
private theorem n12619_0_0j0 : SpanFeatureComponent (atomOwner ⟨12619,by decide⟩) 142 (⟨503781067,707788800,by decide,by decide⟩ : ℚ) (⟨2332443,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12619_0_0v (by simp) n12619_0_0t0
private theorem n12619_0_0j1 : SpanFeatureComponent (atomOwner ⟨12619,by decide⟩) 142 (⟨503781067,707788800,by decide,by decide⟩ : ℚ) (⟨2332443,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12619_0_0v (by simp) n12619_0_0t1
private theorem n12619_0_0j2 : SpanFeatureComponent (atomOwner ⟨12619,by decide⟩) 142 (⟨503781067,707788800,by decide,by decide⟩ : ℚ) (⟨2332443,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12619_0_0v (by simp) n12619_0_0t2
private theorem n12619_0_0j3 : SpanFeatureComponent (atomOwner ⟨12619,by decide⟩) 142 (⟨503781067,707788800,by decide,by decide⟩ : ℚ) (⟨2332443,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12619_0_0v (by simp) n12619_0_0t3
private theorem n12619_0_0j5 : SpanFeatureComponent (atomOwner ⟨12619,by decide⟩) 142 (⟨503781067,707788800,by decide,by decide⟩ : ℚ) (⟨2332443,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12619_0_0v (by simp) n12619_0_0t5
private theorem n12619_0_0j6 : SpanFeatureComponent (atomOwner ⟨12619,by decide⟩) 142 (⟨503781067,707788800,by decide,by decide⟩ : ℚ) (⟨2332443,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12619_0_0v (fun _ => activeSpan142) n12619_0_0t6
private theorem n12619_0_0j7 : SpanFeatureComponent (atomOwner ⟨12619,by decide⟩) 142 (⟨503781067,707788800,by decide,by decide⟩ : ℚ) (⟨2332443,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12619_0_0v (by simp) n12619_0_0t7
private theorem n12619_0_0j8 : SpanFeatureComponent (atomOwner ⟨12619,by decide⟩) 142 (⟨503781067,707788800,by decide,by decide⟩ : ℚ) (⟨2332443,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12619_0_0v (by simp) n12619_0_0t8
private theorem n12619_0_0j9 : SpanFeatureComponent (atomOwner ⟨12619,by decide⟩) 142 (⟨503781067,707788800,by decide,by decide⟩ : ℚ) (⟨2332443,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12619_0_0v (by simp) n12619_0_0t9
private theorem n12619_0_0j4 : SpanFeatureComponent (atomOwner ⟨12619,by decide⟩) 142 (⟨503781067,707788800,by decide,by decide⟩ : ℚ) (⟨2332443,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12619_valid endpointValue12620_valid endpointPass12619_4
private theorem n12619_0_0j10 : SpanFeatureComponent (atomOwner ⟨12619,by decide⟩) 142 (⟨503781067,707788800,by decide,by decide⟩ : ℚ) (⟨2332443,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12619_valid endpointValue12620_valid endpointPass12619_10
theorem atomReplay12619 : Numerics.SpanFeatureBounds (atomOwner ⟨12619,by decide⟩) (atomSpan ⟨12619,by decide⟩) (atomLeft ⟨12619,by decide⟩) (atomRight ⟨12619,by decide⟩) := by
  have hs : atomSpan ⟨12619,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12619,by decide⟩ = (⟨503781067,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12619,by decide⟩ = (⟨2332443,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12619_0_0j0
  · exact n12619_0_0j1
  · exact n12619_0_0j2
  · exact n12619_0_0j3
  · exact n12619_0_0j4
  · exact n12619_0_0j5
  · exact n12619_0_0j6
  · exact n12619_0_0j7
  · exact n12619_0_0j8
  · exact n12619_0_0j9
  · exact n12619_0_0j10
private theorem n12620_0_0j0 : SpanFeatureComponent (atomOwner ⟨12620,by decide⟩) 142 (⟨2332443,3276800,by decide,by decide⟩ : ℚ) (⟨503834417,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12620_0_0v (by simp) n12620_0_0t0
private theorem n12620_0_0j1 : SpanFeatureComponent (atomOwner ⟨12620,by decide⟩) 142 (⟨2332443,3276800,by decide,by decide⟩ : ℚ) (⟨503834417,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12620_0_0v (by simp) n12620_0_0t1
private theorem n12620_0_0j2 : SpanFeatureComponent (atomOwner ⟨12620,by decide⟩) 142 (⟨2332443,3276800,by decide,by decide⟩ : ℚ) (⟨503834417,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12620_0_0v (by simp) n12620_0_0t2
private theorem n12620_0_0j3 : SpanFeatureComponent (atomOwner ⟨12620,by decide⟩) 142 (⟨2332443,3276800,by decide,by decide⟩ : ℚ) (⟨503834417,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12620_0_0v (by simp) n12620_0_0t3
private theorem n12620_0_0j5 : SpanFeatureComponent (atomOwner ⟨12620,by decide⟩) 142 (⟨2332443,3276800,by decide,by decide⟩ : ℚ) (⟨503834417,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12620_0_0v (by simp) n12620_0_0t5
private theorem n12620_0_0j6 : SpanFeatureComponent (atomOwner ⟨12620,by decide⟩) 142 (⟨2332443,3276800,by decide,by decide⟩ : ℚ) (⟨503834417,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12620_0_0v (fun _ => activeSpan142) n12620_0_0t6
private theorem n12620_0_0j7 : SpanFeatureComponent (atomOwner ⟨12620,by decide⟩) 142 (⟨2332443,3276800,by decide,by decide⟩ : ℚ) (⟨503834417,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12620_0_0v (by simp) n12620_0_0t7
private theorem n12620_0_0j8 : SpanFeatureComponent (atomOwner ⟨12620,by decide⟩) 142 (⟨2332443,3276800,by decide,by decide⟩ : ℚ) (⟨503834417,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12620_0_0v (by simp) n12620_0_0t8
private theorem n12620_0_0j9 : SpanFeatureComponent (atomOwner ⟨12620,by decide⟩) 142 (⟨2332443,3276800,by decide,by decide⟩ : ℚ) (⟨503834417,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12620_0_0v (by simp) n12620_0_0t9
private theorem n12620_0_0j4 : SpanFeatureComponent (atomOwner ⟨12620,by decide⟩) 142 (⟨2332443,3276800,by decide,by decide⟩ : ℚ) (⟨503834417,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12620_valid endpointValue12621_valid endpointPass12620_4
private theorem n12620_0_0j10 : SpanFeatureComponent (atomOwner ⟨12620,by decide⟩) 142 (⟨2332443,3276800,by decide,by decide⟩ : ℚ) (⟨503834417,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12620_valid endpointValue12621_valid endpointPass12620_10
theorem atomReplay12620 : Numerics.SpanFeatureBounds (atomOwner ⟨12620,by decide⟩) (atomSpan ⟨12620,by decide⟩) (atomLeft ⟨12620,by decide⟩) (atomRight ⟨12620,by decide⟩) := by
  have hs : atomSpan ⟨12620,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12620,by decide⟩ = (⟨2332443,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12620,by decide⟩ = (⟨503834417,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12620_0_0j0
  · exact n12620_0_0j1
  · exact n12620_0_0j2
  · exact n12620_0_0j3
  · exact n12620_0_0j4
  · exact n12620_0_0j5
  · exact n12620_0_0j6
  · exact n12620_0_0j7
  · exact n12620_0_0j8
  · exact n12620_0_0j9
  · exact n12620_0_0j10
private theorem n12621_0_0j0 : SpanFeatureComponent (atomOwner ⟨12621,by decide⟩) 142 (⟨503834417,707788800,by decide,by decide⟩ : ℚ) (⟨123013,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12621_0_0v (by simp) n12621_0_0t0
private theorem n12621_0_0j1 : SpanFeatureComponent (atomOwner ⟨12621,by decide⟩) 142 (⟨503834417,707788800,by decide,by decide⟩ : ℚ) (⟨123013,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12621_0_0v (by simp) n12621_0_0t1
private theorem n12621_0_0j2 : SpanFeatureComponent (atomOwner ⟨12621,by decide⟩) 142 (⟨503834417,707788800,by decide,by decide⟩ : ℚ) (⟨123013,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12621_0_0v (by simp) n12621_0_0t2
private theorem n12621_0_0j3 : SpanFeatureComponent (atomOwner ⟨12621,by decide⟩) 142 (⟨503834417,707788800,by decide,by decide⟩ : ℚ) (⟨123013,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12621_0_0v (by simp) n12621_0_0t3
private theorem n12621_0_0j5 : SpanFeatureComponent (atomOwner ⟨12621,by decide⟩) 142 (⟨503834417,707788800,by decide,by decide⟩ : ℚ) (⟨123013,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12621_0_0v (by simp) n12621_0_0t5
private theorem n12621_0_0j6 : SpanFeatureComponent (atomOwner ⟨12621,by decide⟩) 142 (⟨503834417,707788800,by decide,by decide⟩ : ℚ) (⟨123013,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12621_0_0v (fun _ => activeSpan142) n12621_0_0t6
private theorem n12621_0_0j7 : SpanFeatureComponent (atomOwner ⟨12621,by decide⟩) 142 (⟨503834417,707788800,by decide,by decide⟩ : ℚ) (⟨123013,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12621_0_0v (by simp) n12621_0_0t7
private theorem n12621_0_0j8 : SpanFeatureComponent (atomOwner ⟨12621,by decide⟩) 142 (⟨503834417,707788800,by decide,by decide⟩ : ℚ) (⟨123013,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12621_0_0v (by simp) n12621_0_0t8
private theorem n12621_0_0j9 : SpanFeatureComponent (atomOwner ⟨12621,by decide⟩) 142 (⟨503834417,707788800,by decide,by decide⟩ : ℚ) (⟨123013,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12621_0_0v (by simp) n12621_0_0t9
private theorem n12621_0_0j4 : SpanFeatureComponent (atomOwner ⟨12621,by decide⟩) 142 (⟨503834417,707788800,by decide,by decide⟩ : ℚ) (⟨123013,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12621_valid endpointValue12622_valid endpointPass12621_4
private theorem n12621_0_0j10 : SpanFeatureComponent (atomOwner ⟨12621,by decide⟩) 142 (⟨503834417,707788800,by decide,by decide⟩ : ℚ) (⟨123013,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12621_valid endpointValue12622_valid endpointPass12621_10
theorem atomReplay12621 : Numerics.SpanFeatureBounds (atomOwner ⟨12621,by decide⟩) (atomSpan ⟨12621,by decide⟩) (atomLeft ⟨12621,by decide⟩) (atomRight ⟨12621,by decide⟩) := by
  have hs : atomSpan ⟨12621,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12621,by decide⟩ = (⟨503834417,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12621,by decide⟩ = (⟨123013,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12621_0_0j0
  · exact n12621_0_0j1
  · exact n12621_0_0j2
  · exact n12621_0_0j3
  · exact n12621_0_0j4
  · exact n12621_0_0j5
  · exact n12621_0_0j6
  · exact n12621_0_0j7
  · exact n12621_0_0j8
  · exact n12621_0_0j9
  · exact n12621_0_0j10
private theorem n12622_0_0j0 : SpanFeatureComponent (atomOwner ⟨12622,by decide⟩) 142 (⟨123013,172800,by decide,by decide⟩ : ℚ) (⟨746501,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12622_0_0v (by simp) n12622_0_0t0
private theorem n12622_0_0j1 : SpanFeatureComponent (atomOwner ⟨12622,by decide⟩) 142 (⟨123013,172800,by decide,by decide⟩ : ℚ) (⟨746501,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12622_0_0v (by simp) n12622_0_0t1
private theorem n12622_0_0j2 : SpanFeatureComponent (atomOwner ⟨12622,by decide⟩) 142 (⟨123013,172800,by decide,by decide⟩ : ℚ) (⟨746501,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12622_0_0v (by simp) n12622_0_0t2
private theorem n12622_0_0j3 : SpanFeatureComponent (atomOwner ⟨12622,by decide⟩) 142 (⟨123013,172800,by decide,by decide⟩ : ℚ) (⟨746501,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12622_0_0v (by simp) n12622_0_0t3
private theorem n12622_0_0j5 : SpanFeatureComponent (atomOwner ⟨12622,by decide⟩) 142 (⟨123013,172800,by decide,by decide⟩ : ℚ) (⟨746501,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12622_0_0v (by simp) n12622_0_0t5
private theorem n12622_0_0j6 : SpanFeatureComponent (atomOwner ⟨12622,by decide⟩) 142 (⟨123013,172800,by decide,by decide⟩ : ℚ) (⟨746501,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12622_0_0v (fun _ => activeSpan142) n12622_0_0t6
private theorem n12622_0_0j7 : SpanFeatureComponent (atomOwner ⟨12622,by decide⟩) 142 (⟨123013,172800,by decide,by decide⟩ : ℚ) (⟨746501,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12622_0_0v (by simp) n12622_0_0t7
private theorem n12622_0_0j8 : SpanFeatureComponent (atomOwner ⟨12622,by decide⟩) 142 (⟨123013,172800,by decide,by decide⟩ : ℚ) (⟨746501,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12622_0_0v (by simp) n12622_0_0t8
private theorem n12622_0_0j9 : SpanFeatureComponent (atomOwner ⟨12622,by decide⟩) 142 (⟨123013,172800,by decide,by decide⟩ : ℚ) (⟨746501,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12622_0_0v (by simp) n12622_0_0t9
private theorem n12622_0_0j4 : SpanFeatureComponent (atomOwner ⟨12622,by decide⟩) 142 (⟨123013,172800,by decide,by decide⟩ : ℚ) (⟨746501,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12622_valid endpointValue12623_valid endpointPass12622_4
private theorem n12622_0_0j10 : SpanFeatureComponent (atomOwner ⟨12622,by decide⟩) 142 (⟨123013,172800,by decide,by decide⟩ : ℚ) (⟨746501,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12622_valid endpointValue12623_valid endpointPass12622_10
theorem atomReplay12622 : Numerics.SpanFeatureBounds (atomOwner ⟨12622,by decide⟩) (atomSpan ⟨12622,by decide⟩) (atomLeft ⟨12622,by decide⟩) (atomRight ⟨12622,by decide⟩) := by
  have hs : atomSpan ⟨12622,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12622,by decide⟩ = (⟨123013,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12622,by decide⟩ = (⟨746501,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12622_0_0j0
  · exact n12622_0_0j1
  · exact n12622_0_0j2
  · exact n12622_0_0j3
  · exact n12622_0_0j4
  · exact n12622_0_0j5
  · exact n12622_0_0j6
  · exact n12622_0_0j7
  · exact n12622_0_0j8
  · exact n12622_0_0j9
  · exact n12622_0_0j10
private theorem n12623_0_0j0 : SpanFeatureComponent (atomOwner ⟨12623,by decide⟩) 142 (⟨746501,1048576,by decide,by decide⟩ : ℚ) (⟨62989399,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12623_0_0v (by simp) n12623_0_0t0
private theorem n12623_0_0j1 : SpanFeatureComponent (atomOwner ⟨12623,by decide⟩) 142 (⟨746501,1048576,by decide,by decide⟩ : ℚ) (⟨62989399,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12623_0_0v (by simp) n12623_0_0t1
private theorem n12623_0_0j2 : SpanFeatureComponent (atomOwner ⟨12623,by decide⟩) 142 (⟨746501,1048576,by decide,by decide⟩ : ℚ) (⟨62989399,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12623_0_0v (by simp) n12623_0_0t2
private theorem n12623_0_0j3 : SpanFeatureComponent (atomOwner ⟨12623,by decide⟩) 142 (⟨746501,1048576,by decide,by decide⟩ : ℚ) (⟨62989399,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12623_0_0v (by simp) n12623_0_0t3
private theorem n12623_0_0j5 : SpanFeatureComponent (atomOwner ⟨12623,by decide⟩) 142 (⟨746501,1048576,by decide,by decide⟩ : ℚ) (⟨62989399,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12623_0_0v (by simp) n12623_0_0t5
private theorem n12623_0_0j6 : SpanFeatureComponent (atomOwner ⟨12623,by decide⟩) 142 (⟨746501,1048576,by decide,by decide⟩ : ℚ) (⟨62989399,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12623_0_0v (fun _ => activeSpan142) n12623_0_0t6
private theorem n12623_0_0j7 : SpanFeatureComponent (atomOwner ⟨12623,by decide⟩) 142 (⟨746501,1048576,by decide,by decide⟩ : ℚ) (⟨62989399,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12623_0_0v (by simp) n12623_0_0t7
private theorem n12623_0_0j8 : SpanFeatureComponent (atomOwner ⟨12623,by decide⟩) 142 (⟨746501,1048576,by decide,by decide⟩ : ℚ) (⟨62989399,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12623_0_0v (by simp) n12623_0_0t8
private theorem n12623_0_0j9 : SpanFeatureComponent (atomOwner ⟨12623,by decide⟩) 142 (⟨746501,1048576,by decide,by decide⟩ : ℚ) (⟨62989399,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12623_0_0v (by simp) n12623_0_0t9
private theorem n12623_0_0j4 : SpanFeatureComponent (atomOwner ⟨12623,by decide⟩) 142 (⟨746501,1048576,by decide,by decide⟩ : ℚ) (⟨62989399,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12623_valid endpointValue12624_valid endpointPass12623_4
private theorem n12623_0_0j10 : SpanFeatureComponent (atomOwner ⟨12623,by decide⟩) 142 (⟨746501,1048576,by decide,by decide⟩ : ℚ) (⟨62989399,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12623_valid endpointValue12624_valid endpointPass12623_10
theorem atomReplay12623 : Numerics.SpanFeatureBounds (atomOwner ⟨12623,by decide⟩) (atomSpan ⟨12623,by decide⟩) (atomLeft ⟨12623,by decide⟩) (atomRight ⟨12623,by decide⟩) := by
  have hs : atomSpan ⟨12623,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12623,by decide⟩ = (⟨746501,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12623,by decide⟩ = (⟨62989399,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12623_0_0j0
  · exact n12623_0_0j1
  · exact n12623_0_0j2
  · exact n12623_0_0j3
  · exact n12623_0_0j4
  · exact n12623_0_0j5
  · exact n12623_0_0j6
  · exact n12623_0_0j7
  · exact n12623_0_0j8
  · exact n12623_0_0j9
  · exact n12623_0_0j10
private theorem n12624_0_0j0 : SpanFeatureComponent (atomOwner ⟨12624,by decide⟩) 142 (⟨62989399,88473600,by decide,by decide⟩ : ℚ) (⟨503942293,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12624_0_0v (by simp) n12624_0_0t0
private theorem n12624_0_0j1 : SpanFeatureComponent (atomOwner ⟨12624,by decide⟩) 142 (⟨62989399,88473600,by decide,by decide⟩ : ℚ) (⟨503942293,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12624_0_0v (by simp) n12624_0_0t1
private theorem n12624_0_0j2 : SpanFeatureComponent (atomOwner ⟨12624,by decide⟩) 142 (⟨62989399,88473600,by decide,by decide⟩ : ℚ) (⟨503942293,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12624_0_0v (by simp) n12624_0_0t2
private theorem n12624_0_0j3 : SpanFeatureComponent (atomOwner ⟨12624,by decide⟩) 142 (⟨62989399,88473600,by decide,by decide⟩ : ℚ) (⟨503942293,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12624_0_0v (by simp) n12624_0_0t3
private theorem n12624_0_0j5 : SpanFeatureComponent (atomOwner ⟨12624,by decide⟩) 142 (⟨62989399,88473600,by decide,by decide⟩ : ℚ) (⟨503942293,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12624_0_0v (by simp) n12624_0_0t5
private theorem n12624_0_0j6 : SpanFeatureComponent (atomOwner ⟨12624,by decide⟩) 142 (⟨62989399,88473600,by decide,by decide⟩ : ℚ) (⟨503942293,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12624_0_0v (fun _ => activeSpan142) n12624_0_0t6
private theorem n12624_0_0j7 : SpanFeatureComponent (atomOwner ⟨12624,by decide⟩) 142 (⟨62989399,88473600,by decide,by decide⟩ : ℚ) (⟨503942293,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12624_0_0v (by simp) n12624_0_0t7
private theorem n12624_0_0j8 : SpanFeatureComponent (atomOwner ⟨12624,by decide⟩) 142 (⟨62989399,88473600,by decide,by decide⟩ : ℚ) (⟨503942293,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12624_0_0v (by simp) n12624_0_0t8
private theorem n12624_0_0j9 : SpanFeatureComponent (atomOwner ⟨12624,by decide⟩) 142 (⟨62989399,88473600,by decide,by decide⟩ : ℚ) (⟨503942293,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12624_0_0v (by simp) n12624_0_0t9
private theorem n12624_0_0j4 : SpanFeatureComponent (atomOwner ⟨12624,by decide⟩) 142 (⟨62989399,88473600,by decide,by decide⟩ : ℚ) (⟨503942293,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12624_valid endpointValue12625_valid endpointPass12624_4
private theorem n12624_0_0j10 : SpanFeatureComponent (atomOwner ⟨12624,by decide⟩) 142 (⟨62989399,88473600,by decide,by decide⟩ : ℚ) (⟨503942293,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12624_valid endpointValue12625_valid endpointPass12624_10
theorem atomReplay12624 : Numerics.SpanFeatureBounds (atomOwner ⟨12624,by decide⟩) (atomSpan ⟨12624,by decide⟩) (atomLeft ⟨12624,by decide⟩) (atomRight ⟨12624,by decide⟩) := by
  have hs : atomSpan ⟨12624,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12624,by decide⟩ = (⟨62989399,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12624,by decide⟩ = (⟨503942293,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12624_0_0j0
  · exact n12624_0_0j1
  · exact n12624_0_0j2
  · exact n12624_0_0j3
  · exact n12624_0_0j4
  · exact n12624_0_0j5
  · exact n12624_0_0j6
  · exact n12624_0_0j7
  · exact n12624_0_0j8
  · exact n12624_0_0j9
  · exact n12624_0_0j10
private theorem n12625_0_0j0 : SpanFeatureComponent (atomOwner ⟨12625,by decide⟩) 142 (⟨503942293,707788800,by decide,by decide⟩ : ℚ) (⟨291649,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12625_0_0v (by simp) n12625_0_0t0
private theorem n12625_0_0j1 : SpanFeatureComponent (atomOwner ⟨12625,by decide⟩) 142 (⟨503942293,707788800,by decide,by decide⟩ : ℚ) (⟨291649,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12625_0_0v (by simp) n12625_0_0t1
private theorem n12625_0_0j2 : SpanFeatureComponent (atomOwner ⟨12625,by decide⟩) 142 (⟨503942293,707788800,by decide,by decide⟩ : ℚ) (⟨291649,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12625_0_0v (by simp) n12625_0_0t2
private theorem n12625_0_0j3 : SpanFeatureComponent (atomOwner ⟨12625,by decide⟩) 142 (⟨503942293,707788800,by decide,by decide⟩ : ℚ) (⟨291649,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12625_0_0v (by simp) n12625_0_0t3
private theorem n12625_0_0j5 : SpanFeatureComponent (atomOwner ⟨12625,by decide⟩) 142 (⟨503942293,707788800,by decide,by decide⟩ : ℚ) (⟨291649,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12625_0_0v (by simp) n12625_0_0t5
private theorem n12625_0_0j6 : SpanFeatureComponent (atomOwner ⟨12625,by decide⟩) 142 (⟨503942293,707788800,by decide,by decide⟩ : ℚ) (⟨291649,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12625_0_0v (fun _ => activeSpan142) n12625_0_0t6
private theorem n12625_0_0j7 : SpanFeatureComponent (atomOwner ⟨12625,by decide⟩) 142 (⟨503942293,707788800,by decide,by decide⟩ : ℚ) (⟨291649,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12625_0_0v (by simp) n12625_0_0t7
private theorem n12625_0_0j8 : SpanFeatureComponent (atomOwner ⟨12625,by decide⟩) 142 (⟨503942293,707788800,by decide,by decide⟩ : ℚ) (⟨291649,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12625_0_0v (by simp) n12625_0_0t8
private theorem n12625_0_0j9 : SpanFeatureComponent (atomOwner ⟨12625,by decide⟩) 142 (⟨503942293,707788800,by decide,by decide⟩ : ℚ) (⟨291649,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12625_0_0v (by simp) n12625_0_0t9
private theorem n12625_0_0j4 : SpanFeatureComponent (atomOwner ⟨12625,by decide⟩) 142 (⟨503942293,707788800,by decide,by decide⟩ : ℚ) (⟨291649,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12625_valid endpointValue12626_valid endpointPass12625_4
private theorem n12625_0_0j10 : SpanFeatureComponent (atomOwner ⟨12625,by decide⟩) 142 (⟨503942293,707788800,by decide,by decide⟩ : ℚ) (⟨291649,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12625_valid endpointValue12626_valid endpointPass12625_10
theorem atomReplay12625 : Numerics.SpanFeatureBounds (atomOwner ⟨12625,by decide⟩) (atomSpan ⟨12625,by decide⟩) (atomLeft ⟨12625,by decide⟩) (atomRight ⟨12625,by decide⟩) := by
  have hs : atomSpan ⟨12625,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12625,by decide⟩ = (⟨503942293,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12625,by decide⟩ = (⟨291649,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12625_0_0j0
  · exact n12625_0_0j1
  · exact n12625_0_0j2
  · exact n12625_0_0j3
  · exact n12625_0_0j4
  · exact n12625_0_0j5
  · exact n12625_0_0j6
  · exact n12625_0_0j7
  · exact n12625_0_0j8
  · exact n12625_0_0j9
  · exact n12625_0_0j10
private theorem n12626_0_0j0 : SpanFeatureComponent (atomOwner ⟨12626,by decide⟩) 142 (⟨291649,409600,by decide,by decide⟩ : ℚ) (⟨503996723,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12626_0_0v (by simp) n12626_0_0t0
private theorem n12626_0_0j1 : SpanFeatureComponent (atomOwner ⟨12626,by decide⟩) 142 (⟨291649,409600,by decide,by decide⟩ : ℚ) (⟨503996723,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12626_0_0v (by simp) n12626_0_0t1
private theorem n12626_0_0j2 : SpanFeatureComponent (atomOwner ⟨12626,by decide⟩) 142 (⟨291649,409600,by decide,by decide⟩ : ℚ) (⟨503996723,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12626_0_0v (by simp) n12626_0_0t2
private theorem n12626_0_0j3 : SpanFeatureComponent (atomOwner ⟨12626,by decide⟩) 142 (⟨291649,409600,by decide,by decide⟩ : ℚ) (⟨503996723,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12626_0_0v (by simp) n12626_0_0t3
private theorem n12626_0_0j5 : SpanFeatureComponent (atomOwner ⟨12626,by decide⟩) 142 (⟨291649,409600,by decide,by decide⟩ : ℚ) (⟨503996723,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12626_0_0v (by simp) n12626_0_0t5
private theorem n12626_0_0j6 : SpanFeatureComponent (atomOwner ⟨12626,by decide⟩) 142 (⟨291649,409600,by decide,by decide⟩ : ℚ) (⟨503996723,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12626_0_0v (fun _ => activeSpan142) n12626_0_0t6
private theorem n12626_0_0j7 : SpanFeatureComponent (atomOwner ⟨12626,by decide⟩) 142 (⟨291649,409600,by decide,by decide⟩ : ℚ) (⟨503996723,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12626_0_0v (by simp) n12626_0_0t7
private theorem n12626_0_0j8 : SpanFeatureComponent (atomOwner ⟨12626,by decide⟩) 142 (⟨291649,409600,by decide,by decide⟩ : ℚ) (⟨503996723,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12626_0_0v (by simp) n12626_0_0t8
private theorem n12626_0_0j9 : SpanFeatureComponent (atomOwner ⟨12626,by decide⟩) 142 (⟨291649,409600,by decide,by decide⟩ : ℚ) (⟨503996723,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12626_0_0v (by simp) n12626_0_0t9
private theorem n12626_0_0j4 : SpanFeatureComponent (atomOwner ⟨12626,by decide⟩) 142 (⟨291649,409600,by decide,by decide⟩ : ℚ) (⟨503996723,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12626_valid endpointValue12627_valid endpointPass12626_4
private theorem n12626_0_0j10 : SpanFeatureComponent (atomOwner ⟨12626,by decide⟩) 142 (⟨291649,409600,by decide,by decide⟩ : ℚ) (⟨503996723,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12626_valid endpointValue12627_valid endpointPass12626_10
theorem atomReplay12626 : Numerics.SpanFeatureBounds (atomOwner ⟨12626,by decide⟩) (atomSpan ⟨12626,by decide⟩) (atomLeft ⟨12626,by decide⟩) (atomRight ⟨12626,by decide⟩) := by
  have hs : atomSpan ⟨12626,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12626,by decide⟩ = (⟨291649,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12626,by decide⟩ = (⟨503996723,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12626_0_0j0
  · exact n12626_0_0j1
  · exact n12626_0_0j2
  · exact n12626_0_0j3
  · exact n12626_0_0j4
  · exact n12626_0_0j5
  · exact n12626_0_0j6
  · exact n12626_0_0j7
  · exact n12626_0_0j8
  · exact n12626_0_0j9
  · exact n12626_0_0j10
private theorem n12627_0_0j0 : SpanFeatureComponent (atomOwner ⟨12627,by decide⟩) 142 (⟨503996723,707788800,by decide,by decide⟩ : ℚ) (⟨12600601,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12627_0_0v (by simp) n12627_0_0t0
private theorem n12627_0_0j1 : SpanFeatureComponent (atomOwner ⟨12627,by decide⟩) 142 (⟨503996723,707788800,by decide,by decide⟩ : ℚ) (⟨12600601,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12627_0_0v (by simp) n12627_0_0t1
private theorem n12627_0_0j2 : SpanFeatureComponent (atomOwner ⟨12627,by decide⟩) 142 (⟨503996723,707788800,by decide,by decide⟩ : ℚ) (⟨12600601,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12627_0_0v (by simp) n12627_0_0t2
private theorem n12627_0_0j3 : SpanFeatureComponent (atomOwner ⟨12627,by decide⟩) 142 (⟨503996723,707788800,by decide,by decide⟩ : ℚ) (⟨12600601,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12627_0_0v (by simp) n12627_0_0t3
private theorem n12627_0_0j5 : SpanFeatureComponent (atomOwner ⟨12627,by decide⟩) 142 (⟨503996723,707788800,by decide,by decide⟩ : ℚ) (⟨12600601,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12627_0_0v (by simp) n12627_0_0t5
private theorem n12627_0_0j6 : SpanFeatureComponent (atomOwner ⟨12627,by decide⟩) 142 (⟨503996723,707788800,by decide,by decide⟩ : ℚ) (⟨12600601,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12627_0_0v (fun _ => activeSpan142) n12627_0_0t6
private theorem n12627_0_0j7 : SpanFeatureComponent (atomOwner ⟨12627,by decide⟩) 142 (⟨503996723,707788800,by decide,by decide⟩ : ℚ) (⟨12600601,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12627_0_0v (by simp) n12627_0_0t7
private theorem n12627_0_0j8 : SpanFeatureComponent (atomOwner ⟨12627,by decide⟩) 142 (⟨503996723,707788800,by decide,by decide⟩ : ℚ) (⟨12600601,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12627_0_0v (by simp) n12627_0_0t8
private theorem n12627_0_0j9 : SpanFeatureComponent (atomOwner ⟨12627,by decide⟩) 142 (⟨503996723,707788800,by decide,by decide⟩ : ℚ) (⟨12600601,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12627_0_0v (by simp) n12627_0_0t9
private theorem n12627_0_0j4 : SpanFeatureComponent (atomOwner ⟨12627,by decide⟩) 142 (⟨503996723,707788800,by decide,by decide⟩ : ℚ) (⟨12600601,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12627_valid endpointValue12628_valid endpointPass12627_4
private theorem n12627_0_0j10 : SpanFeatureComponent (atomOwner ⟨12627,by decide⟩) 142 (⟨503996723,707788800,by decide,by decide⟩ : ℚ) (⟨12600601,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12627_valid endpointValue12628_valid endpointPass12627_10
theorem atomReplay12627 : Numerics.SpanFeatureBounds (atomOwner ⟨12627,by decide⟩) (atomSpan ⟨12627,by decide⟩) (atomLeft ⟨12627,by decide⟩) (atomRight ⟨12627,by decide⟩) := by
  have hs : atomSpan ⟨12627,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12627,by decide⟩ = (⟨503996723,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12627,by decide⟩ = (⟨12600601,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12627_0_0j0
  · exact n12627_0_0j1
  · exact n12627_0_0j2
  · exact n12627_0_0j3
  · exact n12627_0_0j4
  · exact n12627_0_0j5
  · exact n12627_0_0j6
  · exact n12627_0_0j7
  · exact n12627_0_0j8
  · exact n12627_0_0j9
  · exact n12627_0_0j10
private theorem n12628_0_0j0 : SpanFeatureComponent (atomOwner ⟨12628,by decide⟩) 142 (⟨12600601,17694720,by decide,by decide⟩ : ℚ) (⟨18668571,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12628_0_0v (by simp) n12628_0_0t0
private theorem n12628_0_0j1 : SpanFeatureComponent (atomOwner ⟨12628,by decide⟩) 142 (⟨12600601,17694720,by decide,by decide⟩ : ℚ) (⟨18668571,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12628_0_0v (by simp) n12628_0_0t1
private theorem n12628_0_0j2 : SpanFeatureComponent (atomOwner ⟨12628,by decide⟩) 142 (⟨12600601,17694720,by decide,by decide⟩ : ℚ) (⟨18668571,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12628_0_0v (by simp) n12628_0_0t2
private theorem n12628_0_0j3 : SpanFeatureComponent (atomOwner ⟨12628,by decide⟩) 142 (⟨12600601,17694720,by decide,by decide⟩ : ℚ) (⟨18668571,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12628_0_0v (by simp) n12628_0_0t3
private theorem n12628_0_0j5 : SpanFeatureComponent (atomOwner ⟨12628,by decide⟩) 142 (⟨12600601,17694720,by decide,by decide⟩ : ℚ) (⟨18668571,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12628_0_0v (by simp) n12628_0_0t5
private theorem n12628_0_0j6 : SpanFeatureComponent (atomOwner ⟨12628,by decide⟩) 142 (⟨12600601,17694720,by decide,by decide⟩ : ℚ) (⟨18668571,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12628_0_0v (fun _ => activeSpan142) n12628_0_0t6
private theorem n12628_0_0j7 : SpanFeatureComponent (atomOwner ⟨12628,by decide⟩) 142 (⟨12600601,17694720,by decide,by decide⟩ : ℚ) (⟨18668571,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12628_0_0v (by simp) n12628_0_0t7
private theorem n12628_0_0j8 : SpanFeatureComponent (atomOwner ⟨12628,by decide⟩) 142 (⟨12600601,17694720,by decide,by decide⟩ : ℚ) (⟨18668571,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12628_0_0v (by simp) n12628_0_0t8
private theorem n12628_0_0j9 : SpanFeatureComponent (atomOwner ⟨12628,by decide⟩) 142 (⟨12600601,17694720,by decide,by decide⟩ : ℚ) (⟨18668571,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12628_0_0v (by simp) n12628_0_0t9
private theorem n12628_0_0j4 : SpanFeatureComponent (atomOwner ⟨12628,by decide⟩) 142 (⟨12600601,17694720,by decide,by decide⟩ : ℚ) (⟨18668571,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12628_valid endpointValue12629_valid endpointPass12628_4
private theorem n12628_0_0j10 : SpanFeatureComponent (atomOwner ⟨12628,by decide⟩) 142 (⟨12600601,17694720,by decide,by decide⟩ : ℚ) (⟨18668571,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12628_valid endpointValue12629_valid endpointPass12628_10
theorem atomReplay12628 : Numerics.SpanFeatureBounds (atomOwner ⟨12628,by decide⟩) (atomSpan ⟨12628,by decide⟩) (atomLeft ⟨12628,by decide⟩) (atomRight ⟨12628,by decide⟩) := by
  have hs : atomSpan ⟨12628,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12628,by decide⟩ = (⟨12600601,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12628,by decide⟩ = (⟨18668571,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12628_0_0j0
  · exact n12628_0_0j1
  · exact n12628_0_0j2
  · exact n12628_0_0j3
  · exact n12628_0_0j4
  · exact n12628_0_0j5
  · exact n12628_0_0j6
  · exact n12628_0_0j7
  · exact n12628_0_0j8
  · exact n12628_0_0j9
  · exact n12628_0_0j10
private theorem n12629_0_0j0 : SpanFeatureComponent (atomOwner ⟨12629,by decide⟩) 142 (⟨18668571,26214400,by decide,by decide⟩ : ℚ) (⟨984529,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12629_0_0v (by simp) n12629_0_0t0
private theorem n12629_0_0j1 : SpanFeatureComponent (atomOwner ⟨12629,by decide⟩) 142 (⟨18668571,26214400,by decide,by decide⟩ : ℚ) (⟨984529,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12629_0_0v (by simp) n12629_0_0t1
private theorem n12629_0_0j2 : SpanFeatureComponent (atomOwner ⟨12629,by decide⟩) 142 (⟨18668571,26214400,by decide,by decide⟩ : ℚ) (⟨984529,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12629_0_0v (by simp) n12629_0_0t2
private theorem n12629_0_0j3 : SpanFeatureComponent (atomOwner ⟨12629,by decide⟩) 142 (⟨18668571,26214400,by decide,by decide⟩ : ℚ) (⟨984529,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12629_0_0v (by simp) n12629_0_0t3
private theorem n12629_0_0j5 : SpanFeatureComponent (atomOwner ⟨12629,by decide⟩) 142 (⟨18668571,26214400,by decide,by decide⟩ : ℚ) (⟨984529,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12629_0_0v (by simp) n12629_0_0t5
private theorem n12629_0_0j6 : SpanFeatureComponent (atomOwner ⟨12629,by decide⟩) 142 (⟨18668571,26214400,by decide,by decide⟩ : ℚ) (⟨984529,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12629_0_0v (fun _ => activeSpan142) n12629_0_0t6
private theorem n12629_0_0j7 : SpanFeatureComponent (atomOwner ⟨12629,by decide⟩) 142 (⟨18668571,26214400,by decide,by decide⟩ : ℚ) (⟨984529,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12629_0_0v (by simp) n12629_0_0t7
private theorem n12629_0_0j8 : SpanFeatureComponent (atomOwner ⟨12629,by decide⟩) 142 (⟨18668571,26214400,by decide,by decide⟩ : ℚ) (⟨984529,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12629_0_0v (by simp) n12629_0_0t8
private theorem n12629_0_0j9 : SpanFeatureComponent (atomOwner ⟨12629,by decide⟩) 142 (⟨18668571,26214400,by decide,by decide⟩ : ℚ) (⟨984529,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12629_0_0v (by simp) n12629_0_0t9
private theorem n12629_0_0j4 : SpanFeatureComponent (atomOwner ⟨12629,by decide⟩) 142 (⟨18668571,26214400,by decide,by decide⟩ : ℚ) (⟨984529,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12629_valid endpointValue12630_valid endpointPass12629_4
private theorem n12629_0_0j10 : SpanFeatureComponent (atomOwner ⟨12629,by decide⟩) 142 (⟨18668571,26214400,by decide,by decide⟩ : ℚ) (⟨984529,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12629_valid endpointValue12630_valid endpointPass12629_10
theorem atomReplay12629 : Numerics.SpanFeatureBounds (atomOwner ⟨12629,by decide⟩) (atomSpan ⟨12629,by decide⟩) (atomLeft ⟨12629,by decide⟩) (atomRight ⟨12629,by decide⟩) := by
  have hs : atomSpan ⟨12629,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12629,by decide⟩ = (⟨18668571,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12629,by decide⟩ = (⟨984529,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12629_0_0j0
  · exact n12629_0_0j1
  · exact n12629_0_0j2
  · exact n12629_0_0j3
  · exact n12629_0_0j4
  · exact n12629_0_0j5
  · exact n12629_0_0j6
  · exact n12629_0_0j7
  · exact n12629_0_0j8
  · exact n12629_0_0j9
  · exact n12629_0_0j10
private theorem n12630_0_0j0 : SpanFeatureComponent (atomOwner ⟨12630,by decide⟩) 142 (⟨984529,1382400,by decide,by decide⟩ : ℚ) (⟨504106327,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12630_0_0v (by simp) n12630_0_0t0
private theorem n12630_0_0j1 : SpanFeatureComponent (atomOwner ⟨12630,by decide⟩) 142 (⟨984529,1382400,by decide,by decide⟩ : ℚ) (⟨504106327,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12630_0_0v (by simp) n12630_0_0t1
private theorem n12630_0_0j2 : SpanFeatureComponent (atomOwner ⟨12630,by decide⟩) 142 (⟨984529,1382400,by decide,by decide⟩ : ℚ) (⟨504106327,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12630_0_0v (by simp) n12630_0_0t2
private theorem n12630_0_0j3 : SpanFeatureComponent (atomOwner ⟨12630,by decide⟩) 142 (⟨984529,1382400,by decide,by decide⟩ : ℚ) (⟨504106327,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12630_0_0v (by simp) n12630_0_0t3
private theorem n12630_0_0j5 : SpanFeatureComponent (atomOwner ⟨12630,by decide⟩) 142 (⟨984529,1382400,by decide,by decide⟩ : ℚ) (⟨504106327,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12630_0_0v (by simp) n12630_0_0t5
private theorem n12630_0_0j6 : SpanFeatureComponent (atomOwner ⟨12630,by decide⟩) 142 (⟨984529,1382400,by decide,by decide⟩ : ℚ) (⟨504106327,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12630_0_0v (fun _ => activeSpan142) n12630_0_0t6
private theorem n12630_0_0j7 : SpanFeatureComponent (atomOwner ⟨12630,by decide⟩) 142 (⟨984529,1382400,by decide,by decide⟩ : ℚ) (⟨504106327,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12630_0_0v (by simp) n12630_0_0t7
private theorem n12630_0_0j8 : SpanFeatureComponent (atomOwner ⟨12630,by decide⟩) 142 (⟨984529,1382400,by decide,by decide⟩ : ℚ) (⟨504106327,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12630_0_0v (by simp) n12630_0_0t8
private theorem n12630_0_0j9 : SpanFeatureComponent (atomOwner ⟨12630,by decide⟩) 142 (⟨984529,1382400,by decide,by decide⟩ : ℚ) (⟨504106327,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12630_0_0v (by simp) n12630_0_0t9
private theorem n12630_0_0j4 : SpanFeatureComponent (atomOwner ⟨12630,by decide⟩) 142 (⟨984529,1382400,by decide,by decide⟩ : ℚ) (⟨504106327,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12630_valid endpointValue12631_valid endpointPass12630_4
private theorem n12630_0_0j10 : SpanFeatureComponent (atomOwner ⟨12630,by decide⟩) 142 (⟨984529,1382400,by decide,by decide⟩ : ℚ) (⟨504106327,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12630_valid endpointValue12631_valid endpointPass12630_10
theorem atomReplay12630 : Numerics.SpanFeatureBounds (atomOwner ⟨12630,by decide⟩) (atomSpan ⟨12630,by decide⟩) (atomLeft ⟨12630,by decide⟩) (atomRight ⟨12630,by decide⟩) := by
  have hs : atomSpan ⟨12630,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12630,by decide⟩ = (⟨984529,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12630,by decide⟩ = (⟨504106327,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12630_0_0j0
  · exact n12630_0_0j1
  · exact n12630_0_0j2
  · exact n12630_0_0j3
  · exact n12630_0_0j4
  · exact n12630_0_0j5
  · exact n12630_0_0j6
  · exact n12630_0_0j7
  · exact n12630_0_0j8
  · exact n12630_0_0j9
  · exact n12630_0_0j10
private theorem n12631_0_0j0 : SpanFeatureComponent (atomOwner ⟨12631,by decide⟩) 142 (⟨504106327,707788800,by decide,by decide⟩ : ℚ) (⟨2333953,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12631_0_0v (by simp) n12631_0_0t0
private theorem n12631_0_0j1 : SpanFeatureComponent (atomOwner ⟨12631,by decide⟩) 142 (⟨504106327,707788800,by decide,by decide⟩ : ℚ) (⟨2333953,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12631_0_0v (by simp) n12631_0_0t1
private theorem n12631_0_0j2 : SpanFeatureComponent (atomOwner ⟨12631,by decide⟩) 142 (⟨504106327,707788800,by decide,by decide⟩ : ℚ) (⟨2333953,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12631_0_0v (by simp) n12631_0_0t2
private theorem n12631_0_0j3 : SpanFeatureComponent (atomOwner ⟨12631,by decide⟩) 142 (⟨504106327,707788800,by decide,by decide⟩ : ℚ) (⟨2333953,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12631_0_0v (by simp) n12631_0_0t3
private theorem n12631_0_0j5 : SpanFeatureComponent (atomOwner ⟨12631,by decide⟩) 142 (⟨504106327,707788800,by decide,by decide⟩ : ℚ) (⟨2333953,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12631_0_0v (by simp) n12631_0_0t5
private theorem n12631_0_0j6 : SpanFeatureComponent (atomOwner ⟨12631,by decide⟩) 142 (⟨504106327,707788800,by decide,by decide⟩ : ℚ) (⟨2333953,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12631_0_0v (fun _ => activeSpan142) n12631_0_0t6
private theorem n12631_0_0j7 : SpanFeatureComponent (atomOwner ⟨12631,by decide⟩) 142 (⟨504106327,707788800,by decide,by decide⟩ : ℚ) (⟨2333953,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12631_0_0v (by simp) n12631_0_0t7
private theorem n12631_0_0j8 : SpanFeatureComponent (atomOwner ⟨12631,by decide⟩) 142 (⟨504106327,707788800,by decide,by decide⟩ : ℚ) (⟨2333953,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12631_0_0v (by simp) n12631_0_0t8
private theorem n12631_0_0j9 : SpanFeatureComponent (atomOwner ⟨12631,by decide⟩) 142 (⟨504106327,707788800,by decide,by decide⟩ : ℚ) (⟨2333953,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12631_0_0v (by simp) n12631_0_0t9
private theorem n12631_0_0j4 : SpanFeatureComponent (atomOwner ⟨12631,by decide⟩) 142 (⟨504106327,707788800,by decide,by decide⟩ : ℚ) (⟨2333953,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12631_valid endpointValue12632_valid endpointPass12631_4
private theorem n12631_0_0j10 : SpanFeatureComponent (atomOwner ⟨12631,by decide⟩) 142 (⟨504106327,707788800,by decide,by decide⟩ : ℚ) (⟨2333953,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12631_valid endpointValue12632_valid endpointPass12631_10
theorem atomReplay12631 : Numerics.SpanFeatureBounds (atomOwner ⟨12631,by decide⟩) (atomSpan ⟨12631,by decide⟩) (atomLeft ⟨12631,by decide⟩) (atomRight ⟨12631,by decide⟩) := by
  have hs : atomSpan ⟨12631,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12631,by decide⟩ = (⟨504106327,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12631,by decide⟩ = (⟨2333953,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12631_0_0j0
  · exact n12631_0_0j1
  · exact n12631_0_0j2
  · exact n12631_0_0j3
  · exact n12631_0_0j4
  · exact n12631_0_0j5
  · exact n12631_0_0j6
  · exact n12631_0_0j7
  · exact n12631_0_0j8
  · exact n12631_0_0j9
  · exact n12631_0_0j10
private theorem n12632_0_0j0 : SpanFeatureComponent (atomOwner ⟨12632,by decide⟩) 142 (⟨2333953,3276800,by decide,by decide⟩ : ℚ) (⟨100832281,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12632_0_0v (by simp) n12632_0_0t0
private theorem n12632_0_0j1 : SpanFeatureComponent (atomOwner ⟨12632,by decide⟩) 142 (⟨2333953,3276800,by decide,by decide⟩ : ℚ) (⟨100832281,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12632_0_0v (by simp) n12632_0_0t1
private theorem n12632_0_0j2 : SpanFeatureComponent (atomOwner ⟨12632,by decide⟩) 142 (⟨2333953,3276800,by decide,by decide⟩ : ℚ) (⟨100832281,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12632_0_0v (by simp) n12632_0_0t2
private theorem n12632_0_0j3 : SpanFeatureComponent (atomOwner ⟨12632,by decide⟩) 142 (⟨2333953,3276800,by decide,by decide⟩ : ℚ) (⟨100832281,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12632_0_0v (by simp) n12632_0_0t3
private theorem n12632_0_0j5 : SpanFeatureComponent (atomOwner ⟨12632,by decide⟩) 142 (⟨2333953,3276800,by decide,by decide⟩ : ℚ) (⟨100832281,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12632_0_0v (by simp) n12632_0_0t5
private theorem n12632_0_0j6 : SpanFeatureComponent (atomOwner ⟨12632,by decide⟩) 142 (⟨2333953,3276800,by decide,by decide⟩ : ℚ) (⟨100832281,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12632_0_0v (fun _ => activeSpan142) n12632_0_0t6
private theorem n12632_0_0j7 : SpanFeatureComponent (atomOwner ⟨12632,by decide⟩) 142 (⟨2333953,3276800,by decide,by decide⟩ : ℚ) (⟨100832281,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12632_0_0v (by simp) n12632_0_0t7
private theorem n12632_0_0j8 : SpanFeatureComponent (atomOwner ⟨12632,by decide⟩) 142 (⟨2333953,3276800,by decide,by decide⟩ : ℚ) (⟨100832281,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12632_0_0v (by simp) n12632_0_0t8
private theorem n12632_0_0j9 : SpanFeatureComponent (atomOwner ⟨12632,by decide⟩) 142 (⟨2333953,3276800,by decide,by decide⟩ : ℚ) (⟨100832281,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12632_0_0v (by simp) n12632_0_0t9
private theorem n12632_0_0j4 : SpanFeatureComponent (atomOwner ⟨12632,by decide⟩) 142 (⟨2333953,3276800,by decide,by decide⟩ : ℚ) (⟨100832281,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12632_valid endpointValue12633_valid endpointPass12632_4
private theorem n12632_0_0j10 : SpanFeatureComponent (atomOwner ⟨12632,by decide⟩) 142 (⟨2333953,3276800,by decide,by decide⟩ : ℚ) (⟨100832281,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12632_valid endpointValue12633_valid endpointPass12632_10
theorem atomReplay12632 : Numerics.SpanFeatureBounds (atomOwner ⟨12632,by decide⟩) (atomSpan ⟨12632,by decide⟩) (atomLeft ⟨12632,by decide⟩) (atomRight ⟨12632,by decide⟩) := by
  have hs : atomSpan ⟨12632,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12632,by decide⟩ = (⟨2333953,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12632,by decide⟩ = (⟨100832281,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12632_0_0j0
  · exact n12632_0_0j1
  · exact n12632_0_0j2
  · exact n12632_0_0j3
  · exact n12632_0_0j4
  · exact n12632_0_0j5
  · exact n12632_0_0j6
  · exact n12632_0_0j7
  · exact n12632_0_0j8
  · exact n12632_0_0j9
  · exact n12632_0_0j10
private theorem n12633_0_0j0 : SpanFeatureComponent (atomOwner ⟨12633,by decide⟩) 142 (⟨100832281,141557760,by decide,by decide⟩ : ℚ) (⟨7877953,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12633_0_0v (by simp) n12633_0_0t0
private theorem n12633_0_0j1 : SpanFeatureComponent (atomOwner ⟨12633,by decide⟩) 142 (⟨100832281,141557760,by decide,by decide⟩ : ℚ) (⟨7877953,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12633_0_0v (by simp) n12633_0_0t1
private theorem n12633_0_0j2 : SpanFeatureComponent (atomOwner ⟨12633,by decide⟩) 142 (⟨100832281,141557760,by decide,by decide⟩ : ℚ) (⟨7877953,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12633_0_0v (by simp) n12633_0_0t2
private theorem n12633_0_0j3 : SpanFeatureComponent (atomOwner ⟨12633,by decide⟩) 142 (⟨100832281,141557760,by decide,by decide⟩ : ℚ) (⟨7877953,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12633_0_0v (by simp) n12633_0_0t3
private theorem n12633_0_0j5 : SpanFeatureComponent (atomOwner ⟨12633,by decide⟩) 142 (⟨100832281,141557760,by decide,by decide⟩ : ℚ) (⟨7877953,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12633_0_0v (by simp) n12633_0_0t5
private theorem n12633_0_0j6 : SpanFeatureComponent (atomOwner ⟨12633,by decide⟩) 142 (⟨100832281,141557760,by decide,by decide⟩ : ℚ) (⟨7877953,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12633_0_0v (fun _ => activeSpan142) n12633_0_0t6
private theorem n12633_0_0j7 : SpanFeatureComponent (atomOwner ⟨12633,by decide⟩) 142 (⟨100832281,141557760,by decide,by decide⟩ : ℚ) (⟨7877953,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12633_0_0v (by simp) n12633_0_0t7
private theorem n12633_0_0j8 : SpanFeatureComponent (atomOwner ⟨12633,by decide⟩) 142 (⟨100832281,141557760,by decide,by decide⟩ : ℚ) (⟨7877953,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12633_0_0v (by simp) n12633_0_0t8
private theorem n12633_0_0j9 : SpanFeatureComponent (atomOwner ⟨12633,by decide⟩) 142 (⟨100832281,141557760,by decide,by decide⟩ : ℚ) (⟨7877953,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12633_0_0v (by simp) n12633_0_0t9
private theorem n12633_0_0j4 : SpanFeatureComponent (atomOwner ⟨12633,by decide⟩) 142 (⟨100832281,141557760,by decide,by decide⟩ : ℚ) (⟨7877953,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12633_valid endpointValue12634_valid endpointPass12633_4
private theorem n12633_0_0j10 : SpanFeatureComponent (atomOwner ⟨12633,by decide⟩) 142 (⟨100832281,141557760,by decide,by decide⟩ : ℚ) (⟨7877953,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12633_valid endpointValue12634_valid endpointPass12633_10
theorem atomReplay12633 : Numerics.SpanFeatureBounds (atomOwner ⟨12633,by decide⟩) (atomSpan ⟨12633,by decide⟩) (atomLeft ⟨12633,by decide⟩) (atomRight ⟨12633,by decide⟩) := by
  have hs : atomSpan ⟨12633,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12633,by decide⟩ = (⟨100832281,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12633,by decide⟩ = (⟨7877953,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12633_0_0j0
  · exact n12633_0_0j1
  · exact n12633_0_0j2
  · exact n12633_0_0j3
  · exact n12633_0_0j4
  · exact n12633_0_0j5
  · exact n12633_0_0j6
  · exact n12633_0_0j7
  · exact n12633_0_0j8
  · exact n12633_0_0j9
  · exact n12633_0_0j10
private theorem n12634_0_0j0 : SpanFeatureComponent (atomOwner ⟨12634,by decide⟩) 142 (⟨7877953,11059200,by decide,by decide⟩ : ℚ) (⟨18674689,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12634_0_0v (by simp) n12634_0_0t0
private theorem n12634_0_0j1 : SpanFeatureComponent (atomOwner ⟨12634,by decide⟩) 142 (⟨7877953,11059200,by decide,by decide⟩ : ℚ) (⟨18674689,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12634_0_0v (by simp) n12634_0_0t1
private theorem n12634_0_0j2 : SpanFeatureComponent (atomOwner ⟨12634,by decide⟩) 142 (⟨7877953,11059200,by decide,by decide⟩ : ℚ) (⟨18674689,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12634_0_0v (by simp) n12634_0_0t2
private theorem n12634_0_0j3 : SpanFeatureComponent (atomOwner ⟨12634,by decide⟩) 142 (⟨7877953,11059200,by decide,by decide⟩ : ℚ) (⟨18674689,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12634_0_0v (by simp) n12634_0_0t3
private theorem n12634_0_0j5 : SpanFeatureComponent (atomOwner ⟨12634,by decide⟩) 142 (⟨7877953,11059200,by decide,by decide⟩ : ℚ) (⟨18674689,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12634_0_0v (by simp) n12634_0_0t5
private theorem n12634_0_0j6 : SpanFeatureComponent (atomOwner ⟨12634,by decide⟩) 142 (⟨7877953,11059200,by decide,by decide⟩ : ℚ) (⟨18674689,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12634_0_0v (fun _ => activeSpan142) n12634_0_0t6
private theorem n12634_0_0j7 : SpanFeatureComponent (atomOwner ⟨12634,by decide⟩) 142 (⟨7877953,11059200,by decide,by decide⟩ : ℚ) (⟨18674689,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12634_0_0v (by simp) n12634_0_0t7
private theorem n12634_0_0j8 : SpanFeatureComponent (atomOwner ⟨12634,by decide⟩) 142 (⟨7877953,11059200,by decide,by decide⟩ : ℚ) (⟨18674689,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12634_0_0v (by simp) n12634_0_0t8
private theorem n12634_0_0j9 : SpanFeatureComponent (atomOwner ⟨12634,by decide⟩) 142 (⟨7877953,11059200,by decide,by decide⟩ : ℚ) (⟨18674689,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12634_0_0v (by simp) n12634_0_0t9
private theorem n12634_0_0j4 : SpanFeatureComponent (atomOwner ⟨12634,by decide⟩) 142 (⟨7877953,11059200,by decide,by decide⟩ : ℚ) (⟨18674689,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12634_valid endpointValue12635_valid endpointPass12634_4
private theorem n12634_0_0j10 : SpanFeatureComponent (atomOwner ⟨12634,by decide⟩) 142 (⟨7877953,11059200,by decide,by decide⟩ : ℚ) (⟨18674689,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12634_valid endpointValue12635_valid endpointPass12634_10
theorem atomReplay12634 : Numerics.SpanFeatureBounds (atomOwner ⟨12634,by decide⟩) (atomSpan ⟨12634,by decide⟩) (atomLeft ⟨12634,by decide⟩) (atomRight ⟨12634,by decide⟩) := by
  have hs : atomSpan ⟨12634,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12634,by decide⟩ = (⟨7877953,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12634,by decide⟩ = (⟨18674689,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12634_0_0j0
  · exact n12634_0_0j1
  · exact n12634_0_0j2
  · exact n12634_0_0j3
  · exact n12634_0_0j4
  · exact n12634_0_0j5
  · exact n12634_0_0j6
  · exact n12634_0_0j7
  · exact n12634_0_0j8
  · exact n12634_0_0j9
  · exact n12634_0_0j10
private theorem n12635_0_0j0 : SpanFeatureComponent (atomOwner ⟨12635,by decide⟩) 142 (⟨18674689,26214400,by decide,by decide⟩ : ℚ) (⟨63030529,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12635_0_0v (by simp) n12635_0_0t0
private theorem n12635_0_0j1 : SpanFeatureComponent (atomOwner ⟨12635,by decide⟩) 142 (⟨18674689,26214400,by decide,by decide⟩ : ℚ) (⟨63030529,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12635_0_0v (by simp) n12635_0_0t1
private theorem n12635_0_0j2 : SpanFeatureComponent (atomOwner ⟨12635,by decide⟩) 142 (⟨18674689,26214400,by decide,by decide⟩ : ℚ) (⟨63030529,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12635_0_0v (by simp) n12635_0_0t2
private theorem n12635_0_0j3 : SpanFeatureComponent (atomOwner ⟨12635,by decide⟩) 142 (⟨18674689,26214400,by decide,by decide⟩ : ℚ) (⟨63030529,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12635_0_0v (by simp) n12635_0_0t3
private theorem n12635_0_0j5 : SpanFeatureComponent (atomOwner ⟨12635,by decide⟩) 142 (⟨18674689,26214400,by decide,by decide⟩ : ℚ) (⟨63030529,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12635_0_0v (by simp) n12635_0_0t5
private theorem n12635_0_0j6 : SpanFeatureComponent (atomOwner ⟨12635,by decide⟩) 142 (⟨18674689,26214400,by decide,by decide⟩ : ℚ) (⟨63030529,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12635_0_0v (fun _ => activeSpan142) n12635_0_0t6
private theorem n12635_0_0j7 : SpanFeatureComponent (atomOwner ⟨12635,by decide⟩) 142 (⟨18674689,26214400,by decide,by decide⟩ : ℚ) (⟨63030529,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12635_0_0v (by simp) n12635_0_0t7
private theorem n12635_0_0j8 : SpanFeatureComponent (atomOwner ⟨12635,by decide⟩) 142 (⟨18674689,26214400,by decide,by decide⟩ : ℚ) (⟨63030529,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12635_0_0v (by simp) n12635_0_0t8
private theorem n12635_0_0j9 : SpanFeatureComponent (atomOwner ⟨12635,by decide⟩) 142 (⟨18674689,26214400,by decide,by decide⟩ : ℚ) (⟨63030529,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12635_0_0v (by simp) n12635_0_0t9
private theorem n12635_0_0j4 : SpanFeatureComponent (atomOwner ⟨12635,by decide⟩) 142 (⟨18674689,26214400,by decide,by decide⟩ : ℚ) (⟨63030529,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12635_valid endpointValue12636_valid endpointPass12635_4
private theorem n12635_0_0j10 : SpanFeatureComponent (atomOwner ⟨12635,by decide⟩) 142 (⟨18674689,26214400,by decide,by decide⟩ : ℚ) (⟨63030529,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12635_valid endpointValue12636_valid endpointPass12635_10
theorem atomReplay12635 : Numerics.SpanFeatureBounds (atomOwner ⟨12635,by decide⟩) (atomSpan ⟨12635,by decide⟩) (atomLeft ⟨12635,by decide⟩) (atomRight ⟨12635,by decide⟩) := by
  have hs : atomSpan ⟨12635,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12635,by decide⟩ = (⟨18674689,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12635,by decide⟩ = (⟨63030529,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12635_0_0j0
  · exact n12635_0_0j1
  · exact n12635_0_0j2
  · exact n12635_0_0j3
  · exact n12635_0_0j4
  · exact n12635_0_0j5
  · exact n12635_0_0j6
  · exact n12635_0_0j7
  · exact n12635_0_0j8
  · exact n12635_0_0j9
  · exact n12635_0_0j10
private theorem n12636_0_0j0 : SpanFeatureComponent (atomOwner ⟨12636,by decide⟩) 142 (⟨63030529,88473600,by decide,by decide⟩ : ℚ) (⟨504271873,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12636_0_0v (by simp) n12636_0_0t0
private theorem n12636_0_0j1 : SpanFeatureComponent (atomOwner ⟨12636,by decide⟩) 142 (⟨63030529,88473600,by decide,by decide⟩ : ℚ) (⟨504271873,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12636_0_0v (by simp) n12636_0_0t1
private theorem n12636_0_0j2 : SpanFeatureComponent (atomOwner ⟨12636,by decide⟩) 142 (⟨63030529,88473600,by decide,by decide⟩ : ℚ) (⟨504271873,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12636_0_0v (by simp) n12636_0_0t2
private theorem n12636_0_0j3 : SpanFeatureComponent (atomOwner ⟨12636,by decide⟩) 142 (⟨63030529,88473600,by decide,by decide⟩ : ℚ) (⟨504271873,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12636_0_0v (by simp) n12636_0_0t3
private theorem n12636_0_0j5 : SpanFeatureComponent (atomOwner ⟨12636,by decide⟩) 142 (⟨63030529,88473600,by decide,by decide⟩ : ℚ) (⟨504271873,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12636_0_0v (by simp) n12636_0_0t5
private theorem n12636_0_0j6 : SpanFeatureComponent (atomOwner ⟨12636,by decide⟩) 142 (⟨63030529,88473600,by decide,by decide⟩ : ℚ) (⟨504271873,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12636_0_0v (fun _ => activeSpan142) n12636_0_0t6
private theorem n12636_0_0j7 : SpanFeatureComponent (atomOwner ⟨12636,by decide⟩) 142 (⟨63030529,88473600,by decide,by decide⟩ : ℚ) (⟨504271873,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12636_0_0v (by simp) n12636_0_0t7
private theorem n12636_0_0j8 : SpanFeatureComponent (atomOwner ⟨12636,by decide⟩) 142 (⟨63030529,88473600,by decide,by decide⟩ : ℚ) (⟨504271873,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12636_0_0v (by simp) n12636_0_0t8
private theorem n12636_0_0j9 : SpanFeatureComponent (atomOwner ⟨12636,by decide⟩) 142 (⟨63030529,88473600,by decide,by decide⟩ : ℚ) (⟨504271873,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12636_0_0v (by simp) n12636_0_0t9
private theorem n12636_0_0j4 : SpanFeatureComponent (atomOwner ⟨12636,by decide⟩) 142 (⟨63030529,88473600,by decide,by decide⟩ : ℚ) (⟨504271873,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12636_valid endpointValue12637_valid endpointPass12636_4
private theorem n12636_0_0j10 : SpanFeatureComponent (atomOwner ⟨12636,by decide⟩) 142 (⟨63030529,88473600,by decide,by decide⟩ : ℚ) (⟨504271873,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12636_valid endpointValue12637_valid endpointPass12636_10
theorem atomReplay12636 : Numerics.SpanFeatureBounds (atomOwner ⟨12636,by decide⟩) (atomSpan ⟨12636,by decide⟩) (atomLeft ⟨12636,by decide⟩) (atomRight ⟨12636,by decide⟩) := by
  have hs : atomSpan ⟨12636,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12636,by decide⟩ = (⟨63030529,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12636,by decide⟩ = (⟨504271873,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12636_0_0j0
  · exact n12636_0_0j1
  · exact n12636_0_0j2
  · exact n12636_0_0j3
  · exact n12636_0_0j4
  · exact n12636_0_0j5
  · exact n12636_0_0j6
  · exact n12636_0_0j7
  · exact n12636_0_0j8
  · exact n12636_0_0j9
  · exact n12636_0_0j10
private theorem n12637_0_0j0 : SpanFeatureComponent (atomOwner ⟨12637,by decide⟩) 142 (⟨504271873,707788800,by decide,by decide⟩ : ℚ) (⟨57,80,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12637_0_0v (by simp) n12637_0_0t0
private theorem n12637_0_0j1 : SpanFeatureComponent (atomOwner ⟨12637,by decide⟩) 142 (⟨504271873,707788800,by decide,by decide⟩ : ℚ) (⟨57,80,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12637_0_0v (by simp) n12637_0_0t1
private theorem n12637_0_0j2 : SpanFeatureComponent (atomOwner ⟨12637,by decide⟩) 142 (⟨504271873,707788800,by decide,by decide⟩ : ℚ) (⟨57,80,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12637_0_0v (by simp) n12637_0_0t2
private theorem n12637_0_0j3 : SpanFeatureComponent (atomOwner ⟨12637,by decide⟩) 142 (⟨504271873,707788800,by decide,by decide⟩ : ℚ) (⟨57,80,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12637_0_0v (by simp) n12637_0_0t3
private theorem n12637_0_0j5 : SpanFeatureComponent (atomOwner ⟨12637,by decide⟩) 142 (⟨504271873,707788800,by decide,by decide⟩ : ℚ) (⟨57,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12637_0_0v (by simp) n12637_0_0t5
private theorem n12637_0_0j6 : SpanFeatureComponent (atomOwner ⟨12637,by decide⟩) 142 (⟨504271873,707788800,by decide,by decide⟩ : ℚ) (⟨57,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12637_0_0v (fun _ => activeSpan142) n12637_0_0t6
private theorem n12637_0_0j7 : SpanFeatureComponent (atomOwner ⟨12637,by decide⟩) 142 (⟨504271873,707788800,by decide,by decide⟩ : ℚ) (⟨57,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12637_0_0v (by simp) n12637_0_0t7
private theorem n12637_0_0j8 : SpanFeatureComponent (atomOwner ⟨12637,by decide⟩) 142 (⟨504271873,707788800,by decide,by decide⟩ : ℚ) (⟨57,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12637_0_0v (by simp) n12637_0_0t8
private theorem n12637_0_0j9 : SpanFeatureComponent (atomOwner ⟨12637,by decide⟩) 142 (⟨504271873,707788800,by decide,by decide⟩ : ℚ) (⟨57,80,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12637_0_0v (by simp) n12637_0_0t9
private theorem n12637_0_0j4 : SpanFeatureComponent (atomOwner ⟨12637,by decide⟩) 142 (⟨504271873,707788800,by decide,by decide⟩ : ℚ) (⟨57,80,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12637_valid endpointValue12638_valid endpointPass12637_4
private theorem n12637_0_0j10 : SpanFeatureComponent (atomOwner ⟨12637,by decide⟩) 142 (⟨504271873,707788800,by decide,by decide⟩ : ℚ) (⟨57,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12637_valid endpointValue12638_valid endpointPass12637_10
theorem atomReplay12637 : Numerics.SpanFeatureBounds (atomOwner ⟨12637,by decide⟩) (atomSpan ⟨12637,by decide⟩) (atomLeft ⟨12637,by decide⟩) (atomRight ⟨12637,by decide⟩) := by
  have hs : atomSpan ⟨12637,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12637,by decide⟩ = (⟨504271873,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12637,by decide⟩ = (⟨57,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12637_0_0j0
  · exact n12637_0_0j1
  · exact n12637_0_0j2
  · exact n12637_0_0j3
  · exact n12637_0_0j4
  · exact n12637_0_0j5
  · exact n12637_0_0j6
  · exact n12637_0_0j7
  · exact n12637_0_0j8
  · exact n12637_0_0j9
  · exact n12637_0_0j10
private theorem n12638_0_0j0 : SpanFeatureComponent (atomOwner ⟨12638,by decide⟩) 142 (⟨57,80,by decide,by decide⟩ : ℚ) (⟨504327167,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12638_0_0v (by simp) n12638_0_0t0
private theorem n12638_0_0j1 : SpanFeatureComponent (atomOwner ⟨12638,by decide⟩) 142 (⟨57,80,by decide,by decide⟩ : ℚ) (⟨504327167,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12638_0_0v (by simp) n12638_0_0t1
private theorem n12638_0_0j2 : SpanFeatureComponent (atomOwner ⟨12638,by decide⟩) 142 (⟨57,80,by decide,by decide⟩ : ℚ) (⟨504327167,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12638_0_0v (by simp) n12638_0_0t2
private theorem n12638_0_0j3 : SpanFeatureComponent (atomOwner ⟨12638,by decide⟩) 142 (⟨57,80,by decide,by decide⟩ : ℚ) (⟨504327167,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12638_0_0v (by simp) n12638_0_0t3
private theorem n12638_0_0j5 : SpanFeatureComponent (atomOwner ⟨12638,by decide⟩) 142 (⟨57,80,by decide,by decide⟩ : ℚ) (⟨504327167,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12638_0_0v (by simp) n12638_0_0t5
private theorem n12638_0_0j6 : SpanFeatureComponent (atomOwner ⟨12638,by decide⟩) 142 (⟨57,80,by decide,by decide⟩ : ℚ) (⟨504327167,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12638_0_0v (fun _ => activeSpan142) n12638_0_0t6
private theorem n12638_0_0j7 : SpanFeatureComponent (atomOwner ⟨12638,by decide⟩) 142 (⟨57,80,by decide,by decide⟩ : ℚ) (⟨504327167,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12638_0_0v (by simp) n12638_0_0t7
private theorem n12638_0_0j8 : SpanFeatureComponent (atomOwner ⟨12638,by decide⟩) 142 (⟨57,80,by decide,by decide⟩ : ℚ) (⟨504327167,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12638_0_0v (by simp) n12638_0_0t8
private theorem n12638_0_0j9 : SpanFeatureComponent (atomOwner ⟨12638,by decide⟩) 142 (⟨57,80,by decide,by decide⟩ : ℚ) (⟨504327167,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12638_0_0v (by simp) n12638_0_0t9
private theorem n12638_0_0j4 : SpanFeatureComponent (atomOwner ⟨12638,by decide⟩) 142 (⟨57,80,by decide,by decide⟩ : ℚ) (⟨504327167,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12638_valid endpointValue12639_valid endpointPass12638_4
private theorem n12638_0_0j10 : SpanFeatureComponent (atomOwner ⟨12638,by decide⟩) 142 (⟨57,80,by decide,by decide⟩ : ℚ) (⟨504327167,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12638_valid endpointValue12639_valid endpointPass12638_10
theorem atomReplay12638 : Numerics.SpanFeatureBounds (atomOwner ⟨12638,by decide⟩) (atomSpan ⟨12638,by decide⟩) (atomLeft ⟨12638,by decide⟩) (atomRight ⟨12638,by decide⟩) := by
  have hs : atomSpan ⟨12638,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12638,by decide⟩ = (⟨57,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12638,by decide⟩ = (⟨504327167,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12638_0_0j0
  · exact n12638_0_0j1
  · exact n12638_0_0j2
  · exact n12638_0_0j3
  · exact n12638_0_0j4
  · exact n12638_0_0j5
  · exact n12638_0_0j6
  · exact n12638_0_0j7
  · exact n12638_0_0j8
  · exact n12638_0_0j9
  · exact n12638_0_0j10
private theorem n12639_0_0j0 : SpanFeatureComponent (atomOwner ⟨12639,by decide⟩) 142 (⟨504327167,707788800,by decide,by decide⟩ : ℚ) (⟨63044351,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12639_0_0v (by simp) n12639_0_0t0
private theorem n12639_0_0j1 : SpanFeatureComponent (atomOwner ⟨12639,by decide⟩) 142 (⟨504327167,707788800,by decide,by decide⟩ : ℚ) (⟨63044351,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12639_0_0v (by simp) n12639_0_0t1
private theorem n12639_0_0j2 : SpanFeatureComponent (atomOwner ⟨12639,by decide⟩) 142 (⟨504327167,707788800,by decide,by decide⟩ : ℚ) (⟨63044351,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12639_0_0v (by simp) n12639_0_0t2
private theorem n12639_0_0j3 : SpanFeatureComponent (atomOwner ⟨12639,by decide⟩) 142 (⟨504327167,707788800,by decide,by decide⟩ : ℚ) (⟨63044351,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12639_0_0v (by simp) n12639_0_0t3
private theorem n12639_0_0j5 : SpanFeatureComponent (atomOwner ⟨12639,by decide⟩) 142 (⟨504327167,707788800,by decide,by decide⟩ : ℚ) (⟨63044351,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12639_0_0v (by simp) n12639_0_0t5
private theorem n12639_0_0j6 : SpanFeatureComponent (atomOwner ⟨12639,by decide⟩) 142 (⟨504327167,707788800,by decide,by decide⟩ : ℚ) (⟨63044351,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12639_0_0v (fun _ => activeSpan142) n12639_0_0t6
private theorem n12639_0_0j7 : SpanFeatureComponent (atomOwner ⟨12639,by decide⟩) 142 (⟨504327167,707788800,by decide,by decide⟩ : ℚ) (⟨63044351,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12639_0_0v (by simp) n12639_0_0t7
private theorem n12639_0_0j8 : SpanFeatureComponent (atomOwner ⟨12639,by decide⟩) 142 (⟨504327167,707788800,by decide,by decide⟩ : ℚ) (⟨63044351,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12639_0_0v (by simp) n12639_0_0t8
private theorem n12639_0_0j9 : SpanFeatureComponent (atomOwner ⟨12639,by decide⟩) 142 (⟨504327167,707788800,by decide,by decide⟩ : ℚ) (⟨63044351,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12639_0_0v (by simp) n12639_0_0t9
private theorem n12639_0_0j4 : SpanFeatureComponent (atomOwner ⟨12639,by decide⟩) 142 (⟨504327167,707788800,by decide,by decide⟩ : ℚ) (⟨63044351,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12639_valid endpointValue12640_valid endpointPass12639_4
private theorem n12639_0_0j10 : SpanFeatureComponent (atomOwner ⟨12639,by decide⟩) 142 (⟨504327167,707788800,by decide,by decide⟩ : ℚ) (⟨63044351,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12639_valid endpointValue12640_valid endpointPass12639_10
theorem atomReplay12639 : Numerics.SpanFeatureBounds (atomOwner ⟨12639,by decide⟩) (atomSpan ⟨12639,by decide⟩) (atomLeft ⟨12639,by decide⟩) (atomRight ⟨12639,by decide⟩) := by
  have hs : atomSpan ⟨12639,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12639,by decide⟩ = (⟨504327167,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12639,by decide⟩ = (⟨63044351,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12639_0_0j0
  · exact n12639_0_0j1
  · exact n12639_0_0j2
  · exact n12639_0_0j3
  · exact n12639_0_0j4
  · exact n12639_0_0j5
  · exact n12639_0_0j6
  · exact n12639_0_0j7
  · exact n12639_0_0j8
  · exact n12639_0_0j9
  · exact n12639_0_0j10

theorem replayPart394 : CoversIndices AtomReplayed 12608 12640 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12608 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12608
  · intro h
    exact atomReplay12609
  · intro h
    exact atomReplay12610
  · intro h
    exact atomReplay12611
  · intro h
    exact atomReplay12612
  · intro h
    exact atomReplay12613
  · intro h
    exact atomReplay12614
  · intro h
    exact atomReplay12615
  · intro h
    exact atomReplay12616
  · intro h
    exact atomReplay12617
  · intro h
    exact atomReplay12618
  · intro h
    exact atomReplay12619
  · intro h
    exact atomReplay12620
  · intro h
    exact atomReplay12621
  · intro h
    exact atomReplay12622
  · intro h
    exact atomReplay12623
  · intro h
    exact atomReplay12624
  · intro h
    exact atomReplay12625
  · intro h
    exact atomReplay12626
  · intro h
    exact atomReplay12627
  · intro h
    exact atomReplay12628
  · intro h
    exact atomReplay12629
  · intro h
    exact atomReplay12630
  · intro h
    exact atomReplay12631
  · intro h
    exact atomReplay12632
  · intro h
    exact atomReplay12633
  · intro h
    exact atomReplay12634
  · intro h
    exact atomReplay12635
  · intro h
    exact atomReplay12636
  · intro h
    exact atomReplay12637
  · intro h
    exact atomReplay12638
  · intro h
    exact atomReplay12639
end Frankl.CertificateFeature
