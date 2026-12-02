import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part393
import Frankl.CertificateFeatureReplay.Part391
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12576_0_0j0 : SpanFeatureComponent (atomOwner ⟨12576,by decide⟩) 142 (⟨959,1350,by decide,by decide⟩ : ℚ) (⟨62852959,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12576_0_0v (by simp) n12576_0_0t0
private theorem n12576_0_0j1 : SpanFeatureComponent (atomOwner ⟨12576,by decide⟩) 142 (⟨959,1350,by decide,by decide⟩ : ℚ) (⟨62852959,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12576_0_0v (by simp) n12576_0_0t1
private theorem n12576_0_0j2 : SpanFeatureComponent (atomOwner ⟨12576,by decide⟩) 142 (⟨959,1350,by decide,by decide⟩ : ℚ) (⟨62852959,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12576_0_0v (by simp) n12576_0_0t2
private theorem n12576_0_0j3 : SpanFeatureComponent (atomOwner ⟨12576,by decide⟩) 142 (⟨959,1350,by decide,by decide⟩ : ℚ) (⟨62852959,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12576_0_0v (by simp) n12576_0_0t3
private theorem n12576_0_0j5 : SpanFeatureComponent (atomOwner ⟨12576,by decide⟩) 142 (⟨959,1350,by decide,by decide⟩ : ℚ) (⟨62852959,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12576_0_0v (by simp) n12576_0_0t5
private theorem n12576_0_0j6 : SpanFeatureComponent (atomOwner ⟨12576,by decide⟩) 142 (⟨959,1350,by decide,by decide⟩ : ℚ) (⟨62852959,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12576_0_0v (fun _ => activeSpan142) n12576_0_0t6
private theorem n12576_0_0j7 : SpanFeatureComponent (atomOwner ⟨12576,by decide⟩) 142 (⟨959,1350,by decide,by decide⟩ : ℚ) (⟨62852959,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12576_0_0v (by simp) n12576_0_0t7
private theorem n12576_0_0j8 : SpanFeatureComponent (atomOwner ⟨12576,by decide⟩) 142 (⟨959,1350,by decide,by decide⟩ : ℚ) (⟨62852959,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12576_0_0v (by simp) n12576_0_0t8
private theorem n12576_0_0j9 : SpanFeatureComponent (atomOwner ⟨12576,by decide⟩) 142 (⟨959,1350,by decide,by decide⟩ : ℚ) (⟨62852959,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12576_0_0v (by simp) n12576_0_0t9
private theorem n12576_0_0j4 : SpanFeatureComponent (atomOwner ⟨12576,by decide⟩) 142 (⟨959,1350,by decide,by decide⟩ : ℚ) (⟨62852959,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12576_valid endpointValue12577_valid endpointPass12576_4
private theorem n12576_0_0j10 : SpanFeatureComponent (atomOwner ⟨12576,by decide⟩) 142 (⟨959,1350,by decide,by decide⟩ : ℚ) (⟨62852959,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12576_valid endpointValue12577_valid endpointPass12576_10
theorem atomReplay12576 : Numerics.SpanFeatureBounds (atomOwner ⟨12576,by decide⟩) (atomSpan ⟨12576,by decide⟩) (atomLeft ⟨12576,by decide⟩) (atomRight ⟨12576,by decide⟩) := by
  have hs : atomSpan ⟨12576,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12576,by decide⟩ = (⟨959,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12576,by decide⟩ = (⟨62852959,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12576_0_0j0
  · exact n12576_0_0j1
  · exact n12576_0_0j2
  · exact n12576_0_0j3
  · exact n12576_0_0j4
  · exact n12576_0_0j5
  · exact n12576_0_0j6
  · exact n12576_0_0j7
  · exact n12576_0_0j8
  · exact n12576_0_0j9
  · exact n12576_0_0j10
private theorem n12577_0_0j0 : SpanFeatureComponent (atomOwner ⟨12577,by decide⟩) 142 (⟨62852959,88473600,by decide,by decide⟩ : ℚ) (⟨58201,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12577_0_0v (by simp) n12577_0_0t0
private theorem n12577_0_0j1 : SpanFeatureComponent (atomOwner ⟨12577,by decide⟩) 142 (⟨62852959,88473600,by decide,by decide⟩ : ℚ) (⟨58201,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12577_0_0v (by simp) n12577_0_0t1
private theorem n12577_0_0j2 : SpanFeatureComponent (atomOwner ⟨12577,by decide⟩) 142 (⟨62852959,88473600,by decide,by decide⟩ : ℚ) (⟨58201,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12577_0_0v (by simp) n12577_0_0t2
private theorem n12577_0_0j3 : SpanFeatureComponent (atomOwner ⟨12577,by decide⟩) 142 (⟨62852959,88473600,by decide,by decide⟩ : ℚ) (⟨58201,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12577_0_0v (by simp) n12577_0_0t3
private theorem n12577_0_0j5 : SpanFeatureComponent (atomOwner ⟨12577,by decide⟩) 142 (⟨62852959,88473600,by decide,by decide⟩ : ℚ) (⟨58201,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12577_0_0v (by simp) n12577_0_0t5
private theorem n12577_0_0j6 : SpanFeatureComponent (atomOwner ⟨12577,by decide⟩) 142 (⟨62852959,88473600,by decide,by decide⟩ : ℚ) (⟨58201,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12577_0_0v (fun _ => activeSpan142) n12577_0_0t6
private theorem n12577_0_0j7 : SpanFeatureComponent (atomOwner ⟨12577,by decide⟩) 142 (⟨62852959,88473600,by decide,by decide⟩ : ℚ) (⟨58201,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12577_0_0v (by simp) n12577_0_0t7
private theorem n12577_0_0j8 : SpanFeatureComponent (atomOwner ⟨12577,by decide⟩) 142 (⟨62852959,88473600,by decide,by decide⟩ : ℚ) (⟨58201,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12577_0_0v (by simp) n12577_0_0t8
private theorem n12577_0_0j9 : SpanFeatureComponent (atomOwner ⟨12577,by decide⟩) 142 (⟨62852959,88473600,by decide,by decide⟩ : ℚ) (⟨58201,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12577_0_0v (by simp) n12577_0_0t9
private theorem n12577_0_0j4 : SpanFeatureComponent (atomOwner ⟨12577,by decide⟩) 142 (⟨62852959,88473600,by decide,by decide⟩ : ℚ) (⟨58201,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12577_valid endpointValue12578_valid endpointPass12577_4
private theorem n12577_0_0j10 : SpanFeatureComponent (atomOwner ⟨12577,by decide⟩) 142 (⟨62852959,88473600,by decide,by decide⟩ : ℚ) (⟨58201,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12577_valid endpointValue12578_valid endpointPass12577_10
theorem atomReplay12577 : Numerics.SpanFeatureBounds (atomOwner ⟨12577,by decide⟩) (atomSpan ⟨12577,by decide⟩) (atomLeft ⟨12577,by decide⟩) (atomRight ⟨12577,by decide⟩) := by
  have hs : atomSpan ⟨12577,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12577,by decide⟩ = (⟨62852959,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12577,by decide⟩ = (⟨58201,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12577_0_0j0
  · exact n12577_0_0j1
  · exact n12577_0_0j2
  · exact n12577_0_0j3
  · exact n12577_0_0j4
  · exact n12577_0_0j5
  · exact n12577_0_0j6
  · exact n12577_0_0j7
  · exact n12577_0_0j8
  · exact n12577_0_0j9
  · exact n12577_0_0j10
private theorem n12578_0_0j0 : SpanFeatureComponent (atomOwner ⟨12578,by decide⟩) 142 (⟨58201,81920,by decide,by decide⟩ : ℚ) (⟨502873667,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12578_0_0v (by simp) n12578_0_0t0
private theorem n12578_0_0j1 : SpanFeatureComponent (atomOwner ⟨12578,by decide⟩) 142 (⟨58201,81920,by decide,by decide⟩ : ℚ) (⟨502873667,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12578_0_0v (by simp) n12578_0_0t1
private theorem n12578_0_0j2 : SpanFeatureComponent (atomOwner ⟨12578,by decide⟩) 142 (⟨58201,81920,by decide,by decide⟩ : ℚ) (⟨502873667,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12578_0_0v (by simp) n12578_0_0t2
private theorem n12578_0_0j3 : SpanFeatureComponent (atomOwner ⟨12578,by decide⟩) 142 (⟨58201,81920,by decide,by decide⟩ : ℚ) (⟨502873667,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12578_0_0v (by simp) n12578_0_0t3
private theorem n12578_0_0j5 : SpanFeatureComponent (atomOwner ⟨12578,by decide⟩) 142 (⟨58201,81920,by decide,by decide⟩ : ℚ) (⟨502873667,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12578_0_0v (by simp) n12578_0_0t5
private theorem n12578_0_0j6 : SpanFeatureComponent (atomOwner ⟨12578,by decide⟩) 142 (⟨58201,81920,by decide,by decide⟩ : ℚ) (⟨502873667,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12578_0_0v (fun _ => activeSpan142) n12578_0_0t6
private theorem n12578_0_0j7 : SpanFeatureComponent (atomOwner ⟨12578,by decide⟩) 142 (⟨58201,81920,by decide,by decide⟩ : ℚ) (⟨502873667,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12578_0_0v (by simp) n12578_0_0t7
private theorem n12578_0_0j8 : SpanFeatureComponent (atomOwner ⟨12578,by decide⟩) 142 (⟨58201,81920,by decide,by decide⟩ : ℚ) (⟨502873667,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12578_0_0v (by simp) n12578_0_0t8
private theorem n12578_0_0j9 : SpanFeatureComponent (atomOwner ⟨12578,by decide⟩) 142 (⟨58201,81920,by decide,by decide⟩ : ℚ) (⟨502873667,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12578_0_0v (by simp) n12578_0_0t9
private theorem n12578_0_0j4 : SpanFeatureComponent (atomOwner ⟨12578,by decide⟩) 142 (⟨58201,81920,by decide,by decide⟩ : ℚ) (⟨502873667,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12578_valid endpointValue12579_valid endpointPass12578_4
private theorem n12578_0_0j10 : SpanFeatureComponent (atomOwner ⟨12578,by decide⟩) 142 (⟨58201,81920,by decide,by decide⟩ : ℚ) (⟨502873667,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12578_valid endpointValue12579_valid endpointPass12578_10
theorem atomReplay12578 : Numerics.SpanFeatureBounds (atomOwner ⟨12578,by decide⟩) (atomSpan ⟨12578,by decide⟩) (atomLeft ⟨12578,by decide⟩) (atomRight ⟨12578,by decide⟩) := by
  have hs : atomSpan ⟨12578,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12578,by decide⟩ = (⟨58201,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12578,by decide⟩ = (⟨502873667,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12578_0_0j0
  · exact n12578_0_0j1
  · exact n12578_0_0j2
  · exact n12578_0_0j3
  · exact n12578_0_0j4
  · exact n12578_0_0j5
  · exact n12578_0_0j6
  · exact n12578_0_0j7
  · exact n12578_0_0j8
  · exact n12578_0_0j9
  · exact n12578_0_0j10
private theorem n12579_0_0j0 : SpanFeatureComponent (atomOwner ⟨12579,by decide⟩) 142 (⟨502873667,707788800,by decide,by decide⟩ : ℚ) (⟨62861381,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12579_0_0v (by simp) n12579_0_0t0
private theorem n12579_0_0j1 : SpanFeatureComponent (atomOwner ⟨12579,by decide⟩) 142 (⟨502873667,707788800,by decide,by decide⟩ : ℚ) (⟨62861381,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12579_0_0v (by simp) n12579_0_0t1
private theorem n12579_0_0j2 : SpanFeatureComponent (atomOwner ⟨12579,by decide⟩) 142 (⟨502873667,707788800,by decide,by decide⟩ : ℚ) (⟨62861381,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12579_0_0v (by simp) n12579_0_0t2
private theorem n12579_0_0j3 : SpanFeatureComponent (atomOwner ⟨12579,by decide⟩) 142 (⟨502873667,707788800,by decide,by decide⟩ : ℚ) (⟨62861381,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12579_0_0v (by simp) n12579_0_0t3
private theorem n12579_0_0j5 : SpanFeatureComponent (atomOwner ⟨12579,by decide⟩) 142 (⟨502873667,707788800,by decide,by decide⟩ : ℚ) (⟨62861381,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12579_0_0v (by simp) n12579_0_0t5
private theorem n12579_0_0j6 : SpanFeatureComponent (atomOwner ⟨12579,by decide⟩) 142 (⟨502873667,707788800,by decide,by decide⟩ : ℚ) (⟨62861381,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12579_0_0v (fun _ => activeSpan142) n12579_0_0t6
private theorem n12579_0_0j7 : SpanFeatureComponent (atomOwner ⟨12579,by decide⟩) 142 (⟨502873667,707788800,by decide,by decide⟩ : ℚ) (⟨62861381,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12579_0_0v (by simp) n12579_0_0t7
private theorem n12579_0_0j8 : SpanFeatureComponent (atomOwner ⟨12579,by decide⟩) 142 (⟨502873667,707788800,by decide,by decide⟩ : ℚ) (⟨62861381,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12579_0_0v (by simp) n12579_0_0t8
private theorem n12579_0_0j9 : SpanFeatureComponent (atomOwner ⟨12579,by decide⟩) 142 (⟨502873667,707788800,by decide,by decide⟩ : ℚ) (⟨62861381,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12579_0_0v (by simp) n12579_0_0t9
private theorem n12579_0_0j4 : SpanFeatureComponent (atomOwner ⟨12579,by decide⟩) 142 (⟨502873667,707788800,by decide,by decide⟩ : ℚ) (⟨62861381,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12579_valid endpointValue12580_valid endpointPass12579_4
private theorem n12579_0_0j10 : SpanFeatureComponent (atomOwner ⟨12579,by decide⟩) 142 (⟨502873667,707788800,by decide,by decide⟩ : ℚ) (⟨62861381,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12579_valid endpointValue12580_valid endpointPass12579_10
theorem atomReplay12579 : Numerics.SpanFeatureBounds (atomOwner ⟨12579,by decide⟩) (atomSpan ⟨12579,by decide⟩) (atomLeft ⟨12579,by decide⟩) (atomRight ⟨12579,by decide⟩) := by
  have hs : atomSpan ⟨12579,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12579,by decide⟩ = (⟨502873667,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12579,by decide⟩ = (⟨62861381,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12579_0_0j0
  · exact n12579_0_0j1
  · exact n12579_0_0j2
  · exact n12579_0_0j3
  · exact n12579_0_0j4
  · exact n12579_0_0j5
  · exact n12579_0_0j6
  · exact n12579_0_0j7
  · exact n12579_0_0j8
  · exact n12579_0_0j9
  · exact n12579_0_0j10
private theorem n12580_0_0j0 : SpanFeatureComponent (atomOwner ⟨12580,by decide⟩) 142 (⟨62861381,88473600,by decide,by decide⟩ : ℚ) (⟨18626251,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12580_0_0v (by simp) n12580_0_0t0
private theorem n12580_0_0j1 : SpanFeatureComponent (atomOwner ⟨12580,by decide⟩) 142 (⟨62861381,88473600,by decide,by decide⟩ : ℚ) (⟨18626251,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12580_0_0v (by simp) n12580_0_0t1
private theorem n12580_0_0j2 : SpanFeatureComponent (atomOwner ⟨12580,by decide⟩) 142 (⟨62861381,88473600,by decide,by decide⟩ : ℚ) (⟨18626251,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12580_0_0v (by simp) n12580_0_0t2
private theorem n12580_0_0j3 : SpanFeatureComponent (atomOwner ⟨12580,by decide⟩) 142 (⟨62861381,88473600,by decide,by decide⟩ : ℚ) (⟨18626251,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12580_0_0v (by simp) n12580_0_0t3
private theorem n12580_0_0j5 : SpanFeatureComponent (atomOwner ⟨12580,by decide⟩) 142 (⟨62861381,88473600,by decide,by decide⟩ : ℚ) (⟨18626251,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12580_0_0v (by simp) n12580_0_0t5
private theorem n12580_0_0j6 : SpanFeatureComponent (atomOwner ⟨12580,by decide⟩) 142 (⟨62861381,88473600,by decide,by decide⟩ : ℚ) (⟨18626251,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12580_0_0v (fun _ => activeSpan142) n12580_0_0t6
private theorem n12580_0_0j7 : SpanFeatureComponent (atomOwner ⟨12580,by decide⟩) 142 (⟨62861381,88473600,by decide,by decide⟩ : ℚ) (⟨18626251,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12580_0_0v (by simp) n12580_0_0t7
private theorem n12580_0_0j8 : SpanFeatureComponent (atomOwner ⟨12580,by decide⟩) 142 (⟨62861381,88473600,by decide,by decide⟩ : ℚ) (⟨18626251,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12580_0_0v (by simp) n12580_0_0t8
private theorem n12580_0_0j9 : SpanFeatureComponent (atomOwner ⟨12580,by decide⟩) 142 (⟨62861381,88473600,by decide,by decide⟩ : ℚ) (⟨18626251,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12580_0_0v (by simp) n12580_0_0t9
private theorem n12580_0_0j4 : SpanFeatureComponent (atomOwner ⟨12580,by decide⟩) 142 (⟨62861381,88473600,by decide,by decide⟩ : ℚ) (⟨18626251,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12580_valid endpointValue12581_valid endpointPass12580_4
private theorem n12580_0_0j10 : SpanFeatureComponent (atomOwner ⟨12580,by decide⟩) 142 (⟨62861381,88473600,by decide,by decide⟩ : ℚ) (⟨18626251,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12580_valid endpointValue12581_valid endpointPass12580_10
theorem atomReplay12580 : Numerics.SpanFeatureBounds (atomOwner ⟨12580,by decide⟩) (atomSpan ⟨12580,by decide⟩) (atomLeft ⟨12580,by decide⟩) (atomRight ⟨12580,by decide⟩) := by
  have hs : atomSpan ⟨12580,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12580,by decide⟩ = (⟨62861381,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12580,by decide⟩ = (⟨18626251,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12580_0_0j0
  · exact n12580_0_0j1
  · exact n12580_0_0j2
  · exact n12580_0_0j3
  · exact n12580_0_0j4
  · exact n12580_0_0j5
  · exact n12580_0_0j6
  · exact n12580_0_0j7
  · exact n12580_0_0j8
  · exact n12580_0_0j9
  · exact n12580_0_0j10
private theorem n12581_0_0j0 : SpanFeatureComponent (atomOwner ⟨12581,by decide⟩) 142 (⟨18626251,26214400,by decide,by decide⟩ : ℚ) (⟨982279,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12581_0_0v (by simp) n12581_0_0t0
private theorem n12581_0_0j1 : SpanFeatureComponent (atomOwner ⟨12581,by decide⟩) 142 (⟨18626251,26214400,by decide,by decide⟩ : ℚ) (⟨982279,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12581_0_0v (by simp) n12581_0_0t1
private theorem n12581_0_0j2 : SpanFeatureComponent (atomOwner ⟨12581,by decide⟩) 142 (⟨18626251,26214400,by decide,by decide⟩ : ℚ) (⟨982279,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12581_0_0v (by simp) n12581_0_0t2
private theorem n12581_0_0j3 : SpanFeatureComponent (atomOwner ⟨12581,by decide⟩) 142 (⟨18626251,26214400,by decide,by decide⟩ : ℚ) (⟨982279,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12581_0_0v (by simp) n12581_0_0t3
private theorem n12581_0_0j5 : SpanFeatureComponent (atomOwner ⟨12581,by decide⟩) 142 (⟨18626251,26214400,by decide,by decide⟩ : ℚ) (⟨982279,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12581_0_0v (by simp) n12581_0_0t5
private theorem n12581_0_0j6 : SpanFeatureComponent (atomOwner ⟨12581,by decide⟩) 142 (⟨18626251,26214400,by decide,by decide⟩ : ℚ) (⟨982279,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12581_0_0v (fun _ => activeSpan142) n12581_0_0t6
private theorem n12581_0_0j7 : SpanFeatureComponent (atomOwner ⟨12581,by decide⟩) 142 (⟨18626251,26214400,by decide,by decide⟩ : ℚ) (⟨982279,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12581_0_0v (by simp) n12581_0_0t7
private theorem n12581_0_0j8 : SpanFeatureComponent (atomOwner ⟨12581,by decide⟩) 142 (⟨18626251,26214400,by decide,by decide⟩ : ℚ) (⟨982279,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12581_0_0v (by simp) n12581_0_0t8
private theorem n12581_0_0j9 : SpanFeatureComponent (atomOwner ⟨12581,by decide⟩) 142 (⟨18626251,26214400,by decide,by decide⟩ : ℚ) (⟨982279,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12581_0_0v (by simp) n12581_0_0t9
private theorem n12581_0_0j4 : SpanFeatureComponent (atomOwner ⟨12581,by decide⟩) 142 (⟨18626251,26214400,by decide,by decide⟩ : ℚ) (⟨982279,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12581_valid endpointValue12582_valid endpointPass12581_4
private theorem n12581_0_0j10 : SpanFeatureComponent (atomOwner ⟨12581,by decide⟩) 142 (⟨18626251,26214400,by decide,by decide⟩ : ℚ) (⟨982279,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12581_valid endpointValue12582_valid endpointPass12581_10
theorem atomReplay12581 : Numerics.SpanFeatureBounds (atomOwner ⟨12581,by decide⟩) (atomSpan ⟨12581,by decide⟩) (atomLeft ⟨12581,by decide⟩) (atomRight ⟨12581,by decide⟩) := by
  have hs : atomSpan ⟨12581,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12581,by decide⟩ = (⟨18626251,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12581,by decide⟩ = (⟨982279,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12581_0_0j0
  · exact n12581_0_0j1
  · exact n12581_0_0j2
  · exact n12581_0_0j3
  · exact n12581_0_0j4
  · exact n12581_0_0j5
  · exact n12581_0_0j6
  · exact n12581_0_0j7
  · exact n12581_0_0j8
  · exact n12581_0_0j9
  · exact n12581_0_0j10
private theorem n12582_0_0j0 : SpanFeatureComponent (atomOwner ⟨12582,by decide⟩) 142 (⟨982279,1382400,by decide,by decide⟩ : ℚ) (⟨100589051,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12582_0_0v (by simp) n12582_0_0t0
private theorem n12582_0_0j1 : SpanFeatureComponent (atomOwner ⟨12582,by decide⟩) 142 (⟨982279,1382400,by decide,by decide⟩ : ℚ) (⟨100589051,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12582_0_0v (by simp) n12582_0_0t1
private theorem n12582_0_0j2 : SpanFeatureComponent (atomOwner ⟨12582,by decide⟩) 142 (⟨982279,1382400,by decide,by decide⟩ : ℚ) (⟨100589051,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12582_0_0v (by simp) n12582_0_0t2
private theorem n12582_0_0j3 : SpanFeatureComponent (atomOwner ⟨12582,by decide⟩) 142 (⟨982279,1382400,by decide,by decide⟩ : ℚ) (⟨100589051,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12582_0_0v (by simp) n12582_0_0t3
private theorem n12582_0_0j5 : SpanFeatureComponent (atomOwner ⟨12582,by decide⟩) 142 (⟨982279,1382400,by decide,by decide⟩ : ℚ) (⟨100589051,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12582_0_0v (by simp) n12582_0_0t5
private theorem n12582_0_0j6 : SpanFeatureComponent (atomOwner ⟨12582,by decide⟩) 142 (⟨982279,1382400,by decide,by decide⟩ : ℚ) (⟨100589051,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12582_0_0v (fun _ => activeSpan142) n12582_0_0t6
private theorem n12582_0_0j7 : SpanFeatureComponent (atomOwner ⟨12582,by decide⟩) 142 (⟨982279,1382400,by decide,by decide⟩ : ℚ) (⟨100589051,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12582_0_0v (by simp) n12582_0_0t7
private theorem n12582_0_0j8 : SpanFeatureComponent (atomOwner ⟨12582,by decide⟩) 142 (⟨982279,1382400,by decide,by decide⟩ : ℚ) (⟨100589051,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12582_0_0v (by simp) n12582_0_0t8
private theorem n12582_0_0j9 : SpanFeatureComponent (atomOwner ⟨12582,by decide⟩) 142 (⟨982279,1382400,by decide,by decide⟩ : ℚ) (⟨100589051,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12582_0_0v (by simp) n12582_0_0t9
private theorem n12582_0_0j4 : SpanFeatureComponent (atomOwner ⟨12582,by decide⟩) 142 (⟨982279,1382400,by decide,by decide⟩ : ℚ) (⟨100589051,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12582_valid endpointValue12583_valid endpointPass12582_4
private theorem n12582_0_0j10 : SpanFeatureComponent (atomOwner ⟨12582,by decide⟩) 142 (⟨982279,1382400,by decide,by decide⟩ : ℚ) (⟨100589051,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12582_valid endpointValue12583_valid endpointPass12582_10
theorem atomReplay12582 : Numerics.SpanFeatureBounds (atomOwner ⟨12582,by decide⟩) (atomSpan ⟨12582,by decide⟩) (atomLeft ⟨12582,by decide⟩) (atomRight ⟨12582,by decide⟩) := by
  have hs : atomSpan ⟨12582,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12582,by decide⟩ = (⟨982279,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12582,by decide⟩ = (⟨100589051,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12582_0_0j0
  · exact n12582_0_0j1
  · exact n12582_0_0j2
  · exact n12582_0_0j3
  · exact n12582_0_0j4
  · exact n12582_0_0j5
  · exact n12582_0_0j6
  · exact n12582_0_0j7
  · exact n12582_0_0j8
  · exact n12582_0_0j9
  · exact n12582_0_0j10
private theorem n12583_0_0j0 : SpanFeatureComponent (atomOwner ⟨12583,by decide⟩) 142 (⟨100589051,141557760,by decide,by decide⟩ : ℚ) (⟨2328537,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12583_0_0v (by simp) n12583_0_0t0
private theorem n12583_0_0j1 : SpanFeatureComponent (atomOwner ⟨12583,by decide⟩) 142 (⟨100589051,141557760,by decide,by decide⟩ : ℚ) (⟨2328537,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12583_0_0v (by simp) n12583_0_0t1
private theorem n12583_0_0j2 : SpanFeatureComponent (atomOwner ⟨12583,by decide⟩) 142 (⟨100589051,141557760,by decide,by decide⟩ : ℚ) (⟨2328537,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12583_0_0v (by simp) n12583_0_0t2
private theorem n12583_0_0j3 : SpanFeatureComponent (atomOwner ⟨12583,by decide⟩) 142 (⟨100589051,141557760,by decide,by decide⟩ : ℚ) (⟨2328537,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12583_0_0v (by simp) n12583_0_0t3
private theorem n12583_0_0j5 : SpanFeatureComponent (atomOwner ⟨12583,by decide⟩) 142 (⟨100589051,141557760,by decide,by decide⟩ : ℚ) (⟨2328537,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12583_0_0v (by simp) n12583_0_0t5
private theorem n12583_0_0j6 : SpanFeatureComponent (atomOwner ⟨12583,by decide⟩) 142 (⟨100589051,141557760,by decide,by decide⟩ : ℚ) (⟨2328537,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12583_0_0v (fun _ => activeSpan142) n12583_0_0t6
private theorem n12583_0_0j7 : SpanFeatureComponent (atomOwner ⟨12583,by decide⟩) 142 (⟨100589051,141557760,by decide,by decide⟩ : ℚ) (⟨2328537,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12583_0_0v (by simp) n12583_0_0t7
private theorem n12583_0_0j8 : SpanFeatureComponent (atomOwner ⟨12583,by decide⟩) 142 (⟨100589051,141557760,by decide,by decide⟩ : ℚ) (⟨2328537,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12583_0_0v (by simp) n12583_0_0t8
private theorem n12583_0_0j9 : SpanFeatureComponent (atomOwner ⟨12583,by decide⟩) 142 (⟨100589051,141557760,by decide,by decide⟩ : ℚ) (⟨2328537,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12583_0_0v (by simp) n12583_0_0t9
private theorem n12583_0_0j4 : SpanFeatureComponent (atomOwner ⟨12583,by decide⟩) 142 (⟨100589051,141557760,by decide,by decide⟩ : ℚ) (⟨2328537,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12583_valid endpointValue12584_valid endpointPass12583_4
private theorem n12583_0_0j10 : SpanFeatureComponent (atomOwner ⟨12583,by decide⟩) 142 (⟨100589051,141557760,by decide,by decide⟩ : ℚ) (⟨2328537,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12583_valid endpointValue12584_valid endpointPass12583_10
theorem atomReplay12583 : Numerics.SpanFeatureBounds (atomOwner ⟨12583,by decide⟩) (atomSpan ⟨12583,by decide⟩) (atomLeft ⟨12583,by decide⟩) (atomRight ⟨12583,by decide⟩) := by
  have hs : atomSpan ⟨12583,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12583,by decide⟩ = (⟨100589051,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12583,by decide⟩ = (⟨2328537,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12583_0_0j0
  · exact n12583_0_0j1
  · exact n12583_0_0j2
  · exact n12583_0_0j3
  · exact n12583_0_0j4
  · exact n12583_0_0j5
  · exact n12583_0_0j6
  · exact n12583_0_0j7
  · exact n12583_0_0j8
  · exact n12583_0_0j9
  · exact n12583_0_0j10
private theorem n12584_0_0j0 : SpanFeatureComponent (atomOwner ⟨12584,by decide⟩) 142 (⟨2328537,3276800,by decide,by decide⟩ : ℚ) (⟨502983053,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12584_0_0v (by simp) n12584_0_0t0
private theorem n12584_0_0j1 : SpanFeatureComponent (atomOwner ⟨12584,by decide⟩) 142 (⟨2328537,3276800,by decide,by decide⟩ : ℚ) (⟨502983053,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12584_0_0v (by simp) n12584_0_0t1
private theorem n12584_0_0j2 : SpanFeatureComponent (atomOwner ⟨12584,by decide⟩) 142 (⟨2328537,3276800,by decide,by decide⟩ : ℚ) (⟨502983053,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12584_0_0v (by simp) n12584_0_0t2
private theorem n12584_0_0j3 : SpanFeatureComponent (atomOwner ⟨12584,by decide⟩) 142 (⟨2328537,3276800,by decide,by decide⟩ : ℚ) (⟨502983053,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12584_0_0v (by simp) n12584_0_0t3
private theorem n12584_0_0j5 : SpanFeatureComponent (atomOwner ⟨12584,by decide⟩) 142 (⟨2328537,3276800,by decide,by decide⟩ : ℚ) (⟨502983053,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12584_0_0v (by simp) n12584_0_0t5
private theorem n12584_0_0j6 : SpanFeatureComponent (atomOwner ⟨12584,by decide⟩) 142 (⟨2328537,3276800,by decide,by decide⟩ : ℚ) (⟨502983053,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12584_0_0v (fun _ => activeSpan142) n12584_0_0t6
private theorem n12584_0_0j7 : SpanFeatureComponent (atomOwner ⟨12584,by decide⟩) 142 (⟨2328537,3276800,by decide,by decide⟩ : ℚ) (⟨502983053,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12584_0_0v (by simp) n12584_0_0t7
private theorem n12584_0_0j8 : SpanFeatureComponent (atomOwner ⟨12584,by decide⟩) 142 (⟨2328537,3276800,by decide,by decide⟩ : ℚ) (⟨502983053,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12584_0_0v (by simp) n12584_0_0t8
private theorem n12584_0_0j9 : SpanFeatureComponent (atomOwner ⟨12584,by decide⟩) 142 (⟨2328537,3276800,by decide,by decide⟩ : ℚ) (⟨502983053,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12584_0_0v (by simp) n12584_0_0t9
private theorem n12584_0_0j4 : SpanFeatureComponent (atomOwner ⟨12584,by decide⟩) 142 (⟨2328537,3276800,by decide,by decide⟩ : ℚ) (⟨502983053,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12584_valid endpointValue12585_valid endpointPass12584_4
private theorem n12584_0_0j10 : SpanFeatureComponent (atomOwner ⟨12584,by decide⟩) 142 (⟨2328537,3276800,by decide,by decide⟩ : ℚ) (⟨502983053,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12584_valid endpointValue12585_valid endpointPass12584_10
theorem atomReplay12584 : Numerics.SpanFeatureBounds (atomOwner ⟨12584,by decide⟩) (atomSpan ⟨12584,by decide⟩) (atomLeft ⟨12584,by decide⟩) (atomRight ⟨12584,by decide⟩) := by
  have hs : atomSpan ⟨12584,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12584,by decide⟩ = (⟨2328537,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12584,by decide⟩ = (⟨502983053,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12584_0_0j0
  · exact n12584_0_0j1
  · exact n12584_0_0j2
  · exact n12584_0_0j3
  · exact n12584_0_0j4
  · exact n12584_0_0j5
  · exact n12584_0_0j6
  · exact n12584_0_0j7
  · exact n12584_0_0j8
  · exact n12584_0_0j9
  · exact n12584_0_0j10
private theorem n12585_0_0j0 : SpanFeatureComponent (atomOwner ⟨12585,by decide⟩) 142 (⟨502983053,707788800,by decide,by decide⟩ : ℚ) (⟨7859413,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12585_0_0v (by simp) n12585_0_0t0
private theorem n12585_0_0j1 : SpanFeatureComponent (atomOwner ⟨12585,by decide⟩) 142 (⟨502983053,707788800,by decide,by decide⟩ : ℚ) (⟨7859413,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12585_0_0v (by simp) n12585_0_0t1
private theorem n12585_0_0j2 : SpanFeatureComponent (atomOwner ⟨12585,by decide⟩) 142 (⟨502983053,707788800,by decide,by decide⟩ : ℚ) (⟨7859413,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12585_0_0v (by simp) n12585_0_0t2
private theorem n12585_0_0j3 : SpanFeatureComponent (atomOwner ⟨12585,by decide⟩) 142 (⟨502983053,707788800,by decide,by decide⟩ : ℚ) (⟨7859413,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12585_0_0v (by simp) n12585_0_0t3
private theorem n12585_0_0j5 : SpanFeatureComponent (atomOwner ⟨12585,by decide⟩) 142 (⟨502983053,707788800,by decide,by decide⟩ : ℚ) (⟨7859413,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12585_0_0v (by simp) n12585_0_0t5
private theorem n12585_0_0j6 : SpanFeatureComponent (atomOwner ⟨12585,by decide⟩) 142 (⟨502983053,707788800,by decide,by decide⟩ : ℚ) (⟨7859413,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12585_0_0v (fun _ => activeSpan142) n12585_0_0t6
private theorem n12585_0_0j7 : SpanFeatureComponent (atomOwner ⟨12585,by decide⟩) 142 (⟨502983053,707788800,by decide,by decide⟩ : ℚ) (⟨7859413,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12585_0_0v (by simp) n12585_0_0t7
private theorem n12585_0_0j8 : SpanFeatureComponent (atomOwner ⟨12585,by decide⟩) 142 (⟨502983053,707788800,by decide,by decide⟩ : ℚ) (⟨7859413,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12585_0_0v (by simp) n12585_0_0t8
private theorem n12585_0_0j9 : SpanFeatureComponent (atomOwner ⟨12585,by decide⟩) 142 (⟨502983053,707788800,by decide,by decide⟩ : ℚ) (⟨7859413,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12585_0_0v (by simp) n12585_0_0t9
private theorem n12585_0_0j4 : SpanFeatureComponent (atomOwner ⟨12585,by decide⟩) 142 (⟨502983053,707788800,by decide,by decide⟩ : ℚ) (⟨7859413,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12585_valid endpointValue12586_valid endpointPass12585_4
private theorem n12585_0_0j10 : SpanFeatureComponent (atomOwner ⟨12585,by decide⟩) 142 (⟨502983053,707788800,by decide,by decide⟩ : ℚ) (⟨7859413,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12585_valid endpointValue12586_valid endpointPass12585_10
theorem atomReplay12585 : Numerics.SpanFeatureBounds (atomOwner ⟨12585,by decide⟩) (atomSpan ⟨12585,by decide⟩) (atomLeft ⟨12585,by decide⟩) (atomRight ⟨12585,by decide⟩) := by
  have hs : atomSpan ⟨12585,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12585,by decide⟩ = (⟨502983053,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12585,by decide⟩ = (⟨7859413,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12585_0_0j0
  · exact n12585_0_0j1
  · exact n12585_0_0j2
  · exact n12585_0_0j3
  · exact n12585_0_0j4
  · exact n12585_0_0j5
  · exact n12585_0_0j6
  · exact n12585_0_0j7
  · exact n12585_0_0j8
  · exact n12585_0_0j9
  · exact n12585_0_0j10
private theorem n12586_0_0j0 : SpanFeatureComponent (atomOwner ⟨12586,by decide⟩) 142 (⟨7859413,11059200,by decide,by decide⟩ : ℚ) (⟨18630449,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12586_0_0v (by simp) n12586_0_0t0
private theorem n12586_0_0j1 : SpanFeatureComponent (atomOwner ⟨12586,by decide⟩) 142 (⟨7859413,11059200,by decide,by decide⟩ : ℚ) (⟨18630449,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12586_0_0v (by simp) n12586_0_0t1
private theorem n12586_0_0j2 : SpanFeatureComponent (atomOwner ⟨12586,by decide⟩) 142 (⟨7859413,11059200,by decide,by decide⟩ : ℚ) (⟨18630449,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12586_0_0v (by simp) n12586_0_0t2
private theorem n12586_0_0j3 : SpanFeatureComponent (atomOwner ⟨12586,by decide⟩) 142 (⟨7859413,11059200,by decide,by decide⟩ : ℚ) (⟨18630449,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12586_0_0v (by simp) n12586_0_0t3
private theorem n12586_0_0j5 : SpanFeatureComponent (atomOwner ⟨12586,by decide⟩) 142 (⟨7859413,11059200,by decide,by decide⟩ : ℚ) (⟨18630449,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12586_0_0v (by simp) n12586_0_0t5
private theorem n12586_0_0j6 : SpanFeatureComponent (atomOwner ⟨12586,by decide⟩) 142 (⟨7859413,11059200,by decide,by decide⟩ : ℚ) (⟨18630449,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12586_0_0v (fun _ => activeSpan142) n12586_0_0t6
private theorem n12586_0_0j7 : SpanFeatureComponent (atomOwner ⟨12586,by decide⟩) 142 (⟨7859413,11059200,by decide,by decide⟩ : ℚ) (⟨18630449,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12586_0_0v (by simp) n12586_0_0t7
private theorem n12586_0_0j8 : SpanFeatureComponent (atomOwner ⟨12586,by decide⟩) 142 (⟨7859413,11059200,by decide,by decide⟩ : ℚ) (⟨18630449,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12586_0_0v (by simp) n12586_0_0t8
private theorem n12586_0_0j9 : SpanFeatureComponent (atomOwner ⟨12586,by decide⟩) 142 (⟨7859413,11059200,by decide,by decide⟩ : ℚ) (⟨18630449,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12586_0_0v (by simp) n12586_0_0t9
private theorem n12586_0_0j4 : SpanFeatureComponent (atomOwner ⟨12586,by decide⟩) 142 (⟨7859413,11059200,by decide,by decide⟩ : ℚ) (⟨18630449,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12586_valid endpointValue12587_valid endpointPass12586_4
private theorem n12586_0_0j10 : SpanFeatureComponent (atomOwner ⟨12586,by decide⟩) 142 (⟨7859413,11059200,by decide,by decide⟩ : ℚ) (⟨18630449,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12586_valid endpointValue12587_valid endpointPass12586_10
theorem atomReplay12586 : Numerics.SpanFeatureBounds (atomOwner ⟨12586,by decide⟩) (atomSpan ⟨12586,by decide⟩) (atomLeft ⟨12586,by decide⟩) (atomRight ⟨12586,by decide⟩) := by
  have hs : atomSpan ⟨12586,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12586,by decide⟩ = (⟨7859413,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12586,by decide⟩ = (⟨18630449,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12586_0_0j0
  · exact n12586_0_0j1
  · exact n12586_0_0j2
  · exact n12586_0_0j3
  · exact n12586_0_0j4
  · exact n12586_0_0j5
  · exact n12586_0_0j6
  · exact n12586_0_0j7
  · exact n12586_0_0j8
  · exact n12586_0_0j9
  · exact n12586_0_0j10
private theorem n12587_0_0j0 : SpanFeatureComponent (atomOwner ⟨12587,by decide⟩) 142 (⟨18630449,26214400,by decide,by decide⟩ : ℚ) (⟨12576053,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12587_0_0v (by simp) n12587_0_0t0
private theorem n12587_0_0j1 : SpanFeatureComponent (atomOwner ⟨12587,by decide⟩) 142 (⟨18630449,26214400,by decide,by decide⟩ : ℚ) (⟨12576053,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12587_0_0v (by simp) n12587_0_0t1
private theorem n12587_0_0j2 : SpanFeatureComponent (atomOwner ⟨12587,by decide⟩) 142 (⟨18630449,26214400,by decide,by decide⟩ : ℚ) (⟨12576053,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12587_0_0v (by simp) n12587_0_0t2
private theorem n12587_0_0j3 : SpanFeatureComponent (atomOwner ⟨12587,by decide⟩) 142 (⟨18630449,26214400,by decide,by decide⟩ : ℚ) (⟨12576053,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12587_0_0v (by simp) n12587_0_0t3
private theorem n12587_0_0j5 : SpanFeatureComponent (atomOwner ⟨12587,by decide⟩) 142 (⟨18630449,26214400,by decide,by decide⟩ : ℚ) (⟨12576053,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12587_0_0v (by simp) n12587_0_0t5
private theorem n12587_0_0j6 : SpanFeatureComponent (atomOwner ⟨12587,by decide⟩) 142 (⟨18630449,26214400,by decide,by decide⟩ : ℚ) (⟨12576053,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12587_0_0v (fun _ => activeSpan142) n12587_0_0t6
private theorem n12587_0_0j7 : SpanFeatureComponent (atomOwner ⟨12587,by decide⟩) 142 (⟨18630449,26214400,by decide,by decide⟩ : ℚ) (⟨12576053,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12587_0_0v (by simp) n12587_0_0t7
private theorem n12587_0_0j8 : SpanFeatureComponent (atomOwner ⟨12587,by decide⟩) 142 (⟨18630449,26214400,by decide,by decide⟩ : ℚ) (⟨12576053,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12587_0_0v (by simp) n12587_0_0t8
private theorem n12587_0_0j9 : SpanFeatureComponent (atomOwner ⟨12587,by decide⟩) 142 (⟨18630449,26214400,by decide,by decide⟩ : ℚ) (⟨12576053,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12587_0_0v (by simp) n12587_0_0t9
private theorem n12587_0_0j4 : SpanFeatureComponent (atomOwner ⟨12587,by decide⟩) 142 (⟨18630449,26214400,by decide,by decide⟩ : ℚ) (⟨12576053,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12587_valid endpointValue12588_valid endpointPass12587_4
private theorem n12587_0_0j10 : SpanFeatureComponent (atomOwner ⟨12587,by decide⟩) 142 (⟨18630449,26214400,by decide,by decide⟩ : ℚ) (⟨12576053,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12587_valid endpointValue12588_valid endpointPass12587_10
theorem atomReplay12587 : Numerics.SpanFeatureBounds (atomOwner ⟨12587,by decide⟩) (atomSpan ⟨12587,by decide⟩) (atomLeft ⟨12587,by decide⟩) (atomRight ⟨12587,by decide⟩) := by
  have hs : atomSpan ⟨12587,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12587,by decide⟩ = (⟨18630449,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12587,by decide⟩ = (⟨12576053,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12587_0_0j0
  · exact n12587_0_0j1
  · exact n12587_0_0j2
  · exact n12587_0_0j3
  · exact n12587_0_0j4
  · exact n12587_0_0j5
  · exact n12587_0_0j6
  · exact n12587_0_0j7
  · exact n12587_0_0j8
  · exact n12587_0_0j9
  · exact n12587_0_0j10
private theorem n12588_0_0j0 : SpanFeatureComponent (atomOwner ⟨12588,by decide⟩) 142 (⟨12576053,17694720,by decide,by decide⟩ : ℚ) (⟨503062417,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12588_0_0v (by simp) n12588_0_0t0
private theorem n12588_0_0j1 : SpanFeatureComponent (atomOwner ⟨12588,by decide⟩) 142 (⟨12576053,17694720,by decide,by decide⟩ : ℚ) (⟨503062417,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12588_0_0v (by simp) n12588_0_0t1
private theorem n12588_0_0j2 : SpanFeatureComponent (atomOwner ⟨12588,by decide⟩) 142 (⟨12576053,17694720,by decide,by decide⟩ : ℚ) (⟨503062417,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12588_0_0v (by simp) n12588_0_0t2
private theorem n12588_0_0j3 : SpanFeatureComponent (atomOwner ⟨12588,by decide⟩) 142 (⟨12576053,17694720,by decide,by decide⟩ : ℚ) (⟨503062417,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12588_0_0v (by simp) n12588_0_0t3
private theorem n12588_0_0j5 : SpanFeatureComponent (atomOwner ⟨12588,by decide⟩) 142 (⟨12576053,17694720,by decide,by decide⟩ : ℚ) (⟨503062417,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12588_0_0v (by simp) n12588_0_0t5
private theorem n12588_0_0j6 : SpanFeatureComponent (atomOwner ⟨12588,by decide⟩) 142 (⟨12576053,17694720,by decide,by decide⟩ : ℚ) (⟨503062417,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12588_0_0v (fun _ => activeSpan142) n12588_0_0t6
private theorem n12588_0_0j7 : SpanFeatureComponent (atomOwner ⟨12588,by decide⟩) 142 (⟨12576053,17694720,by decide,by decide⟩ : ℚ) (⟨503062417,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12588_0_0v (by simp) n12588_0_0t7
private theorem n12588_0_0j8 : SpanFeatureComponent (atomOwner ⟨12588,by decide⟩) 142 (⟨12576053,17694720,by decide,by decide⟩ : ℚ) (⟨503062417,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12588_0_0v (by simp) n12588_0_0t8
private theorem n12588_0_0j9 : SpanFeatureComponent (atomOwner ⟨12588,by decide⟩) 142 (⟨12576053,17694720,by decide,by decide⟩ : ℚ) (⟨503062417,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12588_0_0v (by simp) n12588_0_0t9
private theorem n12588_0_0j4 : SpanFeatureComponent (atomOwner ⟨12588,by decide⟩) 142 (⟨12576053,17694720,by decide,by decide⟩ : ℚ) (⟨503062417,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12588_valid endpointValue12589_valid endpointPass12588_4
private theorem n12588_0_0j10 : SpanFeatureComponent (atomOwner ⟨12588,by decide⟩) 142 (⟨12576053,17694720,by decide,by decide⟩ : ℚ) (⟨503062417,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12588_valid endpointValue12589_valid endpointPass12588_10
theorem atomReplay12588 : Numerics.SpanFeatureBounds (atomOwner ⟨12588,by decide⟩) (atomSpan ⟨12588,by decide⟩) (atomLeft ⟨12588,by decide⟩) (atomRight ⟨12588,by decide⟩) := by
  have hs : atomSpan ⟨12588,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12588,by decide⟩ = (⟨12576053,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12588,by decide⟩ = (⟨503062417,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12588_0_0j0
  · exact n12588_0_0j1
  · exact n12588_0_0j2
  · exact n12588_0_0j3
  · exact n12588_0_0j4
  · exact n12588_0_0j5
  · exact n12588_0_0j6
  · exact n12588_0_0j7
  · exact n12588_0_0j8
  · exact n12588_0_0j9
  · exact n12588_0_0j10
private theorem n12589_0_0j0 : SpanFeatureComponent (atomOwner ⟨12589,by decide⟩) 142 (⟨503062417,707788800,by decide,by decide⟩ : ℚ) (⟨4549,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12589_0_0v (by simp) n12589_0_0t0
private theorem n12589_0_0j1 : SpanFeatureComponent (atomOwner ⟨12589,by decide⟩) 142 (⟨503062417,707788800,by decide,by decide⟩ : ℚ) (⟨4549,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12589_0_0v (by simp) n12589_0_0t1
private theorem n12589_0_0j2 : SpanFeatureComponent (atomOwner ⟨12589,by decide⟩) 142 (⟨503062417,707788800,by decide,by decide⟩ : ℚ) (⟨4549,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12589_0_0v (by simp) n12589_0_0t2
private theorem n12589_0_0j3 : SpanFeatureComponent (atomOwner ⟨12589,by decide⟩) 142 (⟨503062417,707788800,by decide,by decide⟩ : ℚ) (⟨4549,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12589_0_0v (by simp) n12589_0_0t3
private theorem n12589_0_0j5 : SpanFeatureComponent (atomOwner ⟨12589,by decide⟩) 142 (⟨503062417,707788800,by decide,by decide⟩ : ℚ) (⟨4549,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12589_0_0v (by simp) n12589_0_0t5
private theorem n12589_0_0j6 : SpanFeatureComponent (atomOwner ⟨12589,by decide⟩) 142 (⟨503062417,707788800,by decide,by decide⟩ : ℚ) (⟨4549,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12589_0_0v (fun _ => activeSpan142) n12589_0_0t6
private theorem n12589_0_0j7 : SpanFeatureComponent (atomOwner ⟨12589,by decide⟩) 142 (⟨503062417,707788800,by decide,by decide⟩ : ℚ) (⟨4549,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12589_0_0v (by simp) n12589_0_0t7
private theorem n12589_0_0j8 : SpanFeatureComponent (atomOwner ⟨12589,by decide⟩) 142 (⟨503062417,707788800,by decide,by decide⟩ : ℚ) (⟨4549,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12589_0_0v (by simp) n12589_0_0t8
private theorem n12589_0_0j9 : SpanFeatureComponent (atomOwner ⟨12589,by decide⟩) 142 (⟨503062417,707788800,by decide,by decide⟩ : ℚ) (⟨4549,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12589_0_0v (by simp) n12589_0_0t9
private theorem n12589_0_0j4 : SpanFeatureComponent (atomOwner ⟨12589,by decide⟩) 142 (⟨503062417,707788800,by decide,by decide⟩ : ℚ) (⟨4549,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12589_valid endpointValue12590_valid endpointPass12589_4
private theorem n12589_0_0j10 : SpanFeatureComponent (atomOwner ⟨12589,by decide⟩) 142 (⟨503062417,707788800,by decide,by decide⟩ : ℚ) (⟨4549,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12589_valid endpointValue12590_valid endpointPass12589_10
theorem atomReplay12589 : Numerics.SpanFeatureBounds (atomOwner ⟨12589,by decide⟩) (atomSpan ⟨12589,by decide⟩) (atomLeft ⟨12589,by decide⟩) (atomRight ⟨12589,by decide⟩) := by
  have hs : atomSpan ⟨12589,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12589,by decide⟩ = (⟨503062417,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12589,by decide⟩ = (⟨4549,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12589_0_0j0
  · exact n12589_0_0j1
  · exact n12589_0_0j2
  · exact n12589_0_0j3
  · exact n12589_0_0j4
  · exact n12589_0_0j5
  · exact n12589_0_0j6
  · exact n12589_0_0j7
  · exact n12589_0_0j8
  · exact n12589_0_0j9
  · exact n12589_0_0j10
private theorem n12590_0_0j0 : SpanFeatureComponent (atomOwner ⟨12590,by decide⟩) 142 (⟨4549,6400,by decide,by decide⟩ : ℚ) (⟨503103887,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12590_0_0v (by simp) n12590_0_0t0
private theorem n12590_0_0j1 : SpanFeatureComponent (atomOwner ⟨12590,by decide⟩) 142 (⟨4549,6400,by decide,by decide⟩ : ℚ) (⟨503103887,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12590_0_0v (by simp) n12590_0_0t1
private theorem n12590_0_0j2 : SpanFeatureComponent (atomOwner ⟨12590,by decide⟩) 142 (⟨4549,6400,by decide,by decide⟩ : ℚ) (⟨503103887,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12590_0_0v (by simp) n12590_0_0t2
private theorem n12590_0_0j3 : SpanFeatureComponent (atomOwner ⟨12590,by decide⟩) 142 (⟨4549,6400,by decide,by decide⟩ : ℚ) (⟨503103887,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12590_0_0v (by simp) n12590_0_0t3
private theorem n12590_0_0j5 : SpanFeatureComponent (atomOwner ⟨12590,by decide⟩) 142 (⟨4549,6400,by decide,by decide⟩ : ℚ) (⟨503103887,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12590_0_0v (by simp) n12590_0_0t5
private theorem n12590_0_0j6 : SpanFeatureComponent (atomOwner ⟨12590,by decide⟩) 142 (⟨4549,6400,by decide,by decide⟩ : ℚ) (⟨503103887,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12590_0_0v (fun _ => activeSpan142) n12590_0_0t6
private theorem n12590_0_0j7 : SpanFeatureComponent (atomOwner ⟨12590,by decide⟩) 142 (⟨4549,6400,by decide,by decide⟩ : ℚ) (⟨503103887,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12590_0_0v (by simp) n12590_0_0t7
private theorem n12590_0_0j8 : SpanFeatureComponent (atomOwner ⟨12590,by decide⟩) 142 (⟨4549,6400,by decide,by decide⟩ : ℚ) (⟨503103887,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12590_0_0v (by simp) n12590_0_0t8
private theorem n12590_0_0j9 : SpanFeatureComponent (atomOwner ⟨12590,by decide⟩) 142 (⟨4549,6400,by decide,by decide⟩ : ℚ) (⟨503103887,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12590_0_0v (by simp) n12590_0_0t9
private theorem n12590_0_0j4 : SpanFeatureComponent (atomOwner ⟨12590,by decide⟩) 142 (⟨4549,6400,by decide,by decide⟩ : ℚ) (⟨503103887,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12590_valid endpointValue12591_valid endpointPass12590_4
private theorem n12590_0_0j10 : SpanFeatureComponent (atomOwner ⟨12590,by decide⟩) 142 (⟨4549,6400,by decide,by decide⟩ : ℚ) (⟨503103887,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12590_valid endpointValue12591_valid endpointPass12590_10
theorem atomReplay12590 : Numerics.SpanFeatureBounds (atomOwner ⟨12590,by decide⟩) (atomSpan ⟨12590,by decide⟩) (atomLeft ⟨12590,by decide⟩) (atomRight ⟨12590,by decide⟩) := by
  have hs : atomSpan ⟨12590,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12590,by decide⟩ = (⟨4549,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12590,by decide⟩ = (⟨503103887,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12590_0_0j0
  · exact n12590_0_0j1
  · exact n12590_0_0j2
  · exact n12590_0_0j3
  · exact n12590_0_0j4
  · exact n12590_0_0j5
  · exact n12590_0_0j6
  · exact n12590_0_0j7
  · exact n12590_0_0j8
  · exact n12590_0_0j9
  · exact n12590_0_0j10
private theorem n12591_0_0j0 : SpanFeatureComponent (atomOwner ⟨12591,by decide⟩) 142 (⟨503103887,707788800,by decide,by decide⟩ : ℚ) (⟨62890631,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12591_0_0v (by simp) n12591_0_0t0
private theorem n12591_0_0j1 : SpanFeatureComponent (atomOwner ⟨12591,by decide⟩) 142 (⟨503103887,707788800,by decide,by decide⟩ : ℚ) (⟨62890631,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12591_0_0v (by simp) n12591_0_0t1
private theorem n12591_0_0j2 : SpanFeatureComponent (atomOwner ⟨12591,by decide⟩) 142 (⟨503103887,707788800,by decide,by decide⟩ : ℚ) (⟨62890631,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12591_0_0v (by simp) n12591_0_0t2
private theorem n12591_0_0j3 : SpanFeatureComponent (atomOwner ⟨12591,by decide⟩) 142 (⟨503103887,707788800,by decide,by decide⟩ : ℚ) (⟨62890631,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12591_0_0v (by simp) n12591_0_0t3
private theorem n12591_0_0j5 : SpanFeatureComponent (atomOwner ⟨12591,by decide⟩) 142 (⟨503103887,707788800,by decide,by decide⟩ : ℚ) (⟨62890631,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12591_0_0v (by simp) n12591_0_0t5
private theorem n12591_0_0j6 : SpanFeatureComponent (atomOwner ⟨12591,by decide⟩) 142 (⟨503103887,707788800,by decide,by decide⟩ : ℚ) (⟨62890631,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12591_0_0v (fun _ => activeSpan142) n12591_0_0t6
private theorem n12591_0_0j7 : SpanFeatureComponent (atomOwner ⟨12591,by decide⟩) 142 (⟨503103887,707788800,by decide,by decide⟩ : ℚ) (⟨62890631,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12591_0_0v (by simp) n12591_0_0t7
private theorem n12591_0_0j8 : SpanFeatureComponent (atomOwner ⟨12591,by decide⟩) 142 (⟨503103887,707788800,by decide,by decide⟩ : ℚ) (⟨62890631,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12591_0_0v (by simp) n12591_0_0t8
private theorem n12591_0_0j9 : SpanFeatureComponent (atomOwner ⟨12591,by decide⟩) 142 (⟨503103887,707788800,by decide,by decide⟩ : ℚ) (⟨62890631,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12591_0_0v (by simp) n12591_0_0t9
private theorem n12591_0_0j4 : SpanFeatureComponent (atomOwner ⟨12591,by decide⟩) 142 (⟨503103887,707788800,by decide,by decide⟩ : ℚ) (⟨62890631,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12591_valid endpointValue12592_valid endpointPass12591_4
private theorem n12591_0_0j10 : SpanFeatureComponent (atomOwner ⟨12591,by decide⟩) 142 (⟨503103887,707788800,by decide,by decide⟩ : ℚ) (⟨62890631,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12591_valid endpointValue12592_valid endpointPass12591_10
theorem atomReplay12591 : Numerics.SpanFeatureBounds (atomOwner ⟨12591,by decide⟩) (atomSpan ⟨12591,by decide⟩) (atomLeft ⟨12591,by decide⟩) (atomRight ⟨12591,by decide⟩) := by
  have hs : atomSpan ⟨12591,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12591,by decide⟩ = (⟨503103887,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12591,by decide⟩ = (⟨62890631,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12591_0_0j0
  · exact n12591_0_0j1
  · exact n12591_0_0j2
  · exact n12591_0_0j3
  · exact n12591_0_0j4
  · exact n12591_0_0j5
  · exact n12591_0_0j6
  · exact n12591_0_0j7
  · exact n12591_0_0j8
  · exact n12591_0_0j9
  · exact n12591_0_0j10
private theorem n12592_0_0j0 : SpanFeatureComponent (atomOwner ⟨12592,by decide⟩) 142 (⟨62890631,88473600,by decide,by decide⟩ : ℚ) (⟨3727011,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12592_0_0v (by simp) n12592_0_0t0
private theorem n12592_0_0j1 : SpanFeatureComponent (atomOwner ⟨12592,by decide⟩) 142 (⟨62890631,88473600,by decide,by decide⟩ : ℚ) (⟨3727011,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12592_0_0v (by simp) n12592_0_0t1
private theorem n12592_0_0j2 : SpanFeatureComponent (atomOwner ⟨12592,by decide⟩) 142 (⟨62890631,88473600,by decide,by decide⟩ : ℚ) (⟨3727011,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12592_0_0v (by simp) n12592_0_0t2
private theorem n12592_0_0j3 : SpanFeatureComponent (atomOwner ⟨12592,by decide⟩) 142 (⟨62890631,88473600,by decide,by decide⟩ : ℚ) (⟨3727011,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12592_0_0v (by simp) n12592_0_0t3
private theorem n12592_0_0j5 : SpanFeatureComponent (atomOwner ⟨12592,by decide⟩) 142 (⟨62890631,88473600,by decide,by decide⟩ : ℚ) (⟨3727011,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12592_0_0v (by simp) n12592_0_0t5
private theorem n12592_0_0j6 : SpanFeatureComponent (atomOwner ⟨12592,by decide⟩) 142 (⟨62890631,88473600,by decide,by decide⟩ : ℚ) (⟨3727011,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12592_0_0v (fun _ => activeSpan142) n12592_0_0t6
private theorem n12592_0_0j7 : SpanFeatureComponent (atomOwner ⟨12592,by decide⟩) 142 (⟨62890631,88473600,by decide,by decide⟩ : ℚ) (⟨3727011,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12592_0_0v (by simp) n12592_0_0t7
private theorem n12592_0_0j8 : SpanFeatureComponent (atomOwner ⟨12592,by decide⟩) 142 (⟨62890631,88473600,by decide,by decide⟩ : ℚ) (⟨3727011,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12592_0_0v (by simp) n12592_0_0t8
private theorem n12592_0_0j9 : SpanFeatureComponent (atomOwner ⟨12592,by decide⟩) 142 (⟨62890631,88473600,by decide,by decide⟩ : ℚ) (⟨3727011,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12592_0_0v (by simp) n12592_0_0t9
private theorem n12592_0_0j4 : SpanFeatureComponent (atomOwner ⟨12592,by decide⟩) 142 (⟨62890631,88473600,by decide,by decide⟩ : ℚ) (⟨3727011,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12592_valid endpointValue12593_valid endpointPass12592_4
private theorem n12592_0_0j10 : SpanFeatureComponent (atomOwner ⟨12592,by decide⟩) 142 (⟨62890631,88473600,by decide,by decide⟩ : ℚ) (⟨3727011,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12592_valid endpointValue12593_valid endpointPass12592_10
theorem atomReplay12592 : Numerics.SpanFeatureBounds (atomOwner ⟨12592,by decide⟩) (atomSpan ⟨12592,by decide⟩) (atomLeft ⟨12592,by decide⟩) (atomRight ⟨12592,by decide⟩) := by
  have hs : atomSpan ⟨12592,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12592,by decide⟩ = (⟨62890631,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12592,by decide⟩ = (⟨3727011,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12592_0_0j0
  · exact n12592_0_0j1
  · exact n12592_0_0j2
  · exact n12592_0_0j3
  · exact n12592_0_0j4
  · exact n12592_0_0j5
  · exact n12592_0_0j6
  · exact n12592_0_0j7
  · exact n12592_0_0j8
  · exact n12592_0_0j9
  · exact n12592_0_0j10
private theorem n12593_0_0j0 : SpanFeatureComponent (atomOwner ⟨12593,by decide⟩) 142 (⟨3727011,5242880,by decide,by decide⟩ : ℚ) (⟨7862003,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12593_0_0v (by simp) n12593_0_0t0
private theorem n12593_0_0j1 : SpanFeatureComponent (atomOwner ⟨12593,by decide⟩) 142 (⟨3727011,5242880,by decide,by decide⟩ : ℚ) (⟨7862003,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12593_0_0v (by simp) n12593_0_0t1
private theorem n12593_0_0j2 : SpanFeatureComponent (atomOwner ⟨12593,by decide⟩) 142 (⟨3727011,5242880,by decide,by decide⟩ : ℚ) (⟨7862003,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12593_0_0v (by simp) n12593_0_0t2
private theorem n12593_0_0j3 : SpanFeatureComponent (atomOwner ⟨12593,by decide⟩) 142 (⟨3727011,5242880,by decide,by decide⟩ : ℚ) (⟨7862003,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12593_0_0v (by simp) n12593_0_0t3
private theorem n12593_0_0j5 : SpanFeatureComponent (atomOwner ⟨12593,by decide⟩) 142 (⟨3727011,5242880,by decide,by decide⟩ : ℚ) (⟨7862003,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12593_0_0v (by simp) n12593_0_0t5
private theorem n12593_0_0j6 : SpanFeatureComponent (atomOwner ⟨12593,by decide⟩) 142 (⟨3727011,5242880,by decide,by decide⟩ : ℚ) (⟨7862003,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12593_0_0v (fun _ => activeSpan142) n12593_0_0t6
private theorem n12593_0_0j7 : SpanFeatureComponent (atomOwner ⟨12593,by decide⟩) 142 (⟨3727011,5242880,by decide,by decide⟩ : ℚ) (⟨7862003,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12593_0_0v (by simp) n12593_0_0t7
private theorem n12593_0_0j8 : SpanFeatureComponent (atomOwner ⟨12593,by decide⟩) 142 (⟨3727011,5242880,by decide,by decide⟩ : ℚ) (⟨7862003,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12593_0_0v (by simp) n12593_0_0t8
private theorem n12593_0_0j9 : SpanFeatureComponent (atomOwner ⟨12593,by decide⟩) 142 (⟨3727011,5242880,by decide,by decide⟩ : ℚ) (⟨7862003,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12593_0_0v (by simp) n12593_0_0t9
private theorem n12593_0_0j4 : SpanFeatureComponent (atomOwner ⟨12593,by decide⟩) 142 (⟨3727011,5242880,by decide,by decide⟩ : ℚ) (⟨7862003,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12593_valid endpointValue12594_valid endpointPass12593_4
private theorem n12593_0_0j10 : SpanFeatureComponent (atomOwner ⟨12593,by decide⟩) 142 (⟨3727011,5242880,by decide,by decide⟩ : ℚ) (⟨7862003,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12593_valid endpointValue12594_valid endpointPass12593_10
theorem atomReplay12593 : Numerics.SpanFeatureBounds (atomOwner ⟨12593,by decide⟩) (atomSpan ⟨12593,by decide⟩) (atomLeft ⟨12593,by decide⟩) (atomRight ⟨12593,by decide⟩) := by
  have hs : atomSpan ⟨12593,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12593,by decide⟩ = (⟨3727011,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12593,by decide⟩ = (⟨7862003,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12593_0_0j0
  · exact n12593_0_0j1
  · exact n12593_0_0j2
  · exact n12593_0_0j3
  · exact n12593_0_0j4
  · exact n12593_0_0j5
  · exact n12593_0_0j6
  · exact n12593_0_0j7
  · exact n12593_0_0j8
  · exact n12593_0_0j9
  · exact n12593_0_0j10
private theorem n12594_0_0j0 : SpanFeatureComponent (atomOwner ⟨12594,by decide⟩) 142 (⟨7862003,11059200,by decide,by decide⟩ : ℚ) (⟨503190163,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12594_0_0v (by simp) n12594_0_0t0
private theorem n12594_0_0j1 : SpanFeatureComponent (atomOwner ⟨12594,by decide⟩) 142 (⟨7862003,11059200,by decide,by decide⟩ : ℚ) (⟨503190163,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12594_0_0v (by simp) n12594_0_0t1
private theorem n12594_0_0j2 : SpanFeatureComponent (atomOwner ⟨12594,by decide⟩) 142 (⟨7862003,11059200,by decide,by decide⟩ : ℚ) (⟨503190163,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12594_0_0v (by simp) n12594_0_0t2
private theorem n12594_0_0j3 : SpanFeatureComponent (atomOwner ⟨12594,by decide⟩) 142 (⟨7862003,11059200,by decide,by decide⟩ : ℚ) (⟨503190163,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12594_0_0v (by simp) n12594_0_0t3
private theorem n12594_0_0j5 : SpanFeatureComponent (atomOwner ⟨12594,by decide⟩) 142 (⟨7862003,11059200,by decide,by decide⟩ : ℚ) (⟨503190163,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12594_0_0v (by simp) n12594_0_0t5
private theorem n12594_0_0j6 : SpanFeatureComponent (atomOwner ⟨12594,by decide⟩) 142 (⟨7862003,11059200,by decide,by decide⟩ : ℚ) (⟨503190163,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12594_0_0v (fun _ => activeSpan142) n12594_0_0t6
private theorem n12594_0_0j7 : SpanFeatureComponent (atomOwner ⟨12594,by decide⟩) 142 (⟨7862003,11059200,by decide,by decide⟩ : ℚ) (⟨503190163,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12594_0_0v (by simp) n12594_0_0t7
private theorem n12594_0_0j8 : SpanFeatureComponent (atomOwner ⟨12594,by decide⟩) 142 (⟨7862003,11059200,by decide,by decide⟩ : ℚ) (⟨503190163,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12594_0_0v (by simp) n12594_0_0t8
private theorem n12594_0_0j9 : SpanFeatureComponent (atomOwner ⟨12594,by decide⟩) 142 (⟨7862003,11059200,by decide,by decide⟩ : ℚ) (⟨503190163,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12594_0_0v (by simp) n12594_0_0t9
private theorem n12594_0_0j4 : SpanFeatureComponent (atomOwner ⟨12594,by decide⟩) 142 (⟨7862003,11059200,by decide,by decide⟩ : ℚ) (⟨503190163,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12594_valid endpointValue12595_valid endpointPass12594_4
private theorem n12594_0_0j10 : SpanFeatureComponent (atomOwner ⟨12594,by decide⟩) 142 (⟨7862003,11059200,by decide,by decide⟩ : ℚ) (⟨503190163,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12594_valid endpointValue12595_valid endpointPass12594_10
theorem atomReplay12594 : Numerics.SpanFeatureBounds (atomOwner ⟨12594,by decide⟩) (atomSpan ⟨12594,by decide⟩) (atomLeft ⟨12594,by decide⟩) (atomRight ⟨12594,by decide⟩) := by
  have hs : atomSpan ⟨12594,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12594,by decide⟩ = (⟨7862003,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12594,by decide⟩ = (⟨503190163,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12594_0_0j0
  · exact n12594_0_0j1
  · exact n12594_0_0j2
  · exact n12594_0_0j3
  · exact n12594_0_0j4
  · exact n12594_0_0j5
  · exact n12594_0_0j6
  · exact n12594_0_0j7
  · exact n12594_0_0j8
  · exact n12594_0_0j9
  · exact n12594_0_0j10
private theorem n12595_0_0j0 : SpanFeatureComponent (atomOwner ⟨12595,by decide⟩) 142 (⟨503190163,707788800,by decide,by decide⟩ : ℚ) (⟨2329687,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12595_0_0v (by simp) n12595_0_0t0
private theorem n12595_0_0j1 : SpanFeatureComponent (atomOwner ⟨12595,by decide⟩) 142 (⟨503190163,707788800,by decide,by decide⟩ : ℚ) (⟨2329687,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12595_0_0v (by simp) n12595_0_0t1
private theorem n12595_0_0j2 : SpanFeatureComponent (atomOwner ⟨12595,by decide⟩) 142 (⟨503190163,707788800,by decide,by decide⟩ : ℚ) (⟨2329687,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12595_0_0v (by simp) n12595_0_0t2
private theorem n12595_0_0j3 : SpanFeatureComponent (atomOwner ⟨12595,by decide⟩) 142 (⟨503190163,707788800,by decide,by decide⟩ : ℚ) (⟨2329687,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12595_0_0v (by simp) n12595_0_0t3
private theorem n12595_0_0j5 : SpanFeatureComponent (atomOwner ⟨12595,by decide⟩) 142 (⟨503190163,707788800,by decide,by decide⟩ : ℚ) (⟨2329687,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12595_0_0v (by simp) n12595_0_0t5
private theorem n12595_0_0j6 : SpanFeatureComponent (atomOwner ⟨12595,by decide⟩) 142 (⟨503190163,707788800,by decide,by decide⟩ : ℚ) (⟨2329687,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12595_0_0v (fun _ => activeSpan142) n12595_0_0t6
private theorem n12595_0_0j7 : SpanFeatureComponent (atomOwner ⟨12595,by decide⟩) 142 (⟨503190163,707788800,by decide,by decide⟩ : ℚ) (⟨2329687,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12595_0_0v (by simp) n12595_0_0t7
private theorem n12595_0_0j8 : SpanFeatureComponent (atomOwner ⟨12595,by decide⟩) 142 (⟨503190163,707788800,by decide,by decide⟩ : ℚ) (⟨2329687,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12595_0_0v (by simp) n12595_0_0t8
private theorem n12595_0_0j9 : SpanFeatureComponent (atomOwner ⟨12595,by decide⟩) 142 (⟨503190163,707788800,by decide,by decide⟩ : ℚ) (⟨2329687,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12595_0_0v (by simp) n12595_0_0t9
private theorem n12595_0_0j4 : SpanFeatureComponent (atomOwner ⟨12595,by decide⟩) 142 (⟨503190163,707788800,by decide,by decide⟩ : ℚ) (⟨2329687,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12595_valid endpointValue12596_valid endpointPass12595_4
private theorem n12595_0_0j10 : SpanFeatureComponent (atomOwner ⟨12595,by decide⟩) 142 (⟨503190163,707788800,by decide,by decide⟩ : ℚ) (⟨2329687,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12595_valid endpointValue12596_valid endpointPass12595_10
theorem atomReplay12595 : Numerics.SpanFeatureBounds (atomOwner ⟨12595,by decide⟩) (atomSpan ⟨12595,by decide⟩) (atomLeft ⟨12595,by decide⟩) (atomRight ⟨12595,by decide⟩) := by
  have hs : atomSpan ⟨12595,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12595,by decide⟩ = (⟨503190163,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12595,by decide⟩ = (⟨2329687,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12595_0_0j0
  · exact n12595_0_0j1
  · exact n12595_0_0j2
  · exact n12595_0_0j3
  · exact n12595_0_0j4
  · exact n12595_0_0j5
  · exact n12595_0_0j6
  · exact n12595_0_0j7
  · exact n12595_0_0j8
  · exact n12595_0_0j9
  · exact n12595_0_0j10
private theorem n12596_0_0j0 : SpanFeatureComponent (atomOwner ⟨12596,by decide⟩) 142 (⟨2329687,3276800,by decide,by decide⟩ : ℚ) (⟨503234873,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12596_0_0v (by simp) n12596_0_0t0
private theorem n12596_0_0j1 : SpanFeatureComponent (atomOwner ⟨12596,by decide⟩) 142 (⟨2329687,3276800,by decide,by decide⟩ : ℚ) (⟨503234873,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12596_0_0v (by simp) n12596_0_0t1
private theorem n12596_0_0j2 : SpanFeatureComponent (atomOwner ⟨12596,by decide⟩) 142 (⟨2329687,3276800,by decide,by decide⟩ : ℚ) (⟨503234873,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12596_0_0v (by simp) n12596_0_0t2
private theorem n12596_0_0j3 : SpanFeatureComponent (atomOwner ⟨12596,by decide⟩) 142 (⟨2329687,3276800,by decide,by decide⟩ : ℚ) (⟨503234873,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12596_0_0v (by simp) n12596_0_0t3
private theorem n12596_0_0j5 : SpanFeatureComponent (atomOwner ⟨12596,by decide⟩) 142 (⟨2329687,3276800,by decide,by decide⟩ : ℚ) (⟨503234873,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12596_0_0v (by simp) n12596_0_0t5
private theorem n12596_0_0j6 : SpanFeatureComponent (atomOwner ⟨12596,by decide⟩) 142 (⟨2329687,3276800,by decide,by decide⟩ : ℚ) (⟨503234873,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12596_0_0v (fun _ => activeSpan142) n12596_0_0t6
private theorem n12596_0_0j7 : SpanFeatureComponent (atomOwner ⟨12596,by decide⟩) 142 (⟨2329687,3276800,by decide,by decide⟩ : ℚ) (⟨503234873,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12596_0_0v (by simp) n12596_0_0t7
private theorem n12596_0_0j8 : SpanFeatureComponent (atomOwner ⟨12596,by decide⟩) 142 (⟨2329687,3276800,by decide,by decide⟩ : ℚ) (⟨503234873,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12596_0_0v (by simp) n12596_0_0t8
private theorem n12596_0_0j9 : SpanFeatureComponent (atomOwner ⟨12596,by decide⟩) 142 (⟨2329687,3276800,by decide,by decide⟩ : ℚ) (⟨503234873,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12596_0_0v (by simp) n12596_0_0t9
private theorem n12596_0_0j4 : SpanFeatureComponent (atomOwner ⟨12596,by decide⟩) 142 (⟨2329687,3276800,by decide,by decide⟩ : ℚ) (⟨503234873,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12596_valid endpointValue12597_valid endpointPass12596_4
private theorem n12596_0_0j10 : SpanFeatureComponent (atomOwner ⟨12596,by decide⟩) 142 (⟨2329687,3276800,by decide,by decide⟩ : ℚ) (⟨503234873,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12596_valid endpointValue12597_valid endpointPass12596_10
theorem atomReplay12596 : Numerics.SpanFeatureBounds (atomOwner ⟨12596,by decide⟩) (atomSpan ⟨12596,by decide⟩) (atomLeft ⟨12596,by decide⟩) (atomRight ⟨12596,by decide⟩) := by
  have hs : atomSpan ⟨12596,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12596,by decide⟩ = (⟨2329687,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12596,by decide⟩ = (⟨503234873,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12596_0_0j0
  · exact n12596_0_0j1
  · exact n12596_0_0j2
  · exact n12596_0_0j3
  · exact n12596_0_0j4
  · exact n12596_0_0j5
  · exact n12596_0_0j6
  · exact n12596_0_0j7
  · exact n12596_0_0j8
  · exact n12596_0_0j9
  · exact n12596_0_0j10
private theorem n12597_0_0j0 : SpanFeatureComponent (atomOwner ⟨12597,by decide⟩) 142 (⟨503234873,707788800,by decide,by decide⟩ : ℚ) (⟨39317,55296,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12597_0_0v (by simp) n12597_0_0t0
private theorem n12597_0_0j1 : SpanFeatureComponent (atomOwner ⟨12597,by decide⟩) 142 (⟨503234873,707788800,by decide,by decide⟩ : ℚ) (⟨39317,55296,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12597_0_0v (by simp) n12597_0_0t1
private theorem n12597_0_0j2 : SpanFeatureComponent (atomOwner ⟨12597,by decide⟩) 142 (⟨503234873,707788800,by decide,by decide⟩ : ℚ) (⟨39317,55296,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12597_0_0v (by simp) n12597_0_0t2
private theorem n12597_0_0j3 : SpanFeatureComponent (atomOwner ⟨12597,by decide⟩) 142 (⟨503234873,707788800,by decide,by decide⟩ : ℚ) (⟨39317,55296,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12597_0_0v (by simp) n12597_0_0t3
private theorem n12597_0_0j5 : SpanFeatureComponent (atomOwner ⟨12597,by decide⟩) 142 (⟨503234873,707788800,by decide,by decide⟩ : ℚ) (⟨39317,55296,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12597_0_0v (by simp) n12597_0_0t5
private theorem n12597_0_0j6 : SpanFeatureComponent (atomOwner ⟨12597,by decide⟩) 142 (⟨503234873,707788800,by decide,by decide⟩ : ℚ) (⟨39317,55296,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12597_0_0v (fun _ => activeSpan142) n12597_0_0t6
private theorem n12597_0_0j7 : SpanFeatureComponent (atomOwner ⟨12597,by decide⟩) 142 (⟨503234873,707788800,by decide,by decide⟩ : ℚ) (⟨39317,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12597_0_0v (by simp) n12597_0_0t7
private theorem n12597_0_0j8 : SpanFeatureComponent (atomOwner ⟨12597,by decide⟩) 142 (⟨503234873,707788800,by decide,by decide⟩ : ℚ) (⟨39317,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12597_0_0v (by simp) n12597_0_0t8
private theorem n12597_0_0j9 : SpanFeatureComponent (atomOwner ⟨12597,by decide⟩) 142 (⟨503234873,707788800,by decide,by decide⟩ : ℚ) (⟨39317,55296,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12597_0_0v (by simp) n12597_0_0t9
private theorem n12597_0_0j4 : SpanFeatureComponent (atomOwner ⟨12597,by decide⟩) 142 (⟨503234873,707788800,by decide,by decide⟩ : ℚ) (⟨39317,55296,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12597_valid endpointValue12598_valid endpointPass12597_4
private theorem n12597_0_0j10 : SpanFeatureComponent (atomOwner ⟨12597,by decide⟩) 142 (⟨503234873,707788800,by decide,by decide⟩ : ℚ) (⟨39317,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12597_valid endpointValue12598_valid endpointPass12597_10
theorem atomReplay12597 : Numerics.SpanFeatureBounds (atomOwner ⟨12597,by decide⟩) (atomSpan ⟨12597,by decide⟩) (atomLeft ⟨12597,by decide⟩) (atomRight ⟨12597,by decide⟩) := by
  have hs : atomSpan ⟨12597,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12597,by decide⟩ = (⟨503234873,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12597,by decide⟩ = (⟨39317,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12597_0_0j0
  · exact n12597_0_0j1
  · exact n12597_0_0j2
  · exact n12597_0_0j3
  · exact n12597_0_0j4
  · exact n12597_0_0j5
  · exact n12597_0_0j6
  · exact n12597_0_0j7
  · exact n12597_0_0j8
  · exact n12597_0_0j9
  · exact n12597_0_0j10
private theorem n12598_0_0j0 : SpanFeatureComponent (atomOwner ⟨12598,by decide⟩) 142 (⟨39317,55296,by decide,by decide⟩ : ℚ) (⟨18640021,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12598_0_0v (by simp) n12598_0_0t0
private theorem n12598_0_0j1 : SpanFeatureComponent (atomOwner ⟨12598,by decide⟩) 142 (⟨39317,55296,by decide,by decide⟩ : ℚ) (⟨18640021,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12598_0_0v (by simp) n12598_0_0t1
private theorem n12598_0_0j2 : SpanFeatureComponent (atomOwner ⟨12598,by decide⟩) 142 (⟨39317,55296,by decide,by decide⟩ : ℚ) (⟨18640021,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12598_0_0v (by simp) n12598_0_0t2
private theorem n12598_0_0j3 : SpanFeatureComponent (atomOwner ⟨12598,by decide⟩) 142 (⟨39317,55296,by decide,by decide⟩ : ℚ) (⟨18640021,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12598_0_0v (by simp) n12598_0_0t3
private theorem n12598_0_0j5 : SpanFeatureComponent (atomOwner ⟨12598,by decide⟩) 142 (⟨39317,55296,by decide,by decide⟩ : ℚ) (⟨18640021,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12598_0_0v (by simp) n12598_0_0t5
private theorem n12598_0_0j6 : SpanFeatureComponent (atomOwner ⟨12598,by decide⟩) 142 (⟨39317,55296,by decide,by decide⟩ : ℚ) (⟨18640021,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12598_0_0v (fun _ => activeSpan142) n12598_0_0t6
private theorem n12598_0_0j7 : SpanFeatureComponent (atomOwner ⟨12598,by decide⟩) 142 (⟨39317,55296,by decide,by decide⟩ : ℚ) (⟨18640021,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12598_0_0v (by simp) n12598_0_0t7
private theorem n12598_0_0j8 : SpanFeatureComponent (atomOwner ⟨12598,by decide⟩) 142 (⟨39317,55296,by decide,by decide⟩ : ℚ) (⟨18640021,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12598_0_0v (by simp) n12598_0_0t8
private theorem n12598_0_0j9 : SpanFeatureComponent (atomOwner ⟨12598,by decide⟩) 142 (⟨39317,55296,by decide,by decide⟩ : ℚ) (⟨18640021,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12598_0_0v (by simp) n12598_0_0t9
private theorem n12598_0_0j4 : SpanFeatureComponent (atomOwner ⟨12598,by decide⟩) 142 (⟨39317,55296,by decide,by decide⟩ : ℚ) (⟨18640021,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12598_valid endpointValue12599_valid endpointPass12598_4
private theorem n12598_0_0j10 : SpanFeatureComponent (atomOwner ⟨12598,by decide⟩) 142 (⟨39317,55296,by decide,by decide⟩ : ℚ) (⟨18640021,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12598_valid endpointValue12599_valid endpointPass12598_10
theorem atomReplay12598 : Numerics.SpanFeatureBounds (atomOwner ⟨12598,by decide⟩) (atomSpan ⟨12598,by decide⟩) (atomLeft ⟨12598,by decide⟩) (atomRight ⟨12598,by decide⟩) := by
  have hs : atomSpan ⟨12598,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12598,by decide⟩ = (⟨39317,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12598,by decide⟩ = (⟨18640021,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12598_0_0j0
  · exact n12598_0_0j1
  · exact n12598_0_0j2
  · exact n12598_0_0j3
  · exact n12598_0_0j4
  · exact n12598_0_0j5
  · exact n12598_0_0j6
  · exact n12598_0_0j7
  · exact n12598_0_0j8
  · exact n12598_0_0j9
  · exact n12598_0_0j10
private theorem n12599_0_0j0 : SpanFeatureComponent (atomOwner ⟨12599,by decide⟩) 142 (⟨18640021,26214400,by decide,by decide⟩ : ℚ) (⟨62912971,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12599_0_0v (by simp) n12599_0_0t0
private theorem n12599_0_0j1 : SpanFeatureComponent (atomOwner ⟨12599,by decide⟩) 142 (⟨18640021,26214400,by decide,by decide⟩ : ℚ) (⟨62912971,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12599_0_0v (by simp) n12599_0_0t1
private theorem n12599_0_0j2 : SpanFeatureComponent (atomOwner ⟨12599,by decide⟩) 142 (⟨18640021,26214400,by decide,by decide⟩ : ℚ) (⟨62912971,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12599_0_0v (by simp) n12599_0_0t2
private theorem n12599_0_0j3 : SpanFeatureComponent (atomOwner ⟨12599,by decide⟩) 142 (⟨18640021,26214400,by decide,by decide⟩ : ℚ) (⟨62912971,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12599_0_0v (by simp) n12599_0_0t3
private theorem n12599_0_0j5 : SpanFeatureComponent (atomOwner ⟨12599,by decide⟩) 142 (⟨18640021,26214400,by decide,by decide⟩ : ℚ) (⟨62912971,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12599_0_0v (by simp) n12599_0_0t5
private theorem n12599_0_0j6 : SpanFeatureComponent (atomOwner ⟨12599,by decide⟩) 142 (⟨18640021,26214400,by decide,by decide⟩ : ℚ) (⟨62912971,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12599_0_0v (fun _ => activeSpan142) n12599_0_0t6
private theorem n12599_0_0j7 : SpanFeatureComponent (atomOwner ⟨12599,by decide⟩) 142 (⟨18640021,26214400,by decide,by decide⟩ : ℚ) (⟨62912971,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12599_0_0v (by simp) n12599_0_0t7
private theorem n12599_0_0j8 : SpanFeatureComponent (atomOwner ⟨12599,by decide⟩) 142 (⟨18640021,26214400,by decide,by decide⟩ : ℚ) (⟨62912971,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12599_0_0v (by simp) n12599_0_0t8
private theorem n12599_0_0j9 : SpanFeatureComponent (atomOwner ⟨12599,by decide⟩) 142 (⟨18640021,26214400,by decide,by decide⟩ : ℚ) (⟨62912971,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12599_0_0v (by simp) n12599_0_0t9
private theorem n12599_0_0j4 : SpanFeatureComponent (atomOwner ⟨12599,by decide⟩) 142 (⟨18640021,26214400,by decide,by decide⟩ : ℚ) (⟨62912971,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12599_valid endpointValue12600_valid endpointPass12599_4
private theorem n12599_0_0j10 : SpanFeatureComponent (atomOwner ⟨12599,by decide⟩) 142 (⟨18640021,26214400,by decide,by decide⟩ : ℚ) (⟨62912971,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12599_valid endpointValue12600_valid endpointPass12599_10
theorem atomReplay12599 : Numerics.SpanFeatureBounds (atomOwner ⟨12599,by decide⟩) (atomSpan ⟨12599,by decide⟩) (atomLeft ⟨12599,by decide⟩) (atomRight ⟨12599,by decide⟩) := by
  have hs : atomSpan ⟨12599,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12599,by decide⟩ = (⟨18640021,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12599,by decide⟩ = (⟨62912971,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12599_0_0j0
  · exact n12599_0_0j1
  · exact n12599_0_0j2
  · exact n12599_0_0j3
  · exact n12599_0_0j4
  · exact n12599_0_0j5
  · exact n12599_0_0j6
  · exact n12599_0_0j7
  · exact n12599_0_0j8
  · exact n12599_0_0j9
  · exact n12599_0_0j10
private theorem n12600_0_0j0 : SpanFeatureComponent (atomOwner ⟨12600,by decide⟩) 142 (⟨62912971,88473600,by decide,by decide⟩ : ℚ) (⟨503327197,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12600_0_0v (by simp) n12600_0_0t0
private theorem n12600_0_0j1 : SpanFeatureComponent (atomOwner ⟨12600,by decide⟩) 142 (⟨62912971,88473600,by decide,by decide⟩ : ℚ) (⟨503327197,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12600_0_0v (by simp) n12600_0_0t1
private theorem n12600_0_0j2 : SpanFeatureComponent (atomOwner ⟨12600,by decide⟩) 142 (⟨62912971,88473600,by decide,by decide⟩ : ℚ) (⟨503327197,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12600_0_0v (by simp) n12600_0_0t2
private theorem n12600_0_0j3 : SpanFeatureComponent (atomOwner ⟨12600,by decide⟩) 142 (⟨62912971,88473600,by decide,by decide⟩ : ℚ) (⟨503327197,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12600_0_0v (by simp) n12600_0_0t3
private theorem n12600_0_0j5 : SpanFeatureComponent (atomOwner ⟨12600,by decide⟩) 142 (⟨62912971,88473600,by decide,by decide⟩ : ℚ) (⟨503327197,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12600_0_0v (by simp) n12600_0_0t5
private theorem n12600_0_0j6 : SpanFeatureComponent (atomOwner ⟨12600,by decide⟩) 142 (⟨62912971,88473600,by decide,by decide⟩ : ℚ) (⟨503327197,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12600_0_0v (fun _ => activeSpan142) n12600_0_0t6
private theorem n12600_0_0j7 : SpanFeatureComponent (atomOwner ⟨12600,by decide⟩) 142 (⟨62912971,88473600,by decide,by decide⟩ : ℚ) (⟨503327197,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12600_0_0v (by simp) n12600_0_0t7
private theorem n12600_0_0j8 : SpanFeatureComponent (atomOwner ⟨12600,by decide⟩) 142 (⟨62912971,88473600,by decide,by decide⟩ : ℚ) (⟨503327197,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12600_0_0v (by simp) n12600_0_0t8
private theorem n12600_0_0j9 : SpanFeatureComponent (atomOwner ⟨12600,by decide⟩) 142 (⟨62912971,88473600,by decide,by decide⟩ : ℚ) (⟨503327197,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12600_0_0v (by simp) n12600_0_0t9
private theorem n12600_0_0j4 : SpanFeatureComponent (atomOwner ⟨12600,by decide⟩) 142 (⟨62912971,88473600,by decide,by decide⟩ : ℚ) (⟨503327197,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12600_valid endpointValue12601_valid endpointPass12600_4
private theorem n12600_0_0j10 : SpanFeatureComponent (atomOwner ⟨12600,by decide⟩) 142 (⟨62912971,88473600,by decide,by decide⟩ : ℚ) (⟨503327197,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12600_valid endpointValue12601_valid endpointPass12600_10
theorem atomReplay12600 : Numerics.SpanFeatureBounds (atomOwner ⟨12600,by decide⟩) (atomSpan ⟨12600,by decide⟩) (atomLeft ⟨12600,by decide⟩) (atomRight ⟨12600,by decide⟩) := by
  have hs : atomSpan ⟨12600,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12600,by decide⟩ = (⟨62912971,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12600,by decide⟩ = (⟨503327197,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12600_0_0j0
  · exact n12600_0_0j1
  · exact n12600_0_0j2
  · exact n12600_0_0j3
  · exact n12600_0_0j4
  · exact n12600_0_0j5
  · exact n12600_0_0j6
  · exact n12600_0_0j7
  · exact n12600_0_0j8
  · exact n12600_0_0j9
  · exact n12600_0_0j10
private theorem n12601_0_0j0 : SpanFeatureComponent (atomOwner ⟨12601,by decide⟩) 142 (⟨503327197,707788800,by decide,by decide⟩ : ℚ) (⟨291291,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12601_0_0v (by simp) n12601_0_0t0
private theorem n12601_0_0j1 : SpanFeatureComponent (atomOwner ⟨12601,by decide⟩) 142 (⟨503327197,707788800,by decide,by decide⟩ : ℚ) (⟨291291,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12601_0_0v (by simp) n12601_0_0t1
private theorem n12601_0_0j2 : SpanFeatureComponent (atomOwner ⟨12601,by decide⟩) 142 (⟨503327197,707788800,by decide,by decide⟩ : ℚ) (⟨291291,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12601_0_0v (by simp) n12601_0_0t2
private theorem n12601_0_0j3 : SpanFeatureComponent (atomOwner ⟨12601,by decide⟩) 142 (⟨503327197,707788800,by decide,by decide⟩ : ℚ) (⟨291291,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12601_0_0v (by simp) n12601_0_0t3
private theorem n12601_0_0j5 : SpanFeatureComponent (atomOwner ⟨12601,by decide⟩) 142 (⟨503327197,707788800,by decide,by decide⟩ : ℚ) (⟨291291,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12601_0_0v (by simp) n12601_0_0t5
private theorem n12601_0_0j6 : SpanFeatureComponent (atomOwner ⟨12601,by decide⟩) 142 (⟨503327197,707788800,by decide,by decide⟩ : ℚ) (⟨291291,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12601_0_0v (fun _ => activeSpan142) n12601_0_0t6
private theorem n12601_0_0j7 : SpanFeatureComponent (atomOwner ⟨12601,by decide⟩) 142 (⟨503327197,707788800,by decide,by decide⟩ : ℚ) (⟨291291,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12601_0_0v (by simp) n12601_0_0t7
private theorem n12601_0_0j8 : SpanFeatureComponent (atomOwner ⟨12601,by decide⟩) 142 (⟨503327197,707788800,by decide,by decide⟩ : ℚ) (⟨291291,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12601_0_0v (by simp) n12601_0_0t8
private theorem n12601_0_0j9 : SpanFeatureComponent (atomOwner ⟨12601,by decide⟩) 142 (⟨503327197,707788800,by decide,by decide⟩ : ℚ) (⟨291291,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12601_0_0v (by simp) n12601_0_0t9
private theorem n12601_0_0j4 : SpanFeatureComponent (atomOwner ⟨12601,by decide⟩) 142 (⟨503327197,707788800,by decide,by decide⟩ : ℚ) (⟨291291,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12601_valid endpointValue12602_valid endpointPass12601_4
private theorem n12601_0_0j10 : SpanFeatureComponent (atomOwner ⟨12601,by decide⟩) 142 (⟨503327197,707788800,by decide,by decide⟩ : ℚ) (⟨291291,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12601_valid endpointValue12602_valid endpointPass12601_10
theorem atomReplay12601 : Numerics.SpanFeatureBounds (atomOwner ⟨12601,by decide⟩) (atomSpan ⟨12601,by decide⟩) (atomLeft ⟨12601,by decide⟩) (atomRight ⟨12601,by decide⟩) := by
  have hs : atomSpan ⟨12601,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12601,by decide⟩ = (⟨503327197,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12601,by decide⟩ = (⟨291291,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12601_0_0j0
  · exact n12601_0_0j1
  · exact n12601_0_0j2
  · exact n12601_0_0j3
  · exact n12601_0_0j4
  · exact n12601_0_0j5
  · exact n12601_0_0j6
  · exact n12601_0_0j7
  · exact n12601_0_0j8
  · exact n12601_0_0j9
  · exact n12601_0_0j10
private theorem n12602_0_0j0 : SpanFeatureComponent (atomOwner ⟨12602,by decide⟩) 142 (⟨291291,409600,by decide,by decide⟩ : ℚ) (⟨100674943,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12602_0_0v (by simp) n12602_0_0t0
private theorem n12602_0_0j1 : SpanFeatureComponent (atomOwner ⟨12602,by decide⟩) 142 (⟨291291,409600,by decide,by decide⟩ : ℚ) (⟨100674943,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12602_0_0v (by simp) n12602_0_0t1
private theorem n12602_0_0j2 : SpanFeatureComponent (atomOwner ⟨12602,by decide⟩) 142 (⟨291291,409600,by decide,by decide⟩ : ℚ) (⟨100674943,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12602_0_0v (by simp) n12602_0_0t2
private theorem n12602_0_0j3 : SpanFeatureComponent (atomOwner ⟨12602,by decide⟩) 142 (⟨291291,409600,by decide,by decide⟩ : ℚ) (⟨100674943,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12602_0_0v (by simp) n12602_0_0t3
private theorem n12602_0_0j5 : SpanFeatureComponent (atomOwner ⟨12602,by decide⟩) 142 (⟨291291,409600,by decide,by decide⟩ : ℚ) (⟨100674943,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12602_0_0v (by simp) n12602_0_0t5
private theorem n12602_0_0j6 : SpanFeatureComponent (atomOwner ⟨12602,by decide⟩) 142 (⟨291291,409600,by decide,by decide⟩ : ℚ) (⟨100674943,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12602_0_0v (fun _ => activeSpan142) n12602_0_0t6
private theorem n12602_0_0j7 : SpanFeatureComponent (atomOwner ⟨12602,by decide⟩) 142 (⟨291291,409600,by decide,by decide⟩ : ℚ) (⟨100674943,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12602_0_0v (by simp) n12602_0_0t7
private theorem n12602_0_0j8 : SpanFeatureComponent (atomOwner ⟨12602,by decide⟩) 142 (⟨291291,409600,by decide,by decide⟩ : ℚ) (⟨100674943,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12602_0_0v (by simp) n12602_0_0t8
private theorem n12602_0_0j9 : SpanFeatureComponent (atomOwner ⟨12602,by decide⟩) 142 (⟨291291,409600,by decide,by decide⟩ : ℚ) (⟨100674943,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12602_0_0v (by simp) n12602_0_0t9
private theorem n12602_0_0j4 : SpanFeatureComponent (atomOwner ⟨12602,by decide⟩) 142 (⟨291291,409600,by decide,by decide⟩ : ℚ) (⟨100674943,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12602_valid endpointValue12603_valid endpointPass12602_4
private theorem n12602_0_0j10 : SpanFeatureComponent (atomOwner ⟨12602,by decide⟩) 142 (⟨291291,409600,by decide,by decide⟩ : ℚ) (⟨100674943,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12602_valid endpointValue12603_valid endpointPass12602_10
theorem atomReplay12602 : Numerics.SpanFeatureBounds (atomOwner ⟨12602,by decide⟩) (atomSpan ⟨12602,by decide⟩) (atomLeft ⟨12602,by decide⟩) (atomRight ⟨12602,by decide⟩) := by
  have hs : atomSpan ⟨12602,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12602,by decide⟩ = (⟨291291,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12602,by decide⟩ = (⟨100674943,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12602_0_0j0
  · exact n12602_0_0j1
  · exact n12602_0_0j2
  · exact n12602_0_0j3
  · exact n12602_0_0j4
  · exact n12602_0_0j5
  · exact n12602_0_0j6
  · exact n12602_0_0j7
  · exact n12602_0_0j8
  · exact n12602_0_0j9
  · exact n12602_0_0j10
private theorem n12603_0_0j0 : SpanFeatureComponent (atomOwner ⟨12603,by decide⟩) 142 (⟨100674943,141557760,by decide,by decide⟩ : ℚ) (⟨62924849,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12603_0_0v (by simp) n12603_0_0t0
private theorem n12603_0_0j1 : SpanFeatureComponent (atomOwner ⟨12603,by decide⟩) 142 (⟨100674943,141557760,by decide,by decide⟩ : ℚ) (⟨62924849,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12603_0_0v (by simp) n12603_0_0t1
private theorem n12603_0_0j2 : SpanFeatureComponent (atomOwner ⟨12603,by decide⟩) 142 (⟨100674943,141557760,by decide,by decide⟩ : ℚ) (⟨62924849,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12603_0_0v (by simp) n12603_0_0t2
private theorem n12603_0_0j3 : SpanFeatureComponent (atomOwner ⟨12603,by decide⟩) 142 (⟨100674943,141557760,by decide,by decide⟩ : ℚ) (⟨62924849,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12603_0_0v (by simp) n12603_0_0t3
private theorem n12603_0_0j5 : SpanFeatureComponent (atomOwner ⟨12603,by decide⟩) 142 (⟨100674943,141557760,by decide,by decide⟩ : ℚ) (⟨62924849,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12603_0_0v (by simp) n12603_0_0t5
private theorem n12603_0_0j6 : SpanFeatureComponent (atomOwner ⟨12603,by decide⟩) 142 (⟨100674943,141557760,by decide,by decide⟩ : ℚ) (⟨62924849,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12603_0_0v (fun _ => activeSpan142) n12603_0_0t6
private theorem n12603_0_0j7 : SpanFeatureComponent (atomOwner ⟨12603,by decide⟩) 142 (⟨100674943,141557760,by decide,by decide⟩ : ℚ) (⟨62924849,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12603_0_0v (by simp) n12603_0_0t7
private theorem n12603_0_0j8 : SpanFeatureComponent (atomOwner ⟨12603,by decide⟩) 142 (⟨100674943,141557760,by decide,by decide⟩ : ℚ) (⟨62924849,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12603_0_0v (by simp) n12603_0_0t8
private theorem n12603_0_0j9 : SpanFeatureComponent (atomOwner ⟨12603,by decide⟩) 142 (⟨100674943,141557760,by decide,by decide⟩ : ℚ) (⟨62924849,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12603_0_0v (by simp) n12603_0_0t9
private theorem n12603_0_0j4 : SpanFeatureComponent (atomOwner ⟨12603,by decide⟩) 142 (⟨100674943,141557760,by decide,by decide⟩ : ℚ) (⟨62924849,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12603_valid endpointValue12604_valid endpointPass12603_4
private theorem n12603_0_0j10 : SpanFeatureComponent (atomOwner ⟨12603,by decide⟩) 142 (⟨100674943,141557760,by decide,by decide⟩ : ℚ) (⟨62924849,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12603_valid endpointValue12604_valid endpointPass12603_10
theorem atomReplay12603 : Numerics.SpanFeatureBounds (atomOwner ⟨12603,by decide⟩) (atomSpan ⟨12603,by decide⟩) (atomLeft ⟨12603,by decide⟩) (atomRight ⟨12603,by decide⟩) := by
  have hs : atomSpan ⟨12603,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12603,by decide⟩ = (⟨100674943,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12603,by decide⟩ = (⟨62924849,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12603_0_0j0
  · exact n12603_0_0j1
  · exact n12603_0_0j2
  · exact n12603_0_0j3
  · exact n12603_0_0j4
  · exact n12603_0_0j5
  · exact n12603_0_0j6
  · exact n12603_0_0j7
  · exact n12603_0_0j8
  · exact n12603_0_0j9
  · exact n12603_0_0j10
private theorem n12604_0_0j0 : SpanFeatureComponent (atomOwner ⟨12604,by decide⟩) 142 (⟨62924849,88473600,by decide,by decide⟩ : ℚ) (⟨18645299,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12604_0_0v (by simp) n12604_0_0t0
private theorem n12604_0_0j1 : SpanFeatureComponent (atomOwner ⟨12604,by decide⟩) 142 (⟨62924849,88473600,by decide,by decide⟩ : ℚ) (⟨18645299,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12604_0_0v (by simp) n12604_0_0t1
private theorem n12604_0_0j2 : SpanFeatureComponent (atomOwner ⟨12604,by decide⟩) 142 (⟨62924849,88473600,by decide,by decide⟩ : ℚ) (⟨18645299,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12604_0_0v (by simp) n12604_0_0t2
private theorem n12604_0_0j3 : SpanFeatureComponent (atomOwner ⟨12604,by decide⟩) 142 (⟨62924849,88473600,by decide,by decide⟩ : ℚ) (⟨18645299,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12604_0_0v (by simp) n12604_0_0t3
private theorem n12604_0_0j5 : SpanFeatureComponent (atomOwner ⟨12604,by decide⟩) 142 (⟨62924849,88473600,by decide,by decide⟩ : ℚ) (⟨18645299,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12604_0_0v (by simp) n12604_0_0t5
private theorem n12604_0_0j6 : SpanFeatureComponent (atomOwner ⟨12604,by decide⟩) 142 (⟨62924849,88473600,by decide,by decide⟩ : ℚ) (⟨18645299,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12604_0_0v (fun _ => activeSpan142) n12604_0_0t6
private theorem n12604_0_0j7 : SpanFeatureComponent (atomOwner ⟨12604,by decide⟩) 142 (⟨62924849,88473600,by decide,by decide⟩ : ℚ) (⟨18645299,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12604_0_0v (by simp) n12604_0_0t7
private theorem n12604_0_0j8 : SpanFeatureComponent (atomOwner ⟨12604,by decide⟩) 142 (⟨62924849,88473600,by decide,by decide⟩ : ℚ) (⟨18645299,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12604_0_0v (by simp) n12604_0_0t8
private theorem n12604_0_0j9 : SpanFeatureComponent (atomOwner ⟨12604,by decide⟩) 142 (⟨62924849,88473600,by decide,by decide⟩ : ℚ) (⟨18645299,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12604_0_0v (by simp) n12604_0_0t9
private theorem n12604_0_0j4 : SpanFeatureComponent (atomOwner ⟨12604,by decide⟩) 142 (⟨62924849,88473600,by decide,by decide⟩ : ℚ) (⟨18645299,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12604_valid endpointValue12605_valid endpointPass12604_4
private theorem n12604_0_0j10 : SpanFeatureComponent (atomOwner ⟨12604,by decide⟩) 142 (⟨62924849,88473600,by decide,by decide⟩ : ℚ) (⟨18645299,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12604_valid endpointValue12605_valid endpointPass12604_10
theorem atomReplay12604 : Numerics.SpanFeatureBounds (atomOwner ⟨12604,by decide⟩) (atomSpan ⟨12604,by decide⟩) (atomLeft ⟨12604,by decide⟩) (atomRight ⟨12604,by decide⟩) := by
  have hs : atomSpan ⟨12604,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12604,by decide⟩ = (⟨62924849,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12604,by decide⟩ = (⟨18645299,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12604_0_0j0
  · exact n12604_0_0j1
  · exact n12604_0_0j2
  · exact n12604_0_0j3
  · exact n12604_0_0j4
  · exact n12604_0_0j5
  · exact n12604_0_0j6
  · exact n12604_0_0j7
  · exact n12604_0_0j8
  · exact n12604_0_0j9
  · exact n12604_0_0j10
private theorem n12605_0_0j0 : SpanFeatureComponent (atomOwner ⟨12605,by decide⟩) 142 (⟨18645299,26214400,by decide,by decide⟩ : ℚ) (⟨3841,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12605_0_0v (by simp) n12605_0_0t0
private theorem n12605_0_0j1 : SpanFeatureComponent (atomOwner ⟨12605,by decide⟩) 142 (⟨18645299,26214400,by decide,by decide⟩ : ℚ) (⟨3841,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12605_0_0v (by simp) n12605_0_0t1
private theorem n12605_0_0j2 : SpanFeatureComponent (atomOwner ⟨12605,by decide⟩) 142 (⟨18645299,26214400,by decide,by decide⟩ : ℚ) (⟨3841,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12605_0_0v (by simp) n12605_0_0t2
private theorem n12605_0_0j3 : SpanFeatureComponent (atomOwner ⟨12605,by decide⟩) 142 (⟨18645299,26214400,by decide,by decide⟩ : ℚ) (⟨3841,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12605_0_0v (by simp) n12605_0_0t3
private theorem n12605_0_0j5 : SpanFeatureComponent (atomOwner ⟨12605,by decide⟩) 142 (⟨18645299,26214400,by decide,by decide⟩ : ℚ) (⟨3841,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12605_0_0v (by simp) n12605_0_0t5
private theorem n12605_0_0j6 : SpanFeatureComponent (atomOwner ⟨12605,by decide⟩) 142 (⟨18645299,26214400,by decide,by decide⟩ : ℚ) (⟨3841,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12605_0_0v (fun _ => activeSpan142) n12605_0_0t6
private theorem n12605_0_0j7 : SpanFeatureComponent (atomOwner ⟨12605,by decide⟩) 142 (⟨18645299,26214400,by decide,by decide⟩ : ℚ) (⟨3841,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12605_0_0v (by simp) n12605_0_0t7
private theorem n12605_0_0j8 : SpanFeatureComponent (atomOwner ⟨12605,by decide⟩) 142 (⟨18645299,26214400,by decide,by decide⟩ : ℚ) (⟨3841,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12605_0_0v (by simp) n12605_0_0t8
private theorem n12605_0_0j9 : SpanFeatureComponent (atomOwner ⟨12605,by decide⟩) 142 (⟨18645299,26214400,by decide,by decide⟩ : ℚ) (⟨3841,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12605_0_0v (by simp) n12605_0_0t9
private theorem n12605_0_0j4 : SpanFeatureComponent (atomOwner ⟨12605,by decide⟩) 142 (⟨18645299,26214400,by decide,by decide⟩ : ℚ) (⟨3841,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12605_valid endpointValue12606_valid endpointPass12605_4
private theorem n12605_0_0j10 : SpanFeatureComponent (atomOwner ⟨12605,by decide⟩) 142 (⟨18645299,26214400,by decide,by decide⟩ : ℚ) (⟨3841,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12605_valid endpointValue12606_valid endpointPass12605_10
theorem atomReplay12605 : Numerics.SpanFeatureBounds (atomOwner ⟨12605,by decide⟩) (atomSpan ⟨12605,by decide⟩) (atomLeft ⟨12605,by decide⟩) (atomRight ⟨12605,by decide⟩) := by
  have hs : atomSpan ⟨12605,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12605,by decide⟩ = (⟨18645299,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12605,by decide⟩ = (⟨3841,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12605_0_0j0
  · exact n12605_0_0j1
  · exact n12605_0_0j2
  · exact n12605_0_0j3
  · exact n12605_0_0j4
  · exact n12605_0_0j5
  · exact n12605_0_0j6
  · exact n12605_0_0j7
  · exact n12605_0_0j8
  · exact n12605_0_0j9
  · exact n12605_0_0j10
private theorem n12606_0_0j0 : SpanFeatureComponent (atomOwner ⟨12606,by decide⟩) 142 (⟨3841,5400,by decide,by decide⟩ : ℚ) (⟨503472223,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12606_0_0v (by simp) n12606_0_0t0
private theorem n12606_0_0j1 : SpanFeatureComponent (atomOwner ⟨12606,by decide⟩) 142 (⟨3841,5400,by decide,by decide⟩ : ℚ) (⟨503472223,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12606_0_0v (by simp) n12606_0_0t1
private theorem n12606_0_0j2 : SpanFeatureComponent (atomOwner ⟨12606,by decide⟩) 142 (⟨3841,5400,by decide,by decide⟩ : ℚ) (⟨503472223,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12606_0_0v (by simp) n12606_0_0t2
private theorem n12606_0_0j3 : SpanFeatureComponent (atomOwner ⟨12606,by decide⟩) 142 (⟨3841,5400,by decide,by decide⟩ : ℚ) (⟨503472223,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12606_0_0v (by simp) n12606_0_0t3
private theorem n12606_0_0j5 : SpanFeatureComponent (atomOwner ⟨12606,by decide⟩) 142 (⟨3841,5400,by decide,by decide⟩ : ℚ) (⟨503472223,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12606_0_0v (by simp) n12606_0_0t5
private theorem n12606_0_0j6 : SpanFeatureComponent (atomOwner ⟨12606,by decide⟩) 142 (⟨3841,5400,by decide,by decide⟩ : ℚ) (⟨503472223,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12606_0_0v (fun _ => activeSpan142) n12606_0_0t6
private theorem n12606_0_0j7 : SpanFeatureComponent (atomOwner ⟨12606,by decide⟩) 142 (⟨3841,5400,by decide,by decide⟩ : ℚ) (⟨503472223,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12606_0_0v (by simp) n12606_0_0t7
private theorem n12606_0_0j8 : SpanFeatureComponent (atomOwner ⟨12606,by decide⟩) 142 (⟨3841,5400,by decide,by decide⟩ : ℚ) (⟨503472223,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12606_0_0v (by simp) n12606_0_0t8
private theorem n12606_0_0j9 : SpanFeatureComponent (atomOwner ⟨12606,by decide⟩) 142 (⟨3841,5400,by decide,by decide⟩ : ℚ) (⟨503472223,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12606_0_0v (by simp) n12606_0_0t9
private theorem n12606_0_0j4 : SpanFeatureComponent (atomOwner ⟨12606,by decide⟩) 142 (⟨3841,5400,by decide,by decide⟩ : ℚ) (⟨503472223,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12606_valid endpointValue12607_valid endpointPass12606_4
private theorem n12606_0_0j10 : SpanFeatureComponent (atomOwner ⟨12606,by decide⟩) 142 (⟨3841,5400,by decide,by decide⟩ : ℚ) (⟨503472223,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12606_valid endpointValue12607_valid endpointPass12606_10
theorem atomReplay12606 : Numerics.SpanFeatureBounds (atomOwner ⟨12606,by decide⟩) (atomSpan ⟨12606,by decide⟩) (atomLeft ⟨12606,by decide⟩) (atomRight ⟨12606,by decide⟩) := by
  have hs : atomSpan ⟨12606,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12606,by decide⟩ = (⟨3841,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12606,by decide⟩ = (⟨503472223,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12606_0_0j0
  · exact n12606_0_0j1
  · exact n12606_0_0j2
  · exact n12606_0_0j3
  · exact n12606_0_0j4
  · exact n12606_0_0j5
  · exact n12606_0_0j6
  · exact n12606_0_0j7
  · exact n12606_0_0j8
  · exact n12606_0_0j9
  · exact n12606_0_0j10
private theorem n12607_0_0j0 : SpanFeatureComponent (atomOwner ⟨12607,by decide⟩) 142 (⟨503472223,707788800,by decide,by decide⟩ : ℚ) (⟨466201,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12607_0_0v (by simp) n12607_0_0t0
private theorem n12607_0_0j1 : SpanFeatureComponent (atomOwner ⟨12607,by decide⟩) 142 (⟨503472223,707788800,by decide,by decide⟩ : ℚ) (⟨466201,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12607_0_0v (by simp) n12607_0_0t1
private theorem n12607_0_0j2 : SpanFeatureComponent (atomOwner ⟨12607,by decide⟩) 142 (⟨503472223,707788800,by decide,by decide⟩ : ℚ) (⟨466201,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12607_0_0v (by simp) n12607_0_0t2
private theorem n12607_0_0j3 : SpanFeatureComponent (atomOwner ⟨12607,by decide⟩) 142 (⟨503472223,707788800,by decide,by decide⟩ : ℚ) (⟨466201,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12607_0_0v (by simp) n12607_0_0t3
private theorem n12607_0_0j5 : SpanFeatureComponent (atomOwner ⟨12607,by decide⟩) 142 (⟨503472223,707788800,by decide,by decide⟩ : ℚ) (⟨466201,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12607_0_0v (by simp) n12607_0_0t5
private theorem n12607_0_0j6 : SpanFeatureComponent (atomOwner ⟨12607,by decide⟩) 142 (⟨503472223,707788800,by decide,by decide⟩ : ℚ) (⟨466201,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12607_0_0v (fun _ => activeSpan142) n12607_0_0t6
private theorem n12607_0_0j7 : SpanFeatureComponent (atomOwner ⟨12607,by decide⟩) 142 (⟨503472223,707788800,by decide,by decide⟩ : ℚ) (⟨466201,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12607_0_0v (by simp) n12607_0_0t7
private theorem n12607_0_0j8 : SpanFeatureComponent (atomOwner ⟨12607,by decide⟩) 142 (⟨503472223,707788800,by decide,by decide⟩ : ℚ) (⟨466201,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12607_0_0v (by simp) n12607_0_0t8
private theorem n12607_0_0j9 : SpanFeatureComponent (atomOwner ⟨12607,by decide⟩) 142 (⟨503472223,707788800,by decide,by decide⟩ : ℚ) (⟨466201,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12607_0_0v (by simp) n12607_0_0t9
private theorem n12607_0_0j4 : SpanFeatureComponent (atomOwner ⟨12607,by decide⟩) 142 (⟨503472223,707788800,by decide,by decide⟩ : ℚ) (⟨466201,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12607_valid endpointValue12608_valid endpointPass12607_4
private theorem n12607_0_0j10 : SpanFeatureComponent (atomOwner ⟨12607,by decide⟩) 142 (⟨503472223,707788800,by decide,by decide⟩ : ℚ) (⟨466201,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12607_valid endpointValue12608_valid endpointPass12607_10
theorem atomReplay12607 : Numerics.SpanFeatureBounds (atomOwner ⟨12607,by decide⟩) (atomSpan ⟨12607,by decide⟩) (atomLeft ⟨12607,by decide⟩) (atomRight ⟨12607,by decide⟩) := by
  have hs : atomSpan ⟨12607,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12607,by decide⟩ = (⟨503472223,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12607,by decide⟩ = (⟨466201,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12607_0_0j0
  · exact n12607_0_0j1
  · exact n12607_0_0j2
  · exact n12607_0_0j3
  · exact n12607_0_0j4
  · exact n12607_0_0j5
  · exact n12607_0_0j6
  · exact n12607_0_0j7
  · exact n12607_0_0j8
  · exact n12607_0_0j9
  · exact n12607_0_0j10

theorem replayPart393 : CoversIndices AtomReplayed 12576 12608 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12576 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12576
  · intro h
    exact atomReplay12577
  · intro h
    exact atomReplay12578
  · intro h
    exact atomReplay12579
  · intro h
    exact atomReplay12580
  · intro h
    exact atomReplay12581
  · intro h
    exact atomReplay12582
  · intro h
    exact atomReplay12583
  · intro h
    exact atomReplay12584
  · intro h
    exact atomReplay12585
  · intro h
    exact atomReplay12586
  · intro h
    exact atomReplay12587
  · intro h
    exact atomReplay12588
  · intro h
    exact atomReplay12589
  · intro h
    exact atomReplay12590
  · intro h
    exact atomReplay12591
  · intro h
    exact atomReplay12592
  · intro h
    exact atomReplay12593
  · intro h
    exact atomReplay12594
  · intro h
    exact atomReplay12595
  · intro h
    exact atomReplay12596
  · intro h
    exact atomReplay12597
  · intro h
    exact atomReplay12598
  · intro h
    exact atomReplay12599
  · intro h
    exact atomReplay12600
  · intro h
    exact atomReplay12601
  · intro h
    exact atomReplay12602
  · intro h
    exact atomReplay12603
  · intro h
    exact atomReplay12604
  · intro h
    exact atomReplay12605
  · intro h
    exact atomReplay12606
  · intro h
    exact atomReplay12607
end Frankl.CertificateFeature
