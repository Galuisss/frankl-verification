import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part398
import Frankl.CertificateFeatureReplay.Part396
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12736_0_0j0 : SpanFeatureComponent (atomOwner ⟨12736,by decide⟩) 143 (⟨18818021,26214400,by decide,by decide⟩ : ℚ) (⟨63514243,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12736_0_0v (by simp) n12736_0_0t0
private theorem n12736_0_0j1 : SpanFeatureComponent (atomOwner ⟨12736,by decide⟩) 143 (⟨18818021,26214400,by decide,by decide⟩ : ℚ) (⟨63514243,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12736_0_0v (by simp) n12736_0_0t1
private theorem n12736_0_0j2 : SpanFeatureComponent (atomOwner ⟨12736,by decide⟩) 143 (⟨18818021,26214400,by decide,by decide⟩ : ℚ) (⟨63514243,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12736_0_0v (by simp) n12736_0_0t2
private theorem n12736_0_0j3 : SpanFeatureComponent (atomOwner ⟨12736,by decide⟩) 143 (⟨18818021,26214400,by decide,by decide⟩ : ℚ) (⟨63514243,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12736_0_0v (by simp) n12736_0_0t3
private theorem n12736_0_0j5 : SpanFeatureComponent (atomOwner ⟨12736,by decide⟩) 143 (⟨18818021,26214400,by decide,by decide⟩ : ℚ) (⟨63514243,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12736_0_0v (by simp) n12736_0_0t5
private theorem n12736_0_0j6 : SpanFeatureComponent (atomOwner ⟨12736,by decide⟩) 143 (⟨18818021,26214400,by decide,by decide⟩ : ℚ) (⟨63514243,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12736_0_0v (fun _ => activeSpan143) n12736_0_0t6
private theorem n12736_0_0j7 : SpanFeatureComponent (atomOwner ⟨12736,by decide⟩) 143 (⟨18818021,26214400,by decide,by decide⟩ : ℚ) (⟨63514243,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12736_0_0v (by simp) n12736_0_0t7
private theorem n12736_0_0j8 : SpanFeatureComponent (atomOwner ⟨12736,by decide⟩) 143 (⟨18818021,26214400,by decide,by decide⟩ : ℚ) (⟨63514243,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12736_0_0v (by simp) n12736_0_0t8
private theorem n12736_0_0j9 : SpanFeatureComponent (atomOwner ⟨12736,by decide⟩) 143 (⟨18818021,26214400,by decide,by decide⟩ : ℚ) (⟨63514243,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12736_0_0v (by simp) n12736_0_0t9
private theorem n12736_0_0j4 : SpanFeatureComponent (atomOwner ⟨12736,by decide⟩) 143 (⟨18818021,26214400,by decide,by decide⟩ : ℚ) (⟨63514243,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12736_valid endpointValue12737_valid endpointPass12736_4
private theorem n12736_0_0j10 : SpanFeatureComponent (atomOwner ⟨12736,by decide⟩) 143 (⟨18818021,26214400,by decide,by decide⟩ : ℚ) (⟨63514243,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12736_valid endpointValue12737_valid endpointPass12736_10
theorem atomReplay12736 : Numerics.SpanFeatureBounds (atomOwner ⟨12736,by decide⟩) (atomSpan ⟨12736,by decide⟩) (atomLeft ⟨12736,by decide⟩) (atomRight ⟨12736,by decide⟩) := by
  have hs : atomSpan ⟨12736,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12736,by decide⟩ = (⟨18818021,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12736,by decide⟩ = (⟨63514243,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12736_0_0j0
  · exact n12736_0_0j1
  · exact n12736_0_0j2
  · exact n12736_0_0j3
  · exact n12736_0_0j4
  · exact n12736_0_0j5
  · exact n12736_0_0j6
  · exact n12736_0_0j7
  · exact n12736_0_0j8
  · exact n12736_0_0j9
  · exact n12736_0_0j10
private theorem n12737_0_0j0 : SpanFeatureComponent (atomOwner ⟨12737,by decide⟩) 143 (⟨63514243,88473600,by decide,by decide⟩ : ℚ) (⟨508141261,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12737_0_0v (by simp) n12737_0_0t0
private theorem n12737_0_0j1 : SpanFeatureComponent (atomOwner ⟨12737,by decide⟩) 143 (⟨63514243,88473600,by decide,by decide⟩ : ℚ) (⟨508141261,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12737_0_0v (by simp) n12737_0_0t1
private theorem n12737_0_0j2 : SpanFeatureComponent (atomOwner ⟨12737,by decide⟩) 143 (⟨63514243,88473600,by decide,by decide⟩ : ℚ) (⟨508141261,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12737_0_0v (by simp) n12737_0_0t2
private theorem n12737_0_0j3 : SpanFeatureComponent (atomOwner ⟨12737,by decide⟩) 143 (⟨63514243,88473600,by decide,by decide⟩ : ℚ) (⟨508141261,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12737_0_0v (by simp) n12737_0_0t3
private theorem n12737_0_0j5 : SpanFeatureComponent (atomOwner ⟨12737,by decide⟩) 143 (⟨63514243,88473600,by decide,by decide⟩ : ℚ) (⟨508141261,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12737_0_0v (by simp) n12737_0_0t5
private theorem n12737_0_0j6 : SpanFeatureComponent (atomOwner ⟨12737,by decide⟩) 143 (⟨63514243,88473600,by decide,by decide⟩ : ℚ) (⟨508141261,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12737_0_0v (fun _ => activeSpan143) n12737_0_0t6
private theorem n12737_0_0j7 : SpanFeatureComponent (atomOwner ⟨12737,by decide⟩) 143 (⟨63514243,88473600,by decide,by decide⟩ : ℚ) (⟨508141261,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12737_0_0v (by simp) n12737_0_0t7
private theorem n12737_0_0j8 : SpanFeatureComponent (atomOwner ⟨12737,by decide⟩) 143 (⟨63514243,88473600,by decide,by decide⟩ : ℚ) (⟨508141261,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12737_0_0v (by simp) n12737_0_0t8
private theorem n12737_0_0j9 : SpanFeatureComponent (atomOwner ⟨12737,by decide⟩) 143 (⟨63514243,88473600,by decide,by decide⟩ : ℚ) (⟨508141261,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12737_0_0v (by simp) n12737_0_0t9
private theorem n12737_0_0j4 : SpanFeatureComponent (atomOwner ⟨12737,by decide⟩) 143 (⟨63514243,88473600,by decide,by decide⟩ : ℚ) (⟨508141261,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12737_valid endpointValue12738_valid endpointPass12737_4
private theorem n12737_0_0j10 : SpanFeatureComponent (atomOwner ⟨12737,by decide⟩) 143 (⟨63514243,88473600,by decide,by decide⟩ : ℚ) (⟨508141261,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12737_valid endpointValue12738_valid endpointPass12737_10
theorem atomReplay12737 : Numerics.SpanFeatureBounds (atomOwner ⟨12737,by decide⟩) (atomSpan ⟨12737,by decide⟩) (atomLeft ⟨12737,by decide⟩) (atomRight ⟨12737,by decide⟩) := by
  have hs : atomSpan ⟨12737,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12737,by decide⟩ = (⟨63514243,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12737,by decide⟩ = (⟨508141261,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12737_0_0j0
  · exact n12737_0_0j1
  · exact n12737_0_0j2
  · exact n12737_0_0j3
  · exact n12737_0_0j4
  · exact n12737_0_0j5
  · exact n12737_0_0j6
  · exact n12737_0_0j7
  · exact n12737_0_0j8
  · exact n12737_0_0j9
  · exact n12737_0_0j10
private theorem n12738_0_0j0 : SpanFeatureComponent (atomOwner ⟨12738,by decide⟩) 143 (⟨508141261,707788800,by decide,by decide⟩ : ℚ) (⟨294079,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12738_0_0v (by simp) n12738_0_0t0
private theorem n12738_0_0j1 : SpanFeatureComponent (atomOwner ⟨12738,by decide⟩) 143 (⟨508141261,707788800,by decide,by decide⟩ : ℚ) (⟨294079,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12738_0_0v (by simp) n12738_0_0t1
private theorem n12738_0_0j2 : SpanFeatureComponent (atomOwner ⟨12738,by decide⟩) 143 (⟨508141261,707788800,by decide,by decide⟩ : ℚ) (⟨294079,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12738_0_0v (by simp) n12738_0_0t2
private theorem n12738_0_0j3 : SpanFeatureComponent (atomOwner ⟨12738,by decide⟩) 143 (⟨508141261,707788800,by decide,by decide⟩ : ℚ) (⟨294079,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12738_0_0v (by simp) n12738_0_0t3
private theorem n12738_0_0j5 : SpanFeatureComponent (atomOwner ⟨12738,by decide⟩) 143 (⟨508141261,707788800,by decide,by decide⟩ : ℚ) (⟨294079,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12738_0_0v (by simp) n12738_0_0t5
private theorem n12738_0_0j6 : SpanFeatureComponent (atomOwner ⟨12738,by decide⟩) 143 (⟨508141261,707788800,by decide,by decide⟩ : ℚ) (⟨294079,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12738_0_0v (fun _ => activeSpan143) n12738_0_0t6
private theorem n12738_0_0j7 : SpanFeatureComponent (atomOwner ⟨12738,by decide⟩) 143 (⟨508141261,707788800,by decide,by decide⟩ : ℚ) (⟨294079,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12738_0_0v (by simp) n12738_0_0t7
private theorem n12738_0_0j8 : SpanFeatureComponent (atomOwner ⟨12738,by decide⟩) 143 (⟨508141261,707788800,by decide,by decide⟩ : ℚ) (⟨294079,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12738_0_0v (by simp) n12738_0_0t8
private theorem n12738_0_0j9 : SpanFeatureComponent (atomOwner ⟨12738,by decide⟩) 143 (⟨508141261,707788800,by decide,by decide⟩ : ℚ) (⟨294079,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12738_0_0v (by simp) n12738_0_0t9
private theorem n12738_0_0j4 : SpanFeatureComponent (atomOwner ⟨12738,by decide⟩) 143 (⟨508141261,707788800,by decide,by decide⟩ : ℚ) (⟨294079,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12738_valid endpointValue12739_valid endpointPass12738_4
private theorem n12738_0_0j10 : SpanFeatureComponent (atomOwner ⟨12738,by decide⟩) 143 (⟨508141261,707788800,by decide,by decide⟩ : ℚ) (⟨294079,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12738_valid endpointValue12739_valid endpointPass12738_10
theorem atomReplay12738 : Numerics.SpanFeatureBounds (atomOwner ⟨12738,by decide⟩) (atomSpan ⟨12738,by decide⟩) (atomLeft ⟨12738,by decide⟩) (atomRight ⟨12738,by decide⟩) := by
  have hs : atomSpan ⟨12738,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12738,by decide⟩ = (⟨508141261,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12738,by decide⟩ = (⟨294079,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12738_0_0j0
  · exact n12738_0_0j1
  · exact n12738_0_0j2
  · exact n12738_0_0j3
  · exact n12738_0_0j4
  · exact n12738_0_0j5
  · exact n12738_0_0j6
  · exact n12738_0_0j7
  · exact n12738_0_0j8
  · exact n12738_0_0j9
  · exact n12738_0_0j10
private theorem n12739_0_0j0 : SpanFeatureComponent (atomOwner ⟨12739,by decide⟩) 143 (⟨294079,409600,by decide,by decide⟩ : ℚ) (⟨508195691,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12739_0_0v (by simp) n12739_0_0t0
private theorem n12739_0_0j1 : SpanFeatureComponent (atomOwner ⟨12739,by decide⟩) 143 (⟨294079,409600,by decide,by decide⟩ : ℚ) (⟨508195691,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12739_0_0v (by simp) n12739_0_0t1
private theorem n12739_0_0j2 : SpanFeatureComponent (atomOwner ⟨12739,by decide⟩) 143 (⟨294079,409600,by decide,by decide⟩ : ℚ) (⟨508195691,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12739_0_0v (by simp) n12739_0_0t2
private theorem n12739_0_0j3 : SpanFeatureComponent (atomOwner ⟨12739,by decide⟩) 143 (⟨294079,409600,by decide,by decide⟩ : ℚ) (⟨508195691,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12739_0_0v (by simp) n12739_0_0t3
private theorem n12739_0_0j5 : SpanFeatureComponent (atomOwner ⟨12739,by decide⟩) 143 (⟨294079,409600,by decide,by decide⟩ : ℚ) (⟨508195691,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12739_0_0v (by simp) n12739_0_0t5
private theorem n12739_0_0j6 : SpanFeatureComponent (atomOwner ⟨12739,by decide⟩) 143 (⟨294079,409600,by decide,by decide⟩ : ℚ) (⟨508195691,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12739_0_0v (fun _ => activeSpan143) n12739_0_0t6
private theorem n12739_0_0j7 : SpanFeatureComponent (atomOwner ⟨12739,by decide⟩) 143 (⟨294079,409600,by decide,by decide⟩ : ℚ) (⟨508195691,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12739_0_0v (by simp) n12739_0_0t7
private theorem n12739_0_0j8 : SpanFeatureComponent (atomOwner ⟨12739,by decide⟩) 143 (⟨294079,409600,by decide,by decide⟩ : ℚ) (⟨508195691,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12739_0_0v (by simp) n12739_0_0t8
private theorem n12739_0_0j9 : SpanFeatureComponent (atomOwner ⟨12739,by decide⟩) 143 (⟨294079,409600,by decide,by decide⟩ : ℚ) (⟨508195691,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12739_0_0v (by simp) n12739_0_0t9
private theorem n12739_0_0j4 : SpanFeatureComponent (atomOwner ⟨12739,by decide⟩) 143 (⟨294079,409600,by decide,by decide⟩ : ℚ) (⟨508195691,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12739_valid endpointValue12740_valid endpointPass12739_4
private theorem n12739_0_0j10 : SpanFeatureComponent (atomOwner ⟨12739,by decide⟩) 143 (⟨294079,409600,by decide,by decide⟩ : ℚ) (⟨508195691,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12739_valid endpointValue12740_valid endpointPass12739_10
theorem atomReplay12739 : Numerics.SpanFeatureBounds (atomOwner ⟨12739,by decide⟩) (atomSpan ⟨12739,by decide⟩) (atomLeft ⟨12739,by decide⟩) (atomRight ⟨12739,by decide⟩) := by
  have hs : atomSpan ⟨12739,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12739,by decide⟩ = (⟨294079,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12739,by decide⟩ = (⟨508195691,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12739_0_0j0
  · exact n12739_0_0j1
  · exact n12739_0_0j2
  · exact n12739_0_0j3
  · exact n12739_0_0j4
  · exact n12739_0_0j5
  · exact n12739_0_0j6
  · exact n12739_0_0j7
  · exact n12739_0_0j8
  · exact n12739_0_0j9
  · exact n12739_0_0j10
private theorem n12740_0_0j0 : SpanFeatureComponent (atomOwner ⟨12740,by decide⟩) 143 (⟨508195691,707788800,by decide,by decide⟩ : ℚ) (⟨63527849,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12740_0_0v (by simp) n12740_0_0t0
private theorem n12740_0_0j1 : SpanFeatureComponent (atomOwner ⟨12740,by decide⟩) 143 (⟨508195691,707788800,by decide,by decide⟩ : ℚ) (⟨63527849,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12740_0_0v (by simp) n12740_0_0t1
private theorem n12740_0_0j2 : SpanFeatureComponent (atomOwner ⟨12740,by decide⟩) 143 (⟨508195691,707788800,by decide,by decide⟩ : ℚ) (⟨63527849,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12740_0_0v (by simp) n12740_0_0t2
private theorem n12740_0_0j3 : SpanFeatureComponent (atomOwner ⟨12740,by decide⟩) 143 (⟨508195691,707788800,by decide,by decide⟩ : ℚ) (⟨63527849,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12740_0_0v (by simp) n12740_0_0t3
private theorem n12740_0_0j5 : SpanFeatureComponent (atomOwner ⟨12740,by decide⟩) 143 (⟨508195691,707788800,by decide,by decide⟩ : ℚ) (⟨63527849,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12740_0_0v (by simp) n12740_0_0t5
private theorem n12740_0_0j6 : SpanFeatureComponent (atomOwner ⟨12740,by decide⟩) 143 (⟨508195691,707788800,by decide,by decide⟩ : ℚ) (⟨63527849,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12740_0_0v (fun _ => activeSpan143) n12740_0_0t6
private theorem n12740_0_0j7 : SpanFeatureComponent (atomOwner ⟨12740,by decide⟩) 143 (⟨508195691,707788800,by decide,by decide⟩ : ℚ) (⟨63527849,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12740_0_0v (by simp) n12740_0_0t7
private theorem n12740_0_0j8 : SpanFeatureComponent (atomOwner ⟨12740,by decide⟩) 143 (⟨508195691,707788800,by decide,by decide⟩ : ℚ) (⟨63527849,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12740_0_0v (by simp) n12740_0_0t8
private theorem n12740_0_0j9 : SpanFeatureComponent (atomOwner ⟨12740,by decide⟩) 143 (⟨508195691,707788800,by decide,by decide⟩ : ℚ) (⟨63527849,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12740_0_0v (by simp) n12740_0_0t9
private theorem n12740_0_0j4 : SpanFeatureComponent (atomOwner ⟨12740,by decide⟩) 143 (⟨508195691,707788800,by decide,by decide⟩ : ℚ) (⟨63527849,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12740_valid endpointValue12741_valid endpointPass12740_4
private theorem n12740_0_0j10 : SpanFeatureComponent (atomOwner ⟨12740,by decide⟩) 143 (⟨508195691,707788800,by decide,by decide⟩ : ℚ) (⟨63527849,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12740_valid endpointValue12741_valid endpointPass12740_10
theorem atomReplay12740 : Numerics.SpanFeatureBounds (atomOwner ⟨12740,by decide⟩) (atomSpan ⟨12740,by decide⟩) (atomLeft ⟨12740,by decide⟩) (atomRight ⟨12740,by decide⟩) := by
  have hs : atomSpan ⟨12740,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12740,by decide⟩ = (⟨508195691,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12740,by decide⟩ = (⟨63527849,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12740_0_0j0
  · exact n12740_0_0j1
  · exact n12740_0_0j2
  · exact n12740_0_0j3
  · exact n12740_0_0j4
  · exact n12740_0_0j5
  · exact n12740_0_0j6
  · exact n12740_0_0j7
  · exact n12740_0_0j8
  · exact n12740_0_0j9
  · exact n12740_0_0j10
private theorem n12741_0_0j0 : SpanFeatureComponent (atomOwner ⟨12741,by decide⟩) 143 (⟨63527849,88473600,by decide,by decide⟩ : ℚ) (⟨18824067,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12741_0_0v (by simp) n12741_0_0t0
private theorem n12741_0_0j1 : SpanFeatureComponent (atomOwner ⟨12741,by decide⟩) 143 (⟨63527849,88473600,by decide,by decide⟩ : ℚ) (⟨18824067,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12741_0_0v (by simp) n12741_0_0t1
private theorem n12741_0_0j2 : SpanFeatureComponent (atomOwner ⟨12741,by decide⟩) 143 (⟨63527849,88473600,by decide,by decide⟩ : ℚ) (⟨18824067,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12741_0_0v (by simp) n12741_0_0t2
private theorem n12741_0_0j3 : SpanFeatureComponent (atomOwner ⟨12741,by decide⟩) 143 (⟨63527849,88473600,by decide,by decide⟩ : ℚ) (⟨18824067,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12741_0_0v (by simp) n12741_0_0t3
private theorem n12741_0_0j5 : SpanFeatureComponent (atomOwner ⟨12741,by decide⟩) 143 (⟨63527849,88473600,by decide,by decide⟩ : ℚ) (⟨18824067,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12741_0_0v (by simp) n12741_0_0t5
private theorem n12741_0_0j6 : SpanFeatureComponent (atomOwner ⟨12741,by decide⟩) 143 (⟨63527849,88473600,by decide,by decide⟩ : ℚ) (⟨18824067,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12741_0_0v (fun _ => activeSpan143) n12741_0_0t6
private theorem n12741_0_0j7 : SpanFeatureComponent (atomOwner ⟨12741,by decide⟩) 143 (⟨63527849,88473600,by decide,by decide⟩ : ℚ) (⟨18824067,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12741_0_0v (by simp) n12741_0_0t7
private theorem n12741_0_0j8 : SpanFeatureComponent (atomOwner ⟨12741,by decide⟩) 143 (⟨63527849,88473600,by decide,by decide⟩ : ℚ) (⟨18824067,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12741_0_0v (by simp) n12741_0_0t8
private theorem n12741_0_0j9 : SpanFeatureComponent (atomOwner ⟨12741,by decide⟩) 143 (⟨63527849,88473600,by decide,by decide⟩ : ℚ) (⟨18824067,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12741_0_0v (by simp) n12741_0_0t9
private theorem n12741_0_0j4 : SpanFeatureComponent (atomOwner ⟨12741,by decide⟩) 143 (⟨63527849,88473600,by decide,by decide⟩ : ℚ) (⟨18824067,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12741_valid endpointValue12742_valid endpointPass12741_4
private theorem n12741_0_0j10 : SpanFeatureComponent (atomOwner ⟨12741,by decide⟩) 143 (⟨63527849,88473600,by decide,by decide⟩ : ℚ) (⟨18824067,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12741_valid endpointValue12742_valid endpointPass12741_10
theorem atomReplay12741 : Numerics.SpanFeatureBounds (atomOwner ⟨12741,by decide⟩) (atomSpan ⟨12741,by decide⟩) (atomLeft ⟨12741,by decide⟩) (atomRight ⟨12741,by decide⟩) := by
  have hs : atomSpan ⟨12741,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12741,by decide⟩ = (⟨63527849,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12741,by decide⟩ = (⟨18824067,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12741_0_0j0
  · exact n12741_0_0j1
  · exact n12741_0_0j2
  · exact n12741_0_0j3
  · exact n12741_0_0j4
  · exact n12741_0_0j5
  · exact n12741_0_0j6
  · exact n12741_0_0j7
  · exact n12741_0_0j8
  · exact n12741_0_0j9
  · exact n12741_0_0j10
private theorem n12742_0_0j0 : SpanFeatureComponent (atomOwner ⟨12742,by decide⟩) 143 (⟨18824067,26214400,by decide,by decide⟩ : ℚ) (⟨124091,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12742_0_0v (by simp) n12742_0_0t0
private theorem n12742_0_0j1 : SpanFeatureComponent (atomOwner ⟨12742,by decide⟩) 143 (⟨18824067,26214400,by decide,by decide⟩ : ℚ) (⟨124091,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12742_0_0v (by simp) n12742_0_0t1
private theorem n12742_0_0j2 : SpanFeatureComponent (atomOwner ⟨12742,by decide⟩) 143 (⟨18824067,26214400,by decide,by decide⟩ : ℚ) (⟨124091,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12742_0_0v (by simp) n12742_0_0t2
private theorem n12742_0_0j3 : SpanFeatureComponent (atomOwner ⟨12742,by decide⟩) 143 (⟨18824067,26214400,by decide,by decide⟩ : ℚ) (⟨124091,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12742_0_0v (by simp) n12742_0_0t3
private theorem n12742_0_0j5 : SpanFeatureComponent (atomOwner ⟨12742,by decide⟩) 143 (⟨18824067,26214400,by decide,by decide⟩ : ℚ) (⟨124091,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12742_0_0v (by simp) n12742_0_0t5
private theorem n12742_0_0j6 : SpanFeatureComponent (atomOwner ⟨12742,by decide⟩) 143 (⟨18824067,26214400,by decide,by decide⟩ : ℚ) (⟨124091,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12742_0_0v (fun _ => activeSpan143) n12742_0_0t6
private theorem n12742_0_0j7 : SpanFeatureComponent (atomOwner ⟨12742,by decide⟩) 143 (⟨18824067,26214400,by decide,by decide⟩ : ℚ) (⟨124091,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12742_0_0v (by simp) n12742_0_0t7
private theorem n12742_0_0j8 : SpanFeatureComponent (atomOwner ⟨12742,by decide⟩) 143 (⟨18824067,26214400,by decide,by decide⟩ : ℚ) (⟨124091,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12742_0_0v (by simp) n12742_0_0t8
private theorem n12742_0_0j9 : SpanFeatureComponent (atomOwner ⟨12742,by decide⟩) 143 (⟨18824067,26214400,by decide,by decide⟩ : ℚ) (⟨124091,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12742_0_0v (by simp) n12742_0_0t9
private theorem n12742_0_0j4 : SpanFeatureComponent (atomOwner ⟨12742,by decide⟩) 143 (⟨18824067,26214400,by decide,by decide⟩ : ℚ) (⟨124091,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12742_valid endpointValue12743_valid endpointPass12742_4
private theorem n12742_0_0j10 : SpanFeatureComponent (atomOwner ⟨12742,by decide⟩) 143 (⟨18824067,26214400,by decide,by decide⟩ : ℚ) (⟨124091,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12742_valid endpointValue12743_valid endpointPass12742_10
theorem atomReplay12742 : Numerics.SpanFeatureBounds (atomOwner ⟨12742,by decide⟩) (atomSpan ⟨12742,by decide⟩) (atomLeft ⟨12742,by decide⟩) (atomRight ⟨12742,by decide⟩) := by
  have hs : atomSpan ⟨12742,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12742,by decide⟩ = (⟨18824067,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12742,by decide⟩ = (⟨124091,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12742_0_0j0
  · exact n12742_0_0j1
  · exact n12742_0_0j2
  · exact n12742_0_0j3
  · exact n12742_0_0j4
  · exact n12742_0_0j5
  · exact n12742_0_0j6
  · exact n12742_0_0j7
  · exact n12742_0_0j8
  · exact n12742_0_0j9
  · exact n12742_0_0j10
private theorem n12743_0_0j0 : SpanFeatureComponent (atomOwner ⟨12743,by decide⟩) 143 (⟨124091,172800,by decide,by decide⟩ : ℚ) (⟨508303567,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12743_0_0v (by simp) n12743_0_0t0
private theorem n12743_0_0j1 : SpanFeatureComponent (atomOwner ⟨12743,by decide⟩) 143 (⟨124091,172800,by decide,by decide⟩ : ℚ) (⟨508303567,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12743_0_0v (by simp) n12743_0_0t1
private theorem n12743_0_0j2 : SpanFeatureComponent (atomOwner ⟨12743,by decide⟩) 143 (⟨124091,172800,by decide,by decide⟩ : ℚ) (⟨508303567,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12743_0_0v (by simp) n12743_0_0t2
private theorem n12743_0_0j3 : SpanFeatureComponent (atomOwner ⟨12743,by decide⟩) 143 (⟨124091,172800,by decide,by decide⟩ : ℚ) (⟨508303567,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12743_0_0v (by simp) n12743_0_0t3
private theorem n12743_0_0j5 : SpanFeatureComponent (atomOwner ⟨12743,by decide⟩) 143 (⟨124091,172800,by decide,by decide⟩ : ℚ) (⟨508303567,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12743_0_0v (by simp) n12743_0_0t5
private theorem n12743_0_0j6 : SpanFeatureComponent (atomOwner ⟨12743,by decide⟩) 143 (⟨124091,172800,by decide,by decide⟩ : ℚ) (⟨508303567,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12743_0_0v (fun _ => activeSpan143) n12743_0_0t6
private theorem n12743_0_0j7 : SpanFeatureComponent (atomOwner ⟨12743,by decide⟩) 143 (⟨124091,172800,by decide,by decide⟩ : ℚ) (⟨508303567,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12743_0_0v (by simp) n12743_0_0t7
private theorem n12743_0_0j8 : SpanFeatureComponent (atomOwner ⟨12743,by decide⟩) 143 (⟨124091,172800,by decide,by decide⟩ : ℚ) (⟨508303567,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12743_0_0v (by simp) n12743_0_0t8
private theorem n12743_0_0j9 : SpanFeatureComponent (atomOwner ⟨12743,by decide⟩) 143 (⟨124091,172800,by decide,by decide⟩ : ℚ) (⟨508303567,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12743_0_0v (by simp) n12743_0_0t9
private theorem n12743_0_0j4 : SpanFeatureComponent (atomOwner ⟨12743,by decide⟩) 143 (⟨124091,172800,by decide,by decide⟩ : ℚ) (⟨508303567,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12743_valid endpointValue12744_valid endpointPass12743_4
private theorem n12743_0_0j10 : SpanFeatureComponent (atomOwner ⟨12743,by decide⟩) 143 (⟨124091,172800,by decide,by decide⟩ : ℚ) (⟨508303567,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12743_valid endpointValue12744_valid endpointPass12743_10
theorem atomReplay12743 : Numerics.SpanFeatureBounds (atomOwner ⟨12743,by decide⟩) (atomSpan ⟨12743,by decide⟩) (atomLeft ⟨12743,by decide⟩) (atomRight ⟨12743,by decide⟩) := by
  have hs : atomSpan ⟨12743,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12743,by decide⟩ = (⟨124091,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12743,by decide⟩ = (⟨508303567,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12743_0_0j0
  · exact n12743_0_0j1
  · exact n12743_0_0j2
  · exact n12743_0_0j3
  · exact n12743_0_0j4
  · exact n12743_0_0j5
  · exact n12743_0_0j6
  · exact n12743_0_0j7
  · exact n12743_0_0j8
  · exact n12743_0_0j9
  · exact n12743_0_0j10
private theorem n12744_0_0j0 : SpanFeatureComponent (atomOwner ⟨12744,by decide⟩) 143 (⟨508303567,707788800,by decide,by decide⟩ : ℚ) (⟨2353381,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12744_0_0v (by simp) n12744_0_0t0
private theorem n12744_0_0j1 : SpanFeatureComponent (atomOwner ⟨12744,by decide⟩) 143 (⟨508303567,707788800,by decide,by decide⟩ : ℚ) (⟨2353381,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12744_0_0v (by simp) n12744_0_0t1
private theorem n12744_0_0j2 : SpanFeatureComponent (atomOwner ⟨12744,by decide⟩) 143 (⟨508303567,707788800,by decide,by decide⟩ : ℚ) (⟨2353381,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12744_0_0v (by simp) n12744_0_0t2
private theorem n12744_0_0j3 : SpanFeatureComponent (atomOwner ⟨12744,by decide⟩) 143 (⟨508303567,707788800,by decide,by decide⟩ : ℚ) (⟨2353381,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12744_0_0v (by simp) n12744_0_0t3
private theorem n12744_0_0j5 : SpanFeatureComponent (atomOwner ⟨12744,by decide⟩) 143 (⟨508303567,707788800,by decide,by decide⟩ : ℚ) (⟨2353381,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12744_0_0v (by simp) n12744_0_0t5
private theorem n12744_0_0j6 : SpanFeatureComponent (atomOwner ⟨12744,by decide⟩) 143 (⟨508303567,707788800,by decide,by decide⟩ : ℚ) (⟨2353381,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12744_0_0v (fun _ => activeSpan143) n12744_0_0t6
private theorem n12744_0_0j7 : SpanFeatureComponent (atomOwner ⟨12744,by decide⟩) 143 (⟨508303567,707788800,by decide,by decide⟩ : ℚ) (⟨2353381,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12744_0_0v (by simp) n12744_0_0t7
private theorem n12744_0_0j8 : SpanFeatureComponent (atomOwner ⟨12744,by decide⟩) 143 (⟨508303567,707788800,by decide,by decide⟩ : ℚ) (⟨2353381,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12744_0_0v (by simp) n12744_0_0t8
private theorem n12744_0_0j9 : SpanFeatureComponent (atomOwner ⟨12744,by decide⟩) 143 (⟨508303567,707788800,by decide,by decide⟩ : ℚ) (⟨2353381,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12744_0_0v (by simp) n12744_0_0t9
private theorem n12744_0_0j4 : SpanFeatureComponent (atomOwner ⟨12744,by decide⟩) 143 (⟨508303567,707788800,by decide,by decide⟩ : ℚ) (⟨2353381,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12744_valid endpointValue12745_valid endpointPass12744_4
private theorem n12744_0_0j10 : SpanFeatureComponent (atomOwner ⟨12744,by decide⟩) 143 (⟨508303567,707788800,by decide,by decide⟩ : ℚ) (⟨2353381,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12744_valid endpointValue12745_valid endpointPass12744_10
theorem atomReplay12744 : Numerics.SpanFeatureBounds (atomOwner ⟨12744,by decide⟩) (atomSpan ⟨12744,by decide⟩) (atomLeft ⟨12744,by decide⟩) (atomRight ⟨12744,by decide⟩) := by
  have hs : atomSpan ⟨12744,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12744,by decide⟩ = (⟨508303567,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12744,by decide⟩ = (⟨2353381,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12744_0_0j0
  · exact n12744_0_0j1
  · exact n12744_0_0j2
  · exact n12744_0_0j3
  · exact n12744_0_0j4
  · exact n12744_0_0j5
  · exact n12744_0_0j6
  · exact n12744_0_0j7
  · exact n12744_0_0j8
  · exact n12744_0_0j9
  · exact n12744_0_0j10
private theorem n12745_0_0j0 : SpanFeatureComponent (atomOwner ⟨12745,by decide⟩) 143 (⟨2353381,3276800,by decide,by decide⟩ : ℚ) (⟨508356917,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12745_0_0v (by simp) n12745_0_0t0
private theorem n12745_0_0j1 : SpanFeatureComponent (atomOwner ⟨12745,by decide⟩) 143 (⟨2353381,3276800,by decide,by decide⟩ : ℚ) (⟨508356917,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12745_0_0v (by simp) n12745_0_0t1
private theorem n12745_0_0j2 : SpanFeatureComponent (atomOwner ⟨12745,by decide⟩) 143 (⟨2353381,3276800,by decide,by decide⟩ : ℚ) (⟨508356917,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12745_0_0v (by simp) n12745_0_0t2
private theorem n12745_0_0j3 : SpanFeatureComponent (atomOwner ⟨12745,by decide⟩) 143 (⟨2353381,3276800,by decide,by decide⟩ : ℚ) (⟨508356917,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12745_0_0v (by simp) n12745_0_0t3
private theorem n12745_0_0j5 : SpanFeatureComponent (atomOwner ⟨12745,by decide⟩) 143 (⟨2353381,3276800,by decide,by decide⟩ : ℚ) (⟨508356917,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12745_0_0v (by simp) n12745_0_0t5
private theorem n12745_0_0j6 : SpanFeatureComponent (atomOwner ⟨12745,by decide⟩) 143 (⟨2353381,3276800,by decide,by decide⟩ : ℚ) (⟨508356917,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12745_0_0v (fun _ => activeSpan143) n12745_0_0t6
private theorem n12745_0_0j7 : SpanFeatureComponent (atomOwner ⟨12745,by decide⟩) 143 (⟨2353381,3276800,by decide,by decide⟩ : ℚ) (⟨508356917,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12745_0_0v (by simp) n12745_0_0t7
private theorem n12745_0_0j8 : SpanFeatureComponent (atomOwner ⟨12745,by decide⟩) 143 (⟨2353381,3276800,by decide,by decide⟩ : ℚ) (⟨508356917,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12745_0_0v (by simp) n12745_0_0t8
private theorem n12745_0_0j9 : SpanFeatureComponent (atomOwner ⟨12745,by decide⟩) 143 (⟨2353381,3276800,by decide,by decide⟩ : ℚ) (⟨508356917,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12745_0_0v (by simp) n12745_0_0t9
private theorem n12745_0_0j4 : SpanFeatureComponent (atomOwner ⟨12745,by decide⟩) 143 (⟨2353381,3276800,by decide,by decide⟩ : ℚ) (⟨508356917,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12745_valid endpointValue12746_valid endpointPass12745_4
private theorem n12745_0_0j10 : SpanFeatureComponent (atomOwner ⟨12745,by decide⟩) 143 (⟨2353381,3276800,by decide,by decide⟩ : ℚ) (⟨508356917,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12745_valid endpointValue12746_valid endpointPass12745_10
theorem atomReplay12745 : Numerics.SpanFeatureBounds (atomOwner ⟨12745,by decide⟩) (atomSpan ⟨12745,by decide⟩) (atomLeft ⟨12745,by decide⟩) (atomRight ⟨12745,by decide⟩) := by
  have hs : atomSpan ⟨12745,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12745,by decide⟩ = (⟨2353381,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12745,by decide⟩ = (⟨508356917,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12745_0_0j0
  · exact n12745_0_0j1
  · exact n12745_0_0j2
  · exact n12745_0_0j3
  · exact n12745_0_0j4
  · exact n12745_0_0j5
  · exact n12745_0_0j6
  · exact n12745_0_0j7
  · exact n12745_0_0j8
  · exact n12745_0_0j9
  · exact n12745_0_0j10
private theorem n12746_0_0j0 : SpanFeatureComponent (atomOwner ⟨12746,by decide⟩) 143 (⟨508356917,707788800,by decide,by decide⟩ : ℚ) (⟨7943491,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12746_0_0v (by simp) n12746_0_0t0
private theorem n12746_0_0j1 : SpanFeatureComponent (atomOwner ⟨12746,by decide⟩) 143 (⟨508356917,707788800,by decide,by decide⟩ : ℚ) (⟨7943491,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12746_0_0v (by simp) n12746_0_0t1
private theorem n12746_0_0j2 : SpanFeatureComponent (atomOwner ⟨12746,by decide⟩) 143 (⟨508356917,707788800,by decide,by decide⟩ : ℚ) (⟨7943491,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12746_0_0v (by simp) n12746_0_0t2
private theorem n12746_0_0j3 : SpanFeatureComponent (atomOwner ⟨12746,by decide⟩) 143 (⟨508356917,707788800,by decide,by decide⟩ : ℚ) (⟨7943491,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12746_0_0v (by simp) n12746_0_0t3
private theorem n12746_0_0j5 : SpanFeatureComponent (atomOwner ⟨12746,by decide⟩) 143 (⟨508356917,707788800,by decide,by decide⟩ : ℚ) (⟨7943491,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12746_0_0v (by simp) n12746_0_0t5
private theorem n12746_0_0j6 : SpanFeatureComponent (atomOwner ⟨12746,by decide⟩) 143 (⟨508356917,707788800,by decide,by decide⟩ : ℚ) (⟨7943491,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12746_0_0v (fun _ => activeSpan143) n12746_0_0t6
private theorem n12746_0_0j7 : SpanFeatureComponent (atomOwner ⟨12746,by decide⟩) 143 (⟨508356917,707788800,by decide,by decide⟩ : ℚ) (⟨7943491,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12746_0_0v (by simp) n12746_0_0t7
private theorem n12746_0_0j8 : SpanFeatureComponent (atomOwner ⟨12746,by decide⟩) 143 (⟨508356917,707788800,by decide,by decide⟩ : ℚ) (⟨7943491,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12746_0_0v (by simp) n12746_0_0t8
private theorem n12746_0_0j9 : SpanFeatureComponent (atomOwner ⟨12746,by decide⟩) 143 (⟨508356917,707788800,by decide,by decide⟩ : ℚ) (⟨7943491,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12746_0_0v (by simp) n12746_0_0t9
private theorem n12746_0_0j4 : SpanFeatureComponent (atomOwner ⟨12746,by decide⟩) 143 (⟨508356917,707788800,by decide,by decide⟩ : ℚ) (⟨7943491,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12746_valid endpointValue12747_valid endpointPass12746_4
private theorem n12746_0_0j10 : SpanFeatureComponent (atomOwner ⟨12746,by decide⟩) 143 (⟨508356917,707788800,by decide,by decide⟩ : ℚ) (⟨7943491,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12746_valid endpointValue12747_valid endpointPass12746_10
theorem atomReplay12746 : Numerics.SpanFeatureBounds (atomOwner ⟨12746,by decide⟩) (atomSpan ⟨12746,by decide⟩) (atomLeft ⟨12746,by decide⟩) (atomRight ⟨12746,by decide⟩) := by
  have hs : atomSpan ⟨12746,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12746,by decide⟩ = (⟨508356917,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12746,by decide⟩ = (⟨7943491,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12746_0_0j0
  · exact n12746_0_0j1
  · exact n12746_0_0j2
  · exact n12746_0_0j3
  · exact n12746_0_0j4
  · exact n12746_0_0j5
  · exact n12746_0_0j6
  · exact n12746_0_0j7
  · exact n12746_0_0j8
  · exact n12746_0_0j9
  · exact n12746_0_0j10
private theorem n12747_0_0j0 : SpanFeatureComponent (atomOwner ⟨12747,by decide⟩) 143 (⟨7943491,11059200,by decide,by decide⟩ : ℚ) (⟨18829993,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12747_0_0v (by simp) n12747_0_0t0
private theorem n12747_0_0j1 : SpanFeatureComponent (atomOwner ⟨12747,by decide⟩) 143 (⟨7943491,11059200,by decide,by decide⟩ : ℚ) (⟨18829993,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12747_0_0v (by simp) n12747_0_0t1
private theorem n12747_0_0j2 : SpanFeatureComponent (atomOwner ⟨12747,by decide⟩) 143 (⟨7943491,11059200,by decide,by decide⟩ : ℚ) (⟨18829993,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12747_0_0v (by simp) n12747_0_0t2
private theorem n12747_0_0j3 : SpanFeatureComponent (atomOwner ⟨12747,by decide⟩) 143 (⟨7943491,11059200,by decide,by decide⟩ : ℚ) (⟨18829993,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12747_0_0v (by simp) n12747_0_0t3
private theorem n12747_0_0j5 : SpanFeatureComponent (atomOwner ⟨12747,by decide⟩) 143 (⟨7943491,11059200,by decide,by decide⟩ : ℚ) (⟨18829993,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12747_0_0v (by simp) n12747_0_0t5
private theorem n12747_0_0j6 : SpanFeatureComponent (atomOwner ⟨12747,by decide⟩) 143 (⟨7943491,11059200,by decide,by decide⟩ : ℚ) (⟨18829993,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12747_0_0v (fun _ => activeSpan143) n12747_0_0t6
private theorem n12747_0_0j7 : SpanFeatureComponent (atomOwner ⟨12747,by decide⟩) 143 (⟨7943491,11059200,by decide,by decide⟩ : ℚ) (⟨18829993,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12747_0_0v (by simp) n12747_0_0t7
private theorem n12747_0_0j8 : SpanFeatureComponent (atomOwner ⟨12747,by decide⟩) 143 (⟨7943491,11059200,by decide,by decide⟩ : ℚ) (⟨18829993,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12747_0_0v (by simp) n12747_0_0t8
private theorem n12747_0_0j9 : SpanFeatureComponent (atomOwner ⟨12747,by decide⟩) 143 (⟨7943491,11059200,by decide,by decide⟩ : ℚ) (⟨18829993,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12747_0_0v (by simp) n12747_0_0t9
private theorem n12747_0_0j4 : SpanFeatureComponent (atomOwner ⟨12747,by decide⟩) 143 (⟨7943491,11059200,by decide,by decide⟩ : ℚ) (⟨18829993,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12747_valid endpointValue12748_valid endpointPass12747_4
private theorem n12747_0_0j10 : SpanFeatureComponent (atomOwner ⟨12747,by decide⟩) 143 (⟨7943491,11059200,by decide,by decide⟩ : ℚ) (⟨18829993,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12747_valid endpointValue12748_valid endpointPass12747_10
theorem atomReplay12747 : Numerics.SpanFeatureBounds (atomOwner ⟨12747,by decide⟩) (atomSpan ⟨12747,by decide⟩) (atomLeft ⟨12747,by decide⟩) (atomRight ⟨12747,by decide⟩) := by
  have hs : atomSpan ⟨12747,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12747,by decide⟩ = (⟨7943491,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12747,by decide⟩ = (⟨18829993,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12747_0_0j0
  · exact n12747_0_0j1
  · exact n12747_0_0j2
  · exact n12747_0_0j3
  · exact n12747_0_0j4
  · exact n12747_0_0j5
  · exact n12747_0_0j6
  · exact n12747_0_0j7
  · exact n12747_0_0j8
  · exact n12747_0_0j9
  · exact n12747_0_0j10
private theorem n12748_0_0j0 : SpanFeatureComponent (atomOwner ⟨12748,by decide⟩) 143 (⟨18829993,26214400,by decide,by decide⟩ : ℚ) (⟨63554509,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12748_0_0v (by simp) n12748_0_0t0
private theorem n12748_0_0j1 : SpanFeatureComponent (atomOwner ⟨12748,by decide⟩) 143 (⟨18829993,26214400,by decide,by decide⟩ : ℚ) (⟨63554509,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12748_0_0v (by simp) n12748_0_0t1
private theorem n12748_0_0j2 : SpanFeatureComponent (atomOwner ⟨12748,by decide⟩) 143 (⟨18829993,26214400,by decide,by decide⟩ : ℚ) (⟨63554509,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12748_0_0v (by simp) n12748_0_0t2
private theorem n12748_0_0j3 : SpanFeatureComponent (atomOwner ⟨12748,by decide⟩) 143 (⟨18829993,26214400,by decide,by decide⟩ : ℚ) (⟨63554509,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12748_0_0v (by simp) n12748_0_0t3
private theorem n12748_0_0j5 : SpanFeatureComponent (atomOwner ⟨12748,by decide⟩) 143 (⟨18829993,26214400,by decide,by decide⟩ : ℚ) (⟨63554509,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12748_0_0v (by simp) n12748_0_0t5
private theorem n12748_0_0j6 : SpanFeatureComponent (atomOwner ⟨12748,by decide⟩) 143 (⟨18829993,26214400,by decide,by decide⟩ : ℚ) (⟨63554509,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12748_0_0v (fun _ => activeSpan143) n12748_0_0t6
private theorem n12748_0_0j7 : SpanFeatureComponent (atomOwner ⟨12748,by decide⟩) 143 (⟨18829993,26214400,by decide,by decide⟩ : ℚ) (⟨63554509,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12748_0_0v (by simp) n12748_0_0t7
private theorem n12748_0_0j8 : SpanFeatureComponent (atomOwner ⟨12748,by decide⟩) 143 (⟨18829993,26214400,by decide,by decide⟩ : ℚ) (⟨63554509,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12748_0_0v (by simp) n12748_0_0t8
private theorem n12748_0_0j9 : SpanFeatureComponent (atomOwner ⟨12748,by decide⟩) 143 (⟨18829993,26214400,by decide,by decide⟩ : ℚ) (⟨63554509,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12748_0_0v (by simp) n12748_0_0t9
private theorem n12748_0_0j4 : SpanFeatureComponent (atomOwner ⟨12748,by decide⟩) 143 (⟨18829993,26214400,by decide,by decide⟩ : ℚ) (⟨63554509,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12748_valid endpointValue12749_valid endpointPass12748_4
private theorem n12748_0_0j10 : SpanFeatureComponent (atomOwner ⟨12748,by decide⟩) 143 (⟨18829993,26214400,by decide,by decide⟩ : ℚ) (⟨63554509,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12748_valid endpointValue12749_valid endpointPass12748_10
theorem atomReplay12748 : Numerics.SpanFeatureBounds (atomOwner ⟨12748,by decide⟩) (atomSpan ⟨12748,by decide⟩) (atomLeft ⟨12748,by decide⟩) (atomRight ⟨12748,by decide⟩) := by
  have hs : atomSpan ⟨12748,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12748,by decide⟩ = (⟨18829993,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12748,by decide⟩ = (⟨63554509,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12748_0_0j0
  · exact n12748_0_0j1
  · exact n12748_0_0j2
  · exact n12748_0_0j3
  · exact n12748_0_0j4
  · exact n12748_0_0j5
  · exact n12748_0_0j6
  · exact n12748_0_0j7
  · exact n12748_0_0j8
  · exact n12748_0_0j9
  · exact n12748_0_0j10
private theorem n12749_0_0j0 : SpanFeatureComponent (atomOwner ⟨12749,by decide⟩) 143 (⟨63554509,88473600,by decide,by decide⟩ : ℚ) (⟨508462201,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12749_0_0v (by simp) n12749_0_0t0
private theorem n12749_0_0j1 : SpanFeatureComponent (atomOwner ⟨12749,by decide⟩) 143 (⟨63554509,88473600,by decide,by decide⟩ : ℚ) (⟨508462201,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12749_0_0v (by simp) n12749_0_0t1
private theorem n12749_0_0j2 : SpanFeatureComponent (atomOwner ⟨12749,by decide⟩) 143 (⟨63554509,88473600,by decide,by decide⟩ : ℚ) (⟨508462201,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12749_0_0v (by simp) n12749_0_0t2
private theorem n12749_0_0j3 : SpanFeatureComponent (atomOwner ⟨12749,by decide⟩) 143 (⟨63554509,88473600,by decide,by decide⟩ : ℚ) (⟨508462201,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12749_0_0v (by simp) n12749_0_0t3
private theorem n12749_0_0j5 : SpanFeatureComponent (atomOwner ⟨12749,by decide⟩) 143 (⟨63554509,88473600,by decide,by decide⟩ : ℚ) (⟨508462201,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12749_0_0v (by simp) n12749_0_0t5
private theorem n12749_0_0j6 : SpanFeatureComponent (atomOwner ⟨12749,by decide⟩) 143 (⟨63554509,88473600,by decide,by decide⟩ : ℚ) (⟨508462201,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12749_0_0v (fun _ => activeSpan143) n12749_0_0t6
private theorem n12749_0_0j7 : SpanFeatureComponent (atomOwner ⟨12749,by decide⟩) 143 (⟨63554509,88473600,by decide,by decide⟩ : ℚ) (⟨508462201,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12749_0_0v (by simp) n12749_0_0t7
private theorem n12749_0_0j8 : SpanFeatureComponent (atomOwner ⟨12749,by decide⟩) 143 (⟨63554509,88473600,by decide,by decide⟩ : ℚ) (⟨508462201,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12749_0_0v (by simp) n12749_0_0t8
private theorem n12749_0_0j9 : SpanFeatureComponent (atomOwner ⟨12749,by decide⟩) 143 (⟨63554509,88473600,by decide,by decide⟩ : ℚ) (⟨508462201,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12749_0_0v (by simp) n12749_0_0t9
private theorem n12749_0_0j4 : SpanFeatureComponent (atomOwner ⟨12749,by decide⟩) 143 (⟨63554509,88473600,by decide,by decide⟩ : ℚ) (⟨508462201,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12749_valid endpointValue12750_valid endpointPass12749_4
private theorem n12749_0_0j10 : SpanFeatureComponent (atomOwner ⟨12749,by decide⟩) 143 (⟨63554509,88473600,by decide,by decide⟩ : ℚ) (⟨508462201,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12749_valid endpointValue12750_valid endpointPass12749_10
theorem atomReplay12749 : Numerics.SpanFeatureBounds (atomOwner ⟨12749,by decide⟩) (atomSpan ⟨12749,by decide⟩) (atomLeft ⟨12749,by decide⟩) (atomRight ⟨12749,by decide⟩) := by
  have hs : atomSpan ⟨12749,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12749,by decide⟩ = (⟨63554509,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12749,by decide⟩ = (⟨508462201,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12749_0_0j0
  · exact n12749_0_0j1
  · exact n12749_0_0j2
  · exact n12749_0_0j3
  · exact n12749_0_0j4
  · exact n12749_0_0j5
  · exact n12749_0_0j6
  · exact n12749_0_0j7
  · exact n12749_0_0j8
  · exact n12749_0_0j9
  · exact n12749_0_0j10
private theorem n12750_0_0j0 : SpanFeatureComponent (atomOwner ⟨12750,by decide⟩) 143 (⟨508462201,707788800,by decide,by decide⟩ : ℚ) (⟨36783,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12750_0_0v (by simp) n12750_0_0t0
private theorem n12750_0_0j1 : SpanFeatureComponent (atomOwner ⟨12750,by decide⟩) 143 (⟨508462201,707788800,by decide,by decide⟩ : ℚ) (⟨36783,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12750_0_0v (by simp) n12750_0_0t1
private theorem n12750_0_0j2 : SpanFeatureComponent (atomOwner ⟨12750,by decide⟩) 143 (⟨508462201,707788800,by decide,by decide⟩ : ℚ) (⟨36783,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12750_0_0v (by simp) n12750_0_0t2
private theorem n12750_0_0j3 : SpanFeatureComponent (atomOwner ⟨12750,by decide⟩) 143 (⟨508462201,707788800,by decide,by decide⟩ : ℚ) (⟨36783,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12750_0_0v (by simp) n12750_0_0t3
private theorem n12750_0_0j5 : SpanFeatureComponent (atomOwner ⟨12750,by decide⟩) 143 (⟨508462201,707788800,by decide,by decide⟩ : ℚ) (⟨36783,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12750_0_0v (by simp) n12750_0_0t5
private theorem n12750_0_0j6 : SpanFeatureComponent (atomOwner ⟨12750,by decide⟩) 143 (⟨508462201,707788800,by decide,by decide⟩ : ℚ) (⟨36783,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12750_0_0v (fun _ => activeSpan143) n12750_0_0t6
private theorem n12750_0_0j7 : SpanFeatureComponent (atomOwner ⟨12750,by decide⟩) 143 (⟨508462201,707788800,by decide,by decide⟩ : ℚ) (⟨36783,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12750_0_0v (by simp) n12750_0_0t7
private theorem n12750_0_0j8 : SpanFeatureComponent (atomOwner ⟨12750,by decide⟩) 143 (⟨508462201,707788800,by decide,by decide⟩ : ℚ) (⟨36783,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12750_0_0v (by simp) n12750_0_0t8
private theorem n12750_0_0j9 : SpanFeatureComponent (atomOwner ⟨12750,by decide⟩) 143 (⟨508462201,707788800,by decide,by decide⟩ : ℚ) (⟨36783,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12750_0_0v (by simp) n12750_0_0t9
private theorem n12750_0_0j4 : SpanFeatureComponent (atomOwner ⟨12750,by decide⟩) 143 (⟨508462201,707788800,by decide,by decide⟩ : ℚ) (⟨36783,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12750_valid endpointValue12751_valid endpointPass12750_4
private theorem n12750_0_0j10 : SpanFeatureComponent (atomOwner ⟨12750,by decide⟩) 143 (⟨508462201,707788800,by decide,by decide⟩ : ℚ) (⟨36783,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12750_valid endpointValue12751_valid endpointPass12750_10
theorem atomReplay12750 : Numerics.SpanFeatureBounds (atomOwner ⟨12750,by decide⟩) (atomSpan ⟨12750,by decide⟩) (atomLeft ⟨12750,by decide⟩) (atomRight ⟨12750,by decide⟩) := by
  have hs : atomSpan ⟨12750,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12750,by decide⟩ = (⟨508462201,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12750,by decide⟩ = (⟨36783,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12750_0_0j0
  · exact n12750_0_0j1
  · exact n12750_0_0j2
  · exact n12750_0_0j3
  · exact n12750_0_0j4
  · exact n12750_0_0j5
  · exact n12750_0_0j6
  · exact n12750_0_0j7
  · exact n12750_0_0j8
  · exact n12750_0_0j9
  · exact n12750_0_0j10
private theorem n12751_0_0j0 : SpanFeatureComponent (atomOwner ⟨12751,by decide⟩) 143 (⟨36783,51200,by decide,by decide⟩ : ℚ) (⟨508514039,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12751_0_0v (by simp) n12751_0_0t0
private theorem n12751_0_0j1 : SpanFeatureComponent (atomOwner ⟨12751,by decide⟩) 143 (⟨36783,51200,by decide,by decide⟩ : ℚ) (⟨508514039,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12751_0_0v (by simp) n12751_0_0t1
private theorem n12751_0_0j2 : SpanFeatureComponent (atomOwner ⟨12751,by decide⟩) 143 (⟨36783,51200,by decide,by decide⟩ : ℚ) (⟨508514039,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12751_0_0v (by simp) n12751_0_0t2
private theorem n12751_0_0j3 : SpanFeatureComponent (atomOwner ⟨12751,by decide⟩) 143 (⟨36783,51200,by decide,by decide⟩ : ℚ) (⟨508514039,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12751_0_0v (by simp) n12751_0_0t3
private theorem n12751_0_0j5 : SpanFeatureComponent (atomOwner ⟨12751,by decide⟩) 143 (⟨36783,51200,by decide,by decide⟩ : ℚ) (⟨508514039,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12751_0_0v (by simp) n12751_0_0t5
private theorem n12751_0_0j6 : SpanFeatureComponent (atomOwner ⟨12751,by decide⟩) 143 (⟨36783,51200,by decide,by decide⟩ : ℚ) (⟨508514039,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12751_0_0v (fun _ => activeSpan143) n12751_0_0t6
private theorem n12751_0_0j7 : SpanFeatureComponent (atomOwner ⟨12751,by decide⟩) 143 (⟨36783,51200,by decide,by decide⟩ : ℚ) (⟨508514039,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12751_0_0v (by simp) n12751_0_0t7
private theorem n12751_0_0j8 : SpanFeatureComponent (atomOwner ⟨12751,by decide⟩) 143 (⟨36783,51200,by decide,by decide⟩ : ℚ) (⟨508514039,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12751_0_0v (by simp) n12751_0_0t8
private theorem n12751_0_0j9 : SpanFeatureComponent (atomOwner ⟨12751,by decide⟩) 143 (⟨36783,51200,by decide,by decide⟩ : ℚ) (⟨508514039,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12751_0_0v (by simp) n12751_0_0t9
private theorem n12751_0_0j4 : SpanFeatureComponent (atomOwner ⟨12751,by decide⟩) 143 (⟨36783,51200,by decide,by decide⟩ : ℚ) (⟨508514039,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12751_valid endpointValue12752_valid endpointPass12751_4
private theorem n12751_0_0j10 : SpanFeatureComponent (atomOwner ⟨12751,by decide⟩) 143 (⟨36783,51200,by decide,by decide⟩ : ℚ) (⟨508514039,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12751_valid endpointValue12752_valid endpointPass12751_10
theorem atomReplay12751 : Numerics.SpanFeatureBounds (atomOwner ⟨12751,by decide⟩) (atomSpan ⟨12751,by decide⟩) (atomLeft ⟨12751,by decide⟩) (atomRight ⟨12751,by decide⟩) := by
  have hs : atomSpan ⟨12751,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12751,by decide⟩ = (⟨36783,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12751,by decide⟩ = (⟨508514039,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12751_0_0j0
  · exact n12751_0_0j1
  · exact n12751_0_0j2
  · exact n12751_0_0j3
  · exact n12751_0_0j4
  · exact n12751_0_0j5
  · exact n12751_0_0j6
  · exact n12751_0_0j7
  · exact n12751_0_0j8
  · exact n12751_0_0j9
  · exact n12751_0_0j10
private theorem n12752_0_0j0 : SpanFeatureComponent (atomOwner ⟨12752,by decide⟩) 143 (⟨508514039,707788800,by decide,by decide⟩ : ℚ) (⟨63567467,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12752_0_0v (by simp) n12752_0_0t0
private theorem n12752_0_0j1 : SpanFeatureComponent (atomOwner ⟨12752,by decide⟩) 143 (⟨508514039,707788800,by decide,by decide⟩ : ℚ) (⟨63567467,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12752_0_0v (by simp) n12752_0_0t1
private theorem n12752_0_0j2 : SpanFeatureComponent (atomOwner ⟨12752,by decide⟩) 143 (⟨508514039,707788800,by decide,by decide⟩ : ℚ) (⟨63567467,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12752_0_0v (by simp) n12752_0_0t2
private theorem n12752_0_0j3 : SpanFeatureComponent (atomOwner ⟨12752,by decide⟩) 143 (⟨508514039,707788800,by decide,by decide⟩ : ℚ) (⟨63567467,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12752_0_0v (by simp) n12752_0_0t3
private theorem n12752_0_0j5 : SpanFeatureComponent (atomOwner ⟨12752,by decide⟩) 143 (⟨508514039,707788800,by decide,by decide⟩ : ℚ) (⟨63567467,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12752_0_0v (by simp) n12752_0_0t5
private theorem n12752_0_0j6 : SpanFeatureComponent (atomOwner ⟨12752,by decide⟩) 143 (⟨508514039,707788800,by decide,by decide⟩ : ℚ) (⟨63567467,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12752_0_0v (fun _ => activeSpan143) n12752_0_0t6
private theorem n12752_0_0j7 : SpanFeatureComponent (atomOwner ⟨12752,by decide⟩) 143 (⟨508514039,707788800,by decide,by decide⟩ : ℚ) (⟨63567467,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12752_0_0v (by simp) n12752_0_0t7
private theorem n12752_0_0j8 : SpanFeatureComponent (atomOwner ⟨12752,by decide⟩) 143 (⟨508514039,707788800,by decide,by decide⟩ : ℚ) (⟨63567467,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12752_0_0v (by simp) n12752_0_0t8
private theorem n12752_0_0j9 : SpanFeatureComponent (atomOwner ⟨12752,by decide⟩) 143 (⟨508514039,707788800,by decide,by decide⟩ : ℚ) (⟨63567467,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12752_0_0v (by simp) n12752_0_0t9
private theorem n12752_0_0j4 : SpanFeatureComponent (atomOwner ⟨12752,by decide⟩) 143 (⟨508514039,707788800,by decide,by decide⟩ : ℚ) (⟨63567467,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12752_valid endpointValue12753_valid endpointPass12752_4
private theorem n12752_0_0j10 : SpanFeatureComponent (atomOwner ⟨12752,by decide⟩) 143 (⟨508514039,707788800,by decide,by decide⟩ : ℚ) (⟨63567467,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12752_valid endpointValue12753_valid endpointPass12752_10
theorem atomReplay12752 : Numerics.SpanFeatureBounds (atomOwner ⟨12752,by decide⟩) (atomSpan ⟨12752,by decide⟩) (atomLeft ⟨12752,by decide⟩) (atomRight ⟨12752,by decide⟩) := by
  have hs : atomSpan ⟨12752,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12752,by decide⟩ = (⟨508514039,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12752,by decide⟩ = (⟨63567467,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12752_0_0j0
  · exact n12752_0_0j1
  · exact n12752_0_0j2
  · exact n12752_0_0j3
  · exact n12752_0_0j4
  · exact n12752_0_0j5
  · exact n12752_0_0j6
  · exact n12752_0_0j7
  · exact n12752_0_0j8
  · exact n12752_0_0j9
  · exact n12752_0_0j10
private theorem n12753_0_0j0 : SpanFeatureComponent (atomOwner ⟨12753,by decide⟩) 143 (⟨63567467,88473600,by decide,by decide⟩ : ℚ) (⟨18835751,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12753_0_0v (by simp) n12753_0_0t0
private theorem n12753_0_0j1 : SpanFeatureComponent (atomOwner ⟨12753,by decide⟩) 143 (⟨63567467,88473600,by decide,by decide⟩ : ℚ) (⟨18835751,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12753_0_0v (by simp) n12753_0_0t1
private theorem n12753_0_0j2 : SpanFeatureComponent (atomOwner ⟨12753,by decide⟩) 143 (⟨63567467,88473600,by decide,by decide⟩ : ℚ) (⟨18835751,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12753_0_0v (by simp) n12753_0_0t2
private theorem n12753_0_0j3 : SpanFeatureComponent (atomOwner ⟨12753,by decide⟩) 143 (⟨63567467,88473600,by decide,by decide⟩ : ℚ) (⟨18835751,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12753_0_0v (by simp) n12753_0_0t3
private theorem n12753_0_0j5 : SpanFeatureComponent (atomOwner ⟨12753,by decide⟩) 143 (⟨63567467,88473600,by decide,by decide⟩ : ℚ) (⟨18835751,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12753_0_0v (by simp) n12753_0_0t5
private theorem n12753_0_0j6 : SpanFeatureComponent (atomOwner ⟨12753,by decide⟩) 143 (⟨63567467,88473600,by decide,by decide⟩ : ℚ) (⟨18835751,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12753_0_0v (fun _ => activeSpan143) n12753_0_0t6
private theorem n12753_0_0j7 : SpanFeatureComponent (atomOwner ⟨12753,by decide⟩) 143 (⟨63567467,88473600,by decide,by decide⟩ : ℚ) (⟨18835751,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12753_0_0v (by simp) n12753_0_0t7
private theorem n12753_0_0j8 : SpanFeatureComponent (atomOwner ⟨12753,by decide⟩) 143 (⟨63567467,88473600,by decide,by decide⟩ : ℚ) (⟨18835751,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12753_0_0v (by simp) n12753_0_0t8
private theorem n12753_0_0j9 : SpanFeatureComponent (atomOwner ⟨12753,by decide⟩) 143 (⟨63567467,88473600,by decide,by decide⟩ : ℚ) (⟨18835751,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12753_0_0v (by simp) n12753_0_0t9
private theorem n12753_0_0j4 : SpanFeatureComponent (atomOwner ⟨12753,by decide⟩) 143 (⟨63567467,88473600,by decide,by decide⟩ : ℚ) (⟨18835751,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12753_valid endpointValue12754_valid endpointPass12753_4
private theorem n12753_0_0j10 : SpanFeatureComponent (atomOwner ⟨12753,by decide⟩) 143 (⟨63567467,88473600,by decide,by decide⟩ : ℚ) (⟨18835751,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12753_valid endpointValue12754_valid endpointPass12753_10
theorem atomReplay12753 : Numerics.SpanFeatureBounds (atomOwner ⟨12753,by decide⟩) (atomSpan ⟨12753,by decide⟩) (atomLeft ⟨12753,by decide⟩) (atomRight ⟨12753,by decide⟩) := by
  have hs : atomSpan ⟨12753,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12753,by decide⟩ = (⟨63567467,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12753,by decide⟩ = (⟨18835751,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12753_0_0j0
  · exact n12753_0_0j1
  · exact n12753_0_0j2
  · exact n12753_0_0j3
  · exact n12753_0_0j4
  · exact n12753_0_0j5
  · exact n12753_0_0j6
  · exact n12753_0_0j7
  · exact n12753_0_0j8
  · exact n12753_0_0j9
  · exact n12753_0_0j10
private theorem n12754_0_0j0 : SpanFeatureComponent (atomOwner ⟨12754,by decide⟩) 143 (⟨18835751,26214400,by decide,by decide⟩ : ℚ) (⟨7946729,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12754_0_0v (by simp) n12754_0_0t0
private theorem n12754_0_0j1 : SpanFeatureComponent (atomOwner ⟨12754,by decide⟩) 143 (⟨18835751,26214400,by decide,by decide⟩ : ℚ) (⟨7946729,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12754_0_0v (by simp) n12754_0_0t1
private theorem n12754_0_0j2 : SpanFeatureComponent (atomOwner ⟨12754,by decide⟩) 143 (⟨18835751,26214400,by decide,by decide⟩ : ℚ) (⟨7946729,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12754_0_0v (by simp) n12754_0_0t2
private theorem n12754_0_0j3 : SpanFeatureComponent (atomOwner ⟨12754,by decide⟩) 143 (⟨18835751,26214400,by decide,by decide⟩ : ℚ) (⟨7946729,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12754_0_0v (by simp) n12754_0_0t3
private theorem n12754_0_0j5 : SpanFeatureComponent (atomOwner ⟨12754,by decide⟩) 143 (⟨18835751,26214400,by decide,by decide⟩ : ℚ) (⟨7946729,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12754_0_0v (by simp) n12754_0_0t5
private theorem n12754_0_0j6 : SpanFeatureComponent (atomOwner ⟨12754,by decide⟩) 143 (⟨18835751,26214400,by decide,by decide⟩ : ℚ) (⟨7946729,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12754_0_0v (fun _ => activeSpan143) n12754_0_0t6
private theorem n12754_0_0j7 : SpanFeatureComponent (atomOwner ⟨12754,by decide⟩) 143 (⟨18835751,26214400,by decide,by decide⟩ : ℚ) (⟨7946729,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12754_0_0v (by simp) n12754_0_0t7
private theorem n12754_0_0j8 : SpanFeatureComponent (atomOwner ⟨12754,by decide⟩) 143 (⟨18835751,26214400,by decide,by decide⟩ : ℚ) (⟨7946729,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12754_0_0v (by simp) n12754_0_0t8
private theorem n12754_0_0j9 : SpanFeatureComponent (atomOwner ⟨12754,by decide⟩) 143 (⟨18835751,26214400,by decide,by decide⟩ : ℚ) (⟨7946729,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12754_0_0v (by simp) n12754_0_0t9
private theorem n12754_0_0j4 : SpanFeatureComponent (atomOwner ⟨12754,by decide⟩) 143 (⟨18835751,26214400,by decide,by decide⟩ : ℚ) (⟨7946729,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12754_valid endpointValue12755_valid endpointPass12754_4
private theorem n12754_0_0j10 : SpanFeatureComponent (atomOwner ⟨12754,by decide⟩) 143 (⟨18835751,26214400,by decide,by decide⟩ : ℚ) (⟨7946729,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12754_valid endpointValue12755_valid endpointPass12754_10
theorem atomReplay12754 : Numerics.SpanFeatureBounds (atomOwner ⟨12754,by decide⟩) (atomSpan ⟨12754,by decide⟩) (atomLeft ⟨12754,by decide⟩) (atomRight ⟨12754,by decide⟩) := by
  have hs : atomSpan ⟨12754,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12754,by decide⟩ = (⟨18835751,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12754,by decide⟩ = (⟨7946729,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12754_0_0j0
  · exact n12754_0_0j1
  · exact n12754_0_0j2
  · exact n12754_0_0j3
  · exact n12754_0_0j4
  · exact n12754_0_0j5
  · exact n12754_0_0j6
  · exact n12754_0_0j7
  · exact n12754_0_0j8
  · exact n12754_0_0j9
  · exact n12754_0_0j10
private theorem n12755_0_0j0 : SpanFeatureComponent (atomOwner ⟨12755,by decide⟩) 143 (⟨7946729,11059200,by decide,by decide⟩ : ℚ) (⟨508615867,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12755_0_0v (by simp) n12755_0_0t0
private theorem n12755_0_0j1 : SpanFeatureComponent (atomOwner ⟨12755,by decide⟩) 143 (⟨7946729,11059200,by decide,by decide⟩ : ℚ) (⟨508615867,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12755_0_0v (by simp) n12755_0_0t1
private theorem n12755_0_0j2 : SpanFeatureComponent (atomOwner ⟨12755,by decide⟩) 143 (⟨7946729,11059200,by decide,by decide⟩ : ℚ) (⟨508615867,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12755_0_0v (by simp) n12755_0_0t2
private theorem n12755_0_0j3 : SpanFeatureComponent (atomOwner ⟨12755,by decide⟩) 143 (⟨7946729,11059200,by decide,by decide⟩ : ℚ) (⟨508615867,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12755_0_0v (by simp) n12755_0_0t3
private theorem n12755_0_0j5 : SpanFeatureComponent (atomOwner ⟨12755,by decide⟩) 143 (⟨7946729,11059200,by decide,by decide⟩ : ℚ) (⟨508615867,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12755_0_0v (by simp) n12755_0_0t5
private theorem n12755_0_0j6 : SpanFeatureComponent (atomOwner ⟨12755,by decide⟩) 143 (⟨7946729,11059200,by decide,by decide⟩ : ℚ) (⟨508615867,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12755_0_0v (fun _ => activeSpan143) n12755_0_0t6
private theorem n12755_0_0j7 : SpanFeatureComponent (atomOwner ⟨12755,by decide⟩) 143 (⟨7946729,11059200,by decide,by decide⟩ : ℚ) (⟨508615867,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12755_0_0v (by simp) n12755_0_0t7
private theorem n12755_0_0j8 : SpanFeatureComponent (atomOwner ⟨12755,by decide⟩) 143 (⟨7946729,11059200,by decide,by decide⟩ : ℚ) (⟨508615867,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12755_0_0v (by simp) n12755_0_0t8
private theorem n12755_0_0j9 : SpanFeatureComponent (atomOwner ⟨12755,by decide⟩) 143 (⟨7946729,11059200,by decide,by decide⟩ : ℚ) (⟨508615867,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12755_0_0v (by simp) n12755_0_0t9
private theorem n12755_0_0j4 : SpanFeatureComponent (atomOwner ⟨12755,by decide⟩) 143 (⟨7946729,11059200,by decide,by decide⟩ : ℚ) (⟨508615867,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12755_valid endpointValue12756_valid endpointPass12755_4
private theorem n12755_0_0j10 : SpanFeatureComponent (atomOwner ⟨12755,by decide⟩) 143 (⟨7946729,11059200,by decide,by decide⟩ : ℚ) (⟨508615867,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12755_valid endpointValue12756_valid endpointPass12755_10
theorem atomReplay12755 : Numerics.SpanFeatureBounds (atomOwner ⟨12755,by decide⟩) (atomSpan ⟨12755,by decide⟩) (atomLeft ⟨12755,by decide⟩) (atomRight ⟨12755,by decide⟩) := by
  have hs : atomSpan ⟨12755,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12755,by decide⟩ = (⟨7946729,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12755,by decide⟩ = (⟨508615867,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12755_0_0j0
  · exact n12755_0_0j1
  · exact n12755_0_0j2
  · exact n12755_0_0j3
  · exact n12755_0_0j4
  · exact n12755_0_0j5
  · exact n12755_0_0j6
  · exact n12755_0_0j7
  · exact n12755_0_0j8
  · exact n12755_0_0j9
  · exact n12755_0_0j10
private theorem n12756_0_0j0 : SpanFeatureComponent (atomOwner ⟨12756,by decide⟩) 143 (⟨508615867,707788800,by decide,by decide⟩ : ℚ) (⟨2354819,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12756_0_0v (by simp) n12756_0_0t0
private theorem n12756_0_0j1 : SpanFeatureComponent (atomOwner ⟨12756,by decide⟩) 143 (⟨508615867,707788800,by decide,by decide⟩ : ℚ) (⟨2354819,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12756_0_0v (by simp) n12756_0_0t1
private theorem n12756_0_0j2 : SpanFeatureComponent (atomOwner ⟨12756,by decide⟩) 143 (⟨508615867,707788800,by decide,by decide⟩ : ℚ) (⟨2354819,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12756_0_0v (by simp) n12756_0_0t2
private theorem n12756_0_0j3 : SpanFeatureComponent (atomOwner ⟨12756,by decide⟩) 143 (⟨508615867,707788800,by decide,by decide⟩ : ℚ) (⟨2354819,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12756_0_0v (by simp) n12756_0_0t3
private theorem n12756_0_0j5 : SpanFeatureComponent (atomOwner ⟨12756,by decide⟩) 143 (⟨508615867,707788800,by decide,by decide⟩ : ℚ) (⟨2354819,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12756_0_0v (by simp) n12756_0_0t5
private theorem n12756_0_0j6 : SpanFeatureComponent (atomOwner ⟨12756,by decide⟩) 143 (⟨508615867,707788800,by decide,by decide⟩ : ℚ) (⟨2354819,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12756_0_0v (fun _ => activeSpan143) n12756_0_0t6
private theorem n12756_0_0j7 : SpanFeatureComponent (atomOwner ⟨12756,by decide⟩) 143 (⟨508615867,707788800,by decide,by decide⟩ : ℚ) (⟨2354819,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12756_0_0v (by simp) n12756_0_0t7
private theorem n12756_0_0j8 : SpanFeatureComponent (atomOwner ⟨12756,by decide⟩) 143 (⟨508615867,707788800,by decide,by decide⟩ : ℚ) (⟨2354819,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12756_0_0v (by simp) n12756_0_0t8
private theorem n12756_0_0j9 : SpanFeatureComponent (atomOwner ⟨12756,by decide⟩) 143 (⟨508615867,707788800,by decide,by decide⟩ : ℚ) (⟨2354819,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12756_0_0v (by simp) n12756_0_0t9
private theorem n12756_0_0j4 : SpanFeatureComponent (atomOwner ⟨12756,by decide⟩) 143 (⟨508615867,707788800,by decide,by decide⟩ : ℚ) (⟨2354819,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12756_valid endpointValue12757_valid endpointPass12756_4
private theorem n12756_0_0j10 : SpanFeatureComponent (atomOwner ⟨12756,by decide⟩) 143 (⟨508615867,707788800,by decide,by decide⟩ : ℚ) (⟨2354819,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12756_valid endpointValue12757_valid endpointPass12756_10
theorem atomReplay12756 : Numerics.SpanFeatureBounds (atomOwner ⟨12756,by decide⟩) (atomSpan ⟨12756,by decide⟩) (atomLeft ⟨12756,by decide⟩) (atomRight ⟨12756,by decide⟩) := by
  have hs : atomSpan ⟨12756,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12756,by decide⟩ = (⟨508615867,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12756,by decide⟩ = (⟨2354819,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12756_0_0j0
  · exact n12756_0_0j1
  · exact n12756_0_0j2
  · exact n12756_0_0j3
  · exact n12756_0_0j4
  · exact n12756_0_0j5
  · exact n12756_0_0j6
  · exact n12756_0_0j7
  · exact n12756_0_0j8
  · exact n12756_0_0j9
  · exact n12756_0_0j10
private theorem n12757_0_0j0 : SpanFeatureComponent (atomOwner ⟨12757,by decide⟩) 143 (⟨2354819,3276800,by decide,by decide⟩ : ℚ) (⟨508665761,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12757_0_0v (by simp) n12757_0_0t0
private theorem n12757_0_0j1 : SpanFeatureComponent (atomOwner ⟨12757,by decide⟩) 143 (⟨2354819,3276800,by decide,by decide⟩ : ℚ) (⟨508665761,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12757_0_0v (by simp) n12757_0_0t1
private theorem n12757_0_0j2 : SpanFeatureComponent (atomOwner ⟨12757,by decide⟩) 143 (⟨2354819,3276800,by decide,by decide⟩ : ℚ) (⟨508665761,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12757_0_0v (by simp) n12757_0_0t2
private theorem n12757_0_0j3 : SpanFeatureComponent (atomOwner ⟨12757,by decide⟩) 143 (⟨2354819,3276800,by decide,by decide⟩ : ℚ) (⟨508665761,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12757_0_0v (by simp) n12757_0_0t3
private theorem n12757_0_0j5 : SpanFeatureComponent (atomOwner ⟨12757,by decide⟩) 143 (⟨2354819,3276800,by decide,by decide⟩ : ℚ) (⟨508665761,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12757_0_0v (by simp) n12757_0_0t5
private theorem n12757_0_0j6 : SpanFeatureComponent (atomOwner ⟨12757,by decide⟩) 143 (⟨2354819,3276800,by decide,by decide⟩ : ℚ) (⟨508665761,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12757_0_0v (fun _ => activeSpan143) n12757_0_0t6
private theorem n12757_0_0j7 : SpanFeatureComponent (atomOwner ⟨12757,by decide⟩) 143 (⟨2354819,3276800,by decide,by decide⟩ : ℚ) (⟨508665761,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12757_0_0v (by simp) n12757_0_0t7
private theorem n12757_0_0j8 : SpanFeatureComponent (atomOwner ⟨12757,by decide⟩) 143 (⟨2354819,3276800,by decide,by decide⟩ : ℚ) (⟨508665761,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12757_0_0v (by simp) n12757_0_0t8
private theorem n12757_0_0j9 : SpanFeatureComponent (atomOwner ⟨12757,by decide⟩) 143 (⟨2354819,3276800,by decide,by decide⟩ : ℚ) (⟨508665761,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12757_0_0v (by simp) n12757_0_0t9
private theorem n12757_0_0j4 : SpanFeatureComponent (atomOwner ⟨12757,by decide⟩) 143 (⟨2354819,3276800,by decide,by decide⟩ : ℚ) (⟨508665761,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12757_valid endpointValue12758_valid endpointPass12757_4
private theorem n12757_0_0j10 : SpanFeatureComponent (atomOwner ⟨12757,by decide⟩) 143 (⟨2354819,3276800,by decide,by decide⟩ : ℚ) (⟨508665761,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12757_valid endpointValue12758_valid endpointPass12757_10
theorem atomReplay12757 : Numerics.SpanFeatureBounds (atomOwner ⟨12757,by decide⟩) (atomSpan ⟨12757,by decide⟩) (atomLeft ⟨12757,by decide⟩) (atomRight ⟨12757,by decide⟩) := by
  have hs : atomSpan ⟨12757,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12757,by decide⟩ = (⟨2354819,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12757,by decide⟩ = (⟨508665761,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12757_0_0j0
  · exact n12757_0_0j1
  · exact n12757_0_0j2
  · exact n12757_0_0j3
  · exact n12757_0_0j4
  · exact n12757_0_0j5
  · exact n12757_0_0j6
  · exact n12757_0_0j7
  · exact n12757_0_0j8
  · exact n12757_0_0j9
  · exact n12757_0_0j10
private theorem n12758_0_0j0 : SpanFeatureComponent (atomOwner ⟨12758,by decide⟩) 143 (⟨508665761,707788800,by decide,by decide⟩ : ℚ) (⟨3881,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12758_0_0v (by simp) n12758_0_0t0
private theorem n12758_0_0j1 : SpanFeatureComponent (atomOwner ⟨12758,by decide⟩) 143 (⟨508665761,707788800,by decide,by decide⟩ : ℚ) (⟨3881,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12758_0_0v (by simp) n12758_0_0t1
private theorem n12758_0_0j2 : SpanFeatureComponent (atomOwner ⟨12758,by decide⟩) 143 (⟨508665761,707788800,by decide,by decide⟩ : ℚ) (⟨3881,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12758_0_0v (by simp) n12758_0_0t2
private theorem n12758_0_0j3 : SpanFeatureComponent (atomOwner ⟨12758,by decide⟩) 143 (⟨508665761,707788800,by decide,by decide⟩ : ℚ) (⟨3881,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12758_0_0v (by simp) n12758_0_0t3
private theorem n12758_0_0j5 : SpanFeatureComponent (atomOwner ⟨12758,by decide⟩) 143 (⟨508665761,707788800,by decide,by decide⟩ : ℚ) (⟨3881,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12758_0_0v (by simp) n12758_0_0t5
private theorem n12758_0_0j6 : SpanFeatureComponent (atomOwner ⟨12758,by decide⟩) 143 (⟨508665761,707788800,by decide,by decide⟩ : ℚ) (⟨3881,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12758_0_0v (fun _ => activeSpan143) n12758_0_0t6
private theorem n12758_0_0j7 : SpanFeatureComponent (atomOwner ⟨12758,by decide⟩) 143 (⟨508665761,707788800,by decide,by decide⟩ : ℚ) (⟨3881,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12758_0_0v (by simp) n12758_0_0t7
private theorem n12758_0_0j8 : SpanFeatureComponent (atomOwner ⟨12758,by decide⟩) 143 (⟨508665761,707788800,by decide,by decide⟩ : ℚ) (⟨3881,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12758_0_0v (by simp) n12758_0_0t8
private theorem n12758_0_0j9 : SpanFeatureComponent (atomOwner ⟨12758,by decide⟩) 143 (⟨508665761,707788800,by decide,by decide⟩ : ℚ) (⟨3881,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12758_0_0v (by simp) n12758_0_0t9
private theorem n12758_0_0j4 : SpanFeatureComponent (atomOwner ⟨12758,by decide⟩) 143 (⟨508665761,707788800,by decide,by decide⟩ : ℚ) (⟨3881,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12758_valid endpointValue12759_valid endpointPass12758_4
private theorem n12758_0_0j10 : SpanFeatureComponent (atomOwner ⟨12758,by decide⟩) 143 (⟨508665761,707788800,by decide,by decide⟩ : ℚ) (⟨3881,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12758_valid endpointValue12759_valid endpointPass12758_10
theorem atomReplay12758 : Numerics.SpanFeatureBounds (atomOwner ⟨12758,by decide⟩) (atomSpan ⟨12758,by decide⟩) (atomLeft ⟨12758,by decide⟩) (atomRight ⟨12758,by decide⟩) := by
  have hs : atomSpan ⟨12758,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12758,by decide⟩ = (⟨508665761,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12758,by decide⟩ = (⟨3881,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12758_0_0j0
  · exact n12758_0_0j1
  · exact n12758_0_0j2
  · exact n12758_0_0j3
  · exact n12758_0_0j4
  · exact n12758_0_0j5
  · exact n12758_0_0j6
  · exact n12758_0_0j7
  · exact n12758_0_0j8
  · exact n12758_0_0j9
  · exact n12758_0_0j10
private theorem n12759_0_0j0 : SpanFeatureComponent (atomOwner ⟨12759,by decide⟩) 143 (⟨3881,5400,by decide,by decide⟩ : ℚ) (⟨18841293,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12759_0_0v (by simp) n12759_0_0t0
private theorem n12759_0_0j1 : SpanFeatureComponent (atomOwner ⟨12759,by decide⟩) 143 (⟨3881,5400,by decide,by decide⟩ : ℚ) (⟨18841293,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12759_0_0v (by simp) n12759_0_0t1
private theorem n12759_0_0j2 : SpanFeatureComponent (atomOwner ⟨12759,by decide⟩) 143 (⟨3881,5400,by decide,by decide⟩ : ℚ) (⟨18841293,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12759_0_0v (by simp) n12759_0_0t2
private theorem n12759_0_0j3 : SpanFeatureComponent (atomOwner ⟨12759,by decide⟩) 143 (⟨3881,5400,by decide,by decide⟩ : ℚ) (⟨18841293,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12759_0_0v (by simp) n12759_0_0t3
private theorem n12759_0_0j5 : SpanFeatureComponent (atomOwner ⟨12759,by decide⟩) 143 (⟨3881,5400,by decide,by decide⟩ : ℚ) (⟨18841293,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12759_0_0v (by simp) n12759_0_0t5
private theorem n12759_0_0j6 : SpanFeatureComponent (atomOwner ⟨12759,by decide⟩) 143 (⟨3881,5400,by decide,by decide⟩ : ℚ) (⟨18841293,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12759_0_0v (fun _ => activeSpan143) n12759_0_0t6
private theorem n12759_0_0j7 : SpanFeatureComponent (atomOwner ⟨12759,by decide⟩) 143 (⟨3881,5400,by decide,by decide⟩ : ℚ) (⟨18841293,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12759_0_0v (by simp) n12759_0_0t7
private theorem n12759_0_0j8 : SpanFeatureComponent (atomOwner ⟨12759,by decide⟩) 143 (⟨3881,5400,by decide,by decide⟩ : ℚ) (⟨18841293,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12759_0_0v (by simp) n12759_0_0t8
private theorem n12759_0_0j9 : SpanFeatureComponent (atomOwner ⟨12759,by decide⟩) 143 (⟨3881,5400,by decide,by decide⟩ : ℚ) (⟨18841293,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12759_0_0v (by simp) n12759_0_0t9
private theorem n12759_0_0j4 : SpanFeatureComponent (atomOwner ⟨12759,by decide⟩) 143 (⟨3881,5400,by decide,by decide⟩ : ℚ) (⟨18841293,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12759_valid endpointValue12760_valid endpointPass12759_4
private theorem n12759_0_0j10 : SpanFeatureComponent (atomOwner ⟨12759,by decide⟩) 143 (⟨3881,5400,by decide,by decide⟩ : ℚ) (⟨18841293,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12759_valid endpointValue12760_valid endpointPass12759_10
theorem atomReplay12759 : Numerics.SpanFeatureBounds (atomOwner ⟨12759,by decide⟩) (atomSpan ⟨12759,by decide⟩) (atomLeft ⟨12759,by decide⟩) (atomRight ⟨12759,by decide⟩) := by
  have hs : atomSpan ⟨12759,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12759,by decide⟩ = (⟨3881,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12759,by decide⟩ = (⟨18841293,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12759_0_0j0
  · exact n12759_0_0j1
  · exact n12759_0_0j2
  · exact n12759_0_0j3
  · exact n12759_0_0j4
  · exact n12759_0_0j5
  · exact n12759_0_0j6
  · exact n12759_0_0j7
  · exact n12759_0_0j8
  · exact n12759_0_0j9
  · exact n12759_0_0j10
private theorem n12760_0_0j0 : SpanFeatureComponent (atomOwner ⟨12760,by decide⟩) 143 (⟨18841293,26214400,by decide,by decide⟩ : ℚ) (⟨63592399,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12760_0_0v (by simp) n12760_0_0t0
private theorem n12760_0_0j1 : SpanFeatureComponent (atomOwner ⟨12760,by decide⟩) 143 (⟨18841293,26214400,by decide,by decide⟩ : ℚ) (⟨63592399,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12760_0_0v (by simp) n12760_0_0t1
private theorem n12760_0_0j2 : SpanFeatureComponent (atomOwner ⟨12760,by decide⟩) 143 (⟨18841293,26214400,by decide,by decide⟩ : ℚ) (⟨63592399,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12760_0_0v (by simp) n12760_0_0t2
private theorem n12760_0_0j3 : SpanFeatureComponent (atomOwner ⟨12760,by decide⟩) 143 (⟨18841293,26214400,by decide,by decide⟩ : ℚ) (⟨63592399,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12760_0_0v (by simp) n12760_0_0t3
private theorem n12760_0_0j5 : SpanFeatureComponent (atomOwner ⟨12760,by decide⟩) 143 (⟨18841293,26214400,by decide,by decide⟩ : ℚ) (⟨63592399,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12760_0_0v (by simp) n12760_0_0t5
private theorem n12760_0_0j6 : SpanFeatureComponent (atomOwner ⟨12760,by decide⟩) 143 (⟨18841293,26214400,by decide,by decide⟩ : ℚ) (⟨63592399,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12760_0_0v (fun _ => activeSpan143) n12760_0_0t6
private theorem n12760_0_0j7 : SpanFeatureComponent (atomOwner ⟨12760,by decide⟩) 143 (⟨18841293,26214400,by decide,by decide⟩ : ℚ) (⟨63592399,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12760_0_0v (by simp) n12760_0_0t7
private theorem n12760_0_0j8 : SpanFeatureComponent (atomOwner ⟨12760,by decide⟩) 143 (⟨18841293,26214400,by decide,by decide⟩ : ℚ) (⟨63592399,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12760_0_0v (by simp) n12760_0_0t8
private theorem n12760_0_0j9 : SpanFeatureComponent (atomOwner ⟨12760,by decide⟩) 143 (⟨18841293,26214400,by decide,by decide⟩ : ℚ) (⟨63592399,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12760_0_0v (by simp) n12760_0_0t9
private theorem n12760_0_0j4 : SpanFeatureComponent (atomOwner ⟨12760,by decide⟩) 143 (⟨18841293,26214400,by decide,by decide⟩ : ℚ) (⟨63592399,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12760_valid endpointValue12761_valid endpointPass12760_4
private theorem n12760_0_0j10 : SpanFeatureComponent (atomOwner ⟨12760,by decide⟩) 143 (⟨18841293,26214400,by decide,by decide⟩ : ℚ) (⟨63592399,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12760_valid endpointValue12761_valid endpointPass12760_10
theorem atomReplay12760 : Numerics.SpanFeatureBounds (atomOwner ⟨12760,by decide⟩) (atomSpan ⟨12760,by decide⟩) (atomLeft ⟨12760,by decide⟩) (atomRight ⟨12760,by decide⟩) := by
  have hs : atomSpan ⟨12760,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12760,by decide⟩ = (⟨18841293,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12760,by decide⟩ = (⟨63592399,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12760_0_0j0
  · exact n12760_0_0j1
  · exact n12760_0_0j2
  · exact n12760_0_0j3
  · exact n12760_0_0j4
  · exact n12760_0_0j5
  · exact n12760_0_0j6
  · exact n12760_0_0j7
  · exact n12760_0_0j8
  · exact n12760_0_0j9
  · exact n12760_0_0j10
private theorem n12761_0_0j0 : SpanFeatureComponent (atomOwner ⟨12761,by decide⟩) 143 (⟨63592399,88473600,by decide,by decide⟩ : ℚ) (⟨508763269,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12761_0_0v (by simp) n12761_0_0t0
private theorem n12761_0_0j1 : SpanFeatureComponent (atomOwner ⟨12761,by decide⟩) 143 (⟨63592399,88473600,by decide,by decide⟩ : ℚ) (⟨508763269,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12761_0_0v (by simp) n12761_0_0t1
private theorem n12761_0_0j2 : SpanFeatureComponent (atomOwner ⟨12761,by decide⟩) 143 (⟨63592399,88473600,by decide,by decide⟩ : ℚ) (⟨508763269,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12761_0_0v (by simp) n12761_0_0t2
private theorem n12761_0_0j3 : SpanFeatureComponent (atomOwner ⟨12761,by decide⟩) 143 (⟨63592399,88473600,by decide,by decide⟩ : ℚ) (⟨508763269,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12761_0_0v (by simp) n12761_0_0t3
private theorem n12761_0_0j5 : SpanFeatureComponent (atomOwner ⟨12761,by decide⟩) 143 (⟨63592399,88473600,by decide,by decide⟩ : ℚ) (⟨508763269,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12761_0_0v (by simp) n12761_0_0t5
private theorem n12761_0_0j6 : SpanFeatureComponent (atomOwner ⟨12761,by decide⟩) 143 (⟨63592399,88473600,by decide,by decide⟩ : ℚ) (⟨508763269,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12761_0_0v (fun _ => activeSpan143) n12761_0_0t6
private theorem n12761_0_0j7 : SpanFeatureComponent (atomOwner ⟨12761,by decide⟩) 143 (⟨63592399,88473600,by decide,by decide⟩ : ℚ) (⟨508763269,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12761_0_0v (by simp) n12761_0_0t7
private theorem n12761_0_0j8 : SpanFeatureComponent (atomOwner ⟨12761,by decide⟩) 143 (⟨63592399,88473600,by decide,by decide⟩ : ℚ) (⟨508763269,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12761_0_0v (by simp) n12761_0_0t8
private theorem n12761_0_0j9 : SpanFeatureComponent (atomOwner ⟨12761,by decide⟩) 143 (⟨63592399,88473600,by decide,by decide⟩ : ℚ) (⟨508763269,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12761_0_0v (by simp) n12761_0_0t9
private theorem n12761_0_0j4 : SpanFeatureComponent (atomOwner ⟨12761,by decide⟩) 143 (⟨63592399,88473600,by decide,by decide⟩ : ℚ) (⟨508763269,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12761_valid endpointValue12762_valid endpointPass12761_4
private theorem n12761_0_0j10 : SpanFeatureComponent (atomOwner ⟨12761,by decide⟩) 143 (⟨63592399,88473600,by decide,by decide⟩ : ℚ) (⟨508763269,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12761_valid endpointValue12762_valid endpointPass12761_10
theorem atomReplay12761 : Numerics.SpanFeatureBounds (atomOwner ⟨12761,by decide⟩) (atomSpan ⟨12761,by decide⟩) (atomLeft ⟨12761,by decide⟩) (atomRight ⟨12761,by decide⟩) := by
  have hs : atomSpan ⟨12761,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12761,by decide⟩ = (⟨63592399,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12761,by decide⟩ = (⟨508763269,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12761_0_0j0
  · exact n12761_0_0j1
  · exact n12761_0_0j2
  · exact n12761_0_0j3
  · exact n12761_0_0j4
  · exact n12761_0_0j5
  · exact n12761_0_0j6
  · exact n12761_0_0j7
  · exact n12761_0_0j8
  · exact n12761_0_0j9
  · exact n12761_0_0j10
private theorem n12762_0_0j0 : SpanFeatureComponent (atomOwner ⟨12762,by decide⟩) 143 (⟨508763269,707788800,by decide,by decide⟩ : ℚ) (⟨294437,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12762_0_0v (by simp) n12762_0_0t0
private theorem n12762_0_0j1 : SpanFeatureComponent (atomOwner ⟨12762,by decide⟩) 143 (⟨508763269,707788800,by decide,by decide⟩ : ℚ) (⟨294437,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12762_0_0v (by simp) n12762_0_0t1
private theorem n12762_0_0j2 : SpanFeatureComponent (atomOwner ⟨12762,by decide⟩) 143 (⟨508763269,707788800,by decide,by decide⟩ : ℚ) (⟨294437,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12762_0_0v (by simp) n12762_0_0t2
private theorem n12762_0_0j3 : SpanFeatureComponent (atomOwner ⟨12762,by decide⟩) 143 (⟨508763269,707788800,by decide,by decide⟩ : ℚ) (⟨294437,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12762_0_0v (by simp) n12762_0_0t3
private theorem n12762_0_0j5 : SpanFeatureComponent (atomOwner ⟨12762,by decide⟩) 143 (⟨508763269,707788800,by decide,by decide⟩ : ℚ) (⟨294437,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12762_0_0v (by simp) n12762_0_0t5
private theorem n12762_0_0j6 : SpanFeatureComponent (atomOwner ⟨12762,by decide⟩) 143 (⟨508763269,707788800,by decide,by decide⟩ : ℚ) (⟨294437,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12762_0_0v (fun _ => activeSpan143) n12762_0_0t6
private theorem n12762_0_0j7 : SpanFeatureComponent (atomOwner ⟨12762,by decide⟩) 143 (⟨508763269,707788800,by decide,by decide⟩ : ℚ) (⟨294437,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12762_0_0v (by simp) n12762_0_0t7
private theorem n12762_0_0j8 : SpanFeatureComponent (atomOwner ⟨12762,by decide⟩) 143 (⟨508763269,707788800,by decide,by decide⟩ : ℚ) (⟨294437,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12762_0_0v (by simp) n12762_0_0t8
private theorem n12762_0_0j9 : SpanFeatureComponent (atomOwner ⟨12762,by decide⟩) 143 (⟨508763269,707788800,by decide,by decide⟩ : ℚ) (⟨294437,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12762_0_0v (by simp) n12762_0_0t9
private theorem n12762_0_0j4 : SpanFeatureComponent (atomOwner ⟨12762,by decide⟩) 143 (⟨508763269,707788800,by decide,by decide⟩ : ℚ) (⟨294437,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12762_valid endpointValue12763_valid endpointPass12762_4
private theorem n12762_0_0j10 : SpanFeatureComponent (atomOwner ⟨12762,by decide⟩) 143 (⟨508763269,707788800,by decide,by decide⟩ : ℚ) (⟨294437,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12762_valid endpointValue12763_valid endpointPass12762_10
theorem atomReplay12762 : Numerics.SpanFeatureBounds (atomOwner ⟨12762,by decide⟩) (atomSpan ⟨12762,by decide⟩) (atomLeft ⟨12762,by decide⟩) (atomRight ⟨12762,by decide⟩) := by
  have hs : atomSpan ⟨12762,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12762,by decide⟩ = (⟨508763269,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12762,by decide⟩ = (⟨294437,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12762_0_0j0
  · exact n12762_0_0j1
  · exact n12762_0_0j2
  · exact n12762_0_0j3
  · exact n12762_0_0j4
  · exact n12762_0_0j5
  · exact n12762_0_0j6
  · exact n12762_0_0j7
  · exact n12762_0_0j8
  · exact n12762_0_0j9
  · exact n12762_0_0j10
private theorem n12763_0_0j0 : SpanFeatureComponent (atomOwner ⟨12763,by decide⟩) 143 (⟨294437,409600,by decide,by decide⟩ : ℚ) (⟨508810787,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12763_0_0v (by simp) n12763_0_0t0
private theorem n12763_0_0j1 : SpanFeatureComponent (atomOwner ⟨12763,by decide⟩) 143 (⟨294437,409600,by decide,by decide⟩ : ℚ) (⟨508810787,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12763_0_0v (by simp) n12763_0_0t1
private theorem n12763_0_0j2 : SpanFeatureComponent (atomOwner ⟨12763,by decide⟩) 143 (⟨294437,409600,by decide,by decide⟩ : ℚ) (⟨508810787,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12763_0_0v (by simp) n12763_0_0t2
private theorem n12763_0_0j3 : SpanFeatureComponent (atomOwner ⟨12763,by decide⟩) 143 (⟨294437,409600,by decide,by decide⟩ : ℚ) (⟨508810787,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12763_0_0v (by simp) n12763_0_0t3
private theorem n12763_0_0j5 : SpanFeatureComponent (atomOwner ⟨12763,by decide⟩) 143 (⟨294437,409600,by decide,by decide⟩ : ℚ) (⟨508810787,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12763_0_0v (by simp) n12763_0_0t5
private theorem n12763_0_0j6 : SpanFeatureComponent (atomOwner ⟨12763,by decide⟩) 143 (⟨294437,409600,by decide,by decide⟩ : ℚ) (⟨508810787,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12763_0_0v (fun _ => activeSpan143) n12763_0_0t6
private theorem n12763_0_0j7 : SpanFeatureComponent (atomOwner ⟨12763,by decide⟩) 143 (⟨294437,409600,by decide,by decide⟩ : ℚ) (⟨508810787,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12763_0_0v (by simp) n12763_0_0t7
private theorem n12763_0_0j8 : SpanFeatureComponent (atomOwner ⟨12763,by decide⟩) 143 (⟨294437,409600,by decide,by decide⟩ : ℚ) (⟨508810787,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12763_0_0v (by simp) n12763_0_0t8
private theorem n12763_0_0j9 : SpanFeatureComponent (atomOwner ⟨12763,by decide⟩) 143 (⟨294437,409600,by decide,by decide⟩ : ℚ) (⟨508810787,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12763_0_0v (by simp) n12763_0_0t9
private theorem n12763_0_0j4 : SpanFeatureComponent (atomOwner ⟨12763,by decide⟩) 143 (⟨294437,409600,by decide,by decide⟩ : ℚ) (⟨508810787,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12763_valid endpointValue12764_valid endpointPass12763_4
private theorem n12763_0_0j10 : SpanFeatureComponent (atomOwner ⟨12763,by decide⟩) 143 (⟨294437,409600,by decide,by decide⟩ : ℚ) (⟨508810787,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12763_valid endpointValue12764_valid endpointPass12763_10
theorem atomReplay12763 : Numerics.SpanFeatureBounds (atomOwner ⟨12763,by decide⟩) (atomSpan ⟨12763,by decide⟩) (atomLeft ⟨12763,by decide⟩) (atomRight ⟨12763,by decide⟩) := by
  have hs : atomSpan ⟨12763,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12763,by decide⟩ = (⟨294437,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12763,by decide⟩ = (⟨508810787,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12763_0_0j0
  · exact n12763_0_0j1
  · exact n12763_0_0j2
  · exact n12763_0_0j3
  · exact n12763_0_0j4
  · exact n12763_0_0j5
  · exact n12763_0_0j6
  · exact n12763_0_0j7
  · exact n12763_0_0j8
  · exact n12763_0_0j9
  · exact n12763_0_0j10
private theorem n12764_0_0j0 : SpanFeatureComponent (atomOwner ⟨12764,by decide⟩) 143 (⟨508810787,707788800,by decide,by decide⟩ : ℚ) (⟨63604277,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12764_0_0v (by simp) n12764_0_0t0
private theorem n12764_0_0j1 : SpanFeatureComponent (atomOwner ⟨12764,by decide⟩) 143 (⟨508810787,707788800,by decide,by decide⟩ : ℚ) (⟨63604277,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12764_0_0v (by simp) n12764_0_0t1
private theorem n12764_0_0j2 : SpanFeatureComponent (atomOwner ⟨12764,by decide⟩) 143 (⟨508810787,707788800,by decide,by decide⟩ : ℚ) (⟨63604277,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12764_0_0v (by simp) n12764_0_0t2
private theorem n12764_0_0j3 : SpanFeatureComponent (atomOwner ⟨12764,by decide⟩) 143 (⟨508810787,707788800,by decide,by decide⟩ : ℚ) (⟨63604277,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12764_0_0v (by simp) n12764_0_0t3
private theorem n12764_0_0j5 : SpanFeatureComponent (atomOwner ⟨12764,by decide⟩) 143 (⟨508810787,707788800,by decide,by decide⟩ : ℚ) (⟨63604277,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12764_0_0v (by simp) n12764_0_0t5
private theorem n12764_0_0j6 : SpanFeatureComponent (atomOwner ⟨12764,by decide⟩) 143 (⟨508810787,707788800,by decide,by decide⟩ : ℚ) (⟨63604277,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12764_0_0v (fun _ => activeSpan143) n12764_0_0t6
private theorem n12764_0_0j7 : SpanFeatureComponent (atomOwner ⟨12764,by decide⟩) 143 (⟨508810787,707788800,by decide,by decide⟩ : ℚ) (⟨63604277,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12764_0_0v (by simp) n12764_0_0t7
private theorem n12764_0_0j8 : SpanFeatureComponent (atomOwner ⟨12764,by decide⟩) 143 (⟨508810787,707788800,by decide,by decide⟩ : ℚ) (⟨63604277,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12764_0_0v (by simp) n12764_0_0t8
private theorem n12764_0_0j9 : SpanFeatureComponent (atomOwner ⟨12764,by decide⟩) 143 (⟨508810787,707788800,by decide,by decide⟩ : ℚ) (⟨63604277,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12764_0_0v (by simp) n12764_0_0t9
private theorem n12764_0_0j4 : SpanFeatureComponent (atomOwner ⟨12764,by decide⟩) 143 (⟨508810787,707788800,by decide,by decide⟩ : ℚ) (⟨63604277,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12764_valid endpointValue12765_valid endpointPass12764_4
private theorem n12764_0_0j10 : SpanFeatureComponent (atomOwner ⟨12764,by decide⟩) 143 (⟨508810787,707788800,by decide,by decide⟩ : ℚ) (⟨63604277,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12764_valid endpointValue12765_valid endpointPass12764_10
theorem atomReplay12764 : Numerics.SpanFeatureBounds (atomOwner ⟨12764,by decide⟩) (atomSpan ⟨12764,by decide⟩) (atomLeft ⟨12764,by decide⟩) (atomRight ⟨12764,by decide⟩) := by
  have hs : atomSpan ⟨12764,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12764,by decide⟩ = (⟨508810787,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12764,by decide⟩ = (⟨63604277,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12764_0_0j0
  · exact n12764_0_0j1
  · exact n12764_0_0j2
  · exact n12764_0_0j3
  · exact n12764_0_0j4
  · exact n12764_0_0j5
  · exact n12764_0_0j6
  · exact n12764_0_0j7
  · exact n12764_0_0j8
  · exact n12764_0_0j9
  · exact n12764_0_0j10
private theorem n12765_0_0j0 : SpanFeatureComponent (atomOwner ⟨12765,by decide⟩) 143 (⟨63604277,88473600,by decide,by decide⟩ : ℚ) (⟨18846571,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12765_0_0v (by simp) n12765_0_0t0
private theorem n12765_0_0j1 : SpanFeatureComponent (atomOwner ⟨12765,by decide⟩) 143 (⟨63604277,88473600,by decide,by decide⟩ : ℚ) (⟨18846571,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12765_0_0v (by simp) n12765_0_0t1
private theorem n12765_0_0j2 : SpanFeatureComponent (atomOwner ⟨12765,by decide⟩) 143 (⟨63604277,88473600,by decide,by decide⟩ : ℚ) (⟨18846571,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12765_0_0v (by simp) n12765_0_0t2
private theorem n12765_0_0j3 : SpanFeatureComponent (atomOwner ⟨12765,by decide⟩) 143 (⟨63604277,88473600,by decide,by decide⟩ : ℚ) (⟨18846571,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12765_0_0v (by simp) n12765_0_0t3
private theorem n12765_0_0j5 : SpanFeatureComponent (atomOwner ⟨12765,by decide⟩) 143 (⟨63604277,88473600,by decide,by decide⟩ : ℚ) (⟨18846571,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12765_0_0v (by simp) n12765_0_0t5
private theorem n12765_0_0j6 : SpanFeatureComponent (atomOwner ⟨12765,by decide⟩) 143 (⟨63604277,88473600,by decide,by decide⟩ : ℚ) (⟨18846571,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12765_0_0v (fun _ => activeSpan143) n12765_0_0t6
private theorem n12765_0_0j7 : SpanFeatureComponent (atomOwner ⟨12765,by decide⟩) 143 (⟨63604277,88473600,by decide,by decide⟩ : ℚ) (⟨18846571,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12765_0_0v (by simp) n12765_0_0t7
private theorem n12765_0_0j8 : SpanFeatureComponent (atomOwner ⟨12765,by decide⟩) 143 (⟨63604277,88473600,by decide,by decide⟩ : ℚ) (⟨18846571,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12765_0_0v (by simp) n12765_0_0t8
private theorem n12765_0_0j9 : SpanFeatureComponent (atomOwner ⟨12765,by decide⟩) 143 (⟨63604277,88473600,by decide,by decide⟩ : ℚ) (⟨18846571,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12765_0_0v (by simp) n12765_0_0t9
private theorem n12765_0_0j4 : SpanFeatureComponent (atomOwner ⟨12765,by decide⟩) 143 (⟨63604277,88473600,by decide,by decide⟩ : ℚ) (⟨18846571,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12765_valid endpointValue12766_valid endpointPass12765_4
private theorem n12765_0_0j10 : SpanFeatureComponent (atomOwner ⟨12765,by decide⟩) 143 (⟨63604277,88473600,by decide,by decide⟩ : ℚ) (⟨18846571,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12765_valid endpointValue12766_valid endpointPass12765_10
theorem atomReplay12765 : Numerics.SpanFeatureBounds (atomOwner ⟨12765,by decide⟩) (atomSpan ⟨12765,by decide⟩) (atomLeft ⟨12765,by decide⟩) (atomRight ⟨12765,by decide⟩) := by
  have hs : atomSpan ⟨12765,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12765,by decide⟩ = (⟨63604277,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12765,by decide⟩ = (⟨18846571,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12765_0_0j0
  · exact n12765_0_0j1
  · exact n12765_0_0j2
  · exact n12765_0_0j3
  · exact n12765_0_0j4
  · exact n12765_0_0j5
  · exact n12765_0_0j6
  · exact n12765_0_0j7
  · exact n12765_0_0j8
  · exact n12765_0_0j9
  · exact n12765_0_0j10
private theorem n12766_0_0j0 : SpanFeatureComponent (atomOwner ⟨12766,by decide⟩) 143 (⟨18846571,26214400,by decide,by decide⟩ : ℚ) (⟨993907,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12766_0_0v (by simp) n12766_0_0t0
private theorem n12766_0_0j1 : SpanFeatureComponent (atomOwner ⟨12766,by decide⟩) 143 (⟨18846571,26214400,by decide,by decide⟩ : ℚ) (⟨993907,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12766_0_0v (by simp) n12766_0_0t1
private theorem n12766_0_0j2 : SpanFeatureComponent (atomOwner ⟨12766,by decide⟩) 143 (⟨18846571,26214400,by decide,by decide⟩ : ℚ) (⟨993907,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12766_0_0v (by simp) n12766_0_0t2
private theorem n12766_0_0j3 : SpanFeatureComponent (atomOwner ⟨12766,by decide⟩) 143 (⟨18846571,26214400,by decide,by decide⟩ : ℚ) (⟨993907,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12766_0_0v (by simp) n12766_0_0t3
private theorem n12766_0_0j5 : SpanFeatureComponent (atomOwner ⟨12766,by decide⟩) 143 (⟨18846571,26214400,by decide,by decide⟩ : ℚ) (⟨993907,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12766_0_0v (by simp) n12766_0_0t5
private theorem n12766_0_0j6 : SpanFeatureComponent (atomOwner ⟨12766,by decide⟩) 143 (⟨18846571,26214400,by decide,by decide⟩ : ℚ) (⟨993907,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12766_0_0v (fun _ => activeSpan143) n12766_0_0t6
private theorem n12766_0_0j7 : SpanFeatureComponent (atomOwner ⟨12766,by decide⟩) 143 (⟨18846571,26214400,by decide,by decide⟩ : ℚ) (⟨993907,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12766_0_0v (by simp) n12766_0_0t7
private theorem n12766_0_0j8 : SpanFeatureComponent (atomOwner ⟨12766,by decide⟩) 143 (⟨18846571,26214400,by decide,by decide⟩ : ℚ) (⟨993907,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12766_0_0v (by simp) n12766_0_0t8
private theorem n12766_0_0j9 : SpanFeatureComponent (atomOwner ⟨12766,by decide⟩) 143 (⟨18846571,26214400,by decide,by decide⟩ : ℚ) (⟨993907,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12766_0_0v (by simp) n12766_0_0t9
private theorem n12766_0_0j4 : SpanFeatureComponent (atomOwner ⟨12766,by decide⟩) 143 (⟨18846571,26214400,by decide,by decide⟩ : ℚ) (⟨993907,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12766_valid endpointValue12767_valid endpointPass12766_4
private theorem n12766_0_0j10 : SpanFeatureComponent (atomOwner ⟨12766,by decide⟩) 143 (⟨18846571,26214400,by decide,by decide⟩ : ℚ) (⟨993907,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12766_valid endpointValue12767_valid endpointPass12766_10
theorem atomReplay12766 : Numerics.SpanFeatureBounds (atomOwner ⟨12766,by decide⟩) (atomSpan ⟨12766,by decide⟩) (atomLeft ⟨12766,by decide⟩) (atomRight ⟨12766,by decide⟩) := by
  have hs : atomSpan ⟨12766,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12766,by decide⟩ = (⟨18846571,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12766,by decide⟩ = (⟨993907,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12766_0_0j0
  · exact n12766_0_0j1
  · exact n12766_0_0j2
  · exact n12766_0_0j3
  · exact n12766_0_0j4
  · exact n12766_0_0j5
  · exact n12766_0_0j6
  · exact n12766_0_0j7
  · exact n12766_0_0j8
  · exact n12766_0_0j9
  · exact n12766_0_0j10
private theorem n12767_0_0j0 : SpanFeatureComponent (atomOwner ⟨12767,by decide⟩) 143 (⟨993907,1382400,by decide,by decide⟩ : ℚ) (⟨508903111,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12767_0_0v (by simp) n12767_0_0t0
private theorem n12767_0_0j1 : SpanFeatureComponent (atomOwner ⟨12767,by decide⟩) 143 (⟨993907,1382400,by decide,by decide⟩ : ℚ) (⟨508903111,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12767_0_0v (by simp) n12767_0_0t1
private theorem n12767_0_0j2 : SpanFeatureComponent (atomOwner ⟨12767,by decide⟩) 143 (⟨993907,1382400,by decide,by decide⟩ : ℚ) (⟨508903111,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12767_0_0v (by simp) n12767_0_0t2
private theorem n12767_0_0j3 : SpanFeatureComponent (atomOwner ⟨12767,by decide⟩) 143 (⟨993907,1382400,by decide,by decide⟩ : ℚ) (⟨508903111,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12767_0_0v (by simp) n12767_0_0t3
private theorem n12767_0_0j5 : SpanFeatureComponent (atomOwner ⟨12767,by decide⟩) 143 (⟨993907,1382400,by decide,by decide⟩ : ℚ) (⟨508903111,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12767_0_0v (by simp) n12767_0_0t5
private theorem n12767_0_0j6 : SpanFeatureComponent (atomOwner ⟨12767,by decide⟩) 143 (⟨993907,1382400,by decide,by decide⟩ : ℚ) (⟨508903111,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes143) n12767_0_0v (fun _ => activeSpan143) n12767_0_0t6
private theorem n12767_0_0j7 : SpanFeatureComponent (atomOwner ⟨12767,by decide⟩) 143 (⟨993907,1382400,by decide,by decide⟩ : ℚ) (⟨508903111,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12767_0_0v (by simp) n12767_0_0t7
private theorem n12767_0_0j8 : SpanFeatureComponent (atomOwner ⟨12767,by decide⟩) 143 (⟨993907,1382400,by decide,by decide⟩ : ℚ) (⟨508903111,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12767_0_0v (by simp) n12767_0_0t8
private theorem n12767_0_0j9 : SpanFeatureComponent (atomOwner ⟨12767,by decide⟩) 143 (⟨993907,1382400,by decide,by decide⟩ : ℚ) (⟨508903111,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12767_0_0v (by simp) n12767_0_0t9
private theorem n12767_0_0j4 : SpanFeatureComponent (atomOwner ⟨12767,by decide⟩) 143 (⟨993907,1382400,by decide,by decide⟩ : ℚ) (⟨508903111,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion158.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12767_valid endpointValue12768_valid endpointPass12767_4
private theorem n12767_0_0j10 : SpanFeatureComponent (atomOwner ⟨12767,by decide⟩) 143 (⟨993907,1382400,by decide,by decide⟩ : ℚ) (⟨508903111,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion311.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12767_valid endpointValue12768_valid endpointPass12767_10
theorem atomReplay12767 : Numerics.SpanFeatureBounds (atomOwner ⟨12767,by decide⟩) (atomSpan ⟨12767,by decide⟩) (atomLeft ⟨12767,by decide⟩) (atomRight ⟨12767,by decide⟩) := by
  have hs : atomSpan ⟨12767,by decide⟩ = 143 := by decide +kernel
  have hl : atomLeft ⟨12767,by decide⟩ = (⟨993907,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12767,by decide⟩ = (⟨508903111,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12767_0_0j0
  · exact n12767_0_0j1
  · exact n12767_0_0j2
  · exact n12767_0_0j3
  · exact n12767_0_0j4
  · exact n12767_0_0j5
  · exact n12767_0_0j6
  · exact n12767_0_0j7
  · exact n12767_0_0j8
  · exact n12767_0_0j9
  · exact n12767_0_0j10

theorem replayPart398 : CoversIndices AtomReplayed 12736 12768 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12736 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12736
  · intro h
    exact atomReplay12737
  · intro h
    exact atomReplay12738
  · intro h
    exact atomReplay12739
  · intro h
    exact atomReplay12740
  · intro h
    exact atomReplay12741
  · intro h
    exact atomReplay12742
  · intro h
    exact atomReplay12743
  · intro h
    exact atomReplay12744
  · intro h
    exact atomReplay12745
  · intro h
    exact atomReplay12746
  · intro h
    exact atomReplay12747
  · intro h
    exact atomReplay12748
  · intro h
    exact atomReplay12749
  · intro h
    exact atomReplay12750
  · intro h
    exact atomReplay12751
  · intro h
    exact atomReplay12752
  · intro h
    exact atomReplay12753
  · intro h
    exact atomReplay12754
  · intro h
    exact atomReplay12755
  · intro h
    exact atomReplay12756
  · intro h
    exact atomReplay12757
  · intro h
    exact atomReplay12758
  · intro h
    exact atomReplay12759
  · intro h
    exact atomReplay12760
  · intro h
    exact atomReplay12761
  · intro h
    exact atomReplay12762
  · intro h
    exact atomReplay12763
  · intro h
    exact atomReplay12764
  · intro h
    exact atomReplay12765
  · intro h
    exact atomReplay12766
  · intro h
    exact atomReplay12767
end Frankl.CertificateFeature
