import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part019
import Frankl.CertificateFeatureReplay.Part017
import Frankl.CertificateActiveSets.Part000
import Frankl.CertificateActiveSets.Part001
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part001
import Frankl.CertificateDerivativeRegions.Part028
import Frankl.CertificateDerivativeRegions.Part029
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n608_0_0j0 : SpanFeatureComponent (atomOwner ⟨608,by decide⟩) 3 (⟨849,51200,by decide,by decide⟩ : ℚ) (⟨2917,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n608_0_0v (by simp) n608_0_0t0
private theorem n608_0_0j1 : SpanFeatureComponent (atomOwner ⟨608,by decide⟩) 3 (⟨849,51200,by decide,by decide⟩ : ℚ) (⟨2917,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n608_0_0v (by simp) n608_0_0t1
private theorem n608_0_0j2 : SpanFeatureComponent (atomOwner ⟨608,by decide⟩) 3 (⟨849,51200,by decide,by decide⟩ : ℚ) (⟨2917,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n608_0_0v (by simp) n608_0_0t2
private theorem n608_0_0j3 : SpanFeatureComponent (atomOwner ⟨608,by decide⟩) 3 (⟨849,51200,by decide,by decide⟩ : ℚ) (⟨2917,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n608_0_0v (by simp) n608_0_0t3
private theorem n608_0_0j5 : SpanFeatureComponent (atomOwner ⟨608,by decide⟩) 3 (⟨849,51200,by decide,by decide⟩ : ℚ) (⟨2917,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n608_0_0v (by simp) n608_0_0t5
private theorem n608_0_0j6 : SpanFeatureComponent (atomOwner ⟨608,by decide⟩) 3 (⟨849,51200,by decide,by decide⟩ : ℚ) (⟨2917,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n608_0_0v (fun _ => activeSpan3) n608_0_0t6
private theorem n608_0_0j7 : SpanFeatureComponent (atomOwner ⟨608,by decide⟩) 3 (⟨849,51200,by decide,by decide⟩ : ℚ) (⟨2917,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n608_0_0v (by simp) n608_0_0t7
private theorem n608_0_0j8 : SpanFeatureComponent (atomOwner ⟨608,by decide⟩) 3 (⟨849,51200,by decide,by decide⟩ : ℚ) (⟨2917,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n608_0_0v (by simp) n608_0_0t8
private theorem n608_0_0j9 : SpanFeatureComponent (atomOwner ⟨608,by decide⟩) 3 (⟨849,51200,by decide,by decide⟩ : ℚ) (⟨2917,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n608_0_0v (by simp) n608_0_0t9
private theorem n608_0_0j4 : SpanFeatureComponent (atomOwner ⟨608,by decide⟩) 3 (⟨849,51200,by decide,by decide⟩ : ℚ) (⟨2917,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue608_valid endpointValue609_valid endpointPass608_4
private theorem n608_0_0j10 : SpanFeatureComponent (atomOwner ⟨608,by decide⟩) 3 (⟨849,51200,by decide,by decide⟩ : ℚ) (⟨2917,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue608_valid endpointValue609_valid endpointPass608_10
theorem atomReplay608 : Numerics.SpanFeatureBounds (atomOwner ⟨608,by decide⟩) (atomSpan ⟨608,by decide⟩) (atomLeft ⟨608,by decide⟩) (atomRight ⟨608,by decide⟩) := by
  have hs : atomSpan ⟨608,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨608,by decide⟩ = (⟨849,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨608,by decide⟩ = (⟨2917,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n608_0_0j0
  · exact n608_0_0j1
  · exact n608_0_0j2
  · exact n608_0_0j3
  · exact n608_0_0j4
  · exact n608_0_0j5
  · exact n608_0_0j6
  · exact n608_0_0j7
  · exact n608_0_0j8
  · exact n608_0_0j9
  · exact n608_0_0j10
private theorem n609_0_0j0 : SpanFeatureComponent (atomOwner ⟨609,by decide⟩) 3 (⟨2917,172800,by decide,by decide⟩ : ℚ) (⟨23761,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n609_0_0v (by simp) n609_0_0t0
private theorem n609_0_0j1 : SpanFeatureComponent (atomOwner ⟨609,by decide⟩) 3 (⟨2917,172800,by decide,by decide⟩ : ℚ) (⟨23761,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n609_0_0v (by simp) n609_0_0t1
private theorem n609_0_0j2 : SpanFeatureComponent (atomOwner ⟨609,by decide⟩) 3 (⟨2917,172800,by decide,by decide⟩ : ℚ) (⟨23761,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n609_0_0v (by simp) n609_0_0t2
private theorem n609_0_0j3 : SpanFeatureComponent (atomOwner ⟨609,by decide⟩) 3 (⟨2917,172800,by decide,by decide⟩ : ℚ) (⟨23761,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n609_0_0v (by simp) n609_0_0t3
private theorem n609_0_0j5 : SpanFeatureComponent (atomOwner ⟨609,by decide⟩) 3 (⟨2917,172800,by decide,by decide⟩ : ℚ) (⟨23761,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n609_0_0v (by simp) n609_0_0t5
private theorem n609_0_0j6 : SpanFeatureComponent (atomOwner ⟨609,by decide⟩) 3 (⟨2917,172800,by decide,by decide⟩ : ℚ) (⟨23761,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n609_0_0v (fun _ => activeSpan3) n609_0_0t6
private theorem n609_0_0j7 : SpanFeatureComponent (atomOwner ⟨609,by decide⟩) 3 (⟨2917,172800,by decide,by decide⟩ : ℚ) (⟨23761,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n609_0_0v (by simp) n609_0_0t7
private theorem n609_0_0j8 : SpanFeatureComponent (atomOwner ⟨609,by decide⟩) 3 (⟨2917,172800,by decide,by decide⟩ : ℚ) (⟨23761,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n609_0_0v (by simp) n609_0_0t8
private theorem n609_0_0j9 : SpanFeatureComponent (atomOwner ⟨609,by decide⟩) 3 (⟨2917,172800,by decide,by decide⟩ : ℚ) (⟨23761,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n609_0_0v (by simp) n609_0_0t9
private theorem n609_0_0j4 : SpanFeatureComponent (atomOwner ⟨609,by decide⟩) 3 (⟨2917,172800,by decide,by decide⟩ : ℚ) (⟨23761,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue609_valid endpointValue610_valid endpointPass609_4
private theorem n609_0_0j10 : SpanFeatureComponent (atomOwner ⟨609,by decide⟩) 3 (⟨2917,172800,by decide,by decide⟩ : ℚ) (⟨23761,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue609_valid endpointValue610_valid endpointPass609_10
theorem atomReplay609 : Numerics.SpanFeatureBounds (atomOwner ⟨609,by decide⟩) (atomSpan ⟨609,by decide⟩) (atomLeft ⟨609,by decide⟩) (atomRight ⟨609,by decide⟩) := by
  have hs : atomSpan ⟨609,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨609,by decide⟩ = (⟨2917,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨609,by decide⟩ = (⟨23761,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n609_0_0j0
  · exact n609_0_0j1
  · exact n609_0_0j2
  · exact n609_0_0j3
  · exact n609_0_0j4
  · exact n609_0_0j5
  · exact n609_0_0j6
  · exact n609_0_0j7
  · exact n609_0_0j8
  · exact n609_0_0j9
  · exact n609_0_0j10
private theorem n610_0_0j0 : SpanFeatureComponent (atomOwner ⟨610,by decide⟩) 3 (⟨23761,1382400,by decide,by decide⟩ : ℚ) (⟨7,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n610_0_0v (by simp) n610_0_0t0
private theorem n610_0_0j1 : SpanFeatureComponent (atomOwner ⟨610,by decide⟩) 3 (⟨23761,1382400,by decide,by decide⟩ : ℚ) (⟨7,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n610_0_0v (by simp) n610_0_0t1
private theorem n610_0_0j2 : SpanFeatureComponent (atomOwner ⟨610,by decide⟩) 3 (⟨23761,1382400,by decide,by decide⟩ : ℚ) (⟨7,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n610_0_0v (by simp) n610_0_0t2
private theorem n610_0_0j3 : SpanFeatureComponent (atomOwner ⟨610,by decide⟩) 3 (⟨23761,1382400,by decide,by decide⟩ : ℚ) (⟨7,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n610_0_0v (by simp) n610_0_0t3
private theorem n610_0_0j5 : SpanFeatureComponent (atomOwner ⟨610,by decide⟩) 3 (⟨23761,1382400,by decide,by decide⟩ : ℚ) (⟨7,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n610_0_0v (by simp) n610_0_0t5
private theorem n610_0_0j6 : SpanFeatureComponent (atomOwner ⟨610,by decide⟩) 3 (⟨23761,1382400,by decide,by decide⟩ : ℚ) (⟨7,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n610_0_0v (fun _ => activeSpan3) n610_0_0t6
private theorem n610_0_0j7 : SpanFeatureComponent (atomOwner ⟨610,by decide⟩) 3 (⟨23761,1382400,by decide,by decide⟩ : ℚ) (⟨7,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n610_0_0v (by simp) n610_0_0t7
private theorem n610_0_0j8 : SpanFeatureComponent (atomOwner ⟨610,by decide⟩) 3 (⟨23761,1382400,by decide,by decide⟩ : ℚ) (⟨7,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n610_0_0v (by simp) n610_0_0t8
private theorem n610_0_0j9 : SpanFeatureComponent (atomOwner ⟨610,by decide⟩) 3 (⟨23761,1382400,by decide,by decide⟩ : ℚ) (⟨7,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n610_0_0v (by simp) n610_0_0t9
private theorem n610_0_0j4 : SpanFeatureComponent (atomOwner ⟨610,by decide⟩) 3 (⟨23761,1382400,by decide,by decide⟩ : ℚ) (⟨7,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue610_valid endpointValue611_valid endpointPass610_4
private theorem n610_0_0j10 : SpanFeatureComponent (atomOwner ⟨610,by decide⟩) 3 (⟨23761,1382400,by decide,by decide⟩ : ℚ) (⟨7,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue610_valid endpointValue611_valid endpointPass610_10
theorem atomReplay610 : Numerics.SpanFeatureBounds (atomOwner ⟨610,by decide⟩) (atomSpan ⟨610,by decide⟩) (atomLeft ⟨610,by decide⟩) (atomRight ⟨610,by decide⟩) := by
  have hs : atomSpan ⟨610,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨610,by decide⟩ = (⟨23761,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨610,by decide⟩ = (⟨7,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n610_0_0j0
  · exact n610_0_0j1
  · exact n610_0_0j2
  · exact n610_0_0j3
  · exact n610_0_0j4
  · exact n610_0_0j5
  · exact n610_0_0j6
  · exact n610_0_0j7
  · exact n610_0_0j8
  · exact n610_0_0j9
  · exact n610_0_0j10
private theorem n611_0_0j0 : SpanFeatureComponent (atomOwner ⟨611,by decide⟩) 3 (⟨7,400,by decide,by decide⟩ : ℚ) (⟨24623,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n611_0_0v (by simp) n611_0_0t0
private theorem n611_0_0j1 : SpanFeatureComponent (atomOwner ⟨611,by decide⟩) 3 (⟨7,400,by decide,by decide⟩ : ℚ) (⟨24623,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n611_0_0v (by simp) n611_0_0t1
private theorem n611_0_0j2 : SpanFeatureComponent (atomOwner ⟨611,by decide⟩) 3 (⟨7,400,by decide,by decide⟩ : ℚ) (⟨24623,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n611_0_0v (by simp) n611_0_0t2
private theorem n611_0_0j3 : SpanFeatureComponent (atomOwner ⟨611,by decide⟩) 3 (⟨7,400,by decide,by decide⟩ : ℚ) (⟨24623,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n611_0_0v (by simp) n611_0_0t3
private theorem n611_0_0j5 : SpanFeatureComponent (atomOwner ⟨611,by decide⟩) 3 (⟨7,400,by decide,by decide⟩ : ℚ) (⟨24623,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n611_0_0v (by simp) n611_0_0t5
private theorem n611_0_0j6 : SpanFeatureComponent (atomOwner ⟨611,by decide⟩) 3 (⟨7,400,by decide,by decide⟩ : ℚ) (⟨24623,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n611_0_0v (fun _ => activeSpan3) n611_0_0t6
private theorem n611_0_0j7 : SpanFeatureComponent (atomOwner ⟨611,by decide⟩) 3 (⟨7,400,by decide,by decide⟩ : ℚ) (⟨24623,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n611_0_0v (by simp) n611_0_0t7
private theorem n611_0_0j8 : SpanFeatureComponent (atomOwner ⟨611,by decide⟩) 3 (⟨7,400,by decide,by decide⟩ : ℚ) (⟨24623,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n611_0_0v (by simp) n611_0_0t8
private theorem n611_0_0j9 : SpanFeatureComponent (atomOwner ⟨611,by decide⟩) 3 (⟨7,400,by decide,by decide⟩ : ℚ) (⟨24623,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n611_0_0v (by simp) n611_0_0t9
private theorem n611_0_0j4 : SpanFeatureComponent (atomOwner ⟨611,by decide⟩) 3 (⟨7,400,by decide,by decide⟩ : ℚ) (⟨24623,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue611_valid endpointValue612_valid endpointPass611_4
private theorem n611_0_0j10 : SpanFeatureComponent (atomOwner ⟨611,by decide⟩) 3 (⟨7,400,by decide,by decide⟩ : ℚ) (⟨24623,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue611_valid endpointValue612_valid endpointPass611_10
theorem atomReplay611 : Numerics.SpanFeatureBounds (atomOwner ⟨611,by decide⟩) (atomSpan ⟨611,by decide⟩) (atomLeft ⟨611,by decide⟩) (atomRight ⟨611,by decide⟩) := by
  have hs : atomSpan ⟨611,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨611,by decide⟩ = (⟨7,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨611,by decide⟩ = (⟨24623,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n611_0_0j0
  · exact n611_0_0j1
  · exact n611_0_0j2
  · exact n611_0_0j3
  · exact n611_0_0j4
  · exact n611_0_0j5
  · exact n611_0_0j6
  · exact n611_0_0j7
  · exact n611_0_0j8
  · exact n611_0_0j9
  · exact n611_0_0j10
private theorem n612_0_0j0 : SpanFeatureComponent (atomOwner ⟨612,by decide⟩) 3 (⟨24623,1382400,by decide,by decide⟩ : ℚ) (⟨3131,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n612_0_0v (by simp) n612_0_0t0
private theorem n612_0_0j1 : SpanFeatureComponent (atomOwner ⟨612,by decide⟩) 3 (⟨24623,1382400,by decide,by decide⟩ : ℚ) (⟨3131,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n612_0_0v (by simp) n612_0_0t1
private theorem n612_0_0j2 : SpanFeatureComponent (atomOwner ⟨612,by decide⟩) 3 (⟨24623,1382400,by decide,by decide⟩ : ℚ) (⟨3131,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n612_0_0v (by simp) n612_0_0t2
private theorem n612_0_0j3 : SpanFeatureComponent (atomOwner ⟨612,by decide⟩) 3 (⟨24623,1382400,by decide,by decide⟩ : ℚ) (⟨3131,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n612_0_0v (by simp) n612_0_0t3
private theorem n612_0_0j5 : SpanFeatureComponent (atomOwner ⟨612,by decide⟩) 3 (⟨24623,1382400,by decide,by decide⟩ : ℚ) (⟨3131,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n612_0_0v (by simp) n612_0_0t5
private theorem n612_0_0j6 : SpanFeatureComponent (atomOwner ⟨612,by decide⟩) 3 (⟨24623,1382400,by decide,by decide⟩ : ℚ) (⟨3131,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n612_0_0v (fun _ => activeSpan3) n612_0_0t6
private theorem n612_0_0j7 : SpanFeatureComponent (atomOwner ⟨612,by decide⟩) 3 (⟨24623,1382400,by decide,by decide⟩ : ℚ) (⟨3131,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n612_0_0v (by simp) n612_0_0t7
private theorem n612_0_0j8 : SpanFeatureComponent (atomOwner ⟨612,by decide⟩) 3 (⟨24623,1382400,by decide,by decide⟩ : ℚ) (⟨3131,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n612_0_0v (by simp) n612_0_0t8
private theorem n612_0_0j9 : SpanFeatureComponent (atomOwner ⟨612,by decide⟩) 3 (⟨24623,1382400,by decide,by decide⟩ : ℚ) (⟨3131,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n612_0_0v (by simp) n612_0_0t9
private theorem n612_0_0j4 : SpanFeatureComponent (atomOwner ⟨612,by decide⟩) 3 (⟨24623,1382400,by decide,by decide⟩ : ℚ) (⟨3131,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue612_valid endpointValue613_valid endpointPass612_4
private theorem n612_0_0j10 : SpanFeatureComponent (atomOwner ⟨612,by decide⟩) 3 (⟨24623,1382400,by decide,by decide⟩ : ℚ) (⟨3131,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue612_valid endpointValue613_valid endpointPass612_10
theorem atomReplay612 : Numerics.SpanFeatureBounds (atomOwner ⟨612,by decide⟩) (atomSpan ⟨612,by decide⟩) (atomLeft ⟨612,by decide⟩) (atomRight ⟨612,by decide⟩) := by
  have hs : atomSpan ⟨612,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨612,by decide⟩ = (⟨24623,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨612,by decide⟩ = (⟨3131,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n612_0_0j0
  · exact n612_0_0j1
  · exact n612_0_0j2
  · exact n612_0_0j3
  · exact n612_0_0j4
  · exact n612_0_0j5
  · exact n612_0_0j6
  · exact n612_0_0j7
  · exact n612_0_0j8
  · exact n612_0_0j9
  · exact n612_0_0j10
private theorem n613_0_0j0 : SpanFeatureComponent (atomOwner ⟨613,by decide⟩) 3 (⟨3131,172800,by decide,by decide⟩ : ℚ) (⟨943,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n613_0_0v (by simp) n613_0_0t0
private theorem n613_0_0j1 : SpanFeatureComponent (atomOwner ⟨613,by decide⟩) 3 (⟨3131,172800,by decide,by decide⟩ : ℚ) (⟨943,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n613_0_0v (by simp) n613_0_0t1
private theorem n613_0_0j2 : SpanFeatureComponent (atomOwner ⟨613,by decide⟩) 3 (⟨3131,172800,by decide,by decide⟩ : ℚ) (⟨943,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n613_0_0v (by simp) n613_0_0t2
private theorem n613_0_0j3 : SpanFeatureComponent (atomOwner ⟨613,by decide⟩) 3 (⟨3131,172800,by decide,by decide⟩ : ℚ) (⟨943,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n613_0_0v (by simp) n613_0_0t3
private theorem n613_0_0j5 : SpanFeatureComponent (atomOwner ⟨613,by decide⟩) 3 (⟨3131,172800,by decide,by decide⟩ : ℚ) (⟨943,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n613_0_0v (by simp) n613_0_0t5
private theorem n613_0_0j6 : SpanFeatureComponent (atomOwner ⟨613,by decide⟩) 3 (⟨3131,172800,by decide,by decide⟩ : ℚ) (⟨943,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n613_0_0v (fun _ => activeSpan3) n613_0_0t6
private theorem n613_0_0j7 : SpanFeatureComponent (atomOwner ⟨613,by decide⟩) 3 (⟨3131,172800,by decide,by decide⟩ : ℚ) (⟨943,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n613_0_0v (by simp) n613_0_0t7
private theorem n613_0_0j8 : SpanFeatureComponent (atomOwner ⟨613,by decide⟩) 3 (⟨3131,172800,by decide,by decide⟩ : ℚ) (⟨943,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n613_0_0v (by simp) n613_0_0t8
private theorem n613_0_0j9 : SpanFeatureComponent (atomOwner ⟨613,by decide⟩) 3 (⟨3131,172800,by decide,by decide⟩ : ℚ) (⟨943,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n613_0_0v (by simp) n613_0_0t9
private theorem n613_0_0j4 : SpanFeatureComponent (atomOwner ⟨613,by decide⟩) 3 (⟨3131,172800,by decide,by decide⟩ : ℚ) (⟨943,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue613_valid endpointValue614_valid endpointPass613_4
private theorem n613_0_0j10 : SpanFeatureComponent (atomOwner ⟨613,by decide⟩) 3 (⟨3131,172800,by decide,by decide⟩ : ℚ) (⟨943,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue613_valid endpointValue614_valid endpointPass613_10
theorem atomReplay613 : Numerics.SpanFeatureBounds (atomOwner ⟨613,by decide⟩) (atomSpan ⟨613,by decide⟩) (atomLeft ⟨613,by decide⟩) (atomRight ⟨613,by decide⟩) := by
  have hs : atomSpan ⟨613,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨613,by decide⟩ = (⟨3131,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨613,by decide⟩ = (⟨943,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n613_0_0j0
  · exact n613_0_0j1
  · exact n613_0_0j2
  · exact n613_0_0j3
  · exact n613_0_0j4
  · exact n613_0_0j5
  · exact n613_0_0j6
  · exact n613_0_0j7
  · exact n613_0_0j8
  · exact n613_0_0j9
  · exact n613_0_0j10
private theorem n614_0_0j0 : SpanFeatureComponent (atomOwner ⟨614,by decide⟩) 3 (⟨943,51200,by decide,by decide⟩ : ℚ) (⟨101,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n614_0_0v (by simp) n614_0_0t0
private theorem n614_0_0j1 : SpanFeatureComponent (atomOwner ⟨614,by decide⟩) 3 (⟨943,51200,by decide,by decide⟩ : ℚ) (⟨101,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n614_0_0v (by simp) n614_0_0t1
private theorem n614_0_0j2 : SpanFeatureComponent (atomOwner ⟨614,by decide⟩) 3 (⟨943,51200,by decide,by decide⟩ : ℚ) (⟨101,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n614_0_0v (by simp) n614_0_0t2
private theorem n614_0_0j3 : SpanFeatureComponent (atomOwner ⟨614,by decide⟩) 3 (⟨943,51200,by decide,by decide⟩ : ℚ) (⟨101,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n614_0_0v (by simp) n614_0_0t3
private theorem n614_0_0j5 : SpanFeatureComponent (atomOwner ⟨614,by decide⟩) 3 (⟨943,51200,by decide,by decide⟩ : ℚ) (⟨101,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n614_0_0v (by simp) n614_0_0t5
private theorem n614_0_0j6 : SpanFeatureComponent (atomOwner ⟨614,by decide⟩) 3 (⟨943,51200,by decide,by decide⟩ : ℚ) (⟨101,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n614_0_0v (fun _ => activeSpan3) n614_0_0t6
private theorem n614_0_0j7 : SpanFeatureComponent (atomOwner ⟨614,by decide⟩) 3 (⟨943,51200,by decide,by decide⟩ : ℚ) (⟨101,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n614_0_0v (by simp) n614_0_0t7
private theorem n614_0_0j8 : SpanFeatureComponent (atomOwner ⟨614,by decide⟩) 3 (⟨943,51200,by decide,by decide⟩ : ℚ) (⟨101,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n614_0_0v (by simp) n614_0_0t8
private theorem n614_0_0j9 : SpanFeatureComponent (atomOwner ⟨614,by decide⟩) 3 (⟨943,51200,by decide,by decide⟩ : ℚ) (⟨101,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n614_0_0v (by simp) n614_0_0t9
private theorem n614_0_0j4 : SpanFeatureComponent (atomOwner ⟨614,by decide⟩) 3 (⟨943,51200,by decide,by decide⟩ : ℚ) (⟨101,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue614_valid endpointValue615_valid endpointPass614_4
private theorem n614_0_0j10 : SpanFeatureComponent (atomOwner ⟨614,by decide⟩) 3 (⟨943,51200,by decide,by decide⟩ : ℚ) (⟨101,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue614_valid endpointValue615_valid endpointPass614_10
theorem atomReplay614 : Numerics.SpanFeatureBounds (atomOwner ⟨614,by decide⟩) (atomSpan ⟨614,by decide⟩) (atomLeft ⟨614,by decide⟩) (atomRight ⟨614,by decide⟩) := by
  have hs : atomSpan ⟨614,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨614,by decide⟩ = (⟨943,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨614,by decide⟩ = (⟨101,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n614_0_0j0
  · exact n614_0_0j1
  · exact n614_0_0j2
  · exact n614_0_0j3
  · exact n614_0_0j4
  · exact n614_0_0j5
  · exact n614_0_0j6
  · exact n614_0_0j7
  · exact n614_0_0j8
  · exact n614_0_0j9
  · exact n614_0_0j10
private theorem n615_0_0j0 : SpanFeatureComponent (atomOwner ⟨615,by decide⟩) 3 (⟨101,5400,by decide,by decide⟩ : ℚ) (⟨26227,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n615_0_0v (by simp) n615_0_0t0
private theorem n615_0_0j1 : SpanFeatureComponent (atomOwner ⟨615,by decide⟩) 3 (⟨101,5400,by decide,by decide⟩ : ℚ) (⟨26227,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n615_0_0v (by simp) n615_0_0t1
private theorem n615_0_0j2 : SpanFeatureComponent (atomOwner ⟨615,by decide⟩) 3 (⟨101,5400,by decide,by decide⟩ : ℚ) (⟨26227,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n615_0_0v (by simp) n615_0_0t2
private theorem n615_0_0j3 : SpanFeatureComponent (atomOwner ⟨615,by decide⟩) 3 (⟨101,5400,by decide,by decide⟩ : ℚ) (⟨26227,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n615_0_0v (by simp) n615_0_0t3
private theorem n615_0_0j5 : SpanFeatureComponent (atomOwner ⟨615,by decide⟩) 3 (⟨101,5400,by decide,by decide⟩ : ℚ) (⟨26227,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n615_0_0v (by simp) n615_0_0t5
private theorem n615_0_0j6 : SpanFeatureComponent (atomOwner ⟨615,by decide⟩) 3 (⟨101,5400,by decide,by decide⟩ : ℚ) (⟨26227,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n615_0_0v (fun _ => activeSpan3) n615_0_0t6
private theorem n615_0_0j7 : SpanFeatureComponent (atomOwner ⟨615,by decide⟩) 3 (⟨101,5400,by decide,by decide⟩ : ℚ) (⟨26227,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n615_0_0v (by simp) n615_0_0t7
private theorem n615_0_0j8 : SpanFeatureComponent (atomOwner ⟨615,by decide⟩) 3 (⟨101,5400,by decide,by decide⟩ : ℚ) (⟨26227,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n615_0_0v (by simp) n615_0_0t8
private theorem n615_0_0j9 : SpanFeatureComponent (atomOwner ⟨615,by decide⟩) 3 (⟨101,5400,by decide,by decide⟩ : ℚ) (⟨26227,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n615_0_0v (by simp) n615_0_0t9
private theorem n615_0_0j4 : SpanFeatureComponent (atomOwner ⟨615,by decide⟩) 3 (⟨101,5400,by decide,by decide⟩ : ℚ) (⟨26227,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue615_valid endpointValue616_valid endpointPass615_4
private theorem n615_0_0j10 : SpanFeatureComponent (atomOwner ⟨615,by decide⟩) 3 (⟨101,5400,by decide,by decide⟩ : ℚ) (⟨26227,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue615_valid endpointValue616_valid endpointPass615_10
theorem atomReplay615 : Numerics.SpanFeatureBounds (atomOwner ⟨615,by decide⟩) (atomSpan ⟨615,by decide⟩) (atomLeft ⟨615,by decide⟩) (atomRight ⟨615,by decide⟩) := by
  have hs : atomSpan ⟨615,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨615,by decide⟩ = (⟨101,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨615,by decide⟩ = (⟨26227,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n615_0_0j0
  · exact n615_0_0j1
  · exact n615_0_0j2
  · exact n615_0_0j3
  · exact n615_0_0j4
  · exact n615_0_0j5
  · exact n615_0_0j6
  · exact n615_0_0j7
  · exact n615_0_0j8
  · exact n615_0_0j9
  · exact n615_0_0j10
private theorem n616_0_0j0 : SpanFeatureComponent (atomOwner ⟨616,by decide⟩) 3 (⟨26227,1382400,by decide,by decide⟩ : ℚ) (⟨123,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n616_0_0v (by simp) n616_0_0t0
private theorem n616_0_0j1 : SpanFeatureComponent (atomOwner ⟨616,by decide⟩) 3 (⟨26227,1382400,by decide,by decide⟩ : ℚ) (⟨123,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n616_0_0v (by simp) n616_0_0t1
private theorem n616_0_0j2 : SpanFeatureComponent (atomOwner ⟨616,by decide⟩) 3 (⟨26227,1382400,by decide,by decide⟩ : ℚ) (⟨123,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n616_0_0v (by simp) n616_0_0t2
private theorem n616_0_0j3 : SpanFeatureComponent (atomOwner ⟨616,by decide⟩) 3 (⟨26227,1382400,by decide,by decide⟩ : ℚ) (⟨123,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n616_0_0v (by simp) n616_0_0t3
private theorem n616_0_0j5 : SpanFeatureComponent (atomOwner ⟨616,by decide⟩) 3 (⟨26227,1382400,by decide,by decide⟩ : ℚ) (⟨123,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n616_0_0v (by simp) n616_0_0t5
private theorem n616_0_0j6 : SpanFeatureComponent (atomOwner ⟨616,by decide⟩) 3 (⟨26227,1382400,by decide,by decide⟩ : ℚ) (⟨123,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n616_0_0v (fun _ => activeSpan3) n616_0_0t6
private theorem n616_0_0j7 : SpanFeatureComponent (atomOwner ⟨616,by decide⟩) 3 (⟨26227,1382400,by decide,by decide⟩ : ℚ) (⟨123,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n616_0_0v (by simp) n616_0_0t7
private theorem n616_0_0j8 : SpanFeatureComponent (atomOwner ⟨616,by decide⟩) 3 (⟨26227,1382400,by decide,by decide⟩ : ℚ) (⟨123,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n616_0_0v (by simp) n616_0_0t8
private theorem n616_0_0j9 : SpanFeatureComponent (atomOwner ⟨616,by decide⟩) 3 (⟨26227,1382400,by decide,by decide⟩ : ℚ) (⟨123,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n616_0_0v (by simp) n616_0_0t9
private theorem n616_0_0j4 : SpanFeatureComponent (atomOwner ⟨616,by decide⟩) 3 (⟨26227,1382400,by decide,by decide⟩ : ℚ) (⟨123,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue616_valid endpointValue617_valid endpointPass616_4
private theorem n616_0_0j10 : SpanFeatureComponent (atomOwner ⟨616,by decide⟩) 3 (⟨26227,1382400,by decide,by decide⟩ : ℚ) (⟨123,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue616_valid endpointValue617_valid endpointPass616_10
theorem atomReplay616 : Numerics.SpanFeatureBounds (atomOwner ⟨616,by decide⟩) (atomSpan ⟨616,by decide⟩) (atomLeft ⟨616,by decide⟩) (atomRight ⟨616,by decide⟩) := by
  have hs : atomSpan ⟨616,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨616,by decide⟩ = (⟨26227,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨616,by decide⟩ = (⟨123,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n616_0_0j0
  · exact n616_0_0j1
  · exact n616_0_0j2
  · exact n616_0_0j3
  · exact n616_0_0j4
  · exact n616_0_0j5
  · exact n616_0_0j6
  · exact n616_0_0j7
  · exact n616_0_0j8
  · exact n616_0_0j9
  · exact n616_0_0j10
private theorem n617_0_0j0 : SpanFeatureComponent (atomOwner ⟨617,by decide⟩) 3 (⟨123,6400,by decide,by decide⟩ : ℚ) (⟨53,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n617_0_0v (by simp) n617_0_0t0
private theorem n617_0_0j1 : SpanFeatureComponent (atomOwner ⟨617,by decide⟩) 3 (⟨123,6400,by decide,by decide⟩ : ℚ) (⟨53,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n617_0_0v (by simp) n617_0_0t1
private theorem n617_0_0j2 : SpanFeatureComponent (atomOwner ⟨617,by decide⟩) 3 (⟨123,6400,by decide,by decide⟩ : ℚ) (⟨53,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n617_0_0v (by simp) n617_0_0t2
private theorem n617_0_0j3 : SpanFeatureComponent (atomOwner ⟨617,by decide⟩) 3 (⟨123,6400,by decide,by decide⟩ : ℚ) (⟨53,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n617_0_0v (by simp) n617_0_0t3
private theorem n617_0_0j5 : SpanFeatureComponent (atomOwner ⟨617,by decide⟩) 3 (⟨123,6400,by decide,by decide⟩ : ℚ) (⟨53,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n617_0_0v (by simp) n617_0_0t5
private theorem n617_0_0j6 : SpanFeatureComponent (atomOwner ⟨617,by decide⟩) 3 (⟨123,6400,by decide,by decide⟩ : ℚ) (⟨53,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n617_0_0v (fun _ => activeSpan3) n617_0_0t6
private theorem n617_0_0j7 : SpanFeatureComponent (atomOwner ⟨617,by decide⟩) 3 (⟨123,6400,by decide,by decide⟩ : ℚ) (⟨53,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n617_0_0v (by simp) n617_0_0t7
private theorem n617_0_0j8 : SpanFeatureComponent (atomOwner ⟨617,by decide⟩) 3 (⟨123,6400,by decide,by decide⟩ : ℚ) (⟨53,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n617_0_0v (by simp) n617_0_0t8
private theorem n617_0_0j9 : SpanFeatureComponent (atomOwner ⟨617,by decide⟩) 3 (⟨123,6400,by decide,by decide⟩ : ℚ) (⟨53,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n617_0_0v (by simp) n617_0_0t9
private theorem n617_0_0j4 : SpanFeatureComponent (atomOwner ⟨617,by decide⟩) 3 (⟨123,6400,by decide,by decide⟩ : ℚ) (⟨53,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue617_valid endpointValue618_valid endpointPass617_4
private theorem n617_0_0j10 : SpanFeatureComponent (atomOwner ⟨617,by decide⟩) 3 (⟨123,6400,by decide,by decide⟩ : ℚ) (⟨53,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue617_valid endpointValue618_valid endpointPass617_10
theorem atomReplay617 : Numerics.SpanFeatureBounds (atomOwner ⟨617,by decide⟩) (atomSpan ⟨617,by decide⟩) (atomLeft ⟨617,by decide⟩) (atomRight ⟨617,by decide⟩) := by
  have hs : atomSpan ⟨617,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨617,by decide⟩ = (⟨123,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨617,by decide⟩ = (⟨53,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n617_0_0j0
  · exact n617_0_0j1
  · exact n617_0_0j2
  · exact n617_0_0j3
  · exact n617_0_0j4
  · exact n617_0_0j5
  · exact n617_0_0j6
  · exact n617_0_0j7
  · exact n617_0_0j8
  · exact n617_0_0j9
  · exact n617_0_0j10
private theorem n618_0_0j0 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨53,2700,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n618_0_0v (by simp) n618_0_0t0
private theorem n618_0_0j1 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨53,2700,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n618_0_0v (by simp) n618_0_0t1
private theorem n618_0_0j2 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨53,2700,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n618_0_0v (by simp) n618_0_0t2
private theorem n618_0_0j3 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨53,2700,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n618_0_0v (by simp) n618_0_0t3
private theorem n618_0_0j7 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨53,2700,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n618_0_0v (by simp) n618_0_0t7
private theorem n618_0_0j8 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨53,2700,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n618_0_0v (by simp) n618_0_0t8
private theorem n618_0_0j9 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨53,2700,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n618_0_0v (by simp) n618_0_0t9
private theorem n618_1_0j5 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨53,2700,by decide,by decide⟩ : ℚ) (⟨3439,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n618_1_0v (by simp) n618_1_0t5
private theorem n618_1_0j6 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨53,2700,by decide,by decide⟩ : ℚ) (⟨3439,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n618_1_0v (fun _ => activeSpan3) n618_1_0t6
private theorem n618_1_1j6 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨3439,172800,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n618_1_1v (fun _ => activeSpan3) n618_1_1t6
private theorem n618_2_2j5 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨3439,172800,by decide,by decide⟩ : ℚ) (⟨27613,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n618_2_2v (by simp) n618_2_2t5
private theorem n618_2_3j5 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨27613,1382400,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n618_2_3v (by simp) n618_2_3t5
private theorem n618_1_1j5 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨3439,172800,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n618_2_2j5 n618_2_3j5
private theorem n618_0_0j5 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨53,2700,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n618_1_0j5 n618_1_1j5
private theorem n618_0_0j6 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨53,2700,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n618_1_0j6 n618_1_1j6
private theorem n618_0_0j4 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨53,2700,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue618_valid endpointValue619_valid endpointPass618_4
private theorem n618_0_0j10 : SpanFeatureComponent (atomOwner ⟨618,by decide⟩) 3 (⟨53,2700,by decide,by decide⟩ : ℚ) (⟨1,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue618_valid endpointValue619_valid endpointPass618_10
theorem atomReplay618 : Numerics.SpanFeatureBounds (atomOwner ⟨618,by decide⟩) (atomSpan ⟨618,by decide⟩) (atomLeft ⟨618,by decide⟩) (atomRight ⟨618,by decide⟩) := by
  have hs : atomSpan ⟨618,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨618,by decide⟩ = (⟨53,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨618,by decide⟩ = (⟨1,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n618_0_0j0
  · exact n618_0_0j1
  · exact n618_0_0j2
  · exact n618_0_0j3
  · exact n618_0_0j4
  · exact n618_0_0j5
  · exact n618_0_0j6
  · exact n618_0_0j7
  · exact n618_0_0j8
  · exact n618_0_0j9
  · exact n618_0_0j10
private theorem n619_0_0j0 : SpanFeatureComponent (atomOwner ⟨619,by decide⟩) 4 (⟨1,50,by decide,by decide⟩ : ℚ) (⟨11,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n619_0_0v (by simp) n619_0_0t0
private theorem n619_0_0j1 : SpanFeatureComponent (atomOwner ⟨619,by decide⟩) 4 (⟨1,50,by decide,by decide⟩ : ℚ) (⟨11,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n619_0_0v (by simp) n619_0_0t1
private theorem n619_0_0j2 : SpanFeatureComponent (atomOwner ⟨619,by decide⟩) 4 (⟨1,50,by decide,by decide⟩ : ℚ) (⟨11,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n619_0_0v (by simp) n619_0_0t2
private theorem n619_0_0j3 : SpanFeatureComponent (atomOwner ⟨619,by decide⟩) 4 (⟨1,50,by decide,by decide⟩ : ℚ) (⟨11,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n619_0_0v (by simp) n619_0_0t3
private theorem n619_0_0j5 : SpanFeatureComponent (atomOwner ⟨619,by decide⟩) 4 (⟨1,50,by decide,by decide⟩ : ℚ) (⟨11,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n619_0_0v (by simp) n619_0_0t5
private theorem n619_0_0j7 : SpanFeatureComponent (atomOwner ⟨619,by decide⟩) 4 (⟨1,50,by decide,by decide⟩ : ℚ) (⟨11,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n619_0_0v (by simp) n619_0_0t7
private theorem n619_0_0j8 : SpanFeatureComponent (atomOwner ⟨619,by decide⟩) 4 (⟨1,50,by decide,by decide⟩ : ℚ) (⟨11,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n619_0_0v (by simp) n619_0_0t8
private theorem n619_0_0j9 : SpanFeatureComponent (atomOwner ⟨619,by decide⟩) 4 (⟨1,50,by decide,by decide⟩ : ℚ) (⟨11,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n619_0_0v (by simp) n619_0_0t9
private theorem n619_1_0j6 : SpanFeatureComponent (atomOwner ⟨619,by decide⟩) 4 (⟨1,50,by decide,by decide⟩ : ℚ) (⟨3473,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n619_1_0v (fun _ => activeSpan4) n619_1_0t6
private theorem n619_1_1j6 : SpanFeatureComponent (atomOwner ⟨619,by decide⟩) 4 (⟨3473,172800,by decide,by decide⟩ : ℚ) (⟨11,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n619_1_1v (fun _ => activeSpan4) n619_1_1t6
private theorem n619_0_0j6 : SpanFeatureComponent (atomOwner ⟨619,by decide⟩) 4 (⟨1,50,by decide,by decide⟩ : ℚ) (⟨11,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n619_1_0j6 n619_1_1j6
private theorem n619_0_0j4 : SpanFeatureComponent (atomOwner ⟨619,by decide⟩) 4 (⟨1,50,by decide,by decide⟩ : ℚ) (⟨11,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion11.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue619_valid endpointValue620_valid endpointPass619_4
private theorem n619_0_0j10 : SpanFeatureComponent (atomOwner ⟨619,by decide⟩) 4 (⟨1,50,by decide,by decide⟩ : ℚ) (⟨11,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion232.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue619_valid endpointValue620_valid endpointPass619_10
theorem atomReplay619 : Numerics.SpanFeatureBounds (atomOwner ⟨619,by decide⟩) (atomSpan ⟨619,by decide⟩) (atomLeft ⟨619,by decide⟩) (atomRight ⟨619,by decide⟩) := by
  have hs : atomSpan ⟨619,by decide⟩ = 4 := by decide +kernel
  have hl : atomLeft ⟨619,by decide⟩ = (⟨1,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨619,by decide⟩ = (⟨11,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n619_0_0j0
  · exact n619_0_0j1
  · exact n619_0_0j2
  · exact n619_0_0j3
  · exact n619_0_0j4
  · exact n619_0_0j5
  · exact n619_0_0j6
  · exact n619_0_0j7
  · exact n619_0_0j8
  · exact n619_0_0j9
  · exact n619_0_0j10
private theorem n620_0_0j0 : SpanFeatureComponent (atomOwner ⟨620,by decide⟩) 4 (⟨11,540,by decide,by decide⟩ : ℚ) (⟨133,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n620_0_0v (by simp) n620_0_0t0
private theorem n620_0_0j1 : SpanFeatureComponent (atomOwner ⟨620,by decide⟩) 4 (⟨11,540,by decide,by decide⟩ : ℚ) (⟨133,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n620_0_0v (by simp) n620_0_0t1
private theorem n620_0_0j2 : SpanFeatureComponent (atomOwner ⟨620,by decide⟩) 4 (⟨11,540,by decide,by decide⟩ : ℚ) (⟨133,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n620_0_0v (by simp) n620_0_0t2
private theorem n620_0_0j3 : SpanFeatureComponent (atomOwner ⟨620,by decide⟩) 4 (⟨11,540,by decide,by decide⟩ : ℚ) (⟨133,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n620_0_0v (by simp) n620_0_0t3
private theorem n620_0_0j5 : SpanFeatureComponent (atomOwner ⟨620,by decide⟩) 4 (⟨11,540,by decide,by decide⟩ : ℚ) (⟨133,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n620_0_0v (by simp) n620_0_0t5
private theorem n620_0_0j6 : SpanFeatureComponent (atomOwner ⟨620,by decide⟩) 4 (⟨11,540,by decide,by decide⟩ : ℚ) (⟨133,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n620_0_0v (fun _ => activeSpan4) n620_0_0t6
private theorem n620_0_0j7 : SpanFeatureComponent (atomOwner ⟨620,by decide⟩) 4 (⟨11,540,by decide,by decide⟩ : ℚ) (⟨133,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n620_0_0v (by simp) n620_0_0t7
private theorem n620_0_0j8 : SpanFeatureComponent (atomOwner ⟨620,by decide⟩) 4 (⟨11,540,by decide,by decide⟩ : ℚ) (⟨133,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n620_0_0v (by simp) n620_0_0t8
private theorem n620_0_0j9 : SpanFeatureComponent (atomOwner ⟨620,by decide⟩) 4 (⟨11,540,by decide,by decide⟩ : ℚ) (⟨133,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n620_0_0v (by simp) n620_0_0t9
private theorem n620_0_0j4 : SpanFeatureComponent (atomOwner ⟨620,by decide⟩) 4 (⟨11,540,by decide,by decide⟩ : ℚ) (⟨133,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion11.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue620_valid endpointValue621_valid endpointPass620_4
private theorem n620_0_0j10 : SpanFeatureComponent (atomOwner ⟨620,by decide⟩) 4 (⟨11,540,by decide,by decide⟩ : ℚ) (⟨133,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion232.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue620_valid endpointValue621_valid endpointPass620_10
theorem atomReplay620 : Numerics.SpanFeatureBounds (atomOwner ⟨620,by decide⟩) (atomSpan ⟨620,by decide⟩) (atomLeft ⟨620,by decide⟩) (atomRight ⟨620,by decide⟩) := by
  have hs : atomSpan ⟨620,by decide⟩ = 4 := by decide +kernel
  have hl : atomLeft ⟨620,by decide⟩ = (⟨11,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨620,by decide⟩ = (⟨133,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n620_0_0j0
  · exact n620_0_0j1
  · exact n620_0_0j2
  · exact n620_0_0j3
  · exact n620_0_0j4
  · exact n620_0_0j5
  · exact n620_0_0j6
  · exact n620_0_0j7
  · exact n620_0_0j8
  · exact n620_0_0j9
  · exact n620_0_0j10
private theorem n621_0_0j0 : SpanFeatureComponent (atomOwner ⟨621,by decide⟩) 4 (⟨133,6400,by decide,by decide⟩ : ℚ) (⟨23,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n621_0_0v (by simp) n621_0_0t0
private theorem n621_0_0j1 : SpanFeatureComponent (atomOwner ⟨621,by decide⟩) 4 (⟨133,6400,by decide,by decide⟩ : ℚ) (⟨23,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n621_0_0v (by simp) n621_0_0t1
private theorem n621_0_0j2 : SpanFeatureComponent (atomOwner ⟨621,by decide⟩) 4 (⟨133,6400,by decide,by decide⟩ : ℚ) (⟨23,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n621_0_0v (by simp) n621_0_0t2
private theorem n621_0_0j3 : SpanFeatureComponent (atomOwner ⟨621,by decide⟩) 4 (⟨133,6400,by decide,by decide⟩ : ℚ) (⟨23,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n621_0_0v (by simp) n621_0_0t3
private theorem n621_0_0j5 : SpanFeatureComponent (atomOwner ⟨621,by decide⟩) 4 (⟨133,6400,by decide,by decide⟩ : ℚ) (⟨23,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n621_0_0v (by simp) n621_0_0t5
private theorem n621_0_0j6 : SpanFeatureComponent (atomOwner ⟨621,by decide⟩) 4 (⟨133,6400,by decide,by decide⟩ : ℚ) (⟨23,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n621_0_0v (fun _ => activeSpan4) n621_0_0t6
private theorem n621_0_0j7 : SpanFeatureComponent (atomOwner ⟨621,by decide⟩) 4 (⟨133,6400,by decide,by decide⟩ : ℚ) (⟨23,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n621_0_0v (by simp) n621_0_0t7
private theorem n621_0_0j8 : SpanFeatureComponent (atomOwner ⟨621,by decide⟩) 4 (⟨133,6400,by decide,by decide⟩ : ℚ) (⟨23,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n621_0_0v (by simp) n621_0_0t8
private theorem n621_0_0j9 : SpanFeatureComponent (atomOwner ⟨621,by decide⟩) 4 (⟨133,6400,by decide,by decide⟩ : ℚ) (⟨23,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n621_0_0v (by simp) n621_0_0t9
private theorem n621_0_0j4 : SpanFeatureComponent (atomOwner ⟨621,by decide⟩) 4 (⟨133,6400,by decide,by decide⟩ : ℚ) (⟨23,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion11.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue621_valid endpointValue622_valid endpointPass621_4
private theorem n621_0_0j10 : SpanFeatureComponent (atomOwner ⟨621,by decide⟩) 4 (⟨133,6400,by decide,by decide⟩ : ℚ) (⟨23,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion232.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue621_valid endpointValue622_valid endpointPass621_10
theorem atomReplay621 : Numerics.SpanFeatureBounds (atomOwner ⟨621,by decide⟩) (atomSpan ⟨621,by decide⟩) (atomLeft ⟨621,by decide⟩) (atomRight ⟨621,by decide⟩) := by
  have hs : atomSpan ⟨621,by decide⟩ = 4 := by decide +kernel
  have hl : atomLeft ⟨621,by decide⟩ = (⟨133,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨621,by decide⟩ = (⟨23,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n621_0_0j0
  · exact n621_0_0j1
  · exact n621_0_0j2
  · exact n621_0_0j3
  · exact n621_0_0j4
  · exact n621_0_0j5
  · exact n621_0_0j6
  · exact n621_0_0j7
  · exact n621_0_0j8
  · exact n621_0_0j9
  · exact n621_0_0j10
private theorem n622_0_0j0 : SpanFeatureComponent (atomOwner ⟨622,by decide⟩) 4 (⟨23,1080,by decide,by decide⟩ : ℚ) (⟨221,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n622_0_0v (by simp) n622_0_0t0
private theorem n622_0_0j1 : SpanFeatureComponent (atomOwner ⟨622,by decide⟩) 4 (⟨23,1080,by decide,by decide⟩ : ℚ) (⟨221,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n622_0_0v (by simp) n622_0_0t1
private theorem n622_0_0j2 : SpanFeatureComponent (atomOwner ⟨622,by decide⟩) 4 (⟨23,1080,by decide,by decide⟩ : ℚ) (⟨221,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n622_0_0v (by simp) n622_0_0t2
private theorem n622_0_0j3 : SpanFeatureComponent (atomOwner ⟨622,by decide⟩) 4 (⟨23,1080,by decide,by decide⟩ : ℚ) (⟨221,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n622_0_0v (by simp) n622_0_0t3
private theorem n622_0_0j5 : SpanFeatureComponent (atomOwner ⟨622,by decide⟩) 4 (⟨23,1080,by decide,by decide⟩ : ℚ) (⟨221,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n622_0_0v (by simp) n622_0_0t5
private theorem n622_0_0j6 : SpanFeatureComponent (atomOwner ⟨622,by decide⟩) 4 (⟨23,1080,by decide,by decide⟩ : ℚ) (⟨221,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n622_0_0v (fun _ => activeSpan4) n622_0_0t6
private theorem n622_0_0j7 : SpanFeatureComponent (atomOwner ⟨622,by decide⟩) 4 (⟨23,1080,by decide,by decide⟩ : ℚ) (⟨221,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n622_0_0v (by simp) n622_0_0t7
private theorem n622_0_0j8 : SpanFeatureComponent (atomOwner ⟨622,by decide⟩) 4 (⟨23,1080,by decide,by decide⟩ : ℚ) (⟨221,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n622_0_0v (by simp) n622_0_0t8
private theorem n622_0_0j9 : SpanFeatureComponent (atomOwner ⟨622,by decide⟩) 4 (⟨23,1080,by decide,by decide⟩ : ℚ) (⟨221,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n622_0_0v (by simp) n622_0_0t9
private theorem n622_0_0j4 : SpanFeatureComponent (atomOwner ⟨622,by decide⟩) 4 (⟨23,1080,by decide,by decide⟩ : ℚ) (⟨221,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion11.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue622_valid endpointValue623_valid endpointPass622_4
private theorem n622_0_0j10 : SpanFeatureComponent (atomOwner ⟨622,by decide⟩) 4 (⟨23,1080,by decide,by decide⟩ : ℚ) (⟨221,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion232.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue622_valid endpointValue623_valid endpointPass622_10
theorem atomReplay622 : Numerics.SpanFeatureBounds (atomOwner ⟨622,by decide⟩) (atomSpan ⟨622,by decide⟩) (atomLeft ⟨622,by decide⟩) (atomRight ⟨622,by decide⟩) := by
  have hs : atomSpan ⟨622,by decide⟩ = 4 := by decide +kernel
  have hl : atomLeft ⟨622,by decide⟩ = (⟨23,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨622,by decide⟩ = (⟨221,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n622_0_0j0
  · exact n622_0_0j1
  · exact n622_0_0j2
  · exact n622_0_0j3
  · exact n622_0_0j4
  · exact n622_0_0j5
  · exact n622_0_0j6
  · exact n622_0_0j7
  · exact n622_0_0j8
  · exact n622_0_0j9
  · exact n622_0_0j10
private theorem n623_0_0j0 : SpanFeatureComponent (atomOwner ⟨623,by decide⟩) 4 (⟨221,10240,by decide,by decide⟩ : ℚ) (⟨3781,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n623_0_0v (by simp) n623_0_0t0
private theorem n623_0_0j1 : SpanFeatureComponent (atomOwner ⟨623,by decide⟩) 4 (⟨221,10240,by decide,by decide⟩ : ℚ) (⟨3781,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n623_0_0v (by simp) n623_0_0t1
private theorem n623_0_0j2 : SpanFeatureComponent (atomOwner ⟨623,by decide⟩) 4 (⟨221,10240,by decide,by decide⟩ : ℚ) (⟨3781,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n623_0_0v (by simp) n623_0_0t2
private theorem n623_0_0j3 : SpanFeatureComponent (atomOwner ⟨623,by decide⟩) 4 (⟨221,10240,by decide,by decide⟩ : ℚ) (⟨3781,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n623_0_0v (by simp) n623_0_0t3
private theorem n623_0_0j5 : SpanFeatureComponent (atomOwner ⟨623,by decide⟩) 4 (⟨221,10240,by decide,by decide⟩ : ℚ) (⟨3781,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n623_0_0v (by simp) n623_0_0t5
private theorem n623_0_0j6 : SpanFeatureComponent (atomOwner ⟨623,by decide⟩) 4 (⟨221,10240,by decide,by decide⟩ : ℚ) (⟨3781,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n623_0_0v (fun _ => activeSpan4) n623_0_0t6
private theorem n623_0_0j7 : SpanFeatureComponent (atomOwner ⟨623,by decide⟩) 4 (⟨221,10240,by decide,by decide⟩ : ℚ) (⟨3781,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n623_0_0v (by simp) n623_0_0t7
private theorem n623_0_0j8 : SpanFeatureComponent (atomOwner ⟨623,by decide⟩) 4 (⟨221,10240,by decide,by decide⟩ : ℚ) (⟨3781,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n623_0_0v (by simp) n623_0_0t8
private theorem n623_0_0j9 : SpanFeatureComponent (atomOwner ⟨623,by decide⟩) 4 (⟨221,10240,by decide,by decide⟩ : ℚ) (⟨3781,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n623_0_0v (by simp) n623_0_0t9
private theorem n623_0_0j4 : SpanFeatureComponent (atomOwner ⟨623,by decide⟩) 4 (⟨221,10240,by decide,by decide⟩ : ℚ) (⟨3781,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion11.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue623_valid endpointValue624_valid endpointPass623_4
private theorem n623_0_0j10 : SpanFeatureComponent (atomOwner ⟨623,by decide⟩) 4 (⟨221,10240,by decide,by decide⟩ : ℚ) (⟨3781,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion232.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue623_valid endpointValue624_valid endpointPass623_10
theorem atomReplay623 : Numerics.SpanFeatureBounds (atomOwner ⟨623,by decide⟩) (atomSpan ⟨623,by decide⟩) (atomLeft ⟨623,by decide⟩) (atomRight ⟨623,by decide⟩) := by
  have hs : atomSpan ⟨623,by decide⟩ = 4 := by decide +kernel
  have hl : atomLeft ⟨623,by decide⟩ = (⟨221,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨623,by decide⟩ = (⟨3781,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n623_0_0j0
  · exact n623_0_0j1
  · exact n623_0_0j2
  · exact n623_0_0j3
  · exact n623_0_0j4
  · exact n623_0_0j5
  · exact n623_0_0j6
  · exact n623_0_0j7
  · exact n623_0_0j8
  · exact n623_0_0j9
  · exact n623_0_0j10
private theorem n624_0_0j0 : SpanFeatureComponent (atomOwner ⟨624,by decide⟩) 4 (⟨3781,172800,by decide,by decide⟩ : ℚ) (⟨30673,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n624_0_0v (by simp) n624_0_0t0
private theorem n624_0_0j1 : SpanFeatureComponent (atomOwner ⟨624,by decide⟩) 4 (⟨3781,172800,by decide,by decide⟩ : ℚ) (⟨30673,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n624_0_0v (by simp) n624_0_0t1
private theorem n624_0_0j2 : SpanFeatureComponent (atomOwner ⟨624,by decide⟩) 4 (⟨3781,172800,by decide,by decide⟩ : ℚ) (⟨30673,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n624_0_0v (by simp) n624_0_0t2
private theorem n624_0_0j3 : SpanFeatureComponent (atomOwner ⟨624,by decide⟩) 4 (⟨3781,172800,by decide,by decide⟩ : ℚ) (⟨30673,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n624_0_0v (by simp) n624_0_0t3
private theorem n624_0_0j5 : SpanFeatureComponent (atomOwner ⟨624,by decide⟩) 4 (⟨3781,172800,by decide,by decide⟩ : ℚ) (⟨30673,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n624_0_0v (by simp) n624_0_0t5
private theorem n624_0_0j6 : SpanFeatureComponent (atomOwner ⟨624,by decide⟩) 4 (⟨3781,172800,by decide,by decide⟩ : ℚ) (⟨30673,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n624_0_0v (fun _ => activeSpan4) n624_0_0t6
private theorem n624_0_0j7 : SpanFeatureComponent (atomOwner ⟨624,by decide⟩) 4 (⟨3781,172800,by decide,by decide⟩ : ℚ) (⟨30673,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n624_0_0v (by simp) n624_0_0t7
private theorem n624_0_0j8 : SpanFeatureComponent (atomOwner ⟨624,by decide⟩) 4 (⟨3781,172800,by decide,by decide⟩ : ℚ) (⟨30673,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n624_0_0v (by simp) n624_0_0t8
private theorem n624_0_0j9 : SpanFeatureComponent (atomOwner ⟨624,by decide⟩) 4 (⟨3781,172800,by decide,by decide⟩ : ℚ) (⟨30673,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n624_0_0v (by simp) n624_0_0t9
private theorem n624_0_0j4 : SpanFeatureComponent (atomOwner ⟨624,by decide⟩) 4 (⟨3781,172800,by decide,by decide⟩ : ℚ) (⟨30673,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion11.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue624_valid endpointValue625_valid endpointPass624_4
private theorem n624_0_0j10 : SpanFeatureComponent (atomOwner ⟨624,by decide⟩) 4 (⟨3781,172800,by decide,by decide⟩ : ℚ) (⟨30673,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion232.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue624_valid endpointValue625_valid endpointPass624_10
theorem atomReplay624 : Numerics.SpanFeatureBounds (atomOwner ⟨624,by decide⟩) (atomSpan ⟨624,by decide⟩) (atomLeft ⟨624,by decide⟩) (atomRight ⟨624,by decide⟩) := by
  have hs : atomSpan ⟨624,by decide⟩ = 4 := by decide +kernel
  have hl : atomLeft ⟨624,by decide⟩ = (⟨3781,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨624,by decide⟩ = (⟨30673,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n624_0_0j0
  · exact n624_0_0j1
  · exact n624_0_0j2
  · exact n624_0_0j3
  · exact n624_0_0j4
  · exact n624_0_0j5
  · exact n624_0_0j6
  · exact n624_0_0j7
  · exact n624_0_0j8
  · exact n624_0_0j9
  · exact n624_0_0j10
private theorem n625_0_0j0 : SpanFeatureComponent (atomOwner ⟨625,by decide⟩) 4 (⟨30673,1382400,by decide,by decide⟩ : ℚ) (⟨9,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n625_0_0v (by simp) n625_0_0t0
private theorem n625_0_0j1 : SpanFeatureComponent (atomOwner ⟨625,by decide⟩) 4 (⟨30673,1382400,by decide,by decide⟩ : ℚ) (⟨9,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n625_0_0v (by simp) n625_0_0t1
private theorem n625_0_0j2 : SpanFeatureComponent (atomOwner ⟨625,by decide⟩) 4 (⟨30673,1382400,by decide,by decide⟩ : ℚ) (⟨9,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n625_0_0v (by simp) n625_0_0t2
private theorem n625_0_0j3 : SpanFeatureComponent (atomOwner ⟨625,by decide⟩) 4 (⟨30673,1382400,by decide,by decide⟩ : ℚ) (⟨9,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n625_0_0v (by simp) n625_0_0t3
private theorem n625_0_0j5 : SpanFeatureComponent (atomOwner ⟨625,by decide⟩) 4 (⟨30673,1382400,by decide,by decide⟩ : ℚ) (⟨9,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n625_0_0v (by simp) n625_0_0t5
private theorem n625_0_0j6 : SpanFeatureComponent (atomOwner ⟨625,by decide⟩) 4 (⟨30673,1382400,by decide,by decide⟩ : ℚ) (⟨9,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n625_0_0v (fun _ => activeSpan4) n625_0_0t6
private theorem n625_0_0j7 : SpanFeatureComponent (atomOwner ⟨625,by decide⟩) 4 (⟨30673,1382400,by decide,by decide⟩ : ℚ) (⟨9,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n625_0_0v (by simp) n625_0_0t7
private theorem n625_0_0j8 : SpanFeatureComponent (atomOwner ⟨625,by decide⟩) 4 (⟨30673,1382400,by decide,by decide⟩ : ℚ) (⟨9,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n625_0_0v (by simp) n625_0_0t8
private theorem n625_0_0j9 : SpanFeatureComponent (atomOwner ⟨625,by decide⟩) 4 (⟨30673,1382400,by decide,by decide⟩ : ℚ) (⟨9,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n625_0_0v (by simp) n625_0_0t9
private theorem n625_0_0j4 : SpanFeatureComponent (atomOwner ⟨625,by decide⟩) 4 (⟨30673,1382400,by decide,by decide⟩ : ℚ) (⟨9,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion11.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue625_valid endpointValue626_valid endpointPass625_4
private theorem n625_0_0j10 : SpanFeatureComponent (atomOwner ⟨625,by decide⟩) 4 (⟨30673,1382400,by decide,by decide⟩ : ℚ) (⟨9,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion232.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue625_valid endpointValue626_valid endpointPass625_10
theorem atomReplay625 : Numerics.SpanFeatureBounds (atomOwner ⟨625,by decide⟩) (atomSpan ⟨625,by decide⟩) (atomLeft ⟨625,by decide⟩) (atomRight ⟨625,by decide⟩) := by
  have hs : atomSpan ⟨625,by decide⟩ = 4 := by decide +kernel
  have hl : atomLeft ⟨625,by decide⟩ = (⟨30673,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨625,by decide⟩ = (⟨9,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n625_0_0j0
  · exact n625_0_0j1
  · exact n625_0_0j2
  · exact n625_0_0j3
  · exact n625_0_0j4
  · exact n625_0_0j5
  · exact n625_0_0j6
  · exact n625_0_0j7
  · exact n625_0_0j8
  · exact n625_0_0j9
  · exact n625_0_0j10
private theorem n626_0_0j0 : SpanFeatureComponent (atomOwner ⟨626,by decide⟩) 4 (⟨9,400,by decide,by decide⟩ : ℚ) (⟨6307,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n626_0_0v (by simp) n626_0_0t0
private theorem n626_0_0j1 : SpanFeatureComponent (atomOwner ⟨626,by decide⟩) 4 (⟨9,400,by decide,by decide⟩ : ℚ) (⟨6307,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n626_0_0v (by simp) n626_0_0t1
private theorem n626_0_0j2 : SpanFeatureComponent (atomOwner ⟨626,by decide⟩) 4 (⟨9,400,by decide,by decide⟩ : ℚ) (⟨6307,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n626_0_0v (by simp) n626_0_0t2
private theorem n626_0_0j3 : SpanFeatureComponent (atomOwner ⟨626,by decide⟩) 4 (⟨9,400,by decide,by decide⟩ : ℚ) (⟨6307,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n626_0_0v (by simp) n626_0_0t3
private theorem n626_0_0j5 : SpanFeatureComponent (atomOwner ⟨626,by decide⟩) 4 (⟨9,400,by decide,by decide⟩ : ℚ) (⟨6307,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n626_0_0v (by simp) n626_0_0t5
private theorem n626_0_0j6 : SpanFeatureComponent (atomOwner ⟨626,by decide⟩) 4 (⟨9,400,by decide,by decide⟩ : ℚ) (⟨6307,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n626_0_0v (fun _ => activeSpan4) n626_0_0t6
private theorem n626_0_0j7 : SpanFeatureComponent (atomOwner ⟨626,by decide⟩) 4 (⟨9,400,by decide,by decide⟩ : ℚ) (⟨6307,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n626_0_0v (by simp) n626_0_0t7
private theorem n626_0_0j8 : SpanFeatureComponent (atomOwner ⟨626,by decide⟩) 4 (⟨9,400,by decide,by decide⟩ : ℚ) (⟨6307,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n626_0_0v (by simp) n626_0_0t8
private theorem n626_0_0j9 : SpanFeatureComponent (atomOwner ⟨626,by decide⟩) 4 (⟨9,400,by decide,by decide⟩ : ℚ) (⟨6307,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n626_0_0v (by simp) n626_0_0t9
private theorem n626_0_0j4 : SpanFeatureComponent (atomOwner ⟨626,by decide⟩) 4 (⟨9,400,by decide,by decide⟩ : ℚ) (⟨6307,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion11.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue626_valid endpointValue627_valid endpointPass626_4
private theorem n626_0_0j10 : SpanFeatureComponent (atomOwner ⟨626,by decide⟩) 4 (⟨9,400,by decide,by decide⟩ : ℚ) (⟨6307,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion232.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue626_valid endpointValue627_valid endpointPass626_10
theorem atomReplay626 : Numerics.SpanFeatureBounds (atomOwner ⟨626,by decide⟩) (atomSpan ⟨626,by decide⟩) (atomLeft ⟨626,by decide⟩) (atomRight ⟨626,by decide⟩) := by
  have hs : atomSpan ⟨626,by decide⟩ = 4 := by decide +kernel
  have hl : atomLeft ⟨626,by decide⟩ = (⟨9,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨626,by decide⟩ = (⟨6307,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n626_0_0j0
  · exact n626_0_0j1
  · exact n626_0_0j2
  · exact n626_0_0j3
  · exact n626_0_0j4
  · exact n626_0_0j5
  · exact n626_0_0j6
  · exact n626_0_0j7
  · exact n626_0_0j8
  · exact n626_0_0j9
  · exact n626_0_0j10
private theorem n627_0_0j0 : SpanFeatureComponent (atomOwner ⟨627,by decide⟩) 4 (⟨6307,276480,by decide,by decide⟩ : ℚ) (⟨799,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n627_0_0v (by simp) n627_0_0t0
private theorem n627_0_0j1 : SpanFeatureComponent (atomOwner ⟨627,by decide⟩) 4 (⟨6307,276480,by decide,by decide⟩ : ℚ) (⟨799,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n627_0_0v (by simp) n627_0_0t1
private theorem n627_0_0j2 : SpanFeatureComponent (atomOwner ⟨627,by decide⟩) 4 (⟨6307,276480,by decide,by decide⟩ : ℚ) (⟨799,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n627_0_0v (by simp) n627_0_0t2
private theorem n627_0_0j3 : SpanFeatureComponent (atomOwner ⟨627,by decide⟩) 4 (⟨6307,276480,by decide,by decide⟩ : ℚ) (⟨799,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n627_0_0v (by simp) n627_0_0t3
private theorem n627_0_0j5 : SpanFeatureComponent (atomOwner ⟨627,by decide⟩) 4 (⟨6307,276480,by decide,by decide⟩ : ℚ) (⟨799,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n627_0_0v (by simp) n627_0_0t5
private theorem n627_0_0j6 : SpanFeatureComponent (atomOwner ⟨627,by decide⟩) 4 (⟨6307,276480,by decide,by decide⟩ : ℚ) (⟨799,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n627_0_0v (fun _ => activeSpan4) n627_0_0t6
private theorem n627_0_0j7 : SpanFeatureComponent (atomOwner ⟨627,by decide⟩) 4 (⟨6307,276480,by decide,by decide⟩ : ℚ) (⟨799,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n627_0_0v (by simp) n627_0_0t7
private theorem n627_0_0j8 : SpanFeatureComponent (atomOwner ⟨627,by decide⟩) 4 (⟨6307,276480,by decide,by decide⟩ : ℚ) (⟨799,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n627_0_0v (by simp) n627_0_0t8
private theorem n627_0_0j9 : SpanFeatureComponent (atomOwner ⟨627,by decide⟩) 4 (⟨6307,276480,by decide,by decide⟩ : ℚ) (⟨799,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n627_0_0v (by simp) n627_0_0t9
private theorem n627_0_0j4 : SpanFeatureComponent (atomOwner ⟨627,by decide⟩) 4 (⟨6307,276480,by decide,by decide⟩ : ℚ) (⟨799,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion11.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue627_valid endpointValue628_valid endpointPass627_4
private theorem n627_0_0j10 : SpanFeatureComponent (atomOwner ⟨627,by decide⟩) 4 (⟨6307,276480,by decide,by decide⟩ : ℚ) (⟨799,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion232.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue627_valid endpointValue628_valid endpointPass627_10
theorem atomReplay627 : Numerics.SpanFeatureBounds (atomOwner ⟨627,by decide⟩) (atomSpan ⟨627,by decide⟩) (atomLeft ⟨627,by decide⟩) (atomRight ⟨627,by decide⟩) := by
  have hs : atomSpan ⟨627,by decide⟩ = 4 := by decide +kernel
  have hl : atomLeft ⟨627,by decide⟩ = (⟨6307,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨627,by decide⟩ = (⟨799,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n627_0_0j0
  · exact n627_0_0j1
  · exact n627_0_0j2
  · exact n627_0_0j3
  · exact n627_0_0j4
  · exact n627_0_0j5
  · exact n627_0_0j6
  · exact n627_0_0j7
  · exact n627_0_0j8
  · exact n627_0_0j9
  · exact n627_0_0j10
private theorem n628_0_0j0 : SpanFeatureComponent (atomOwner ⟨628,by decide⟩) 4 (⟨799,34560,by decide,by decide⟩ : ℚ) (⟨16,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n628_0_0v (by simp) n628_0_0t0
private theorem n628_0_0j1 : SpanFeatureComponent (atomOwner ⟨628,by decide⟩) 4 (⟨799,34560,by decide,by decide⟩ : ℚ) (⟨16,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n628_0_0v (by simp) n628_0_0t1
private theorem n628_0_0j2 : SpanFeatureComponent (atomOwner ⟨628,by decide⟩) 4 (⟨799,34560,by decide,by decide⟩ : ℚ) (⟨16,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n628_0_0v (by simp) n628_0_0t2
private theorem n628_0_0j3 : SpanFeatureComponent (atomOwner ⟨628,by decide⟩) 4 (⟨799,34560,by decide,by decide⟩ : ℚ) (⟨16,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n628_0_0v (by simp) n628_0_0t3
private theorem n628_0_0j5 : SpanFeatureComponent (atomOwner ⟨628,by decide⟩) 4 (⟨799,34560,by decide,by decide⟩ : ℚ) (⟨16,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n628_0_0v (by simp) n628_0_0t5
private theorem n628_0_0j6 : SpanFeatureComponent (atomOwner ⟨628,by decide⟩) 4 (⟨799,34560,by decide,by decide⟩ : ℚ) (⟨16,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n628_0_0v (fun _ => activeSpan4) n628_0_0t6
private theorem n628_0_0j7 : SpanFeatureComponent (atomOwner ⟨628,by decide⟩) 4 (⟨799,34560,by decide,by decide⟩ : ℚ) (⟨16,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n628_0_0v (by simp) n628_0_0t7
private theorem n628_0_0j8 : SpanFeatureComponent (atomOwner ⟨628,by decide⟩) 4 (⟨799,34560,by decide,by decide⟩ : ℚ) (⟨16,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n628_0_0v (by simp) n628_0_0t8
private theorem n628_0_0j9 : SpanFeatureComponent (atomOwner ⟨628,by decide⟩) 4 (⟨799,34560,by decide,by decide⟩ : ℚ) (⟨16,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n628_0_0v (by simp) n628_0_0t9
private theorem n628_0_0j4 : SpanFeatureComponent (atomOwner ⟨628,by decide⟩) 4 (⟨799,34560,by decide,by decide⟩ : ℚ) (⟨16,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion11.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue628_valid endpointValue629_valid endpointPass628_4
private theorem n628_0_0j10 : SpanFeatureComponent (atomOwner ⟨628,by decide⟩) 4 (⟨799,34560,by decide,by decide⟩ : ℚ) (⟨16,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion232.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue628_valid endpointValue629_valid endpointPass628_10
theorem atomReplay628 : Numerics.SpanFeatureBounds (atomOwner ⟨628,by decide⟩) (atomSpan ⟨628,by decide⟩) (atomLeft ⟨628,by decide⟩) (atomRight ⟨628,by decide⟩) := by
  have hs : atomSpan ⟨628,by decide⟩ = 4 := by decide +kernel
  have hl : atomLeft ⟨628,by decide⟩ = (⟨799,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨628,by decide⟩ = (⟨16,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n628_0_0j0
  · exact n628_0_0j1
  · exact n628_0_0j2
  · exact n628_0_0j3
  · exact n628_0_0j4
  · exact n628_0_0j5
  · exact n628_0_0j6
  · exact n628_0_0j7
  · exact n628_0_0j8
  · exact n628_0_0j9
  · exact n628_0_0j10
private theorem n629_0_0j0 : SpanFeatureComponent (atomOwner ⟨629,by decide⟩) 4 (⟨16,675,by decide,by decide⟩ : ℚ) (⟨31,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n629_0_0v (by simp) n629_0_0t0
private theorem n629_0_0j1 : SpanFeatureComponent (atomOwner ⟨629,by decide⟩) 4 (⟨16,675,by decide,by decide⟩ : ℚ) (⟨31,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n629_0_0v (by simp) n629_0_0t1
private theorem n629_0_0j2 : SpanFeatureComponent (atomOwner ⟨629,by decide⟩) 4 (⟨16,675,by decide,by decide⟩ : ℚ) (⟨31,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n629_0_0v (by simp) n629_0_0t2
private theorem n629_0_0j3 : SpanFeatureComponent (atomOwner ⟨629,by decide⟩) 4 (⟨16,675,by decide,by decide⟩ : ℚ) (⟨31,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n629_0_0v (by simp) n629_0_0t3
private theorem n629_0_0j5 : SpanFeatureComponent (atomOwner ⟨629,by decide⟩) 4 (⟨16,675,by decide,by decide⟩ : ℚ) (⟨31,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n629_0_0v (by simp) n629_0_0t5
private theorem n629_0_0j6 : SpanFeatureComponent (atomOwner ⟨629,by decide⟩) 4 (⟨16,675,by decide,by decide⟩ : ℚ) (⟨31,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n629_0_0v (fun _ => activeSpan4) n629_0_0t6
private theorem n629_0_0j7 : SpanFeatureComponent (atomOwner ⟨629,by decide⟩) 4 (⟨16,675,by decide,by decide⟩ : ℚ) (⟨31,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n629_0_0v (by simp) n629_0_0t7
private theorem n629_0_0j8 : SpanFeatureComponent (atomOwner ⟨629,by decide⟩) 4 (⟨16,675,by decide,by decide⟩ : ℚ) (⟨31,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n629_0_0v (by simp) n629_0_0t8
private theorem n629_0_0j9 : SpanFeatureComponent (atomOwner ⟨629,by decide⟩) 4 (⟨16,675,by decide,by decide⟩ : ℚ) (⟨31,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n629_0_0v (by simp) n629_0_0t9
private theorem n629_0_0j4 : SpanFeatureComponent (atomOwner ⟨629,by decide⟩) 4 (⟨16,675,by decide,by decide⟩ : ℚ) (⟨31,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion11.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue629_valid endpointValue630_valid endpointPass629_4
private theorem n629_0_0j10 : SpanFeatureComponent (atomOwner ⟨629,by decide⟩) 4 (⟨16,675,by decide,by decide⟩ : ℚ) (⟨31,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion232.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue629_valid endpointValue630_valid endpointPass629_10
theorem atomReplay629 : Numerics.SpanFeatureBounds (atomOwner ⟨629,by decide⟩) (atomSpan ⟨629,by decide⟩) (atomLeft ⟨629,by decide⟩) (atomRight ⟨629,by decide⟩) := by
  have hs : atomSpan ⟨629,by decide⟩ = 4 := by decide +kernel
  have hl : atomLeft ⟨629,by decide⟩ = (⟨16,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨629,by decide⟩ = (⟨31,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n629_0_0j0
  · exact n629_0_0j1
  · exact n629_0_0j2
  · exact n629_0_0j3
  · exact n629_0_0j4
  · exact n629_0_0j5
  · exact n629_0_0j6
  · exact n629_0_0j7
  · exact n629_0_0j8
  · exact n629_0_0j9
  · exact n629_0_0j10
private theorem n630_0_0j0 : SpanFeatureComponent (atomOwner ⟨630,by decide⟩) 4 (⟨31,1280,by decide,by decide⟩ : ℚ) (⟨133,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n630_0_0v (by simp) n630_0_0t0
private theorem n630_0_0j1 : SpanFeatureComponent (atomOwner ⟨630,by decide⟩) 4 (⟨31,1280,by decide,by decide⟩ : ℚ) (⟨133,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n630_0_0v (by simp) n630_0_0t1
private theorem n630_0_0j2 : SpanFeatureComponent (atomOwner ⟨630,by decide⟩) 4 (⟨31,1280,by decide,by decide⟩ : ℚ) (⟨133,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n630_0_0v (by simp) n630_0_0t2
private theorem n630_0_0j3 : SpanFeatureComponent (atomOwner ⟨630,by decide⟩) 4 (⟨31,1280,by decide,by decide⟩ : ℚ) (⟨133,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n630_0_0v (by simp) n630_0_0t3
private theorem n630_0_0j5 : SpanFeatureComponent (atomOwner ⟨630,by decide⟩) 4 (⟨31,1280,by decide,by decide⟩ : ℚ) (⟨133,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n630_0_0v (by simp) n630_0_0t5
private theorem n630_0_0j6 : SpanFeatureComponent (atomOwner ⟨630,by decide⟩) 4 (⟨31,1280,by decide,by decide⟩ : ℚ) (⟨133,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n630_0_0v (fun _ => activeSpan4) n630_0_0t6
private theorem n630_0_0j7 : SpanFeatureComponent (atomOwner ⟨630,by decide⟩) 4 (⟨31,1280,by decide,by decide⟩ : ℚ) (⟨133,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n630_0_0v (by simp) n630_0_0t7
private theorem n630_0_0j8 : SpanFeatureComponent (atomOwner ⟨630,by decide⟩) 4 (⟨31,1280,by decide,by decide⟩ : ℚ) (⟨133,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n630_0_0v (by simp) n630_0_0t8
private theorem n630_0_0j9 : SpanFeatureComponent (atomOwner ⟨630,by decide⟩) 4 (⟨31,1280,by decide,by decide⟩ : ℚ) (⟨133,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n630_0_0v (by simp) n630_0_0t9
private theorem n630_0_0j4 : SpanFeatureComponent (atomOwner ⟨630,by decide⟩) 4 (⟨31,1280,by decide,by decide⟩ : ℚ) (⟨133,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion11.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue630_valid endpointValue631_valid endpointPass630_4
private theorem n630_0_0j10 : SpanFeatureComponent (atomOwner ⟨630,by decide⟩) 4 (⟨31,1280,by decide,by decide⟩ : ℚ) (⟨133,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion232.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue630_valid endpointValue631_valid endpointPass630_10
theorem atomReplay630 : Numerics.SpanFeatureBounds (atomOwner ⟨630,by decide⟩) (atomSpan ⟨630,by decide⟩) (atomLeft ⟨630,by decide⟩) (atomRight ⟨630,by decide⟩) := by
  have hs : atomSpan ⟨630,by decide⟩ = 4 := by decide +kernel
  have hl : atomLeft ⟨630,by decide⟩ = (⟨31,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨630,by decide⟩ = (⟨133,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n630_0_0j0
  · exact n630_0_0j1
  · exact n630_0_0j2
  · exact n630_0_0j3
  · exact n630_0_0j4
  · exact n630_0_0j5
  · exact n630_0_0j6
  · exact n630_0_0j7
  · exact n630_0_0j8
  · exact n630_0_0j9
  · exact n630_0_0j10
private theorem n631_0_0j0 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨133,5400,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n631_0_0v (by simp) n631_0_0t0
private theorem n631_0_0j1 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨133,5400,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n631_0_0v (by simp) n631_0_0t1
private theorem n631_0_0j2 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨133,5400,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n631_0_0v (by simp) n631_0_0t2
private theorem n631_0_0j3 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨133,5400,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n631_0_0v (by simp) n631_0_0t3
private theorem n631_0_0j7 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨133,5400,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n631_0_0v (by simp) n631_0_0t7
private theorem n631_0_0j8 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨133,5400,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n631_0_0v (by simp) n631_0_0t8
private theorem n631_0_0j9 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨133,5400,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n631_0_0v (by simp) n631_0_0t9
private theorem n631_1_0j5 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨133,5400,by decide,by decide⟩ : ℚ) (⟨4303,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n631_1_0v (by simp) n631_1_0t5
private theorem n631_1_0j6 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨133,5400,by decide,by decide⟩ : ℚ) (⟨4303,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n631_1_0v (fun _ => activeSpan4) n631_1_0t6
private theorem n631_1_1j6 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨4303,172800,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes4) n631_1_1v (fun _ => activeSpan4) n631_1_1t6
private theorem n631_2_2j5 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨4303,172800,by decide,by decide⟩ : ℚ) (⟨1381,55296,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n631_2_2v (by simp) n631_2_2t5
private theorem n631_2_3j5 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨1381,55296,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n631_2_3v (by simp) n631_2_3t5
private theorem n631_1_1j5 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨4303,172800,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n631_2_2j5 n631_2_3j5
private theorem n631_0_0j5 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨133,5400,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n631_1_0j5 n631_1_1j5
private theorem n631_0_0j6 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨133,5400,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n631_1_0j6 n631_1_1j6
private theorem n631_0_0j4 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨133,5400,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion11.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue631_valid endpointValue632_valid endpointPass631_4
private theorem n631_0_0j10 : SpanFeatureComponent (atomOwner ⟨631,by decide⟩) 4 (⟨133,5400,by decide,by decide⟩ : ℚ) (⟨1,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion232.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue631_valid endpointValue632_valid endpointPass631_10
theorem atomReplay631 : Numerics.SpanFeatureBounds (atomOwner ⟨631,by decide⟩) (atomSpan ⟨631,by decide⟩) (atomLeft ⟨631,by decide⟩) (atomRight ⟨631,by decide⟩) := by
  have hs : atomSpan ⟨631,by decide⟩ = 4 := by decide +kernel
  have hl : atomLeft ⟨631,by decide⟩ = (⟨133,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨631,by decide⟩ = (⟨1,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n631_0_0j0
  · exact n631_0_0j1
  · exact n631_0_0j2
  · exact n631_0_0j3
  · exact n631_0_0j4
  · exact n631_0_0j5
  · exact n631_0_0j6
  · exact n631_0_0j7
  · exact n631_0_0j8
  · exact n631_0_0j9
  · exact n631_0_0j10
private theorem n632_0_0j0 : SpanFeatureComponent (atomOwner ⟨632,by decide⟩) 5 (⟨1,40,by decide,by decide⟩ : ℚ) (⟨137,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n632_0_0v (by simp) n632_0_0t0
private theorem n632_0_0j1 : SpanFeatureComponent (atomOwner ⟨632,by decide⟩) 5 (⟨1,40,by decide,by decide⟩ : ℚ) (⟨137,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n632_0_0v (by simp) n632_0_0t1
private theorem n632_0_0j2 : SpanFeatureComponent (atomOwner ⟨632,by decide⟩) 5 (⟨1,40,by decide,by decide⟩ : ℚ) (⟨137,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n632_0_0v (by simp) n632_0_0t2
private theorem n632_0_0j3 : SpanFeatureComponent (atomOwner ⟨632,by decide⟩) 5 (⟨1,40,by decide,by decide⟩ : ℚ) (⟨137,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n632_0_0v (by simp) n632_0_0t3
private theorem n632_0_0j5 : SpanFeatureComponent (atomOwner ⟨632,by decide⟩) 5 (⟨1,40,by decide,by decide⟩ : ℚ) (⟨137,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n632_0_0v (by simp) n632_0_0t5
private theorem n632_0_0j7 : SpanFeatureComponent (atomOwner ⟨632,by decide⟩) 5 (⟨1,40,by decide,by decide⟩ : ℚ) (⟨137,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n632_0_0v (by simp) n632_0_0t7
private theorem n632_0_0j8 : SpanFeatureComponent (atomOwner ⟨632,by decide⟩) 5 (⟨1,40,by decide,by decide⟩ : ℚ) (⟨137,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n632_0_0v (by simp) n632_0_0t8
private theorem n632_0_0j9 : SpanFeatureComponent (atomOwner ⟨632,by decide⟩) 5 (⟨1,40,by decide,by decide⟩ : ℚ) (⟨137,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n632_0_0v (by simp) n632_0_0t9
private theorem n632_1_0j6 : SpanFeatureComponent (atomOwner ⟨632,by decide⟩) 5 (⟨1,40,by decide,by decide⟩ : ℚ) (⟨4337,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes5) n632_1_0v (fun _ => activeSpan5) n632_1_0t6
private theorem n632_1_1j6 : SpanFeatureComponent (atomOwner ⟨632,by decide⟩) 5 (⟨4337,172800,by decide,by decide⟩ : ℚ) (⟨137,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes5) n632_1_1v (fun _ => activeSpan5) n632_1_1t6
private theorem n632_0_0j6 : SpanFeatureComponent (atomOwner ⟨632,by decide⟩) 5 (⟨1,40,by decide,by decide⟩ : ℚ) (⟨137,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n632_1_0j6 n632_1_1j6
private theorem n632_0_0j4 : SpanFeatureComponent (atomOwner ⟨632,by decide⟩) 5 (⟨1,40,by decide,by decide⟩ : ℚ) (⟨137,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion12.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue632_valid endpointValue633_valid endpointPass632_4
private theorem n632_0_0j10 : SpanFeatureComponent (atomOwner ⟨632,by decide⟩) 5 (⟨1,40,by decide,by decide⟩ : ℚ) (⟨137,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion233.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue632_valid endpointValue633_valid endpointPass632_10
theorem atomReplay632 : Numerics.SpanFeatureBounds (atomOwner ⟨632,by decide⟩) (atomSpan ⟨632,by decide⟩) (atomLeft ⟨632,by decide⟩) (atomRight ⟨632,by decide⟩) := by
  have hs : atomSpan ⟨632,by decide⟩ = 5 := by decide +kernel
  have hl : atomLeft ⟨632,by decide⟩ = (⟨1,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨632,by decide⟩ = (⟨137,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n632_0_0j0
  · exact n632_0_0j1
  · exact n632_0_0j2
  · exact n632_0_0j3
  · exact n632_0_0j4
  · exact n632_0_0j5
  · exact n632_0_0j6
  · exact n632_0_0j7
  · exact n632_0_0j8
  · exact n632_0_0j9
  · exact n632_0_0j10
private theorem n633_0_0j0 : SpanFeatureComponent (atomOwner ⟨633,by decide⟩) 5 (⟨137,5400,by decide,by decide⟩ : ℚ) (⟨33,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n633_0_0v (by simp) n633_0_0t0
private theorem n633_0_0j1 : SpanFeatureComponent (atomOwner ⟨633,by decide⟩) 5 (⟨137,5400,by decide,by decide⟩ : ℚ) (⟨33,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n633_0_0v (by simp) n633_0_0t1
private theorem n633_0_0j2 : SpanFeatureComponent (atomOwner ⟨633,by decide⟩) 5 (⟨137,5400,by decide,by decide⟩ : ℚ) (⟨33,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n633_0_0v (by simp) n633_0_0t2
private theorem n633_0_0j3 : SpanFeatureComponent (atomOwner ⟨633,by decide⟩) 5 (⟨137,5400,by decide,by decide⟩ : ℚ) (⟨33,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n633_0_0v (by simp) n633_0_0t3
private theorem n633_0_0j5 : SpanFeatureComponent (atomOwner ⟨633,by decide⟩) 5 (⟨137,5400,by decide,by decide⟩ : ℚ) (⟨33,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n633_0_0v (by simp) n633_0_0t5
private theorem n633_0_0j6 : SpanFeatureComponent (atomOwner ⟨633,by decide⟩) 5 (⟨137,5400,by decide,by decide⟩ : ℚ) (⟨33,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes5) n633_0_0v (fun _ => activeSpan5) n633_0_0t6
private theorem n633_0_0j7 : SpanFeatureComponent (atomOwner ⟨633,by decide⟩) 5 (⟨137,5400,by decide,by decide⟩ : ℚ) (⟨33,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n633_0_0v (by simp) n633_0_0t7
private theorem n633_0_0j8 : SpanFeatureComponent (atomOwner ⟨633,by decide⟩) 5 (⟨137,5400,by decide,by decide⟩ : ℚ) (⟨33,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n633_0_0v (by simp) n633_0_0t8
private theorem n633_0_0j9 : SpanFeatureComponent (atomOwner ⟨633,by decide⟩) 5 (⟨137,5400,by decide,by decide⟩ : ℚ) (⟨33,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n633_0_0v (by simp) n633_0_0t9
private theorem n633_0_0j4 : SpanFeatureComponent (atomOwner ⟨633,by decide⟩) 5 (⟨137,5400,by decide,by decide⟩ : ℚ) (⟨33,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion12.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue633_valid endpointValue634_valid endpointPass633_4
private theorem n633_0_0j10 : SpanFeatureComponent (atomOwner ⟨633,by decide⟩) 5 (⟨137,5400,by decide,by decide⟩ : ℚ) (⟨33,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion233.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue633_valid endpointValue634_valid endpointPass633_10
theorem atomReplay633 : Numerics.SpanFeatureBounds (atomOwner ⟨633,by decide⟩) (atomSpan ⟨633,by decide⟩) (atomLeft ⟨633,by decide⟩) (atomRight ⟨633,by decide⟩) := by
  have hs : atomSpan ⟨633,by decide⟩ = 5 := by decide +kernel
  have hl : atomLeft ⟨633,by decide⟩ = (⟨137,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨633,by decide⟩ = (⟨33,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n633_0_0j0
  · exact n633_0_0j1
  · exact n633_0_0j2
  · exact n633_0_0j3
  · exact n633_0_0j4
  · exact n633_0_0j5
  · exact n633_0_0j6
  · exact n633_0_0j7
  · exact n633_0_0j8
  · exact n633_0_0j9
  · exact n633_0_0j10
private theorem n634_0_0j0 : SpanFeatureComponent (atomOwner ⟨634,by decide⟩) 5 (⟨33,1280,by decide,by decide⟩ : ℚ) (⟨71,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n634_0_0v (by simp) n634_0_0t0
private theorem n634_0_0j1 : SpanFeatureComponent (atomOwner ⟨634,by decide⟩) 5 (⟨33,1280,by decide,by decide⟩ : ℚ) (⟨71,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n634_0_0v (by simp) n634_0_0t1
private theorem n634_0_0j2 : SpanFeatureComponent (atomOwner ⟨634,by decide⟩) 5 (⟨33,1280,by decide,by decide⟩ : ℚ) (⟨71,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n634_0_0v (by simp) n634_0_0t2
private theorem n634_0_0j3 : SpanFeatureComponent (atomOwner ⟨634,by decide⟩) 5 (⟨33,1280,by decide,by decide⟩ : ℚ) (⟨71,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n634_0_0v (by simp) n634_0_0t3
private theorem n634_0_0j5 : SpanFeatureComponent (atomOwner ⟨634,by decide⟩) 5 (⟨33,1280,by decide,by decide⟩ : ℚ) (⟨71,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n634_0_0v (by simp) n634_0_0t5
private theorem n634_0_0j6 : SpanFeatureComponent (atomOwner ⟨634,by decide⟩) 5 (⟨33,1280,by decide,by decide⟩ : ℚ) (⟨71,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes5) n634_0_0v (fun _ => activeSpan5) n634_0_0t6
private theorem n634_0_0j7 : SpanFeatureComponent (atomOwner ⟨634,by decide⟩) 5 (⟨33,1280,by decide,by decide⟩ : ℚ) (⟨71,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n634_0_0v (by simp) n634_0_0t7
private theorem n634_0_0j8 : SpanFeatureComponent (atomOwner ⟨634,by decide⟩) 5 (⟨33,1280,by decide,by decide⟩ : ℚ) (⟨71,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n634_0_0v (by simp) n634_0_0t8
private theorem n634_0_0j9 : SpanFeatureComponent (atomOwner ⟨634,by decide⟩) 5 (⟨33,1280,by decide,by decide⟩ : ℚ) (⟨71,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n634_0_0v (by simp) n634_0_0t9
private theorem n634_0_0j4 : SpanFeatureComponent (atomOwner ⟨634,by decide⟩) 5 (⟨33,1280,by decide,by decide⟩ : ℚ) (⟨71,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion12.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue634_valid endpointValue635_valid endpointPass634_4
private theorem n634_0_0j10 : SpanFeatureComponent (atomOwner ⟨634,by decide⟩) 5 (⟨33,1280,by decide,by decide⟩ : ℚ) (⟨71,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion233.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue634_valid endpointValue635_valid endpointPass634_10
theorem atomReplay634 : Numerics.SpanFeatureBounds (atomOwner ⟨634,by decide⟩) (atomSpan ⟨634,by decide⟩) (atomLeft ⟨634,by decide⟩) (atomRight ⟨634,by decide⟩) := by
  have hs : atomSpan ⟨634,by decide⟩ = 5 := by decide +kernel
  have hl : atomLeft ⟨634,by decide⟩ = (⟨33,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨634,by decide⟩ = (⟨71,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n634_0_0j0
  · exact n634_0_0j1
  · exact n634_0_0j2
  · exact n634_0_0j3
  · exact n634_0_0j4
  · exact n634_0_0j5
  · exact n634_0_0j6
  · exact n634_0_0j7
  · exact n634_0_0j8
  · exact n634_0_0j9
  · exact n634_0_0j10
private theorem n635_0_0j0 : SpanFeatureComponent (atomOwner ⟨635,by decide⟩) 5 (⟨71,2700,by decide,by decide⟩ : ℚ) (⟨929,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n635_0_0v (by simp) n635_0_0t0
private theorem n635_0_0j1 : SpanFeatureComponent (atomOwner ⟨635,by decide⟩) 5 (⟨71,2700,by decide,by decide⟩ : ℚ) (⟨929,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n635_0_0v (by simp) n635_0_0t1
private theorem n635_0_0j2 : SpanFeatureComponent (atomOwner ⟨635,by decide⟩) 5 (⟨71,2700,by decide,by decide⟩ : ℚ) (⟨929,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n635_0_0v (by simp) n635_0_0t2
private theorem n635_0_0j3 : SpanFeatureComponent (atomOwner ⟨635,by decide⟩) 5 (⟨71,2700,by decide,by decide⟩ : ℚ) (⟨929,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n635_0_0v (by simp) n635_0_0t3
private theorem n635_0_0j5 : SpanFeatureComponent (atomOwner ⟨635,by decide⟩) 5 (⟨71,2700,by decide,by decide⟩ : ℚ) (⟨929,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n635_0_0v (by simp) n635_0_0t5
private theorem n635_0_0j6 : SpanFeatureComponent (atomOwner ⟨635,by decide⟩) 5 (⟨71,2700,by decide,by decide⟩ : ℚ) (⟨929,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes5) n635_0_0v (fun _ => activeSpan5) n635_0_0t6
private theorem n635_0_0j7 : SpanFeatureComponent (atomOwner ⟨635,by decide⟩) 5 (⟨71,2700,by decide,by decide⟩ : ℚ) (⟨929,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n635_0_0v (by simp) n635_0_0t7
private theorem n635_0_0j8 : SpanFeatureComponent (atomOwner ⟨635,by decide⟩) 5 (⟨71,2700,by decide,by decide⟩ : ℚ) (⟨929,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n635_0_0v (by simp) n635_0_0t8
private theorem n635_0_0j9 : SpanFeatureComponent (atomOwner ⟨635,by decide⟩) 5 (⟨71,2700,by decide,by decide⟩ : ℚ) (⟨929,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n635_0_0v (by simp) n635_0_0t9
private theorem n635_0_0j4 : SpanFeatureComponent (atomOwner ⟨635,by decide⟩) 5 (⟨71,2700,by decide,by decide⟩ : ℚ) (⟨929,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion12.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue635_valid endpointValue636_valid endpointPass635_4
private theorem n635_0_0j10 : SpanFeatureComponent (atomOwner ⟨635,by decide⟩) 5 (⟨71,2700,by decide,by decide⟩ : ℚ) (⟨929,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion233.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue635_valid endpointValue636_valid endpointPass635_10
theorem atomReplay635 : Numerics.SpanFeatureBounds (atomOwner ⟨635,by decide⟩) (atomSpan ⟨635,by decide⟩) (atomLeft ⟨635,by decide⟩) (atomRight ⟨635,by decide⟩) := by
  have hs : atomSpan ⟨635,by decide⟩ = 5 := by decide +kernel
  have hl : atomLeft ⟨635,by decide⟩ = (⟨71,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨635,by decide⟩ = (⟨929,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n635_0_0j0
  · exact n635_0_0j1
  · exact n635_0_0j2
  · exact n635_0_0j3
  · exact n635_0_0j4
  · exact n635_0_0j5
  · exact n635_0_0j6
  · exact n635_0_0j7
  · exact n635_0_0j8
  · exact n635_0_0j9
  · exact n635_0_0j10
private theorem n636_0_0j0 : SpanFeatureComponent (atomOwner ⟨636,by decide⟩) 5 (⟨929,34560,by decide,by decide⟩ : ℚ) (⟨11,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n636_0_0v (by simp) n636_0_0t0
private theorem n636_0_0j1 : SpanFeatureComponent (atomOwner ⟨636,by decide⟩) 5 (⟨929,34560,by decide,by decide⟩ : ℚ) (⟨11,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n636_0_0v (by simp) n636_0_0t1
private theorem n636_0_0j2 : SpanFeatureComponent (atomOwner ⟨636,by decide⟩) 5 (⟨929,34560,by decide,by decide⟩ : ℚ) (⟨11,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n636_0_0v (by simp) n636_0_0t2
private theorem n636_0_0j3 : SpanFeatureComponent (atomOwner ⟨636,by decide⟩) 5 (⟨929,34560,by decide,by decide⟩ : ℚ) (⟨11,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n636_0_0v (by simp) n636_0_0t3
private theorem n636_0_0j5 : SpanFeatureComponent (atomOwner ⟨636,by decide⟩) 5 (⟨929,34560,by decide,by decide⟩ : ℚ) (⟨11,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n636_0_0v (by simp) n636_0_0t5
private theorem n636_0_0j6 : SpanFeatureComponent (atomOwner ⟨636,by decide⟩) 5 (⟨929,34560,by decide,by decide⟩ : ℚ) (⟨11,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes5) n636_0_0v (fun _ => activeSpan5) n636_0_0t6
private theorem n636_0_0j7 : SpanFeatureComponent (atomOwner ⟨636,by decide⟩) 5 (⟨929,34560,by decide,by decide⟩ : ℚ) (⟨11,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n636_0_0v (by simp) n636_0_0t7
private theorem n636_0_0j8 : SpanFeatureComponent (atomOwner ⟨636,by decide⟩) 5 (⟨929,34560,by decide,by decide⟩ : ℚ) (⟨11,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n636_0_0v (by simp) n636_0_0t8
private theorem n636_0_0j9 : SpanFeatureComponent (atomOwner ⟨636,by decide⟩) 5 (⟨929,34560,by decide,by decide⟩ : ℚ) (⟨11,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n636_0_0v (by simp) n636_0_0t9
private theorem n636_0_0j4 : SpanFeatureComponent (atomOwner ⟨636,by decide⟩) 5 (⟨929,34560,by decide,by decide⟩ : ℚ) (⟨11,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion12.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue636_valid endpointValue637_valid endpointPass636_4
private theorem n636_0_0j10 : SpanFeatureComponent (atomOwner ⟨636,by decide⟩) 5 (⟨929,34560,by decide,by decide⟩ : ℚ) (⟨11,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion233.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue636_valid endpointValue637_valid endpointPass636_10
theorem atomReplay636 : Numerics.SpanFeatureBounds (atomOwner ⟨636,by decide⟩) (atomSpan ⟨636,by decide⟩) (atomLeft ⟨636,by decide⟩) (atomRight ⟨636,by decide⟩) := by
  have hs : atomSpan ⟨636,by decide⟩ = 5 := by decide +kernel
  have hl : atomLeft ⟨636,by decide⟩ = (⟨929,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨636,by decide⟩ = (⟨11,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n636_0_0j0
  · exact n636_0_0j1
  · exact n636_0_0j2
  · exact n636_0_0j3
  · exact n636_0_0j4
  · exact n636_0_0j5
  · exact n636_0_0j6
  · exact n636_0_0j7
  · exact n636_0_0j8
  · exact n636_0_0j9
  · exact n636_0_0j10
private theorem n637_0_0j0 : SpanFeatureComponent (atomOwner ⟨637,by decide⟩) 5 (⟨11,400,by decide,by decide⟩ : ℚ) (⟨4859,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n637_0_0v (by simp) n637_0_0t0
private theorem n637_0_0j1 : SpanFeatureComponent (atomOwner ⟨637,by decide⟩) 5 (⟨11,400,by decide,by decide⟩ : ℚ) (⟨4859,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n637_0_0v (by simp) n637_0_0t1
private theorem n637_0_0j2 : SpanFeatureComponent (atomOwner ⟨637,by decide⟩) 5 (⟨11,400,by decide,by decide⟩ : ℚ) (⟨4859,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n637_0_0v (by simp) n637_0_0t2
private theorem n637_0_0j3 : SpanFeatureComponent (atomOwner ⟨637,by decide⟩) 5 (⟨11,400,by decide,by decide⟩ : ℚ) (⟨4859,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n637_0_0v (by simp) n637_0_0t3
private theorem n637_0_0j5 : SpanFeatureComponent (atomOwner ⟨637,by decide⟩) 5 (⟨11,400,by decide,by decide⟩ : ℚ) (⟨4859,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n637_0_0v (by simp) n637_0_0t5
private theorem n637_0_0j6 : SpanFeatureComponent (atomOwner ⟨637,by decide⟩) 5 (⟨11,400,by decide,by decide⟩ : ℚ) (⟨4859,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes5) n637_0_0v (fun _ => activeSpan5) n637_0_0t6
private theorem n637_0_0j7 : SpanFeatureComponent (atomOwner ⟨637,by decide⟩) 5 (⟨11,400,by decide,by decide⟩ : ℚ) (⟨4859,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n637_0_0v (by simp) n637_0_0t7
private theorem n637_0_0j8 : SpanFeatureComponent (atomOwner ⟨637,by decide⟩) 5 (⟨11,400,by decide,by decide⟩ : ℚ) (⟨4859,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n637_0_0v (by simp) n637_0_0t8
private theorem n637_0_0j9 : SpanFeatureComponent (atomOwner ⟨637,by decide⟩) 5 (⟨11,400,by decide,by decide⟩ : ℚ) (⟨4859,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n637_0_0v (by simp) n637_0_0t9
private theorem n637_0_0j4 : SpanFeatureComponent (atomOwner ⟨637,by decide⟩) 5 (⟨11,400,by decide,by decide⟩ : ℚ) (⟨4859,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion12.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue637_valid endpointValue638_valid endpointPass637_4
private theorem n637_0_0j10 : SpanFeatureComponent (atomOwner ⟨637,by decide⟩) 5 (⟨11,400,by decide,by decide⟩ : ℚ) (⟨4859,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion233.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue637_valid endpointValue638_valid endpointPass637_10
theorem atomReplay637 : Numerics.SpanFeatureBounds (atomOwner ⟨637,by decide⟩) (atomSpan ⟨637,by decide⟩) (atomLeft ⟨637,by decide⟩) (atomRight ⟨637,by decide⟩) := by
  have hs : atomSpan ⟨637,by decide⟩ = 5 := by decide +kernel
  have hl : atomLeft ⟨637,by decide⟩ = (⟨11,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨637,by decide⟩ = (⟨4859,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n637_0_0j0
  · exact n637_0_0j1
  · exact n637_0_0j2
  · exact n637_0_0j3
  · exact n637_0_0j4
  · exact n637_0_0j5
  · exact n637_0_0j6
  · exact n637_0_0j7
  · exact n637_0_0j8
  · exact n637_0_0j9
  · exact n637_0_0j10
private theorem n638_0_0j0 : SpanFeatureComponent (atomOwner ⟨638,by decide⟩) 5 (⟨4859,172800,by decide,by decide⟩ : ℚ) (⟨31,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n638_0_0v (by simp) n638_0_0t0
private theorem n638_0_0j1 : SpanFeatureComponent (atomOwner ⟨638,by decide⟩) 5 (⟨4859,172800,by decide,by decide⟩ : ℚ) (⟨31,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n638_0_0v (by simp) n638_0_0t1
private theorem n638_0_0j2 : SpanFeatureComponent (atomOwner ⟨638,by decide⟩) 5 (⟨4859,172800,by decide,by decide⟩ : ℚ) (⟨31,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n638_0_0v (by simp) n638_0_0t2
private theorem n638_0_0j3 : SpanFeatureComponent (atomOwner ⟨638,by decide⟩) 5 (⟨4859,172800,by decide,by decide⟩ : ℚ) (⟨31,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n638_0_0v (by simp) n638_0_0t3
private theorem n638_0_0j5 : SpanFeatureComponent (atomOwner ⟨638,by decide⟩) 5 (⟨4859,172800,by decide,by decide⟩ : ℚ) (⟨31,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n638_0_0v (by simp) n638_0_0t5
private theorem n638_0_0j6 : SpanFeatureComponent (atomOwner ⟨638,by decide⟩) 5 (⟨4859,172800,by decide,by decide⟩ : ℚ) (⟨31,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes5) n638_0_0v (fun _ => activeSpan5) n638_0_0t6
private theorem n638_0_0j7 : SpanFeatureComponent (atomOwner ⟨638,by decide⟩) 5 (⟨4859,172800,by decide,by decide⟩ : ℚ) (⟨31,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n638_0_0v (by simp) n638_0_0t7
private theorem n638_0_0j8 : SpanFeatureComponent (atomOwner ⟨638,by decide⟩) 5 (⟨4859,172800,by decide,by decide⟩ : ℚ) (⟨31,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n638_0_0v (by simp) n638_0_0t8
private theorem n638_0_0j9 : SpanFeatureComponent (atomOwner ⟨638,by decide⟩) 5 (⟨4859,172800,by decide,by decide⟩ : ℚ) (⟨31,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n638_0_0v (by simp) n638_0_0t9
private theorem n638_0_0j4 : SpanFeatureComponent (atomOwner ⟨638,by decide⟩) 5 (⟨4859,172800,by decide,by decide⟩ : ℚ) (⟨31,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion12.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue638_valid endpointValue639_valid endpointPass638_4
private theorem n638_0_0j10 : SpanFeatureComponent (atomOwner ⟨638,by decide⟩) 5 (⟨4859,172800,by decide,by decide⟩ : ℚ) (⟨31,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion233.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue638_valid endpointValue639_valid endpointPass638_10
theorem atomReplay638 : Numerics.SpanFeatureBounds (atomOwner ⟨638,by decide⟩) (atomSpan ⟨638,by decide⟩) (atomLeft ⟨638,by decide⟩) (atomRight ⟨638,by decide⟩) := by
  have hs : atomSpan ⟨638,by decide⟩ = 5 := by decide +kernel
  have hl : atomLeft ⟨638,by decide⟩ = (⟨4859,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨638,by decide⟩ = (⟨31,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n638_0_0j0
  · exact n638_0_0j1
  · exact n638_0_0j2
  · exact n638_0_0j3
  · exact n638_0_0j4
  · exact n638_0_0j5
  · exact n638_0_0j6
  · exact n638_0_0j7
  · exact n638_0_0j8
  · exact n638_0_0j9
  · exact n638_0_0j10
private theorem n639_0_0j0 : SpanFeatureComponent (atomOwner ⟨639,by decide⟩) 5 (⟨31,1080,by decide,by decide⟩ : ℚ) (⟨187,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n639_0_0v (by simp) n639_0_0t0
private theorem n639_0_0j1 : SpanFeatureComponent (atomOwner ⟨639,by decide⟩) 5 (⟨31,1080,by decide,by decide⟩ : ℚ) (⟨187,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n639_0_0v (by simp) n639_0_0t1
private theorem n639_0_0j2 : SpanFeatureComponent (atomOwner ⟨639,by decide⟩) 5 (⟨31,1080,by decide,by decide⟩ : ℚ) (⟨187,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n639_0_0v (by simp) n639_0_0t2
private theorem n639_0_0j3 : SpanFeatureComponent (atomOwner ⟨639,by decide⟩) 5 (⟨31,1080,by decide,by decide⟩ : ℚ) (⟨187,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n639_0_0v (by simp) n639_0_0t3
private theorem n639_0_0j5 : SpanFeatureComponent (atomOwner ⟨639,by decide⟩) 5 (⟨31,1080,by decide,by decide⟩ : ℚ) (⟨187,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n639_0_0v (by simp) n639_0_0t5
private theorem n639_0_0j6 : SpanFeatureComponent (atomOwner ⟨639,by decide⟩) 5 (⟨31,1080,by decide,by decide⟩ : ℚ) (⟨187,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes5) n639_0_0v (fun _ => activeSpan5) n639_0_0t6
private theorem n639_0_0j7 : SpanFeatureComponent (atomOwner ⟨639,by decide⟩) 5 (⟨31,1080,by decide,by decide⟩ : ℚ) (⟨187,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n639_0_0v (by simp) n639_0_0t7
private theorem n639_0_0j8 : SpanFeatureComponent (atomOwner ⟨639,by decide⟩) 5 (⟨31,1080,by decide,by decide⟩ : ℚ) (⟨187,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n639_0_0v (by simp) n639_0_0t8
private theorem n639_0_0j9 : SpanFeatureComponent (atomOwner ⟨639,by decide⟩) 5 (⟨31,1080,by decide,by decide⟩ : ℚ) (⟨187,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n639_0_0v (by simp) n639_0_0t9
private theorem n639_0_0j4 : SpanFeatureComponent (atomOwner ⟨639,by decide⟩) 5 (⟨31,1080,by decide,by decide⟩ : ℚ) (⟨187,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion12.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue639_valid endpointValue640_valid endpointPass639_4
private theorem n639_0_0j10 : SpanFeatureComponent (atomOwner ⟨639,by decide⟩) 5 (⟨31,1080,by decide,by decide⟩ : ℚ) (⟨187,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion233.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue639_valid endpointValue640_valid endpointPass639_10
theorem atomReplay639 : Numerics.SpanFeatureBounds (atomOwner ⟨639,by decide⟩) (atomSpan ⟨639,by decide⟩) (atomLeft ⟨639,by decide⟩) (atomRight ⟨639,by decide⟩) := by
  have hs : atomSpan ⟨639,by decide⟩ = 5 := by decide +kernel
  have hl : atomLeft ⟨639,by decide⟩ = (⟨31,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨639,by decide⟩ = (⟨187,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n639_0_0j0
  · exact n639_0_0j1
  · exact n639_0_0j2
  · exact n639_0_0j3
  · exact n639_0_0j4
  · exact n639_0_0j5
  · exact n639_0_0j6
  · exact n639_0_0j7
  · exact n639_0_0j8
  · exact n639_0_0j9
  · exact n639_0_0j10

theorem replayPart19 : CoversIndices AtomReplayed 608 640 := by
  refine coversIndices_of_fin (P := AtomReplayed) 608 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay608
  · intro h
    exact atomReplay609
  · intro h
    exact atomReplay610
  · intro h
    exact atomReplay611
  · intro h
    exact atomReplay612
  · intro h
    exact atomReplay613
  · intro h
    exact atomReplay614
  · intro h
    exact atomReplay615
  · intro h
    exact atomReplay616
  · intro h
    exact atomReplay617
  · intro h
    exact atomReplay618
  · intro h
    exact atomReplay619
  · intro h
    exact atomReplay620
  · intro h
    exact atomReplay621
  · intro h
    exact atomReplay622
  · intro h
    exact atomReplay623
  · intro h
    exact atomReplay624
  · intro h
    exact atomReplay625
  · intro h
    exact atomReplay626
  · intro h
    exact atomReplay627
  · intro h
    exact atomReplay628
  · intro h
    exact atomReplay629
  · intro h
    exact atomReplay630
  · intro h
    exact atomReplay631
  · intro h
    exact atomReplay632
  · intro h
    exact atomReplay633
  · intro h
    exact atomReplay634
  · intro h
    exact atomReplay635
  · intro h
    exact atomReplay636
  · intro h
    exact atomReplay637
  · intro h
    exact atomReplay638
  · intro h
    exact atomReplay639
end Frankl.CertificateFeature
