import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part029
import Frankl.CertificateFeatureReplay.Part027
import Frankl.CertificateActiveSets.Part019
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part010
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n928_0_0j0 : SpanFeatureComponent (atomOwner ⟨928,by decide⟩) 79 (⟨10457963,26214400,by decide,by decide⟩ : ℚ) (⟨551539,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n928_0_0v (by simp) n928_0_0t0
private theorem n928_0_0j1 : SpanFeatureComponent (atomOwner ⟨928,by decide⟩) 79 (⟨10457963,26214400,by decide,by decide⟩ : ℚ) (⟨551539,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n928_0_0v (by simp) n928_0_0t1
private theorem n928_0_0j2 : SpanFeatureComponent (atomOwner ⟨928,by decide⟩) 79 (⟨10457963,26214400,by decide,by decide⟩ : ℚ) (⟨551539,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n928_0_0v (by simp) n928_0_0t2
private theorem n928_0_0j3 : SpanFeatureComponent (atomOwner ⟨928,by decide⟩) 79 (⟨10457963,26214400,by decide,by decide⟩ : ℚ) (⟨551539,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n928_0_0v (by simp) n928_0_0t3
private theorem n928_0_0j5 : SpanFeatureComponent (atomOwner ⟨928,by decide⟩) 79 (⟨10457963,26214400,by decide,by decide⟩ : ℚ) (⟨551539,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n928_0_0v (by simp) n928_0_0t5
private theorem n928_0_0j6 : SpanFeatureComponent (atomOwner ⟨928,by decide⟩) 79 (⟨10457963,26214400,by decide,by decide⟩ : ℚ) (⟨551539,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n928_0_0v (fun _ => activeSpan79) n928_0_0t6
private theorem n928_0_0j7 : SpanFeatureComponent (atomOwner ⟨928,by decide⟩) 79 (⟨10457963,26214400,by decide,by decide⟩ : ℚ) (⟨551539,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n928_0_0v (by simp) n928_0_0t7
private theorem n928_0_0j8 : SpanFeatureComponent (atomOwner ⟨928,by decide⟩) 79 (⟨10457963,26214400,by decide,by decide⟩ : ℚ) (⟨551539,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n928_0_0v (by simp) n928_0_0t8
private theorem n928_0_0j9 : SpanFeatureComponent (atomOwner ⟨928,by decide⟩) 79 (⟨10457963,26214400,by decide,by decide⟩ : ℚ) (⟨551539,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n928_0_0v (by simp) n928_0_0t9
private theorem n928_0_0j4 : SpanFeatureComponent (atomOwner ⟨928,by decide⟩) 79 (⟨10457963,26214400,by decide,by decide⟩ : ℚ) (⟨551539,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue928_valid endpointValue929_valid endpointPass928_4
private theorem n928_0_0j10 : SpanFeatureComponent (atomOwner ⟨928,by decide⟩) 79 (⟨10457963,26214400,by decide,by decide⟩ : ℚ) (⟨551539,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue928_valid endpointValue929_valid endpointPass928_10
theorem atomReplay928 : Numerics.SpanFeatureBounds (atomOwner ⟨928,by decide⟩) (atomSpan ⟨928,by decide⟩) (atomLeft ⟨928,by decide⟩) (atomRight ⟨928,by decide⟩) := by
  have hs : atomSpan ⟨928,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨928,by decide⟩ = (⟨10457963,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨928,by decide⟩ = (⟨551539,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n928_0_0j0
  · exact n928_0_0j1
  · exact n928_0_0j2
  · exact n928_0_0j3
  · exact n928_0_0j4
  · exact n928_0_0j5
  · exact n928_0_0j6
  · exact n928_0_0j7
  · exact n928_0_0j8
  · exact n928_0_0j9
  · exact n928_0_0j10
private theorem n929_0_0j0 : SpanFeatureComponent (atomOwner ⟨929,by decide⟩) 79 (⟨551539,1382400,by decide,by decide⟩ : ℚ) (⟨56482139,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n929_0_0v (by simp) n929_0_0t0
private theorem n929_0_0j1 : SpanFeatureComponent (atomOwner ⟨929,by decide⟩) 79 (⟨551539,1382400,by decide,by decide⟩ : ℚ) (⟨56482139,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n929_0_0v (by simp) n929_0_0t1
private theorem n929_0_0j2 : SpanFeatureComponent (atomOwner ⟨929,by decide⟩) 79 (⟨551539,1382400,by decide,by decide⟩ : ℚ) (⟨56482139,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n929_0_0v (by simp) n929_0_0t2
private theorem n929_0_0j3 : SpanFeatureComponent (atomOwner ⟨929,by decide⟩) 79 (⟨551539,1382400,by decide,by decide⟩ : ℚ) (⟨56482139,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n929_0_0v (by simp) n929_0_0t3
private theorem n929_0_0j5 : SpanFeatureComponent (atomOwner ⟨929,by decide⟩) 79 (⟨551539,1382400,by decide,by decide⟩ : ℚ) (⟨56482139,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n929_0_0v (by simp) n929_0_0t5
private theorem n929_0_0j6 : SpanFeatureComponent (atomOwner ⟨929,by decide⟩) 79 (⟨551539,1382400,by decide,by decide⟩ : ℚ) (⟨56482139,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n929_0_0v (fun _ => activeSpan79) n929_0_0t6
private theorem n929_0_0j7 : SpanFeatureComponent (atomOwner ⟨929,by decide⟩) 79 (⟨551539,1382400,by decide,by decide⟩ : ℚ) (⟨56482139,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n929_0_0v (by simp) n929_0_0t7
private theorem n929_0_0j8 : SpanFeatureComponent (atomOwner ⟨929,by decide⟩) 79 (⟨551539,1382400,by decide,by decide⟩ : ℚ) (⟨56482139,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n929_0_0v (by simp) n929_0_0t8
private theorem n929_0_0j9 : SpanFeatureComponent (atomOwner ⟨929,by decide⟩) 79 (⟨551539,1382400,by decide,by decide⟩ : ℚ) (⟨56482139,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n929_0_0v (by simp) n929_0_0t9
private theorem n929_0_0j4 : SpanFeatureComponent (atomOwner ⟨929,by decide⟩) 79 (⟨551539,1382400,by decide,by decide⟩ : ℚ) (⟨56482139,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue929_valid endpointValue930_valid endpointPass929_4
private theorem n929_0_0j10 : SpanFeatureComponent (atomOwner ⟨929,by decide⟩) 79 (⟨551539,1382400,by decide,by decide⟩ : ℚ) (⟨56482139,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue929_valid endpointValue930_valid endpointPass929_10
theorem atomReplay929 : Numerics.SpanFeatureBounds (atomOwner ⟨929,by decide⟩) (atomSpan ⟨929,by decide⟩) (atomLeft ⟨929,by decide⟩) (atomRight ⟨929,by decide⟩) := by
  have hs : atomSpan ⟨929,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨929,by decide⟩ = (⟨551539,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨929,by decide⟩ = (⟨56482139,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n929_0_0j0
  · exact n929_0_0j1
  · exact n929_0_0j2
  · exact n929_0_0j3
  · exact n929_0_0j4
  · exact n929_0_0j5
  · exact n929_0_0j6
  · exact n929_0_0j7
  · exact n929_0_0j8
  · exact n929_0_0j9
  · exact n929_0_0j10
private theorem n930_0_0j0 : SpanFeatureComponent (atomOwner ⟨930,by decide⟩) 79 (⟨56482139,141557760,by decide,by decide⟩ : ℚ) (⟨1307561,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n930_0_0v (by simp) n930_0_0t0
private theorem n930_0_0j1 : SpanFeatureComponent (atomOwner ⟨930,by decide⟩) 79 (⟨56482139,141557760,by decide,by decide⟩ : ℚ) (⟨1307561,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n930_0_0v (by simp) n930_0_0t1
private theorem n930_0_0j2 : SpanFeatureComponent (atomOwner ⟨930,by decide⟩) 79 (⟨56482139,141557760,by decide,by decide⟩ : ℚ) (⟨1307561,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n930_0_0v (by simp) n930_0_0t2
private theorem n930_0_0j3 : SpanFeatureComponent (atomOwner ⟨930,by decide⟩) 79 (⟨56482139,141557760,by decide,by decide⟩ : ℚ) (⟨1307561,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n930_0_0v (by simp) n930_0_0t3
private theorem n930_0_0j5 : SpanFeatureComponent (atomOwner ⟨930,by decide⟩) 79 (⟨56482139,141557760,by decide,by decide⟩ : ℚ) (⟨1307561,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n930_0_0v (by simp) n930_0_0t5
private theorem n930_0_0j6 : SpanFeatureComponent (atomOwner ⟨930,by decide⟩) 79 (⟨56482139,141557760,by decide,by decide⟩ : ℚ) (⟨1307561,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n930_0_0v (fun _ => activeSpan79) n930_0_0t6
private theorem n930_0_0j7 : SpanFeatureComponent (atomOwner ⟨930,by decide⟩) 79 (⟨56482139,141557760,by decide,by decide⟩ : ℚ) (⟨1307561,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n930_0_0v (by simp) n930_0_0t7
private theorem n930_0_0j8 : SpanFeatureComponent (atomOwner ⟨930,by decide⟩) 79 (⟨56482139,141557760,by decide,by decide⟩ : ℚ) (⟨1307561,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n930_0_0v (by simp) n930_0_0t8
private theorem n930_0_0j9 : SpanFeatureComponent (atomOwner ⟨930,by decide⟩) 79 (⟨56482139,141557760,by decide,by decide⟩ : ℚ) (⟨1307561,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n930_0_0v (by simp) n930_0_0t9
private theorem n930_0_0j4 : SpanFeatureComponent (atomOwner ⟨930,by decide⟩) 79 (⟨56482139,141557760,by decide,by decide⟩ : ℚ) (⟨1307561,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue930_valid endpointValue931_valid endpointPass930_4
private theorem n930_0_0j10 : SpanFeatureComponent (atomOwner ⟨930,by decide⟩) 79 (⟨56482139,141557760,by decide,by decide⟩ : ℚ) (⟨1307561,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue930_valid endpointValue931_valid endpointPass930_10
theorem atomReplay930 : Numerics.SpanFeatureBounds (atomOwner ⟨930,by decide⟩) (atomSpan ⟨930,by decide⟩) (atomLeft ⟨930,by decide⟩) (atomRight ⟨930,by decide⟩) := by
  have hs : atomSpan ⟨930,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨930,by decide⟩ = (⟨56482139,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨930,by decide⟩ = (⟨1307561,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n930_0_0j0
  · exact n930_0_0j1
  · exact n930_0_0j2
  · exact n930_0_0j3
  · exact n930_0_0j4
  · exact n930_0_0j5
  · exact n930_0_0j6
  · exact n930_0_0j7
  · exact n930_0_0j8
  · exact n930_0_0j9
  · exact n930_0_0j10
private theorem n931_0_0j0 : SpanFeatureComponent (atomOwner ⟨931,by decide⟩) 79 (⟨1307561,3276800,by decide,by decide⟩ : ℚ) (⟨56491081,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n931_0_0v (by simp) n931_0_0t0
private theorem n931_0_0j1 : SpanFeatureComponent (atomOwner ⟨931,by decide⟩) 79 (⟨1307561,3276800,by decide,by decide⟩ : ℚ) (⟨56491081,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n931_0_0v (by simp) n931_0_0t1
private theorem n931_0_0j2 : SpanFeatureComponent (atomOwner ⟨931,by decide⟩) 79 (⟨1307561,3276800,by decide,by decide⟩ : ℚ) (⟨56491081,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n931_0_0v (by simp) n931_0_0t2
private theorem n931_0_0j3 : SpanFeatureComponent (atomOwner ⟨931,by decide⟩) 79 (⟨1307561,3276800,by decide,by decide⟩ : ℚ) (⟨56491081,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n931_0_0v (by simp) n931_0_0t3
private theorem n931_0_0j5 : SpanFeatureComponent (atomOwner ⟨931,by decide⟩) 79 (⟨1307561,3276800,by decide,by decide⟩ : ℚ) (⟨56491081,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n931_0_0v (by simp) n931_0_0t5
private theorem n931_0_0j6 : SpanFeatureComponent (atomOwner ⟨931,by decide⟩) 79 (⟨1307561,3276800,by decide,by decide⟩ : ℚ) (⟨56491081,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n931_0_0v (fun _ => activeSpan79) n931_0_0t6
private theorem n931_0_0j7 : SpanFeatureComponent (atomOwner ⟨931,by decide⟩) 79 (⟨1307561,3276800,by decide,by decide⟩ : ℚ) (⟨56491081,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n931_0_0v (by simp) n931_0_0t7
private theorem n931_0_0j8 : SpanFeatureComponent (atomOwner ⟨931,by decide⟩) 79 (⟨1307561,3276800,by decide,by decide⟩ : ℚ) (⟨56491081,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n931_0_0v (by simp) n931_0_0t8
private theorem n931_0_0j9 : SpanFeatureComponent (atomOwner ⟨931,by decide⟩) 79 (⟨1307561,3276800,by decide,by decide⟩ : ℚ) (⟨56491081,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n931_0_0v (by simp) n931_0_0t9
private theorem n931_0_0j4 : SpanFeatureComponent (atomOwner ⟨931,by decide⟩) 79 (⟨1307561,3276800,by decide,by decide⟩ : ℚ) (⟨56491081,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue931_valid endpointValue932_valid endpointPass931_4
private theorem n931_0_0j10 : SpanFeatureComponent (atomOwner ⟨931,by decide⟩) 79 (⟨1307561,3276800,by decide,by decide⟩ : ℚ) (⟨56491081,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue931_valid endpointValue932_valid endpointPass931_10
theorem atomReplay931 : Numerics.SpanFeatureBounds (atomOwner ⟨931,by decide⟩) (atomSpan ⟨931,by decide⟩) (atomLeft ⟨931,by decide⟩) (atomRight ⟨931,by decide⟩) := by
  have hs : atomSpan ⟨931,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨931,by decide⟩ = (⟨1307561,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨931,by decide⟩ = (⟨56491081,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n931_0_0j0
  · exact n931_0_0j1
  · exact n931_0_0j2
  · exact n931_0_0j3
  · exact n931_0_0j4
  · exact n931_0_0j5
  · exact n931_0_0j6
  · exact n931_0_0j7
  · exact n931_0_0j8
  · exact n931_0_0j9
  · exact n931_0_0j10
private theorem n932_0_0j0 : SpanFeatureComponent (atomOwner ⟨932,by decide⟩) 79 (⟨56491081,141557760,by decide,by decide⟩ : ℚ) (⟨4413709,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n932_0_0v (by simp) n932_0_0t0
private theorem n932_0_0j1 : SpanFeatureComponent (atomOwner ⟨932,by decide⟩) 79 (⟨56491081,141557760,by decide,by decide⟩ : ℚ) (⟨4413709,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n932_0_0v (by simp) n932_0_0t1
private theorem n932_0_0j2 : SpanFeatureComponent (atomOwner ⟨932,by decide⟩) 79 (⟨56491081,141557760,by decide,by decide⟩ : ℚ) (⟨4413709,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n932_0_0v (by simp) n932_0_0t2
private theorem n932_0_0j3 : SpanFeatureComponent (atomOwner ⟨932,by decide⟩) 79 (⟨56491081,141557760,by decide,by decide⟩ : ℚ) (⟨4413709,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n932_0_0v (by simp) n932_0_0t3
private theorem n932_0_0j5 : SpanFeatureComponent (atomOwner ⟨932,by decide⟩) 79 (⟨56491081,141557760,by decide,by decide⟩ : ℚ) (⟨4413709,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n932_0_0v (by simp) n932_0_0t5
private theorem n932_0_0j6 : SpanFeatureComponent (atomOwner ⟨932,by decide⟩) 79 (⟨56491081,141557760,by decide,by decide⟩ : ℚ) (⟨4413709,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n932_0_0v (fun _ => activeSpan79) n932_0_0t6
private theorem n932_0_0j7 : SpanFeatureComponent (atomOwner ⟨932,by decide⟩) 79 (⟨56491081,141557760,by decide,by decide⟩ : ℚ) (⟨4413709,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n932_0_0v (by simp) n932_0_0t7
private theorem n932_0_0j8 : SpanFeatureComponent (atomOwner ⟨932,by decide⟩) 79 (⟨56491081,141557760,by decide,by decide⟩ : ℚ) (⟨4413709,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n932_0_0v (by simp) n932_0_0t8
private theorem n932_0_0j9 : SpanFeatureComponent (atomOwner ⟨932,by decide⟩) 79 (⟨56491081,141557760,by decide,by decide⟩ : ℚ) (⟨4413709,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n932_0_0v (by simp) n932_0_0t9
private theorem n932_0_0j4 : SpanFeatureComponent (atomOwner ⟨932,by decide⟩) 79 (⟨56491081,141557760,by decide,by decide⟩ : ℚ) (⟨4413709,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue932_valid endpointValue933_valid endpointPass932_4
private theorem n932_0_0j10 : SpanFeatureComponent (atomOwner ⟨932,by decide⟩) 79 (⟨56491081,141557760,by decide,by decide⟩ : ℚ) (⟨4413709,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue932_valid endpointValue933_valid endpointPass932_10
theorem atomReplay932 : Numerics.SpanFeatureBounds (atomOwner ⟨932,by decide⟩) (atomSpan ⟨932,by decide⟩) (atomLeft ⟨932,by decide⟩) (atomRight ⟨932,by decide⟩) := by
  have hs : atomSpan ⟨932,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨932,by decide⟩ = (⟨56491081,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨932,by decide⟩ = (⟨4413709,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n932_0_0j0
  · exact n932_0_0j1
  · exact n932_0_0j2
  · exact n932_0_0j3
  · exact n932_0_0j4
  · exact n932_0_0j5
  · exact n932_0_0j6
  · exact n932_0_0j7
  · exact n932_0_0j8
  · exact n932_0_0j9
  · exact n932_0_0j10
private theorem n933_0_0j0 : SpanFeatureComponent (atomOwner ⟨933,by decide⟩) 79 (⟨4413709,11059200,by decide,by decide⟩ : ℚ) (⟨10462929,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n933_0_0v (by simp) n933_0_0t0
private theorem n933_0_0j1 : SpanFeatureComponent (atomOwner ⟨933,by decide⟩) 79 (⟨4413709,11059200,by decide,by decide⟩ : ℚ) (⟨10462929,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n933_0_0v (by simp) n933_0_0t1
private theorem n933_0_0j2 : SpanFeatureComponent (atomOwner ⟨933,by decide⟩) 79 (⟨4413709,11059200,by decide,by decide⟩ : ℚ) (⟨10462929,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n933_0_0v (by simp) n933_0_0t2
private theorem n933_0_0j3 : SpanFeatureComponent (atomOwner ⟨933,by decide⟩) 79 (⟨4413709,11059200,by decide,by decide⟩ : ℚ) (⟨10462929,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n933_0_0v (by simp) n933_0_0t3
private theorem n933_0_0j5 : SpanFeatureComponent (atomOwner ⟨933,by decide⟩) 79 (⟨4413709,11059200,by decide,by decide⟩ : ℚ) (⟨10462929,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n933_0_0v (by simp) n933_0_0t5
private theorem n933_0_0j6 : SpanFeatureComponent (atomOwner ⟨933,by decide⟩) 79 (⟨4413709,11059200,by decide,by decide⟩ : ℚ) (⟨10462929,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n933_0_0v (fun _ => activeSpan79) n933_0_0t6
private theorem n933_0_0j7 : SpanFeatureComponent (atomOwner ⟨933,by decide⟩) 79 (⟨4413709,11059200,by decide,by decide⟩ : ℚ) (⟨10462929,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n933_0_0v (by simp) n933_0_0t7
private theorem n933_0_0j8 : SpanFeatureComponent (atomOwner ⟨933,by decide⟩) 79 (⟨4413709,11059200,by decide,by decide⟩ : ℚ) (⟨10462929,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n933_0_0v (by simp) n933_0_0t8
private theorem n933_0_0j9 : SpanFeatureComponent (atomOwner ⟨933,by decide⟩) 79 (⟨4413709,11059200,by decide,by decide⟩ : ℚ) (⟨10462929,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n933_0_0v (by simp) n933_0_0t9
private theorem n933_0_0j4 : SpanFeatureComponent (atomOwner ⟨933,by decide⟩) 79 (⟨4413709,11059200,by decide,by decide⟩ : ℚ) (⟨10462929,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue933_valid endpointValue934_valid endpointPass933_4
private theorem n933_0_0j10 : SpanFeatureComponent (atomOwner ⟨933,by decide⟩) 79 (⟨4413709,11059200,by decide,by decide⟩ : ℚ) (⟨10462929,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue933_valid endpointValue934_valid endpointPass933_10
theorem atomReplay933 : Numerics.SpanFeatureBounds (atomOwner ⟨933,by decide⟩) (atomSpan ⟨933,by decide⟩) (atomLeft ⟨933,by decide⟩) (atomRight ⟨933,by decide⟩) := by
  have hs : atomSpan ⟨933,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨933,by decide⟩ = (⟨4413709,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨933,by decide⟩ = (⟨10462929,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n933_0_0j0
  · exact n933_0_0j1
  · exact n933_0_0j2
  · exact n933_0_0j3
  · exact n933_0_0j4
  · exact n933_0_0j5
  · exact n933_0_0j6
  · exact n933_0_0j7
  · exact n933_0_0j8
  · exact n933_0_0j9
  · exact n933_0_0j10
private theorem n934_0_0j0 : SpanFeatureComponent (atomOwner ⟨934,by decide⟩) 79 (⟨10462929,26214400,by decide,by decide⟩ : ℚ) (⟨7063013,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n934_0_0v (by simp) n934_0_0t0
private theorem n934_0_0j1 : SpanFeatureComponent (atomOwner ⟨934,by decide⟩) 79 (⟨10462929,26214400,by decide,by decide⟩ : ℚ) (⟨7063013,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n934_0_0v (by simp) n934_0_0t1
private theorem n934_0_0j2 : SpanFeatureComponent (atomOwner ⟨934,by decide⟩) 79 (⟨10462929,26214400,by decide,by decide⟩ : ℚ) (⟨7063013,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n934_0_0v (by simp) n934_0_0t2
private theorem n934_0_0j3 : SpanFeatureComponent (atomOwner ⟨934,by decide⟩) 79 (⟨10462929,26214400,by decide,by decide⟩ : ℚ) (⟨7063013,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n934_0_0v (by simp) n934_0_0t3
private theorem n934_0_0j5 : SpanFeatureComponent (atomOwner ⟨934,by decide⟩) 79 (⟨10462929,26214400,by decide,by decide⟩ : ℚ) (⟨7063013,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n934_0_0v (by simp) n934_0_0t5
private theorem n934_0_0j6 : SpanFeatureComponent (atomOwner ⟨934,by decide⟩) 79 (⟨10462929,26214400,by decide,by decide⟩ : ℚ) (⟨7063013,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n934_0_0v (fun _ => activeSpan79) n934_0_0t6
private theorem n934_0_0j7 : SpanFeatureComponent (atomOwner ⟨934,by decide⟩) 79 (⟨10462929,26214400,by decide,by decide⟩ : ℚ) (⟨7063013,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n934_0_0v (by simp) n934_0_0t7
private theorem n934_0_0j8 : SpanFeatureComponent (atomOwner ⟨934,by decide⟩) 79 (⟨10462929,26214400,by decide,by decide⟩ : ℚ) (⟨7063013,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n934_0_0v (by simp) n934_0_0t8
private theorem n934_0_0j9 : SpanFeatureComponent (atomOwner ⟨934,by decide⟩) 79 (⟨10462929,26214400,by decide,by decide⟩ : ℚ) (⟨7063013,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n934_0_0v (by simp) n934_0_0t9
private theorem n934_0_0j4 : SpanFeatureComponent (atomOwner ⟨934,by decide⟩) 79 (⟨10462929,26214400,by decide,by decide⟩ : ℚ) (⟨7063013,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue934_valid endpointValue935_valid endpointPass934_4
private theorem n934_0_0j10 : SpanFeatureComponent (atomOwner ⟨934,by decide⟩) 79 (⟨10462929,26214400,by decide,by decide⟩ : ℚ) (⟨7063013,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue934_valid endpointValue935_valid endpointPass934_10
theorem atomReplay934 : Numerics.SpanFeatureBounds (atomOwner ⟨934,by decide⟩) (atomSpan ⟨934,by decide⟩) (atomLeft ⟨934,by decide⟩) (atomRight ⟨934,by decide⟩) := by
  have hs : atomSpan ⟨934,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨934,by decide⟩ = (⟨10462929,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨934,by decide⟩ = (⟨7063013,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n934_0_0j0
  · exact n934_0_0j1
  · exact n934_0_0j2
  · exact n934_0_0j3
  · exact n934_0_0j4
  · exact n934_0_0j5
  · exact n934_0_0j6
  · exact n934_0_0j7
  · exact n934_0_0j8
  · exact n934_0_0j9
  · exact n934_0_0j10
private theorem n935_0_0j0 : SpanFeatureComponent (atomOwner ⟨935,by decide⟩) 79 (⟨7063013,17694720,by decide,by decide⟩ : ℚ) (⟨282541681,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n935_0_0v (by simp) n935_0_0t0
private theorem n935_0_0j1 : SpanFeatureComponent (atomOwner ⟨935,by decide⟩) 79 (⟨7063013,17694720,by decide,by decide⟩ : ℚ) (⟨282541681,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n935_0_0v (by simp) n935_0_0t1
private theorem n935_0_0j2 : SpanFeatureComponent (atomOwner ⟨935,by decide⟩) 79 (⟨7063013,17694720,by decide,by decide⟩ : ℚ) (⟨282541681,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n935_0_0v (by simp) n935_0_0t2
private theorem n935_0_0j3 : SpanFeatureComponent (atomOwner ⟨935,by decide⟩) 79 (⟨7063013,17694720,by decide,by decide⟩ : ℚ) (⟨282541681,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n935_0_0v (by simp) n935_0_0t3
private theorem n935_0_0j5 : SpanFeatureComponent (atomOwner ⟨935,by decide⟩) 79 (⟨7063013,17694720,by decide,by decide⟩ : ℚ) (⟨282541681,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n935_0_0v (by simp) n935_0_0t5
private theorem n935_0_0j6 : SpanFeatureComponent (atomOwner ⟨935,by decide⟩) 79 (⟨7063013,17694720,by decide,by decide⟩ : ℚ) (⟨282541681,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n935_0_0v (fun _ => activeSpan79) n935_0_0t6
private theorem n935_0_0j7 : SpanFeatureComponent (atomOwner ⟨935,by decide⟩) 79 (⟨7063013,17694720,by decide,by decide⟩ : ℚ) (⟨282541681,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n935_0_0v (by simp) n935_0_0t7
private theorem n935_0_0j8 : SpanFeatureComponent (atomOwner ⟨935,by decide⟩) 79 (⟨7063013,17694720,by decide,by decide⟩ : ℚ) (⟨282541681,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n935_0_0v (by simp) n935_0_0t8
private theorem n935_0_0j9 : SpanFeatureComponent (atomOwner ⟨935,by decide⟩) 79 (⟨7063013,17694720,by decide,by decide⟩ : ℚ) (⟨282541681,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n935_0_0v (by simp) n935_0_0t9
private theorem n935_0_0j4 : SpanFeatureComponent (atomOwner ⟨935,by decide⟩) 79 (⟨7063013,17694720,by decide,by decide⟩ : ℚ) (⟨282541681,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue935_valid endpointValue936_valid endpointPass935_4
private theorem n935_0_0j10 : SpanFeatureComponent (atomOwner ⟨935,by decide⟩) 79 (⟨7063013,17694720,by decide,by decide⟩ : ℚ) (⟨282541681,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue935_valid endpointValue936_valid endpointPass935_10
theorem atomReplay935 : Numerics.SpanFeatureBounds (atomOwner ⟨935,by decide⟩) (atomSpan ⟨935,by decide⟩) (atomLeft ⟨935,by decide⟩) (atomRight ⟨935,by decide⟩) := by
  have hs : atomSpan ⟨935,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨935,by decide⟩ = (⟨7063013,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨935,by decide⟩ = (⟨282541681,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n935_0_0j0
  · exact n935_0_0j1
  · exact n935_0_0j2
  · exact n935_0_0j3
  · exact n935_0_0j4
  · exact n935_0_0j5
  · exact n935_0_0j6
  · exact n935_0_0j7
  · exact n935_0_0j8
  · exact n935_0_0j9
  · exact n935_0_0j10
private theorem n936_0_0j0 : SpanFeatureComponent (atomOwner ⟨936,by decide⟩) 79 (⟨282541681,707788800,by decide,by decide⟩ : ℚ) (⟨511,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n936_0_0v (by simp) n936_0_0t0
private theorem n936_0_0j1 : SpanFeatureComponent (atomOwner ⟨936,by decide⟩) 79 (⟨282541681,707788800,by decide,by decide⟩ : ℚ) (⟨511,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n936_0_0v (by simp) n936_0_0t1
private theorem n936_0_0j2 : SpanFeatureComponent (atomOwner ⟨936,by decide⟩) 79 (⟨282541681,707788800,by decide,by decide⟩ : ℚ) (⟨511,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n936_0_0v (by simp) n936_0_0t2
private theorem n936_0_0j3 : SpanFeatureComponent (atomOwner ⟨936,by decide⟩) 79 (⟨282541681,707788800,by decide,by decide⟩ : ℚ) (⟨511,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n936_0_0v (by simp) n936_0_0t3
private theorem n936_0_0j5 : SpanFeatureComponent (atomOwner ⟨936,by decide⟩) 79 (⟨282541681,707788800,by decide,by decide⟩ : ℚ) (⟨511,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n936_0_0v (by simp) n936_0_0t5
private theorem n936_0_0j6 : SpanFeatureComponent (atomOwner ⟨936,by decide⟩) 79 (⟨282541681,707788800,by decide,by decide⟩ : ℚ) (⟨511,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n936_0_0v (fun _ => activeSpan79) n936_0_0t6
private theorem n936_0_0j7 : SpanFeatureComponent (atomOwner ⟨936,by decide⟩) 79 (⟨282541681,707788800,by decide,by decide⟩ : ℚ) (⟨511,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n936_0_0v (by simp) n936_0_0t7
private theorem n936_0_0j8 : SpanFeatureComponent (atomOwner ⟨936,by decide⟩) 79 (⟨282541681,707788800,by decide,by decide⟩ : ℚ) (⟨511,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n936_0_0v (by simp) n936_0_0t8
private theorem n936_0_0j9 : SpanFeatureComponent (atomOwner ⟨936,by decide⟩) 79 (⟨282541681,707788800,by decide,by decide⟩ : ℚ) (⟨511,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n936_0_0v (by simp) n936_0_0t9
private theorem n936_0_0j4 : SpanFeatureComponent (atomOwner ⟨936,by decide⟩) 79 (⟨282541681,707788800,by decide,by decide⟩ : ℚ) (⟨511,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue936_valid endpointValue937_valid endpointPass936_4
private theorem n936_0_0j10 : SpanFeatureComponent (atomOwner ⟨936,by decide⟩) 79 (⟨282541681,707788800,by decide,by decide⟩ : ℚ) (⟨511,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue936_valid endpointValue937_valid endpointPass936_10
theorem atomReplay936 : Numerics.SpanFeatureBounds (atomOwner ⟨936,by decide⟩) (atomSpan ⟨936,by decide⟩) (atomLeft ⟨936,by decide⟩) (atomRight ⟨936,by decide⟩) := by
  have hs : atomSpan ⟨936,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨936,by decide⟩ = (⟨282541681,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨936,by decide⟩ = (⟨511,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n936_0_0j0
  · exact n936_0_0j1
  · exact n936_0_0j2
  · exact n936_0_0j3
  · exact n936_0_0j4
  · exact n936_0_0j5
  · exact n936_0_0j6
  · exact n936_0_0j7
  · exact n936_0_0j8
  · exact n936_0_0j9
  · exact n936_0_0j10
private theorem n937_0_0j0 : SpanFeatureComponent (atomOwner ⟨937,by decide⟩) 79 (⟨511,1280,by decide,by decide⟩ : ℚ) (⟨282583151,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n937_0_0v (by simp) n937_0_0t0
private theorem n937_0_0j1 : SpanFeatureComponent (atomOwner ⟨937,by decide⟩) 79 (⟨511,1280,by decide,by decide⟩ : ℚ) (⟨282583151,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n937_0_0v (by simp) n937_0_0t1
private theorem n937_0_0j2 : SpanFeatureComponent (atomOwner ⟨937,by decide⟩) 79 (⟨511,1280,by decide,by decide⟩ : ℚ) (⟨282583151,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n937_0_0v (by simp) n937_0_0t2
private theorem n937_0_0j3 : SpanFeatureComponent (atomOwner ⟨937,by decide⟩) 79 (⟨511,1280,by decide,by decide⟩ : ℚ) (⟨282583151,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n937_0_0v (by simp) n937_0_0t3
private theorem n937_0_0j5 : SpanFeatureComponent (atomOwner ⟨937,by decide⟩) 79 (⟨511,1280,by decide,by decide⟩ : ℚ) (⟨282583151,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n937_0_0v (by simp) n937_0_0t5
private theorem n937_0_0j6 : SpanFeatureComponent (atomOwner ⟨937,by decide⟩) 79 (⟨511,1280,by decide,by decide⟩ : ℚ) (⟨282583151,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n937_0_0v (fun _ => activeSpan79) n937_0_0t6
private theorem n937_0_0j7 : SpanFeatureComponent (atomOwner ⟨937,by decide⟩) 79 (⟨511,1280,by decide,by decide⟩ : ℚ) (⟨282583151,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n937_0_0v (by simp) n937_0_0t7
private theorem n937_0_0j8 : SpanFeatureComponent (atomOwner ⟨937,by decide⟩) 79 (⟨511,1280,by decide,by decide⟩ : ℚ) (⟨282583151,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n937_0_0v (by simp) n937_0_0t8
private theorem n937_0_0j9 : SpanFeatureComponent (atomOwner ⟨937,by decide⟩) 79 (⟨511,1280,by decide,by decide⟩ : ℚ) (⟨282583151,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n937_0_0v (by simp) n937_0_0t9
private theorem n937_0_0j4 : SpanFeatureComponent (atomOwner ⟨937,by decide⟩) 79 (⟨511,1280,by decide,by decide⟩ : ℚ) (⟨282583151,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue937_valid endpointValue938_valid endpointPass937_4
private theorem n937_0_0j10 : SpanFeatureComponent (atomOwner ⟨937,by decide⟩) 79 (⟨511,1280,by decide,by decide⟩ : ℚ) (⟨282583151,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue937_valid endpointValue938_valid endpointPass937_10
theorem atomReplay937 : Numerics.SpanFeatureBounds (atomOwner ⟨937,by decide⟩) (atomSpan ⟨937,by decide⟩) (atomLeft ⟨937,by decide⟩) (atomRight ⟨937,by decide⟩) := by
  have hs : atomSpan ⟨937,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨937,by decide⟩ = (⟨511,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨937,by decide⟩ = (⟨282583151,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n937_0_0j0
  · exact n937_0_0j1
  · exact n937_0_0j2
  · exact n937_0_0j3
  · exact n937_0_0j4
  · exact n937_0_0j5
  · exact n937_0_0j6
  · exact n937_0_0j7
  · exact n937_0_0j8
  · exact n937_0_0j9
  · exact n937_0_0j10
private theorem n938_0_0j0 : SpanFeatureComponent (atomOwner ⟨938,by decide⟩) 79 (⟨282583151,707788800,by decide,by decide⟩ : ℚ) (⟨35325431,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n938_0_0v (by simp) n938_0_0t0
private theorem n938_0_0j1 : SpanFeatureComponent (atomOwner ⟨938,by decide⟩) 79 (⟨282583151,707788800,by decide,by decide⟩ : ℚ) (⟨35325431,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n938_0_0v (by simp) n938_0_0t1
private theorem n938_0_0j2 : SpanFeatureComponent (atomOwner ⟨938,by decide⟩) 79 (⟨282583151,707788800,by decide,by decide⟩ : ℚ) (⟨35325431,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n938_0_0v (by simp) n938_0_0t2
private theorem n938_0_0j3 : SpanFeatureComponent (atomOwner ⟨938,by decide⟩) 79 (⟨282583151,707788800,by decide,by decide⟩ : ℚ) (⟨35325431,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n938_0_0v (by simp) n938_0_0t3
private theorem n938_0_0j5 : SpanFeatureComponent (atomOwner ⟨938,by decide⟩) 79 (⟨282583151,707788800,by decide,by decide⟩ : ℚ) (⟨35325431,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n938_0_0v (by simp) n938_0_0t5
private theorem n938_0_0j6 : SpanFeatureComponent (atomOwner ⟨938,by decide⟩) 79 (⟨282583151,707788800,by decide,by decide⟩ : ℚ) (⟨35325431,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n938_0_0v (fun _ => activeSpan79) n938_0_0t6
private theorem n938_0_0j7 : SpanFeatureComponent (atomOwner ⟨938,by decide⟩) 79 (⟨282583151,707788800,by decide,by decide⟩ : ℚ) (⟨35325431,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n938_0_0v (by simp) n938_0_0t7
private theorem n938_0_0j8 : SpanFeatureComponent (atomOwner ⟨938,by decide⟩) 79 (⟨282583151,707788800,by decide,by decide⟩ : ℚ) (⟨35325431,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n938_0_0v (by simp) n938_0_0t8
private theorem n938_0_0j9 : SpanFeatureComponent (atomOwner ⟨938,by decide⟩) 79 (⟨282583151,707788800,by decide,by decide⟩ : ℚ) (⟨35325431,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n938_0_0v (by simp) n938_0_0t9
private theorem n938_0_0j4 : SpanFeatureComponent (atomOwner ⟨938,by decide⟩) 79 (⟨282583151,707788800,by decide,by decide⟩ : ℚ) (⟨35325431,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue938_valid endpointValue939_valid endpointPass938_4
private theorem n938_0_0j10 : SpanFeatureComponent (atomOwner ⟨938,by decide⟩) 79 (⟨282583151,707788800,by decide,by decide⟩ : ℚ) (⟨35325431,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue938_valid endpointValue939_valid endpointPass938_10
theorem atomReplay938 : Numerics.SpanFeatureBounds (atomOwner ⟨938,by decide⟩) (atomSpan ⟨938,by decide⟩) (atomLeft ⟨938,by decide⟩) (atomRight ⟨938,by decide⟩) := by
  have hs : atomSpan ⟨938,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨938,by decide⟩ = (⟨282583151,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨938,by decide⟩ = (⟨35325431,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n938_0_0j0
  · exact n938_0_0j1
  · exact n938_0_0j2
  · exact n938_0_0j3
  · exact n938_0_0j4
  · exact n938_0_0j5
  · exact n938_0_0j6
  · exact n938_0_0j7
  · exact n938_0_0j8
  · exact n938_0_0j9
  · exact n938_0_0j10
private theorem n939_0_0j0 : SpanFeatureComponent (atomOwner ⟨939,by decide⟩) 79 (⟨35325431,88473600,by decide,by decide⟩ : ℚ) (⟨2093507,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n939_0_0v (by simp) n939_0_0t0
private theorem n939_0_0j1 : SpanFeatureComponent (atomOwner ⟨939,by decide⟩) 79 (⟨35325431,88473600,by decide,by decide⟩ : ℚ) (⟨2093507,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n939_0_0v (by simp) n939_0_0t1
private theorem n939_0_0j2 : SpanFeatureComponent (atomOwner ⟨939,by decide⟩) 79 (⟨35325431,88473600,by decide,by decide⟩ : ℚ) (⟨2093507,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n939_0_0v (by simp) n939_0_0t2
private theorem n939_0_0j3 : SpanFeatureComponent (atomOwner ⟨939,by decide⟩) 79 (⟨35325431,88473600,by decide,by decide⟩ : ℚ) (⟨2093507,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n939_0_0v (by simp) n939_0_0t3
private theorem n939_0_0j5 : SpanFeatureComponent (atomOwner ⟨939,by decide⟩) 79 (⟨35325431,88473600,by decide,by decide⟩ : ℚ) (⟨2093507,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n939_0_0v (by simp) n939_0_0t5
private theorem n939_0_0j6 : SpanFeatureComponent (atomOwner ⟨939,by decide⟩) 79 (⟨35325431,88473600,by decide,by decide⟩ : ℚ) (⟨2093507,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n939_0_0v (fun _ => activeSpan79) n939_0_0t6
private theorem n939_0_0j7 : SpanFeatureComponent (atomOwner ⟨939,by decide⟩) 79 (⟨35325431,88473600,by decide,by decide⟩ : ℚ) (⟨2093507,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n939_0_0v (by simp) n939_0_0t7
private theorem n939_0_0j8 : SpanFeatureComponent (atomOwner ⟨939,by decide⟩) 79 (⟨35325431,88473600,by decide,by decide⟩ : ℚ) (⟨2093507,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n939_0_0v (by simp) n939_0_0t8
private theorem n939_0_0j9 : SpanFeatureComponent (atomOwner ⟨939,by decide⟩) 79 (⟨35325431,88473600,by decide,by decide⟩ : ℚ) (⟨2093507,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n939_0_0v (by simp) n939_0_0t9
private theorem n939_0_0j4 : SpanFeatureComponent (atomOwner ⟨939,by decide⟩) 79 (⟨35325431,88473600,by decide,by decide⟩ : ℚ) (⟨2093507,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue939_valid endpointValue940_valid endpointPass939_4
private theorem n939_0_0j10 : SpanFeatureComponent (atomOwner ⟨939,by decide⟩) 79 (⟨35325431,88473600,by decide,by decide⟩ : ℚ) (⟨2093507,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue939_valid endpointValue940_valid endpointPass939_10
theorem atomReplay939 : Numerics.SpanFeatureBounds (atomOwner ⟨939,by decide⟩) (atomSpan ⟨939,by decide⟩) (atomLeft ⟨939,by decide⟩) (atomRight ⟨939,by decide⟩) := by
  have hs : atomSpan ⟨939,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨939,by decide⟩ = (⟨35325431,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨939,by decide⟩ = (⟨2093507,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n939_0_0j0
  · exact n939_0_0j1
  · exact n939_0_0j2
  · exact n939_0_0j3
  · exact n939_0_0j4
  · exact n939_0_0j5
  · exact n939_0_0j6
  · exact n939_0_0j7
  · exact n939_0_0j8
  · exact n939_0_0j9
  · exact n939_0_0j10
private theorem n940_0_0j0 : SpanFeatureComponent (atomOwner ⟨940,by decide⟩) 79 (⟨2093507,5242880,by decide,by decide⟩ : ℚ) (⟨4416299,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n940_0_0v (by simp) n940_0_0t0
private theorem n940_0_0j1 : SpanFeatureComponent (atomOwner ⟨940,by decide⟩) 79 (⟨2093507,5242880,by decide,by decide⟩ : ℚ) (⟨4416299,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n940_0_0v (by simp) n940_0_0t1
private theorem n940_0_0j2 : SpanFeatureComponent (atomOwner ⟨940,by decide⟩) 79 (⟨2093507,5242880,by decide,by decide⟩ : ℚ) (⟨4416299,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n940_0_0v (by simp) n940_0_0t2
private theorem n940_0_0j3 : SpanFeatureComponent (atomOwner ⟨940,by decide⟩) 79 (⟨2093507,5242880,by decide,by decide⟩ : ℚ) (⟨4416299,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n940_0_0v (by simp) n940_0_0t3
private theorem n940_0_0j5 : SpanFeatureComponent (atomOwner ⟨940,by decide⟩) 79 (⟨2093507,5242880,by decide,by decide⟩ : ℚ) (⟨4416299,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n940_0_0v (by simp) n940_0_0t5
private theorem n940_0_0j6 : SpanFeatureComponent (atomOwner ⟨940,by decide⟩) 79 (⟨2093507,5242880,by decide,by decide⟩ : ℚ) (⟨4416299,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n940_0_0v (fun _ => activeSpan79) n940_0_0t6
private theorem n940_0_0j7 : SpanFeatureComponent (atomOwner ⟨940,by decide⟩) 79 (⟨2093507,5242880,by decide,by decide⟩ : ℚ) (⟨4416299,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n940_0_0v (by simp) n940_0_0t7
private theorem n940_0_0j8 : SpanFeatureComponent (atomOwner ⟨940,by decide⟩) 79 (⟨2093507,5242880,by decide,by decide⟩ : ℚ) (⟨4416299,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n940_0_0v (by simp) n940_0_0t8
private theorem n940_0_0j9 : SpanFeatureComponent (atomOwner ⟨940,by decide⟩) 79 (⟨2093507,5242880,by decide,by decide⟩ : ℚ) (⟨4416299,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n940_0_0v (by simp) n940_0_0t9
private theorem n940_0_0j4 : SpanFeatureComponent (atomOwner ⟨940,by decide⟩) 79 (⟨2093507,5242880,by decide,by decide⟩ : ℚ) (⟨4416299,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue940_valid endpointValue941_valid endpointPass940_4
private theorem n940_0_0j10 : SpanFeatureComponent (atomOwner ⟨940,by decide⟩) 79 (⟨2093507,5242880,by decide,by decide⟩ : ℚ) (⟨4416299,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue940_valid endpointValue941_valid endpointPass940_10
theorem atomReplay940 : Numerics.SpanFeatureBounds (atomOwner ⟨940,by decide⟩) (atomSpan ⟨940,by decide⟩) (atomLeft ⟨940,by decide⟩) (atomRight ⟨940,by decide⟩) := by
  have hs : atomSpan ⟨940,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨940,by decide⟩ = (⟨2093507,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨940,by decide⟩ = (⟨4416299,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n940_0_0j0
  · exact n940_0_0j1
  · exact n940_0_0j2
  · exact n940_0_0j3
  · exact n940_0_0j4
  · exact n940_0_0j5
  · exact n940_0_0j6
  · exact n940_0_0j7
  · exact n940_0_0j8
  · exact n940_0_0j9
  · exact n940_0_0j10
private theorem n941_0_0j0 : SpanFeatureComponent (atomOwner ⟨941,by decide⟩) 79 (⟨4416299,11059200,by decide,by decide⟩ : ℚ) (⟨56532503,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n941_0_0v (by simp) n941_0_0t0
private theorem n941_0_0j1 : SpanFeatureComponent (atomOwner ⟨941,by decide⟩) 79 (⟨4416299,11059200,by decide,by decide⟩ : ℚ) (⟨56532503,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n941_0_0v (by simp) n941_0_0t1
private theorem n941_0_0j2 : SpanFeatureComponent (atomOwner ⟨941,by decide⟩) 79 (⟨4416299,11059200,by decide,by decide⟩ : ℚ) (⟨56532503,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n941_0_0v (by simp) n941_0_0t2
private theorem n941_0_0j3 : SpanFeatureComponent (atomOwner ⟨941,by decide⟩) 79 (⟨4416299,11059200,by decide,by decide⟩ : ℚ) (⟨56532503,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n941_0_0v (by simp) n941_0_0t3
private theorem n941_0_0j5 : SpanFeatureComponent (atomOwner ⟨941,by decide⟩) 79 (⟨4416299,11059200,by decide,by decide⟩ : ℚ) (⟨56532503,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n941_0_0v (by simp) n941_0_0t5
private theorem n941_0_0j6 : SpanFeatureComponent (atomOwner ⟨941,by decide⟩) 79 (⟨4416299,11059200,by decide,by decide⟩ : ℚ) (⟨56532503,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n941_0_0v (fun _ => activeSpan79) n941_0_0t6
private theorem n941_0_0j7 : SpanFeatureComponent (atomOwner ⟨941,by decide⟩) 79 (⟨4416299,11059200,by decide,by decide⟩ : ℚ) (⟨56532503,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n941_0_0v (by simp) n941_0_0t7
private theorem n941_0_0j8 : SpanFeatureComponent (atomOwner ⟨941,by decide⟩) 79 (⟨4416299,11059200,by decide,by decide⟩ : ℚ) (⟨56532503,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n941_0_0v (by simp) n941_0_0t8
private theorem n941_0_0j9 : SpanFeatureComponent (atomOwner ⟨941,by decide⟩) 79 (⟨4416299,11059200,by decide,by decide⟩ : ℚ) (⟨56532503,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n941_0_0v (by simp) n941_0_0t9
private theorem n941_0_0j4 : SpanFeatureComponent (atomOwner ⟨941,by decide⟩) 79 (⟨4416299,11059200,by decide,by decide⟩ : ℚ) (⟨56532503,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue941_valid endpointValue942_valid endpointPass941_4
private theorem n941_0_0j10 : SpanFeatureComponent (atomOwner ⟨941,by decide⟩) 79 (⟨4416299,11059200,by decide,by decide⟩ : ℚ) (⟨56532503,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue941_valid endpointValue942_valid endpointPass941_10
theorem atomReplay941 : Numerics.SpanFeatureBounds (atomOwner ⟨941,by decide⟩) (atomSpan ⟨941,by decide⟩) (atomLeft ⟨941,by decide⟩) (atomRight ⟨941,by decide⟩) := by
  have hs : atomSpan ⟨941,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨941,by decide⟩ = (⟨4416299,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨941,by decide⟩ = (⟨56532503,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n941_0_0j0
  · exact n941_0_0j1
  · exact n941_0_0j2
  · exact n941_0_0j3
  · exact n941_0_0j4
  · exact n941_0_0j5
  · exact n941_0_0j6
  · exact n941_0_0j7
  · exact n941_0_0j8
  · exact n941_0_0j9
  · exact n941_0_0j10
private theorem n942_0_0j0 : SpanFeatureComponent (atomOwner ⟨942,by decide⟩) 79 (⟨56532503,141557760,by decide,by decide⟩ : ℚ) (⟨1308711,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n942_0_0v (by simp) n942_0_0t0
private theorem n942_0_0j1 : SpanFeatureComponent (atomOwner ⟨942,by decide⟩) 79 (⟨56532503,141557760,by decide,by decide⟩ : ℚ) (⟨1308711,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n942_0_0v (by simp) n942_0_0t1
private theorem n942_0_0j2 : SpanFeatureComponent (atomOwner ⟨942,by decide⟩) 79 (⟨56532503,141557760,by decide,by decide⟩ : ℚ) (⟨1308711,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n942_0_0v (by simp) n942_0_0t2
private theorem n942_0_0j3 : SpanFeatureComponent (atomOwner ⟨942,by decide⟩) 79 (⟨56532503,141557760,by decide,by decide⟩ : ℚ) (⟨1308711,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n942_0_0v (by simp) n942_0_0t3
private theorem n942_0_0j5 : SpanFeatureComponent (atomOwner ⟨942,by decide⟩) 79 (⟨56532503,141557760,by decide,by decide⟩ : ℚ) (⟨1308711,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n942_0_0v (by simp) n942_0_0t5
private theorem n942_0_0j6 : SpanFeatureComponent (atomOwner ⟨942,by decide⟩) 79 (⟨56532503,141557760,by decide,by decide⟩ : ℚ) (⟨1308711,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n942_0_0v (fun _ => activeSpan79) n942_0_0t6
private theorem n942_0_0j7 : SpanFeatureComponent (atomOwner ⟨942,by decide⟩) 79 (⟨56532503,141557760,by decide,by decide⟩ : ℚ) (⟨1308711,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n942_0_0v (by simp) n942_0_0t7
private theorem n942_0_0j8 : SpanFeatureComponent (atomOwner ⟨942,by decide⟩) 79 (⟨56532503,141557760,by decide,by decide⟩ : ℚ) (⟨1308711,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n942_0_0v (by simp) n942_0_0t8
private theorem n942_0_0j9 : SpanFeatureComponent (atomOwner ⟨942,by decide⟩) 79 (⟨56532503,141557760,by decide,by decide⟩ : ℚ) (⟨1308711,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n942_0_0v (by simp) n942_0_0t9
private theorem n942_0_0j4 : SpanFeatureComponent (atomOwner ⟨942,by decide⟩) 79 (⟨56532503,141557760,by decide,by decide⟩ : ℚ) (⟨1308711,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue942_valid endpointValue943_valid endpointPass942_4
private theorem n942_0_0j10 : SpanFeatureComponent (atomOwner ⟨942,by decide⟩) 79 (⟨56532503,141557760,by decide,by decide⟩ : ℚ) (⟨1308711,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue942_valid endpointValue943_valid endpointPass942_10
theorem atomReplay942 : Numerics.SpanFeatureBounds (atomOwner ⟨942,by decide⟩) (atomSpan ⟨942,by decide⟩) (atomLeft ⟨942,by decide⟩) (atomRight ⟨942,by decide⟩) := by
  have hs : atomSpan ⟨942,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨942,by decide⟩ = (⟨56532503,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨942,by decide⟩ = (⟨1308711,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n942_0_0j0
  · exact n942_0_0j1
  · exact n942_0_0j2
  · exact n942_0_0j3
  · exact n942_0_0j4
  · exact n942_0_0j5
  · exact n942_0_0j6
  · exact n942_0_0j7
  · exact n942_0_0j8
  · exact n942_0_0j9
  · exact n942_0_0j10
private theorem n943_0_0j0 : SpanFeatureComponent (atomOwner ⟨943,by decide⟩) 79 (⟨1308711,3276800,by decide,by decide⟩ : ℚ) (⟨282700313,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n943_0_0v (by simp) n943_0_0t0
private theorem n943_0_0j1 : SpanFeatureComponent (atomOwner ⟨943,by decide⟩) 79 (⟨1308711,3276800,by decide,by decide⟩ : ℚ) (⟨282700313,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n943_0_0v (by simp) n943_0_0t1
private theorem n943_0_0j2 : SpanFeatureComponent (atomOwner ⟨943,by decide⟩) 79 (⟨1308711,3276800,by decide,by decide⟩ : ℚ) (⟨282700313,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n943_0_0v (by simp) n943_0_0t2
private theorem n943_0_0j3 : SpanFeatureComponent (atomOwner ⟨943,by decide⟩) 79 (⟨1308711,3276800,by decide,by decide⟩ : ℚ) (⟨282700313,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n943_0_0v (by simp) n943_0_0t3
private theorem n943_0_0j5 : SpanFeatureComponent (atomOwner ⟨943,by decide⟩) 79 (⟨1308711,3276800,by decide,by decide⟩ : ℚ) (⟨282700313,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n943_0_0v (by simp) n943_0_0t5
private theorem n943_0_0j6 : SpanFeatureComponent (atomOwner ⟨943,by decide⟩) 79 (⟨1308711,3276800,by decide,by decide⟩ : ℚ) (⟨282700313,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n943_0_0v (fun _ => activeSpan79) n943_0_0t6
private theorem n943_0_0j7 : SpanFeatureComponent (atomOwner ⟨943,by decide⟩) 79 (⟨1308711,3276800,by decide,by decide⟩ : ℚ) (⟨282700313,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n943_0_0v (by simp) n943_0_0t7
private theorem n943_0_0j8 : SpanFeatureComponent (atomOwner ⟨943,by decide⟩) 79 (⟨1308711,3276800,by decide,by decide⟩ : ℚ) (⟨282700313,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n943_0_0v (by simp) n943_0_0t8
private theorem n943_0_0j9 : SpanFeatureComponent (atomOwner ⟨943,by decide⟩) 79 (⟨1308711,3276800,by decide,by decide⟩ : ℚ) (⟨282700313,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n943_0_0v (by simp) n943_0_0t9
private theorem n943_0_0j4 : SpanFeatureComponent (atomOwner ⟨943,by decide⟩) 79 (⟨1308711,3276800,by decide,by decide⟩ : ℚ) (⟨282700313,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue943_valid endpointValue944_valid endpointPass943_4
private theorem n943_0_0j10 : SpanFeatureComponent (atomOwner ⟨943,by decide⟩) 79 (⟨1308711,3276800,by decide,by decide⟩ : ℚ) (⟨282700313,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue943_valid endpointValue944_valid endpointPass943_10
theorem atomReplay943 : Numerics.SpanFeatureBounds (atomOwner ⟨943,by decide⟩) (atomSpan ⟨943,by decide⟩) (atomLeft ⟨943,by decide⟩) (atomRight ⟨943,by decide⟩) := by
  have hs : atomSpan ⟨943,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨943,by decide⟩ = (⟨1308711,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨943,by decide⟩ = (⟨282700313,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n943_0_0j0
  · exact n943_0_0j1
  · exact n943_0_0j2
  · exact n943_0_0j3
  · exact n943_0_0j4
  · exact n943_0_0j5
  · exact n943_0_0j6
  · exact n943_0_0j7
  · exact n943_0_0j8
  · exact n943_0_0j9
  · exact n943_0_0j10
private theorem n944_0_0j0 : SpanFeatureComponent (atomOwner ⟨944,by decide⟩) 79 (⟨282700313,707788800,by decide,by decide⟩ : ℚ) (⟨110437,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n944_0_0v (by simp) n944_0_0t0
private theorem n944_0_0j1 : SpanFeatureComponent (atomOwner ⟨944,by decide⟩) 79 (⟨282700313,707788800,by decide,by decide⟩ : ℚ) (⟨110437,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n944_0_0v (by simp) n944_0_0t1
private theorem n944_0_0j2 : SpanFeatureComponent (atomOwner ⟨944,by decide⟩) 79 (⟨282700313,707788800,by decide,by decide⟩ : ℚ) (⟨110437,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n944_0_0v (by simp) n944_0_0t2
private theorem n944_0_0j3 : SpanFeatureComponent (atomOwner ⟨944,by decide⟩) 79 (⟨282700313,707788800,by decide,by decide⟩ : ℚ) (⟨110437,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n944_0_0v (by simp) n944_0_0t3
private theorem n944_0_0j5 : SpanFeatureComponent (atomOwner ⟨944,by decide⟩) 79 (⟨282700313,707788800,by decide,by decide⟩ : ℚ) (⟨110437,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n944_0_0v (by simp) n944_0_0t5
private theorem n944_0_0j6 : SpanFeatureComponent (atomOwner ⟨944,by decide⟩) 79 (⟨282700313,707788800,by decide,by decide⟩ : ℚ) (⟨110437,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n944_0_0v (fun _ => activeSpan79) n944_0_0t6
private theorem n944_0_0j7 : SpanFeatureComponent (atomOwner ⟨944,by decide⟩) 79 (⟨282700313,707788800,by decide,by decide⟩ : ℚ) (⟨110437,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n944_0_0v (by simp) n944_0_0t7
private theorem n944_0_0j8 : SpanFeatureComponent (atomOwner ⟨944,by decide⟩) 79 (⟨282700313,707788800,by decide,by decide⟩ : ℚ) (⟨110437,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n944_0_0v (by simp) n944_0_0t8
private theorem n944_0_0j9 : SpanFeatureComponent (atomOwner ⟨944,by decide⟩) 79 (⟨282700313,707788800,by decide,by decide⟩ : ℚ) (⟨110437,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n944_0_0v (by simp) n944_0_0t9
private theorem n944_0_0j4 : SpanFeatureComponent (atomOwner ⟨944,by decide⟩) 79 (⟨282700313,707788800,by decide,by decide⟩ : ℚ) (⟨110437,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue944_valid endpointValue945_valid endpointPass944_4
private theorem n944_0_0j10 : SpanFeatureComponent (atomOwner ⟨944,by decide⟩) 79 (⟨282700313,707788800,by decide,by decide⟩ : ℚ) (⟨110437,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue944_valid endpointValue945_valid endpointPass944_10
theorem atomReplay944 : Numerics.SpanFeatureBounds (atomOwner ⟨944,by decide⟩) (atomSpan ⟨944,by decide⟩) (atomLeft ⟨944,by decide⟩) (atomRight ⟨944,by decide⟩) := by
  have hs : atomSpan ⟨944,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨944,by decide⟩ = (⟨282700313,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨944,by decide⟩ = (⟨110437,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n944_0_0j0
  · exact n944_0_0j1
  · exact n944_0_0j2
  · exact n944_0_0j3
  · exact n944_0_0j4
  · exact n944_0_0j5
  · exact n944_0_0j6
  · exact n944_0_0j7
  · exact n944_0_0j8
  · exact n944_0_0j9
  · exact n944_0_0j10
private theorem n945_0_0j0 : SpanFeatureComponent (atomOwner ⟨945,by decide⟩) 79 (⟨110437,276480,by decide,by decide⟩ : ℚ) (⟨10471733,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n945_0_0v (by simp) n945_0_0t0
private theorem n945_0_0j1 : SpanFeatureComponent (atomOwner ⟨945,by decide⟩) 79 (⟨110437,276480,by decide,by decide⟩ : ℚ) (⟨10471733,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n945_0_0v (by simp) n945_0_0t1
private theorem n945_0_0j2 : SpanFeatureComponent (atomOwner ⟨945,by decide⟩) 79 (⟨110437,276480,by decide,by decide⟩ : ℚ) (⟨10471733,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n945_0_0v (by simp) n945_0_0t2
private theorem n945_0_0j3 : SpanFeatureComponent (atomOwner ⟨945,by decide⟩) 79 (⟨110437,276480,by decide,by decide⟩ : ℚ) (⟨10471733,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n945_0_0v (by simp) n945_0_0t3
private theorem n945_0_0j5 : SpanFeatureComponent (atomOwner ⟨945,by decide⟩) 79 (⟨110437,276480,by decide,by decide⟩ : ℚ) (⟨10471733,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n945_0_0v (by simp) n945_0_0t5
private theorem n945_0_0j6 : SpanFeatureComponent (atomOwner ⟨945,by decide⟩) 79 (⟨110437,276480,by decide,by decide⟩ : ℚ) (⟨10471733,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n945_0_0v (fun _ => activeSpan79) n945_0_0t6
private theorem n945_0_0j7 : SpanFeatureComponent (atomOwner ⟨945,by decide⟩) 79 (⟨110437,276480,by decide,by decide⟩ : ℚ) (⟨10471733,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n945_0_0v (by simp) n945_0_0t7
private theorem n945_0_0j8 : SpanFeatureComponent (atomOwner ⟨945,by decide⟩) 79 (⟨110437,276480,by decide,by decide⟩ : ℚ) (⟨10471733,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n945_0_0v (by simp) n945_0_0t8
private theorem n945_0_0j9 : SpanFeatureComponent (atomOwner ⟨945,by decide⟩) 79 (⟨110437,276480,by decide,by decide⟩ : ℚ) (⟨10471733,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n945_0_0v (by simp) n945_0_0t9
private theorem n945_0_0j4 : SpanFeatureComponent (atomOwner ⟨945,by decide⟩) 79 (⟨110437,276480,by decide,by decide⟩ : ℚ) (⟨10471733,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue945_valid endpointValue946_valid endpointPass945_4
private theorem n945_0_0j10 : SpanFeatureComponent (atomOwner ⟨945,by decide⟩) 79 (⟨110437,276480,by decide,by decide⟩ : ℚ) (⟨10471733,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue945_valid endpointValue946_valid endpointPass945_10
theorem atomReplay945 : Numerics.SpanFeatureBounds (atomOwner ⟨945,by decide⟩) (atomSpan ⟨945,by decide⟩) (atomLeft ⟨945,by decide⟩) (atomRight ⟨945,by decide⟩) := by
  have hs : atomSpan ⟨945,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨945,by decide⟩ = (⟨110437,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨945,by decide⟩ = (⟨10471733,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n945_0_0j0
  · exact n945_0_0j1
  · exact n945_0_0j2
  · exact n945_0_0j3
  · exact n945_0_0j4
  · exact n945_0_0j5
  · exact n945_0_0j6
  · exact n945_0_0j7
  · exact n945_0_0j8
  · exact n945_0_0j9
  · exact n945_0_0j10
private theorem n946_0_0j0 : SpanFeatureComponent (atomOwner ⟨946,by decide⟩) 79 (⟨10471733,26214400,by decide,by decide⟩ : ℚ) (⟨7068863,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n946_0_0v (by simp) n946_0_0t0
private theorem n946_0_0j1 : SpanFeatureComponent (atomOwner ⟨946,by decide⟩) 79 (⟨10471733,26214400,by decide,by decide⟩ : ℚ) (⟨7068863,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n946_0_0v (by simp) n946_0_0t1
private theorem n946_0_0j2 : SpanFeatureComponent (atomOwner ⟨946,by decide⟩) 79 (⟨10471733,26214400,by decide,by decide⟩ : ℚ) (⟨7068863,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n946_0_0v (by simp) n946_0_0t2
private theorem n946_0_0j3 : SpanFeatureComponent (atomOwner ⟨946,by decide⟩) 79 (⟨10471733,26214400,by decide,by decide⟩ : ℚ) (⟨7068863,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n946_0_0v (by simp) n946_0_0t3
private theorem n946_0_0j5 : SpanFeatureComponent (atomOwner ⟨946,by decide⟩) 79 (⟨10471733,26214400,by decide,by decide⟩ : ℚ) (⟨7068863,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n946_0_0v (by simp) n946_0_0t5
private theorem n946_0_0j6 : SpanFeatureComponent (atomOwner ⟨946,by decide⟩) 79 (⟨10471733,26214400,by decide,by decide⟩ : ℚ) (⟨7068863,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n946_0_0v (fun _ => activeSpan79) n946_0_0t6
private theorem n946_0_0j7 : SpanFeatureComponent (atomOwner ⟨946,by decide⟩) 79 (⟨10471733,26214400,by decide,by decide⟩ : ℚ) (⟨7068863,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n946_0_0v (by simp) n946_0_0t7
private theorem n946_0_0j8 : SpanFeatureComponent (atomOwner ⟨946,by decide⟩) 79 (⟨10471733,26214400,by decide,by decide⟩ : ℚ) (⟨7068863,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n946_0_0v (by simp) n946_0_0t8
private theorem n946_0_0j9 : SpanFeatureComponent (atomOwner ⟨946,by decide⟩) 79 (⟨10471733,26214400,by decide,by decide⟩ : ℚ) (⟨7068863,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n946_0_0v (by simp) n946_0_0t9
private theorem n946_0_0j4 : SpanFeatureComponent (atomOwner ⟨946,by decide⟩) 79 (⟨10471733,26214400,by decide,by decide⟩ : ℚ) (⟨7068863,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue946_valid endpointValue947_valid endpointPass946_4
private theorem n946_0_0j10 : SpanFeatureComponent (atomOwner ⟨946,by decide⟩) 79 (⟨10471733,26214400,by decide,by decide⟩ : ℚ) (⟨7068863,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue946_valid endpointValue947_valid endpointPass946_10
theorem atomReplay946 : Numerics.SpanFeatureBounds (atomOwner ⟨946,by decide⟩) (atomSpan ⟨946,by decide⟩) (atomLeft ⟨946,by decide⟩) (atomRight ⟨946,by decide⟩) := by
  have hs : atomSpan ⟨946,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨946,by decide⟩ = (⟨10471733,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨946,by decide⟩ = (⟨7068863,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n946_0_0j0
  · exact n946_0_0j1
  · exact n946_0_0j2
  · exact n946_0_0j3
  · exact n946_0_0j4
  · exact n946_0_0j5
  · exact n946_0_0j6
  · exact n946_0_0j7
  · exact n946_0_0j8
  · exact n946_0_0j9
  · exact n946_0_0j10
private theorem n947_0_0j0 : SpanFeatureComponent (atomOwner ⟨947,by decide⟩) 79 (⟨7068863,17694720,by decide,by decide⟩ : ℚ) (⟨282771901,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n947_0_0v (by simp) n947_0_0t0
private theorem n947_0_0j1 : SpanFeatureComponent (atomOwner ⟨947,by decide⟩) 79 (⟨7068863,17694720,by decide,by decide⟩ : ℚ) (⟨282771901,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n947_0_0v (by simp) n947_0_0t1
private theorem n947_0_0j2 : SpanFeatureComponent (atomOwner ⟨947,by decide⟩) 79 (⟨7068863,17694720,by decide,by decide⟩ : ℚ) (⟨282771901,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n947_0_0v (by simp) n947_0_0t2
private theorem n947_0_0j3 : SpanFeatureComponent (atomOwner ⟨947,by decide⟩) 79 (⟨7068863,17694720,by decide,by decide⟩ : ℚ) (⟨282771901,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n947_0_0v (by simp) n947_0_0t3
private theorem n947_0_0j5 : SpanFeatureComponent (atomOwner ⟨947,by decide⟩) 79 (⟨7068863,17694720,by decide,by decide⟩ : ℚ) (⟨282771901,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n947_0_0v (by simp) n947_0_0t5
private theorem n947_0_0j6 : SpanFeatureComponent (atomOwner ⟨947,by decide⟩) 79 (⟨7068863,17694720,by decide,by decide⟩ : ℚ) (⟨282771901,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n947_0_0v (fun _ => activeSpan79) n947_0_0t6
private theorem n947_0_0j7 : SpanFeatureComponent (atomOwner ⟨947,by decide⟩) 79 (⟨7068863,17694720,by decide,by decide⟩ : ℚ) (⟨282771901,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n947_0_0v (by simp) n947_0_0t7
private theorem n947_0_0j8 : SpanFeatureComponent (atomOwner ⟨947,by decide⟩) 79 (⟨7068863,17694720,by decide,by decide⟩ : ℚ) (⟨282771901,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n947_0_0v (by simp) n947_0_0t8
private theorem n947_0_0j9 : SpanFeatureComponent (atomOwner ⟨947,by decide⟩) 79 (⟨7068863,17694720,by decide,by decide⟩ : ℚ) (⟨282771901,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n947_0_0v (by simp) n947_0_0t9
private theorem n947_0_0j4 : SpanFeatureComponent (atomOwner ⟨947,by decide⟩) 79 (⟨7068863,17694720,by decide,by decide⟩ : ℚ) (⟨282771901,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue947_valid endpointValue948_valid endpointPass947_4
private theorem n947_0_0j10 : SpanFeatureComponent (atomOwner ⟨947,by decide⟩) 79 (⟨7068863,17694720,by decide,by decide⟩ : ℚ) (⟨282771901,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue947_valid endpointValue948_valid endpointPass947_10
theorem atomReplay947 : Numerics.SpanFeatureBounds (atomOwner ⟨947,by decide⟩) (atomSpan ⟨947,by decide⟩) (atomLeft ⟨947,by decide⟩) (atomRight ⟨947,by decide⟩) := by
  have hs : atomSpan ⟨947,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨947,by decide⟩ = (⟨7068863,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨947,by decide⟩ = (⟨282771901,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n947_0_0j0
  · exact n947_0_0j1
  · exact n947_0_0j2
  · exact n947_0_0j3
  · exact n947_0_0j4
  · exact n947_0_0j5
  · exact n947_0_0j6
  · exact n947_0_0j7
  · exact n947_0_0j8
  · exact n947_0_0j9
  · exact n947_0_0j10
private theorem n948_0_0j0 : SpanFeatureComponent (atomOwner ⟨948,by decide⟩) 79 (⟨282771901,707788800,by decide,by decide⟩ : ℚ) (⟨163651,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n948_0_0v (by simp) n948_0_0t0
private theorem n948_0_0j1 : SpanFeatureComponent (atomOwner ⟨948,by decide⟩) 79 (⟨282771901,707788800,by decide,by decide⟩ : ℚ) (⟨163651,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n948_0_0v (by simp) n948_0_0t1
private theorem n948_0_0j2 : SpanFeatureComponent (atomOwner ⟨948,by decide⟩) 79 (⟨282771901,707788800,by decide,by decide⟩ : ℚ) (⟨163651,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n948_0_0v (by simp) n948_0_0t2
private theorem n948_0_0j3 : SpanFeatureComponent (atomOwner ⟨948,by decide⟩) 79 (⟨282771901,707788800,by decide,by decide⟩ : ℚ) (⟨163651,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n948_0_0v (by simp) n948_0_0t3
private theorem n948_0_0j5 : SpanFeatureComponent (atomOwner ⟨948,by decide⟩) 79 (⟨282771901,707788800,by decide,by decide⟩ : ℚ) (⟨163651,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n948_0_0v (by simp) n948_0_0t5
private theorem n948_0_0j6 : SpanFeatureComponent (atomOwner ⟨948,by decide⟩) 79 (⟨282771901,707788800,by decide,by decide⟩ : ℚ) (⟨163651,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n948_0_0v (fun _ => activeSpan79) n948_0_0t6
private theorem n948_0_0j7 : SpanFeatureComponent (atomOwner ⟨948,by decide⟩) 79 (⟨282771901,707788800,by decide,by decide⟩ : ℚ) (⟨163651,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n948_0_0v (by simp) n948_0_0t7
private theorem n948_0_0j8 : SpanFeatureComponent (atomOwner ⟨948,by decide⟩) 79 (⟨282771901,707788800,by decide,by decide⟩ : ℚ) (⟨163651,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n948_0_0v (by simp) n948_0_0t8
private theorem n948_0_0j9 : SpanFeatureComponent (atomOwner ⟨948,by decide⟩) 79 (⟨282771901,707788800,by decide,by decide⟩ : ℚ) (⟨163651,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n948_0_0v (by simp) n948_0_0t9
private theorem n948_0_0j4 : SpanFeatureComponent (atomOwner ⟨948,by decide⟩) 79 (⟨282771901,707788800,by decide,by decide⟩ : ℚ) (⟨163651,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue948_valid endpointValue949_valid endpointPass948_4
private theorem n948_0_0j10 : SpanFeatureComponent (atomOwner ⟨948,by decide⟩) 79 (⟨282771901,707788800,by decide,by decide⟩ : ℚ) (⟨163651,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue948_valid endpointValue949_valid endpointPass948_10
theorem atomReplay948 : Numerics.SpanFeatureBounds (atomOwner ⟨948,by decide⟩) (atomSpan ⟨948,by decide⟩) (atomLeft ⟨948,by decide⟩) (atomRight ⟨948,by decide⟩) := by
  have hs : atomSpan ⟨948,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨948,by decide⟩ = (⟨282771901,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨948,by decide⟩ = (⟨163651,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n948_0_0j0
  · exact n948_0_0j1
  · exact n948_0_0j2
  · exact n948_0_0j3
  · exact n948_0_0j4
  · exact n948_0_0j5
  · exact n948_0_0j6
  · exact n948_0_0j7
  · exact n948_0_0j8
  · exact n948_0_0j9
  · exact n948_0_0j10
private theorem n949_0_0j0 : SpanFeatureComponent (atomOwner ⟨949,by decide⟩) 79 (⟨163651,409600,by decide,by decide⟩ : ℚ) (⟨56561119,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n949_0_0v (by simp) n949_0_0t0
private theorem n949_0_0j1 : SpanFeatureComponent (atomOwner ⟨949,by decide⟩) 79 (⟨163651,409600,by decide,by decide⟩ : ℚ) (⟨56561119,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n949_0_0v (by simp) n949_0_0t1
private theorem n949_0_0j2 : SpanFeatureComponent (atomOwner ⟨949,by decide⟩) 79 (⟨163651,409600,by decide,by decide⟩ : ℚ) (⟨56561119,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n949_0_0v (by simp) n949_0_0t2
private theorem n949_0_0j3 : SpanFeatureComponent (atomOwner ⟨949,by decide⟩) 79 (⟨163651,409600,by decide,by decide⟩ : ℚ) (⟨56561119,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n949_0_0v (by simp) n949_0_0t3
private theorem n949_0_0j5 : SpanFeatureComponent (atomOwner ⟨949,by decide⟩) 79 (⟨163651,409600,by decide,by decide⟩ : ℚ) (⟨56561119,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n949_0_0v (by simp) n949_0_0t5
private theorem n949_0_0j6 : SpanFeatureComponent (atomOwner ⟨949,by decide⟩) 79 (⟨163651,409600,by decide,by decide⟩ : ℚ) (⟨56561119,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n949_0_0v (fun _ => activeSpan79) n949_0_0t6
private theorem n949_0_0j7 : SpanFeatureComponent (atomOwner ⟨949,by decide⟩) 79 (⟨163651,409600,by decide,by decide⟩ : ℚ) (⟨56561119,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n949_0_0v (by simp) n949_0_0t7
private theorem n949_0_0j8 : SpanFeatureComponent (atomOwner ⟨949,by decide⟩) 79 (⟨163651,409600,by decide,by decide⟩ : ℚ) (⟨56561119,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n949_0_0v (by simp) n949_0_0t8
private theorem n949_0_0j9 : SpanFeatureComponent (atomOwner ⟨949,by decide⟩) 79 (⟨163651,409600,by decide,by decide⟩ : ℚ) (⟨56561119,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n949_0_0v (by simp) n949_0_0t9
private theorem n949_0_0j4 : SpanFeatureComponent (atomOwner ⟨949,by decide⟩) 79 (⟨163651,409600,by decide,by decide⟩ : ℚ) (⟨56561119,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue949_valid endpointValue950_valid endpointPass949_4
private theorem n949_0_0j10 : SpanFeatureComponent (atomOwner ⟨949,by decide⟩) 79 (⟨163651,409600,by decide,by decide⟩ : ℚ) (⟨56561119,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue949_valid endpointValue950_valid endpointPass949_10
theorem atomReplay949 : Numerics.SpanFeatureBounds (atomOwner ⟨949,by decide⟩) (atomSpan ⟨949,by decide⟩) (atomLeft ⟨949,by decide⟩) (atomRight ⟨949,by decide⟩) := by
  have hs : atomSpan ⟨949,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨949,by decide⟩ = (⟨163651,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨949,by decide⟩ = (⟨56561119,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n949_0_0j0
  · exact n949_0_0j1
  · exact n949_0_0j2
  · exact n949_0_0j3
  · exact n949_0_0j4
  · exact n949_0_0j5
  · exact n949_0_0j6
  · exact n949_0_0j7
  · exact n949_0_0j8
  · exact n949_0_0j9
  · exact n949_0_0j10
private theorem n950_0_0j0 : SpanFeatureComponent (atomOwner ⟨950,by decide⟩) 79 (⟨56561119,141557760,by decide,by decide⟩ : ℚ) (⟨35352737,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n950_0_0v (by simp) n950_0_0t0
private theorem n950_0_0j1 : SpanFeatureComponent (atomOwner ⟨950,by decide⟩) 79 (⟨56561119,141557760,by decide,by decide⟩ : ℚ) (⟨35352737,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n950_0_0v (by simp) n950_0_0t1
private theorem n950_0_0j2 : SpanFeatureComponent (atomOwner ⟨950,by decide⟩) 79 (⟨56561119,141557760,by decide,by decide⟩ : ℚ) (⟨35352737,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n950_0_0v (by simp) n950_0_0t2
private theorem n950_0_0j3 : SpanFeatureComponent (atomOwner ⟨950,by decide⟩) 79 (⟨56561119,141557760,by decide,by decide⟩ : ℚ) (⟨35352737,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n950_0_0v (by simp) n950_0_0t3
private theorem n950_0_0j5 : SpanFeatureComponent (atomOwner ⟨950,by decide⟩) 79 (⟨56561119,141557760,by decide,by decide⟩ : ℚ) (⟨35352737,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n950_0_0v (by simp) n950_0_0t5
private theorem n950_0_0j6 : SpanFeatureComponent (atomOwner ⟨950,by decide⟩) 79 (⟨56561119,141557760,by decide,by decide⟩ : ℚ) (⟨35352737,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n950_0_0v (fun _ => activeSpan79) n950_0_0t6
private theorem n950_0_0j7 : SpanFeatureComponent (atomOwner ⟨950,by decide⟩) 79 (⟨56561119,141557760,by decide,by decide⟩ : ℚ) (⟨35352737,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n950_0_0v (by simp) n950_0_0t7
private theorem n950_0_0j8 : SpanFeatureComponent (atomOwner ⟨950,by decide⟩) 79 (⟨56561119,141557760,by decide,by decide⟩ : ℚ) (⟨35352737,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n950_0_0v (by simp) n950_0_0t8
private theorem n950_0_0j9 : SpanFeatureComponent (atomOwner ⟨950,by decide⟩) 79 (⟨56561119,141557760,by decide,by decide⟩ : ℚ) (⟨35352737,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n950_0_0v (by simp) n950_0_0t9
private theorem n950_0_0j4 : SpanFeatureComponent (atomOwner ⟨950,by decide⟩) 79 (⟨56561119,141557760,by decide,by decide⟩ : ℚ) (⟨35352737,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue950_valid endpointValue951_valid endpointPass950_4
private theorem n950_0_0j10 : SpanFeatureComponent (atomOwner ⟨950,by decide⟩) 79 (⟨56561119,141557760,by decide,by decide⟩ : ℚ) (⟨35352737,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue950_valid endpointValue951_valid endpointPass950_10
theorem atomReplay950 : Numerics.SpanFeatureBounds (atomOwner ⟨950,by decide⟩) (atomSpan ⟨950,by decide⟩) (atomLeft ⟨950,by decide⟩) (atomRight ⟨950,by decide⟩) := by
  have hs : atomSpan ⟨950,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨950,by decide⟩ = (⟨56561119,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨950,by decide⟩ = (⟨35352737,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n950_0_0j0
  · exact n950_0_0j1
  · exact n950_0_0j2
  · exact n950_0_0j3
  · exact n950_0_0j4
  · exact n950_0_0j5
  · exact n950_0_0j6
  · exact n950_0_0j7
  · exact n950_0_0j8
  · exact n950_0_0j9
  · exact n950_0_0j10
private theorem n951_0_0j0 : SpanFeatureComponent (atomOwner ⟨951,by decide⟩) 79 (⟨35352737,88473600,by decide,by decide⟩ : ℚ) (⟨419019,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n951_0_0v (by simp) n951_0_0t0
private theorem n951_0_0j1 : SpanFeatureComponent (atomOwner ⟨951,by decide⟩) 79 (⟨35352737,88473600,by decide,by decide⟩ : ℚ) (⟨419019,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n951_0_0v (by simp) n951_0_0t1
private theorem n951_0_0j2 : SpanFeatureComponent (atomOwner ⟨951,by decide⟩) 79 (⟨35352737,88473600,by decide,by decide⟩ : ℚ) (⟨419019,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n951_0_0v (by simp) n951_0_0t2
private theorem n951_0_0j3 : SpanFeatureComponent (atomOwner ⟨951,by decide⟩) 79 (⟨35352737,88473600,by decide,by decide⟩ : ℚ) (⟨419019,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n951_0_0v (by simp) n951_0_0t3
private theorem n951_0_0j5 : SpanFeatureComponent (atomOwner ⟨951,by decide⟩) 79 (⟨35352737,88473600,by decide,by decide⟩ : ℚ) (⟨419019,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n951_0_0v (by simp) n951_0_0t5
private theorem n951_0_0j6 : SpanFeatureComponent (atomOwner ⟨951,by decide⟩) 79 (⟨35352737,88473600,by decide,by decide⟩ : ℚ) (⟨419019,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n951_0_0v (fun _ => activeSpan79) n951_0_0t6
private theorem n951_0_0j7 : SpanFeatureComponent (atomOwner ⟨951,by decide⟩) 79 (⟨35352737,88473600,by decide,by decide⟩ : ℚ) (⟨419019,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n951_0_0v (by simp) n951_0_0t7
private theorem n951_0_0j8 : SpanFeatureComponent (atomOwner ⟨951,by decide⟩) 79 (⟨35352737,88473600,by decide,by decide⟩ : ℚ) (⟨419019,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n951_0_0v (by simp) n951_0_0t8
private theorem n951_0_0j9 : SpanFeatureComponent (atomOwner ⟨951,by decide⟩) 79 (⟨35352737,88473600,by decide,by decide⟩ : ℚ) (⟨419019,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n951_0_0v (by simp) n951_0_0t9
private theorem n951_0_0j4 : SpanFeatureComponent (atomOwner ⟨951,by decide⟩) 79 (⟨35352737,88473600,by decide,by decide⟩ : ℚ) (⟨419019,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue951_valid endpointValue952_valid endpointPass951_4
private theorem n951_0_0j10 : SpanFeatureComponent (atomOwner ⟨951,by decide⟩) 79 (⟨35352737,88473600,by decide,by decide⟩ : ℚ) (⟨419019,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue951_valid endpointValue952_valid endpointPass951_10
theorem atomReplay951 : Numerics.SpanFeatureBounds (atomOwner ⟨951,by decide⟩) (atomSpan ⟨951,by decide⟩) (atomLeft ⟨951,by decide⟩) (atomRight ⟨951,by decide⟩) := by
  have hs : atomSpan ⟨951,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨951,by decide⟩ = (⟨35352737,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨951,by decide⟩ = (⟨419019,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n951_0_0j0
  · exact n951_0_0j1
  · exact n951_0_0j2
  · exact n951_0_0j3
  · exact n951_0_0j4
  · exact n951_0_0j5
  · exact n951_0_0j6
  · exact n951_0_0j7
  · exact n951_0_0j8
  · exact n951_0_0j9
  · exact n951_0_0j10
private theorem n952_0_0j0 : SpanFeatureComponent (atomOwner ⟨952,by decide⟩) 79 (⟨419019,1048576,by decide,by decide⟩ : ℚ) (⟨1079,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n952_0_0v (by simp) n952_0_0t0
private theorem n952_0_0j1 : SpanFeatureComponent (atomOwner ⟨952,by decide⟩) 79 (⟨419019,1048576,by decide,by decide⟩ : ℚ) (⟨1079,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n952_0_0v (by simp) n952_0_0t1
private theorem n952_0_0j2 : SpanFeatureComponent (atomOwner ⟨952,by decide⟩) 79 (⟨419019,1048576,by decide,by decide⟩ : ℚ) (⟨1079,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n952_0_0v (by simp) n952_0_0t2
private theorem n952_0_0j3 : SpanFeatureComponent (atomOwner ⟨952,by decide⟩) 79 (⟨419019,1048576,by decide,by decide⟩ : ℚ) (⟨1079,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n952_0_0v (by simp) n952_0_0t3
private theorem n952_0_0j5 : SpanFeatureComponent (atomOwner ⟨952,by decide⟩) 79 (⟨419019,1048576,by decide,by decide⟩ : ℚ) (⟨1079,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n952_0_0v (by simp) n952_0_0t5
private theorem n952_0_0j6 : SpanFeatureComponent (atomOwner ⟨952,by decide⟩) 79 (⟨419019,1048576,by decide,by decide⟩ : ℚ) (⟨1079,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n952_0_0v (fun _ => activeSpan79) n952_0_0t6
private theorem n952_0_0j7 : SpanFeatureComponent (atomOwner ⟨952,by decide⟩) 79 (⟨419019,1048576,by decide,by decide⟩ : ℚ) (⟨1079,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n952_0_0v (by simp) n952_0_0t7
private theorem n952_0_0j8 : SpanFeatureComponent (atomOwner ⟨952,by decide⟩) 79 (⟨419019,1048576,by decide,by decide⟩ : ℚ) (⟨1079,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n952_0_0v (by simp) n952_0_0t8
private theorem n952_0_0j9 : SpanFeatureComponent (atomOwner ⟨952,by decide⟩) 79 (⟨419019,1048576,by decide,by decide⟩ : ℚ) (⟨1079,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n952_0_0v (by simp) n952_0_0t9
private theorem n952_0_0j4 : SpanFeatureComponent (atomOwner ⟨952,by decide⟩) 79 (⟨419019,1048576,by decide,by decide⟩ : ℚ) (⟨1079,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue952_valid endpointValue953_valid endpointPass952_4
private theorem n952_0_0j10 : SpanFeatureComponent (atomOwner ⟨952,by decide⟩) 79 (⟨419019,1048576,by decide,by decide⟩ : ℚ) (⟨1079,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue952_valid endpointValue953_valid endpointPass952_10
theorem atomReplay952 : Numerics.SpanFeatureBounds (atomOwner ⟨952,by decide⟩) (atomSpan ⟨952,by decide⟩) (atomLeft ⟨952,by decide⟩) (atomRight ⟨952,by decide⟩) := by
  have hs : atomSpan ⟨952,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨952,by decide⟩ = (⟨419019,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨952,by decide⟩ = (⟨1079,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n952_0_0j0
  · exact n952_0_0j1
  · exact n952_0_0j2
  · exact n952_0_0j3
  · exact n952_0_0j4
  · exact n952_0_0j5
  · exact n952_0_0j6
  · exact n952_0_0j7
  · exact n952_0_0j8
  · exact n952_0_0j9
  · exact n952_0_0j10
private theorem n953_0_0j0 : SpanFeatureComponent (atomOwner ⟨953,by decide⟩) 79 (⟨1079,2700,by decide,by decide⟩ : ℚ) (⟨83810669,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n953_0_0v (by simp) n953_0_0t0
private theorem n953_0_0j1 : SpanFeatureComponent (atomOwner ⟨953,by decide⟩) 79 (⟨1079,2700,by decide,by decide⟩ : ℚ) (⟨83810669,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n953_0_0v (by simp) n953_0_0t1
private theorem n953_0_0j2 : SpanFeatureComponent (atomOwner ⟨953,by decide⟩) 79 (⟨1079,2700,by decide,by decide⟩ : ℚ) (⟨83810669,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n953_0_0v (by simp) n953_0_0t2
private theorem n953_0_0j3 : SpanFeatureComponent (atomOwner ⟨953,by decide⟩) 79 (⟨1079,2700,by decide,by decide⟩ : ℚ) (⟨83810669,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n953_0_0v (by simp) n953_0_0t3
private theorem n953_0_0j5 : SpanFeatureComponent (atomOwner ⟨953,by decide⟩) 79 (⟨1079,2700,by decide,by decide⟩ : ℚ) (⟨83810669,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n953_0_0v (by simp) n953_0_0t5
private theorem n953_0_0j6 : SpanFeatureComponent (atomOwner ⟨953,by decide⟩) 79 (⟨1079,2700,by decide,by decide⟩ : ℚ) (⟨83810669,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n953_0_0v (fun _ => activeSpan79) n953_0_0t6
private theorem n953_0_0j7 : SpanFeatureComponent (atomOwner ⟨953,by decide⟩) 79 (⟨1079,2700,by decide,by decide⟩ : ℚ) (⟨83810669,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n953_0_0v (by simp) n953_0_0t7
private theorem n953_0_0j8 : SpanFeatureComponent (atomOwner ⟨953,by decide⟩) 79 (⟨1079,2700,by decide,by decide⟩ : ℚ) (⟨83810669,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n953_0_0v (by simp) n953_0_0t8
private theorem n953_0_0j9 : SpanFeatureComponent (atomOwner ⟨953,by decide⟩) 79 (⟨1079,2700,by decide,by decide⟩ : ℚ) (⟨83810669,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n953_0_0v (by simp) n953_0_0t9
private theorem n953_0_0j4 : SpanFeatureComponent (atomOwner ⟨953,by decide⟩) 79 (⟨1079,2700,by decide,by decide⟩ : ℚ) (⟨83810669,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue953_valid endpointValue954_valid endpointPass953_4
private theorem n953_0_0j10 : SpanFeatureComponent (atomOwner ⟨953,by decide⟩) 79 (⟨1079,2700,by decide,by decide⟩ : ℚ) (⟨83810669,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue953_valid endpointValue954_valid endpointPass953_10
theorem atomReplay953 : Numerics.SpanFeatureBounds (atomOwner ⟨953,by decide⟩) (atomSpan ⟨953,by decide⟩) (atomLeft ⟨953,by decide⟩) (atomRight ⟨953,by decide⟩) := by
  have hs : atomSpan ⟨953,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨953,by decide⟩ = (⟨1079,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨953,by decide⟩ = (⟨83810669,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n953_0_0j0
  · exact n953_0_0j1
  · exact n953_0_0j2
  · exact n953_0_0j3
  · exact n953_0_0j4
  · exact n953_0_0j5
  · exact n953_0_0j6
  · exact n953_0_0j7
  · exact n953_0_0j8
  · exact n953_0_0j9
  · exact n953_0_0j10
private theorem n954_0_0j0 : SpanFeatureComponent (atomOwner ⟨954,by decide⟩) 79 (⟨83810669,209715200,by decide,by decide⟩ : ℚ) (⟨282868543,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n954_0_0v (by simp) n954_0_0t0
private theorem n954_0_0j1 : SpanFeatureComponent (atomOwner ⟨954,by decide⟩) 79 (⟨83810669,209715200,by decide,by decide⟩ : ℚ) (⟨282868543,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n954_0_0v (by simp) n954_0_0t1
private theorem n954_0_0j2 : SpanFeatureComponent (atomOwner ⟨954,by decide⟩) 79 (⟨83810669,209715200,by decide,by decide⟩ : ℚ) (⟨282868543,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n954_0_0v (by simp) n954_0_0t2
private theorem n954_0_0j3 : SpanFeatureComponent (atomOwner ⟨954,by decide⟩) 79 (⟨83810669,209715200,by decide,by decide⟩ : ℚ) (⟨282868543,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n954_0_0v (by simp) n954_0_0t3
private theorem n954_0_0j5 : SpanFeatureComponent (atomOwner ⟨954,by decide⟩) 79 (⟨83810669,209715200,by decide,by decide⟩ : ℚ) (⟨282868543,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n954_0_0v (by simp) n954_0_0t5
private theorem n954_0_0j6 : SpanFeatureComponent (atomOwner ⟨954,by decide⟩) 79 (⟨83810669,209715200,by decide,by decide⟩ : ℚ) (⟨282868543,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n954_0_0v (fun _ => activeSpan79) n954_0_0t6
private theorem n954_0_0j7 : SpanFeatureComponent (atomOwner ⟨954,by decide⟩) 79 (⟨83810669,209715200,by decide,by decide⟩ : ℚ) (⟨282868543,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n954_0_0v (by simp) n954_0_0t7
private theorem n954_0_0j8 : SpanFeatureComponent (atomOwner ⟨954,by decide⟩) 79 (⟨83810669,209715200,by decide,by decide⟩ : ℚ) (⟨282868543,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n954_0_0v (by simp) n954_0_0t8
private theorem n954_0_0j9 : SpanFeatureComponent (atomOwner ⟨954,by decide⟩) 79 (⟨83810669,209715200,by decide,by decide⟩ : ℚ) (⟨282868543,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n954_0_0v (by simp) n954_0_0t9
private theorem n954_0_0j4 : SpanFeatureComponent (atomOwner ⟨954,by decide⟩) 79 (⟨83810669,209715200,by decide,by decide⟩ : ℚ) (⟨282868543,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue954_valid endpointValue955_valid endpointPass954_4
private theorem n954_0_0j10 : SpanFeatureComponent (atomOwner ⟨954,by decide⟩) 79 (⟨83810669,209715200,by decide,by decide⟩ : ℚ) (⟨282868543,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue954_valid endpointValue955_valid endpointPass954_10
theorem atomReplay954 : Numerics.SpanFeatureBounds (atomOwner ⟨954,by decide⟩) (atomSpan ⟨954,by decide⟩) (atomLeft ⟨954,by decide⟩) (atomRight ⟨954,by decide⟩) := by
  have hs : atomSpan ⟨954,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨954,by decide⟩ = (⟨83810669,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨954,by decide⟩ = (⟨282868543,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n954_0_0j0
  · exact n954_0_0j1
  · exact n954_0_0j2
  · exact n954_0_0j3
  · exact n954_0_0j4
  · exact n954_0_0j5
  · exact n954_0_0j6
  · exact n954_0_0j7
  · exact n954_0_0j8
  · exact n954_0_0j9
  · exact n954_0_0j10
private theorem n955_0_0j0 : SpanFeatureComponent (atomOwner ⟨955,by decide⟩) 79 (⟨282868543,707788800,by decide,by decide⟩ : ℚ) (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n955_0_0v (by simp) n955_0_0t0
private theorem n955_0_0j1 : SpanFeatureComponent (atomOwner ⟨955,by decide⟩) 79 (⟨282868543,707788800,by decide,by decide⟩ : ℚ) (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n955_0_0v (by simp) n955_0_0t1
private theorem n955_0_0j2 : SpanFeatureComponent (atomOwner ⟨955,by decide⟩) 79 (⟨282868543,707788800,by decide,by decide⟩ : ℚ) (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n955_0_0v (by simp) n955_0_0t2
private theorem n955_0_0j3 : SpanFeatureComponent (atomOwner ⟨955,by decide⟩) 79 (⟨282868543,707788800,by decide,by decide⟩ : ℚ) (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n955_0_0v (by simp) n955_0_0t3
private theorem n955_0_0j5 : SpanFeatureComponent (atomOwner ⟨955,by decide⟩) 79 (⟨282868543,707788800,by decide,by decide⟩ : ℚ) (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n955_0_0v (by simp) n955_0_0t5
private theorem n955_0_0j6 : SpanFeatureComponent (atomOwner ⟨955,by decide⟩) 79 (⟨282868543,707788800,by decide,by decide⟩ : ℚ) (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n955_0_0v (fun _ => activeSpan79) n955_0_0t6
private theorem n955_0_0j7 : SpanFeatureComponent (atomOwner ⟨955,by decide⟩) 79 (⟨282868543,707788800,by decide,by decide⟩ : ℚ) (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n955_0_0v (by simp) n955_0_0t7
private theorem n955_0_0j8 : SpanFeatureComponent (atomOwner ⟨955,by decide⟩) 79 (⟨282868543,707788800,by decide,by decide⟩ : ℚ) (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n955_0_0v (by simp) n955_0_0t8
private theorem n955_0_0j9 : SpanFeatureComponent (atomOwner ⟨955,by decide⟩) 79 (⟨282868543,707788800,by decide,by decide⟩ : ℚ) (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n955_0_0v (by simp) n955_0_0t9
private theorem n955_0_0j4 : SpanFeatureComponent (atomOwner ⟨955,by decide⟩) 79 (⟨282868543,707788800,by decide,by decide⟩ : ℚ) (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue955_valid endpointValue956_valid endpointPass955_4
private theorem n955_0_0j10 : SpanFeatureComponent (atomOwner ⟨955,by decide⟩) 79 (⟨282868543,707788800,by decide,by decide⟩ : ℚ) (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue955_valid endpointValue956_valid endpointPass955_10
theorem atomReplay955 : Numerics.SpanFeatureBounds (atomOwner ⟨955,by decide⟩) (atomSpan ⟨955,by decide⟩) (atomLeft ⟨955,by decide⟩) (atomRight ⟨955,by decide⟩) := by
  have hs : atomSpan ⟨955,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨955,by decide⟩ = (⟨282868543,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨955,by decide⟩ = (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n955_0_0j0
  · exact n955_0_0j1
  · exact n955_0_0j2
  · exact n955_0_0j3
  · exact n955_0_0j4
  · exact n955_0_0j5
  · exact n955_0_0j6
  · exact n955_0_0j7
  · exact n955_0_0j8
  · exact n955_0_0j9
  · exact n955_0_0j10
private theorem n956_0_0j0 : SpanFeatureComponent (atomOwner ⟨956,by decide⟩) 79 (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) (⟨261929,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n956_0_0v (by simp) n956_0_0t0
private theorem n956_0_0j1 : SpanFeatureComponent (atomOwner ⟨956,by decide⟩) 79 (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) (⟨261929,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n956_0_0v (by simp) n956_0_0t1
private theorem n956_0_0j2 : SpanFeatureComponent (atomOwner ⟨956,by decide⟩) 79 (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) (⟨261929,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n956_0_0v (by simp) n956_0_0t2
private theorem n956_0_0j3 : SpanFeatureComponent (atomOwner ⟨956,by decide⟩) 79 (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) (⟨261929,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n956_0_0v (by simp) n956_0_0t3
private theorem n956_0_0j5 : SpanFeatureComponent (atomOwner ⟨956,by decide⟩) 79 (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) (⟨261929,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n956_0_0v (by simp) n956_0_0t5
private theorem n956_0_0j6 : SpanFeatureComponent (atomOwner ⟨956,by decide⟩) 79 (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) (⟨261929,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n956_0_0v (fun _ => activeSpan79) n956_0_0t6
private theorem n956_0_0j7 : SpanFeatureComponent (atomOwner ⟨956,by decide⟩) 79 (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) (⟨261929,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n956_0_0v (by simp) n956_0_0t7
private theorem n956_0_0j8 : SpanFeatureComponent (atomOwner ⟨956,by decide⟩) 79 (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) (⟨261929,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n956_0_0v (by simp) n956_0_0t8
private theorem n956_0_0j9 : SpanFeatureComponent (atomOwner ⟨956,by decide⟩) 79 (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) (⟨261929,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n956_0_0v (by simp) n956_0_0t9
private theorem n956_0_0j4 : SpanFeatureComponent (atomOwner ⟨956,by decide⟩) 79 (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) (⟨261929,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue956_valid endpointValue957_valid endpointPass956_4
private theorem n956_0_0j10 : SpanFeatureComponent (atomOwner ⟨956,by decide⟩) 79 (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) (⟨261929,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue956_valid endpointValue957_valid endpointPass956_10
theorem atomReplay956 : Numerics.SpanFeatureBounds (atomOwner ⟨956,by decide⟩) (atomSpan ⟨956,by decide⟩) (atomLeft ⟨956,by decide⟩) (atomRight ⟨956,by decide⟩) := by
  have hs : atomSpan ⟨956,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨956,by decide⟩ = (⟨452601569,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨956,by decide⟩ = (⟨261929,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n956_0_0j0
  · exact n956_0_0j1
  · exact n956_0_0j2
  · exact n956_0_0j3
  · exact n956_0_0j4
  · exact n956_0_0j5
  · exact n956_0_0j6
  · exact n956_0_0j7
  · exact n956_0_0j8
  · exact n956_0_0j9
  · exact n956_0_0j10
private theorem n957_0_0j0 : SpanFeatureComponent (atomOwner ⟨957,by decide⟩) 79 (⟨261929,655360,by decide,by decide⟩ : ℚ) (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n957_0_0v (by simp) n957_0_0t0
private theorem n957_0_0j1 : SpanFeatureComponent (atomOwner ⟨957,by decide⟩) 79 (⟨261929,655360,by decide,by decide⟩ : ℚ) (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n957_0_0v (by simp) n957_0_0t1
private theorem n957_0_0j2 : SpanFeatureComponent (atomOwner ⟨957,by decide⟩) 79 (⟨261929,655360,by decide,by decide⟩ : ℚ) (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n957_0_0v (by simp) n957_0_0t2
private theorem n957_0_0j3 : SpanFeatureComponent (atomOwner ⟨957,by decide⟩) 79 (⟨261929,655360,by decide,by decide⟩ : ℚ) (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n957_0_0v (by simp) n957_0_0t3
private theorem n957_0_0j5 : SpanFeatureComponent (atomOwner ⟨957,by decide⟩) 79 (⟨261929,655360,by decide,by decide⟩ : ℚ) (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n957_0_0v (by simp) n957_0_0t5
private theorem n957_0_0j6 : SpanFeatureComponent (atomOwner ⟨957,by decide⟩) 79 (⟨261929,655360,by decide,by decide⟩ : ℚ) (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n957_0_0v (fun _ => activeSpan79) n957_0_0t6
private theorem n957_0_0j7 : SpanFeatureComponent (atomOwner ⟨957,by decide⟩) 79 (⟨261929,655360,by decide,by decide⟩ : ℚ) (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n957_0_0v (by simp) n957_0_0t7
private theorem n957_0_0j8 : SpanFeatureComponent (atomOwner ⟨957,by decide⟩) 79 (⟨261929,655360,by decide,by decide⟩ : ℚ) (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n957_0_0v (by simp) n957_0_0t8
private theorem n957_0_0j9 : SpanFeatureComponent (atomOwner ⟨957,by decide⟩) 79 (⟨261929,655360,by decide,by decide⟩ : ℚ) (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n957_0_0v (by simp) n957_0_0t9
private theorem n957_0_0j4 : SpanFeatureComponent (atomOwner ⟨957,by decide⟩) 79 (⟨261929,655360,by decide,by decide⟩ : ℚ) (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue957_valid endpointValue958_valid endpointPass957_4
private theorem n957_0_0j10 : SpanFeatureComponent (atomOwner ⟨957,by decide⟩) 79 (⟨261929,655360,by decide,by decide⟩ : ℚ) (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue957_valid endpointValue958_valid endpointPass957_10
theorem atomReplay957 : Numerics.SpanFeatureBounds (atomOwner ⟨957,by decide⟩) (atomSpan ⟨957,by decide⟩) (atomLeft ⟨957,by decide⟩) (atomRight ⟨957,by decide⟩) := by
  have hs : atomSpan ⟨957,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨957,by decide⟩ = (⟨261929,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨957,by decide⟩ = (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n957_0_0j0
  · exact n957_0_0j1
  · exact n957_0_0j2
  · exact n957_0_0j3
  · exact n957_0_0j4
  · exact n957_0_0j5
  · exact n957_0_0j6
  · exact n957_0_0j7
  · exact n957_0_0j8
  · exact n957_0_0j9
  · exact n957_0_0j10
private theorem n958_0_0j0 : SpanFeatureComponent (atomOwner ⟨958,by decide⟩) 79 (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) (⟨282897701,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n958_0_0v (by simp) n958_0_0t0
private theorem n958_0_0j1 : SpanFeatureComponent (atomOwner ⟨958,by decide⟩) 79 (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) (⟨282897701,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n958_0_0v (by simp) n958_0_0t1
private theorem n958_0_0j2 : SpanFeatureComponent (atomOwner ⟨958,by decide⟩) 79 (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) (⟨282897701,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n958_0_0v (by simp) n958_0_0t2
private theorem n958_0_0j3 : SpanFeatureComponent (atomOwner ⟨958,by decide⟩) 79 (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) (⟨282897701,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n958_0_0v (by simp) n958_0_0t3
private theorem n958_0_0j5 : SpanFeatureComponent (atomOwner ⟨958,by decide⟩) 79 (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) (⟨282897701,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n958_0_0v (by simp) n958_0_0t5
private theorem n958_0_0j6 : SpanFeatureComponent (atomOwner ⟨958,by decide⟩) 79 (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) (⟨282897701,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n958_0_0v (fun _ => activeSpan79) n958_0_0t6
private theorem n958_0_0j7 : SpanFeatureComponent (atomOwner ⟨958,by decide⟩) 79 (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) (⟨282897701,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n958_0_0v (by simp) n958_0_0t7
private theorem n958_0_0j8 : SpanFeatureComponent (atomOwner ⟨958,by decide⟩) 79 (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) (⟨282897701,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n958_0_0v (by simp) n958_0_0t8
private theorem n958_0_0j9 : SpanFeatureComponent (atomOwner ⟨958,by decide⟩) 79 (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) (⟨282897701,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n958_0_0v (by simp) n958_0_0t9
private theorem n958_0_0j4 : SpanFeatureComponent (atomOwner ⟨958,by decide⟩) 79 (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) (⟨282897701,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue958_valid endpointValue959_valid endpointPass958_4
private theorem n958_0_0j10 : SpanFeatureComponent (atomOwner ⟨958,by decide⟩) 79 (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) (⟨282897701,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue958_valid endpointValue959_valid endpointPass958_10
theorem atomReplay958 : Numerics.SpanFeatureBounds (atomOwner ⟨958,by decide⟩) (atomSpan ⟨958,by decide⟩) (atomLeft ⟨958,by decide⟩) (atomRight ⟨958,by decide⟩) := by
  have hs : atomSpan ⟨958,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨958,by decide⟩ = (⟨2263124483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨958,by decide⟩ = (⟨282897701,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n958_0_0j0
  · exact n958_0_0j1
  · exact n958_0_0j2
  · exact n958_0_0j3
  · exact n958_0_0j4
  · exact n958_0_0j5
  · exact n958_0_0j6
  · exact n958_0_0j7
  · exact n958_0_0j8
  · exact n958_0_0j9
  · exact n958_0_0j10
private theorem n959_0_0j0 : SpanFeatureComponent (atomOwner ⟨959,by decide⟩) 79 (⟨282897701,707788800,by decide,by decide⟩ : ℚ) (⟨83823627,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n959_0_0v (by simp) n959_0_0t0
private theorem n959_0_0j1 : SpanFeatureComponent (atomOwner ⟨959,by decide⟩) 79 (⟨282897701,707788800,by decide,by decide⟩ : ℚ) (⟨83823627,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n959_0_0v (by simp) n959_0_0t1
private theorem n959_0_0j2 : SpanFeatureComponent (atomOwner ⟨959,by decide⟩) 79 (⟨282897701,707788800,by decide,by decide⟩ : ℚ) (⟨83823627,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n959_0_0v (by simp) n959_0_0t2
private theorem n959_0_0j3 : SpanFeatureComponent (atomOwner ⟨959,by decide⟩) 79 (⟨282897701,707788800,by decide,by decide⟩ : ℚ) (⟨83823627,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n959_0_0v (by simp) n959_0_0t3
private theorem n959_0_0j5 : SpanFeatureComponent (atomOwner ⟨959,by decide⟩) 79 (⟨282897701,707788800,by decide,by decide⟩ : ℚ) (⟨83823627,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n959_0_0v (by simp) n959_0_0t5
private theorem n959_0_0j6 : SpanFeatureComponent (atomOwner ⟨959,by decide⟩) 79 (⟨282897701,707788800,by decide,by decide⟩ : ℚ) (⟨83823627,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n959_0_0v (fun _ => activeSpan79) n959_0_0t6
private theorem n959_0_0j7 : SpanFeatureComponent (atomOwner ⟨959,by decide⟩) 79 (⟨282897701,707788800,by decide,by decide⟩ : ℚ) (⟨83823627,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n959_0_0v (by simp) n959_0_0t7
private theorem n959_0_0j8 : SpanFeatureComponent (atomOwner ⟨959,by decide⟩) 79 (⟨282897701,707788800,by decide,by decide⟩ : ℚ) (⟨83823627,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n959_0_0v (by simp) n959_0_0t8
private theorem n959_0_0j9 : SpanFeatureComponent (atomOwner ⟨959,by decide⟩) 79 (⟨282897701,707788800,by decide,by decide⟩ : ℚ) (⟨83823627,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n959_0_0v (by simp) n959_0_0t9
private theorem n959_0_0j4 : SpanFeatureComponent (atomOwner ⟨959,by decide⟩) 79 (⟨282897701,707788800,by decide,by decide⟩ : ℚ) (⟨83823627,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue959_valid endpointValue960_valid endpointPass959_4
private theorem n959_0_0j10 : SpanFeatureComponent (atomOwner ⟨959,by decide⟩) 79 (⟨282897701,707788800,by decide,by decide⟩ : ℚ) (⟨83823627,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue959_valid endpointValue960_valid endpointPass959_10
theorem atomReplay959 : Numerics.SpanFeatureBounds (atomOwner ⟨959,by decide⟩) (atomSpan ⟨959,by decide⟩) (atomLeft ⟨959,by decide⟩) (atomRight ⟨959,by decide⟩) := by
  have hs : atomSpan ⟨959,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨959,by decide⟩ = (⟨282897701,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨959,by decide⟩ = (⟨83823627,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n959_0_0j0
  · exact n959_0_0j1
  · exact n959_0_0j2
  · exact n959_0_0j3
  · exact n959_0_0j4
  · exact n959_0_0j5
  · exact n959_0_0j6
  · exact n959_0_0j7
  · exact n959_0_0j8
  · exact n959_0_0j9
  · exact n959_0_0j10

theorem replayPart29 : CoversIndices AtomReplayed 928 960 := by
  refine coversIndices_of_fin (P := AtomReplayed) 928 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay928
  · intro h
    exact atomReplay929
  · intro h
    exact atomReplay930
  · intro h
    exact atomReplay931
  · intro h
    exact atomReplay932
  · intro h
    exact atomReplay933
  · intro h
    exact atomReplay934
  · intro h
    exact atomReplay935
  · intro h
    exact atomReplay936
  · intro h
    exact atomReplay937
  · intro h
    exact atomReplay938
  · intro h
    exact atomReplay939
  · intro h
    exact atomReplay940
  · intro h
    exact atomReplay941
  · intro h
    exact atomReplay942
  · intro h
    exact atomReplay943
  · intro h
    exact atomReplay944
  · intro h
    exact atomReplay945
  · intro h
    exact atomReplay946
  · intro h
    exact atomReplay947
  · intro h
    exact atomReplay948
  · intro h
    exact atomReplay949
  · intro h
    exact atomReplay950
  · intro h
    exact atomReplay951
  · intro h
    exact atomReplay952
  · intro h
    exact atomReplay953
  · intro h
    exact atomReplay954
  · intro h
    exact atomReplay955
  · intro h
    exact atomReplay956
  · intro h
    exact atomReplay957
  · intro h
    exact atomReplay958
  · intro h
    exact atomReplay959
end Frankl.CertificateFeature
