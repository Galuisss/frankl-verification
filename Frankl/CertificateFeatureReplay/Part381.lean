import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part381
import Frankl.CertificateFeatureReplay.Part379
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12192_0_0j0 : SpanFeatureComponent (atomOwner ⟨12192,by decide⟩) 140 (⟨147744841,209715200,by decide,by decide⟩ : ℚ) (⟨99729497,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12192_0_0v (by simp) n12192_0_0t0
private theorem n12192_0_0j1 : SpanFeatureComponent (atomOwner ⟨12192,by decide⟩) 140 (⟨147744841,209715200,by decide,by decide⟩ : ℚ) (⟨99729497,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12192_0_0v (by simp) n12192_0_0t1
private theorem n12192_0_0j2 : SpanFeatureComponent (atomOwner ⟨12192,by decide⟩) 140 (⟨147744841,209715200,by decide,by decide⟩ : ℚ) (⟨99729497,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12192_0_0v (by simp) n12192_0_0t2
private theorem n12192_0_0j3 : SpanFeatureComponent (atomOwner ⟨12192,by decide⟩) 140 (⟨147744841,209715200,by decide,by decide⟩ : ℚ) (⟨99729497,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12192_0_0v (by simp) n12192_0_0t3
private theorem n12192_0_0j5 : SpanFeatureComponent (atomOwner ⟨12192,by decide⟩) 140 (⟨147744841,209715200,by decide,by decide⟩ : ℚ) (⟨99729497,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12192_0_0v (by simp) n12192_0_0t5
private theorem n12192_0_0j6 : SpanFeatureComponent (atomOwner ⟨12192,by decide⟩) 140 (⟨147744841,209715200,by decide,by decide⟩ : ℚ) (⟨99729497,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12192_0_0v (fun _ => activeSpan140) n12192_0_0t6
private theorem n12192_0_0j7 : SpanFeatureComponent (atomOwner ⟨12192,by decide⟩) 140 (⟨147744841,209715200,by decide,by decide⟩ : ℚ) (⟨99729497,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12192_0_0v (by simp) n12192_0_0t7
private theorem n12192_0_0j8 : SpanFeatureComponent (atomOwner ⟨12192,by decide⟩) 140 (⟨147744841,209715200,by decide,by decide⟩ : ℚ) (⟨99729497,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12192_0_0v (by simp) n12192_0_0t8
private theorem n12192_0_0j9 : SpanFeatureComponent (atomOwner ⟨12192,by decide⟩) 140 (⟨147744841,209715200,by decide,by decide⟩ : ℚ) (⟨99729497,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12192_0_0v (by simp) n12192_0_0t9
private theorem n12192_0_0j4 : SpanFeatureComponent (atomOwner ⟨12192,by decide⟩) 140 (⟨147744841,209715200,by decide,by decide⟩ : ℚ) (⟨99729497,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12192_valid endpointValue12193_valid endpointPass12192_4
private theorem n12192_0_0j10 : SpanFeatureComponent (atomOwner ⟨12192,by decide⟩) 140 (⟨147744841,209715200,by decide,by decide⟩ : ℚ) (⟨99729497,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12192_valid endpointValue12193_valid endpointPass12192_10
theorem atomReplay12192 : Numerics.SpanFeatureBounds (atomOwner ⟨12192,by decide⟩) (atomSpan ⟨12192,by decide⟩) (atomLeft ⟨12192,by decide⟩) (atomRight ⟨12192,by decide⟩) := by
  have hs : atomSpan ⟨12192,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12192,by decide⟩ = (⟨147744841,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12192,by decide⟩ = (⟨99729497,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12192_0_0j0
  · exact n12192_0_0j1
  · exact n12192_0_0j2
  · exact n12192_0_0j3
  · exact n12192_0_0j4
  · exact n12192_0_0j5
  · exact n12192_0_0j6
  · exact n12192_0_0j7
  · exact n12192_0_0j8
  · exact n12192_0_0j9
  · exact n12192_0_0j10
private theorem n12193_0_0j0 : SpanFeatureComponent (atomOwner ⟨12193,by decide⟩) 140 (⟨99729497,141557760,by decide,by decide⟩ : ℚ) (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12193_0_0v (by simp) n12193_0_0t0
private theorem n12193_0_0j1 : SpanFeatureComponent (atomOwner ⟨12193,by decide⟩) 140 (⟨99729497,141557760,by decide,by decide⟩ : ℚ) (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12193_0_0v (by simp) n12193_0_0t1
private theorem n12193_0_0j2 : SpanFeatureComponent (atomOwner ⟨12193,by decide⟩) 140 (⟨99729497,141557760,by decide,by decide⟩ : ℚ) (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12193_0_0v (by simp) n12193_0_0t2
private theorem n12193_0_0j3 : SpanFeatureComponent (atomOwner ⟨12193,by decide⟩) 140 (⟨99729497,141557760,by decide,by decide⟩ : ℚ) (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12193_0_0v (by simp) n12193_0_0t3
private theorem n12193_0_0j5 : SpanFeatureComponent (atomOwner ⟨12193,by decide⟩) 140 (⟨99729497,141557760,by decide,by decide⟩ : ℚ) (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12193_0_0v (by simp) n12193_0_0t5
private theorem n12193_0_0j6 : SpanFeatureComponent (atomOwner ⟨12193,by decide⟩) 140 (⟨99729497,141557760,by decide,by decide⟩ : ℚ) (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12193_0_0v (fun _ => activeSpan140) n12193_0_0t6
private theorem n12193_0_0j7 : SpanFeatureComponent (atomOwner ⟨12193,by decide⟩) 140 (⟨99729497,141557760,by decide,by decide⟩ : ℚ) (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12193_0_0v (by simp) n12193_0_0t7
private theorem n12193_0_0j8 : SpanFeatureComponent (atomOwner ⟨12193,by decide⟩) 140 (⟨99729497,141557760,by decide,by decide⟩ : ℚ) (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12193_0_0v (by simp) n12193_0_0t8
private theorem n12193_0_0j9 : SpanFeatureComponent (atomOwner ⟨12193,by decide⟩) 140 (⟨99729497,141557760,by decide,by decide⟩ : ℚ) (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12193_0_0v (by simp) n12193_0_0t9
private theorem n12193_0_0j4 : SpanFeatureComponent (atomOwner ⟨12193,by decide⟩) 140 (⟨99729497,141557760,by decide,by decide⟩ : ℚ) (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12193_valid endpointValue12194_valid endpointPass12193_4
private theorem n12193_0_0j10 : SpanFeatureComponent (atomOwner ⟨12193,by decide⟩) 140 (⟨99729497,141557760,by decide,by decide⟩ : ℚ) (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12193_valid endpointValue12194_valid endpointPass12193_10
theorem atomReplay12193 : Numerics.SpanFeatureBounds (atomOwner ⟨12193,by decide⟩) (atomSpan ⟨12193,by decide⟩) (atomLeft ⟨12193,by decide⟩) (atomRight ⟨12193,by decide⟩) := by
  have hs : atomSpan ⟨12193,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12193,by decide⟩ = (⟨99729497,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12193,by decide⟩ = (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12193_0_0j0
  · exact n12193_0_0j1
  · exact n12193_0_0j2
  · exact n12193_0_0j3
  · exact n12193_0_0j4
  · exact n12193_0_0j5
  · exact n12193_0_0j6
  · exact n12193_0_0j7
  · exact n12193_0_0j8
  · exact n12193_0_0j9
  · exact n12193_0_0j10
private theorem n12194_0_0j0 : SpanFeatureComponent (atomOwner ⟨12194,by decide⟩) 140 (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) (⟨288579,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12194_0_0v (by simp) n12194_0_0t0
private theorem n12194_0_0j1 : SpanFeatureComponent (atomOwner ⟨12194,by decide⟩) 140 (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) (⟨288579,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12194_0_0v (by simp) n12194_0_0t1
private theorem n12194_0_0j2 : SpanFeatureComponent (atomOwner ⟨12194,by decide⟩) 140 (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) (⟨288579,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12194_0_0v (by simp) n12194_0_0t2
private theorem n12194_0_0j3 : SpanFeatureComponent (atomOwner ⟨12194,by decide⟩) 140 (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) (⟨288579,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12194_0_0v (by simp) n12194_0_0t3
private theorem n12194_0_0j5 : SpanFeatureComponent (atomOwner ⟨12194,by decide⟩) 140 (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) (⟨288579,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12194_0_0v (by simp) n12194_0_0t5
private theorem n12194_0_0j6 : SpanFeatureComponent (atomOwner ⟨12194,by decide⟩) 140 (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) (⟨288579,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12194_0_0v (fun _ => activeSpan140) n12194_0_0t6
private theorem n12194_0_0j7 : SpanFeatureComponent (atomOwner ⟨12194,by decide⟩) 140 (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) (⟨288579,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12194_0_0v (by simp) n12194_0_0t7
private theorem n12194_0_0j8 : SpanFeatureComponent (atomOwner ⟨12194,by decide⟩) 140 (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) (⟨288579,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12194_0_0v (by simp) n12194_0_0t8
private theorem n12194_0_0j9 : SpanFeatureComponent (atomOwner ⟨12194,by decide⟩) 140 (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) (⟨288579,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12194_0_0v (by simp) n12194_0_0t9
private theorem n12194_0_0j4 : SpanFeatureComponent (atomOwner ⟨12194,by decide⟩) 140 (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) (⟨288579,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12194_valid endpointValue12195_valid endpointPass12194_4
private theorem n12194_0_0j10 : SpanFeatureComponent (atomOwner ⟨12194,by decide⟩) 140 (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) (⟨288579,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12194_valid endpointValue12195_valid endpointPass12194_10
theorem atomReplay12194 : Numerics.SpanFeatureBounds (atomOwner ⟨12194,by decide⟩) (atomSpan ⟨12194,by decide⟩) (atomLeft ⟨12194,by decide⟩) (atomRight ⟨12194,by decide⟩) := by
  have hs : atomSpan ⟨12194,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12194,by decide⟩ = (⟨797849669,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12194,by decide⟩ = (⟨288579,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12194_0_0j0
  · exact n12194_0_0j1
  · exact n12194_0_0j2
  · exact n12194_0_0j3
  · exact n12194_0_0j4
  · exact n12194_0_0j5
  · exact n12194_0_0j6
  · exact n12194_0_0j7
  · exact n12194_0_0j8
  · exact n12194_0_0j9
  · exact n12194_0_0j10
private theorem n12195_0_0j0 : SpanFeatureComponent (atomOwner ⟨12195,by decide⟩) 140 (⟨288579,409600,by decide,by decide⟩ : ℚ) (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12195_0_0v (by simp) n12195_0_0t0
private theorem n12195_0_0j1 : SpanFeatureComponent (atomOwner ⟨12195,by decide⟩) 140 (⟨288579,409600,by decide,by decide⟩ : ℚ) (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12195_0_0v (by simp) n12195_0_0t1
private theorem n12195_0_0j2 : SpanFeatureComponent (atomOwner ⟨12195,by decide⟩) 140 (⟨288579,409600,by decide,by decide⟩ : ℚ) (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12195_0_0v (by simp) n12195_0_0t2
private theorem n12195_0_0j3 : SpanFeatureComponent (atomOwner ⟨12195,by decide⟩) 140 (⟨288579,409600,by decide,by decide⟩ : ℚ) (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12195_0_0v (by simp) n12195_0_0t3
private theorem n12195_0_0j5 : SpanFeatureComponent (atomOwner ⟨12195,by decide⟩) 140 (⟨288579,409600,by decide,by decide⟩ : ℚ) (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12195_0_0v (by simp) n12195_0_0t5
private theorem n12195_0_0j6 : SpanFeatureComponent (atomOwner ⟨12195,by decide⟩) 140 (⟨288579,409600,by decide,by decide⟩ : ℚ) (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12195_0_0v (fun _ => activeSpan140) n12195_0_0t6
private theorem n12195_0_0j7 : SpanFeatureComponent (atomOwner ⟨12195,by decide⟩) 140 (⟨288579,409600,by decide,by decide⟩ : ℚ) (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12195_0_0v (by simp) n12195_0_0t7
private theorem n12195_0_0j8 : SpanFeatureComponent (atomOwner ⟨12195,by decide⟩) 140 (⟨288579,409600,by decide,by decide⟩ : ℚ) (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12195_0_0v (by simp) n12195_0_0t8
private theorem n12195_0_0j9 : SpanFeatureComponent (atomOwner ⟨12195,by decide⟩) 140 (⟨288579,409600,by decide,by decide⟩ : ℚ) (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12195_0_0v (by simp) n12195_0_0t9
private theorem n12195_0_0j4 : SpanFeatureComponent (atomOwner ⟨12195,by decide⟩) 140 (⟨288579,409600,by decide,by decide⟩ : ℚ) (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12195_valid endpointValue12196_valid endpointPass12195_4
private theorem n12195_0_0j10 : SpanFeatureComponent (atomOwner ⟨12195,by decide⟩) 140 (⟨288579,409600,by decide,by decide⟩ : ℚ) (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12195_valid endpointValue12196_valid endpointPass12195_10
theorem atomReplay12195 : Numerics.SpanFeatureBounds (atomOwner ⟨12195,by decide⟩) (atomSpan ⟨12195,by decide⟩) (atomLeft ⟨12195,by decide⟩) (atomRight ⟨12195,by decide⟩) := by
  have hs : atomSpan ⟨12195,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12195,by decide⟩ = (⟨288579,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12195,by decide⟩ = (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12195_0_0j0
  · exact n12195_0_0j1
  · exact n12195_0_0j2
  · exact n12195_0_0j3
  · exact n12195_0_0j4
  · exact n12195_0_0j5
  · exact n12195_0_0j6
  · exact n12195_0_0j7
  · exact n12195_0_0j8
  · exact n12195_0_0j9
  · exact n12195_0_0j10
private theorem n12196_0_0j0 : SpanFeatureComponent (atomOwner ⟨12196,by decide⟩) 140 (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) (⟨498681179,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12196_0_0v (by simp) n12196_0_0t0
private theorem n12196_0_0j1 : SpanFeatureComponent (atomOwner ⟨12196,by decide⟩) 140 (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) (⟨498681179,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12196_0_0v (by simp) n12196_0_0t1
private theorem n12196_0_0j2 : SpanFeatureComponent (atomOwner ⟨12196,by decide⟩) 140 (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) (⟨498681179,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12196_0_0v (by simp) n12196_0_0t2
private theorem n12196_0_0j3 : SpanFeatureComponent (atomOwner ⟨12196,by decide⟩) 140 (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) (⟨498681179,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12196_0_0v (by simp) n12196_0_0t3
private theorem n12196_0_0j5 : SpanFeatureComponent (atomOwner ⟨12196,by decide⟩) 140 (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) (⟨498681179,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12196_0_0v (by simp) n12196_0_0t5
private theorem n12196_0_0j6 : SpanFeatureComponent (atomOwner ⟨12196,by decide⟩) 140 (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) (⟨498681179,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12196_0_0v (fun _ => activeSpan140) n12196_0_0t6
private theorem n12196_0_0j7 : SpanFeatureComponent (atomOwner ⟨12196,by decide⟩) 140 (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) (⟨498681179,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12196_0_0v (by simp) n12196_0_0t7
private theorem n12196_0_0j8 : SpanFeatureComponent (atomOwner ⟨12196,by decide⟩) 140 (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) (⟨498681179,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12196_0_0v (by simp) n12196_0_0t8
private theorem n12196_0_0j9 : SpanFeatureComponent (atomOwner ⟨12196,by decide⟩) 140 (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) (⟨498681179,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12196_0_0v (by simp) n12196_0_0t9
private theorem n12196_0_0j4 : SpanFeatureComponent (atomOwner ⟨12196,by decide⟩) 140 (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) (⟨498681179,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12196_valid endpointValue12197_valid endpointPass12196_4
private theorem n12196_0_0j10 : SpanFeatureComponent (atomOwner ⟨12196,by decide⟩) 140 (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) (⟨498681179,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12196_valid endpointValue12197_valid endpointPass12196_10
theorem atomReplay12196 : Numerics.SpanFeatureBounds (atomOwner ⟨12196,by decide⟩) (atomSpan ⟨12196,by decide⟩) (atomLeft ⟨12196,by decide⟩) (atomRight ⟨12196,by decide⟩) := by
  have hs : atomSpan ⟨12196,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12196,by decide⟩ = (⟨3989383127,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12196,by decide⟩ = (⟨498681179,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12196_0_0j0
  · exact n12196_0_0j1
  · exact n12196_0_0j2
  · exact n12196_0_0j3
  · exact n12196_0_0j4
  · exact n12196_0_0j5
  · exact n12196_0_0j6
  · exact n12196_0_0j7
  · exact n12196_0_0j8
  · exact n12196_0_0j9
  · exact n12196_0_0j10
private theorem n12197_0_0j0 : SpanFeatureComponent (atomOwner ⟨12197,by decide⟩) 140 (⟨498681179,707788800,by decide,by decide⟩ : ℚ) (⟨29551963,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12197_0_0v (by simp) n12197_0_0t0
private theorem n12197_0_0j1 : SpanFeatureComponent (atomOwner ⟨12197,by decide⟩) 140 (⟨498681179,707788800,by decide,by decide⟩ : ℚ) (⟨29551963,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12197_0_0v (by simp) n12197_0_0t1
private theorem n12197_0_0j2 : SpanFeatureComponent (atomOwner ⟨12197,by decide⟩) 140 (⟨498681179,707788800,by decide,by decide⟩ : ℚ) (⟨29551963,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12197_0_0v (by simp) n12197_0_0t2
private theorem n12197_0_0j3 : SpanFeatureComponent (atomOwner ⟨12197,by decide⟩) 140 (⟨498681179,707788800,by decide,by decide⟩ : ℚ) (⟨29551963,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12197_0_0v (by simp) n12197_0_0t3
private theorem n12197_0_0j5 : SpanFeatureComponent (atomOwner ⟨12197,by decide⟩) 140 (⟨498681179,707788800,by decide,by decide⟩ : ℚ) (⟨29551963,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12197_0_0v (by simp) n12197_0_0t5
private theorem n12197_0_0j6 : SpanFeatureComponent (atomOwner ⟨12197,by decide⟩) 140 (⟨498681179,707788800,by decide,by decide⟩ : ℚ) (⟨29551963,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12197_0_0v (fun _ => activeSpan140) n12197_0_0t6
private theorem n12197_0_0j7 : SpanFeatureComponent (atomOwner ⟨12197,by decide⟩) 140 (⟨498681179,707788800,by decide,by decide⟩ : ℚ) (⟨29551963,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12197_0_0v (by simp) n12197_0_0t7
private theorem n12197_0_0j8 : SpanFeatureComponent (atomOwner ⟨12197,by decide⟩) 140 (⟨498681179,707788800,by decide,by decide⟩ : ℚ) (⟨29551963,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12197_0_0v (by simp) n12197_0_0t8
private theorem n12197_0_0j9 : SpanFeatureComponent (atomOwner ⟨12197,by decide⟩) 140 (⟨498681179,707788800,by decide,by decide⟩ : ℚ) (⟨29551963,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12197_0_0v (by simp) n12197_0_0t9
private theorem n12197_0_0j4 : SpanFeatureComponent (atomOwner ⟨12197,by decide⟩) 140 (⟨498681179,707788800,by decide,by decide⟩ : ℚ) (⟨29551963,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12197_valid endpointValue12198_valid endpointPass12197_4
private theorem n12197_0_0j10 : SpanFeatureComponent (atomOwner ⟨12197,by decide⟩) 140 (⟨498681179,707788800,by decide,by decide⟩ : ℚ) (⟨29551963,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12197_valid endpointValue12198_valid endpointPass12197_10
theorem atomReplay12197 : Numerics.SpanFeatureBounds (atomOwner ⟨12197,by decide⟩) (atomSpan ⟨12197,by decide⟩) (atomLeft ⟨12197,by decide⟩) (atomRight ⟨12197,by decide⟩) := by
  have hs : atomSpan ⟨12197,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12197,by decide⟩ = (⟨498681179,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12197,by decide⟩ = (⟨29551963,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12197_0_0j0
  · exact n12197_0_0j1
  · exact n12197_0_0j2
  · exact n12197_0_0j3
  · exact n12197_0_0j4
  · exact n12197_0_0j5
  · exact n12197_0_0j6
  · exact n12197_0_0j7
  · exact n12197_0_0j8
  · exact n12197_0_0j9
  · exact n12197_0_0j10
private theorem n12198_0_0j0 : SpanFeatureComponent (atomOwner ⟨12198,by decide⟩) 140 (⟨29551963,41943040,by decide,by decide⟩ : ℚ) (⟨12467437,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12198_0_0v (by simp) n12198_0_0t0
private theorem n12198_0_0j1 : SpanFeatureComponent (atomOwner ⟨12198,by decide⟩) 140 (⟨29551963,41943040,by decide,by decide⟩ : ℚ) (⟨12467437,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12198_0_0v (by simp) n12198_0_0t1
private theorem n12198_0_0j2 : SpanFeatureComponent (atomOwner ⟨12198,by decide⟩) 140 (⟨29551963,41943040,by decide,by decide⟩ : ℚ) (⟨12467437,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12198_0_0v (by simp) n12198_0_0t2
private theorem n12198_0_0j3 : SpanFeatureComponent (atomOwner ⟨12198,by decide⟩) 140 (⟨29551963,41943040,by decide,by decide⟩ : ℚ) (⟨12467437,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12198_0_0v (by simp) n12198_0_0t3
private theorem n12198_0_0j5 : SpanFeatureComponent (atomOwner ⟨12198,by decide⟩) 140 (⟨29551963,41943040,by decide,by decide⟩ : ℚ) (⟨12467437,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12198_0_0v (by simp) n12198_0_0t5
private theorem n12198_0_0j6 : SpanFeatureComponent (atomOwner ⟨12198,by decide⟩) 140 (⟨29551963,41943040,by decide,by decide⟩ : ℚ) (⟨12467437,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12198_0_0v (fun _ => activeSpan140) n12198_0_0t6
private theorem n12198_0_0j7 : SpanFeatureComponent (atomOwner ⟨12198,by decide⟩) 140 (⟨29551963,41943040,by decide,by decide⟩ : ℚ) (⟨12467437,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12198_0_0v (by simp) n12198_0_0t7
private theorem n12198_0_0j8 : SpanFeatureComponent (atomOwner ⟨12198,by decide⟩) 140 (⟨29551963,41943040,by decide,by decide⟩ : ℚ) (⟨12467437,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12198_0_0v (by simp) n12198_0_0t8
private theorem n12198_0_0j9 : SpanFeatureComponent (atomOwner ⟨12198,by decide⟩) 140 (⟨29551963,41943040,by decide,by decide⟩ : ℚ) (⟨12467437,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12198_0_0v (by simp) n12198_0_0t9
private theorem n12198_0_0j4 : SpanFeatureComponent (atomOwner ⟨12198,by decide⟩) 140 (⟨29551963,41943040,by decide,by decide⟩ : ℚ) (⟨12467437,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12198_valid endpointValue12199_valid endpointPass12198_4
private theorem n12198_0_0j10 : SpanFeatureComponent (atomOwner ⟨12198,by decide⟩) 140 (⟨29551963,41943040,by decide,by decide⟩ : ℚ) (⟨12467437,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12198_valid endpointValue12199_valid endpointPass12198_10
theorem atomReplay12198 : Numerics.SpanFeatureBounds (atomOwner ⟨12198,by decide⟩) (atomSpan ⟨12198,by decide⟩) (atomLeft ⟨12198,by decide⟩) (atomRight ⟨12198,by decide⟩) := by
  have hs : atomSpan ⟨12198,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12198,by decide⟩ = (⟨29551963,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12198,by decide⟩ = (⟨12467437,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12198_0_0j0
  · exact n12198_0_0j1
  · exact n12198_0_0j2
  · exact n12198_0_0j3
  · exact n12198_0_0j4
  · exact n12198_0_0j5
  · exact n12198_0_0j6
  · exact n12198_0_0j7
  · exact n12198_0_0j8
  · exact n12198_0_0j9
  · exact n12198_0_0j10
private theorem n12199_0_0j0 : SpanFeatureComponent (atomOwner ⟨12199,by decide⟩) 140 (⟨12467437,17694720,by decide,by decide⟩ : ℚ) (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12199_0_0v (by simp) n12199_0_0t0
private theorem n12199_0_0j1 : SpanFeatureComponent (atomOwner ⟨12199,by decide⟩) 140 (⟨12467437,17694720,by decide,by decide⟩ : ℚ) (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12199_0_0v (by simp) n12199_0_0t1
private theorem n12199_0_0j2 : SpanFeatureComponent (atomOwner ⟨12199,by decide⟩) 140 (⟨12467437,17694720,by decide,by decide⟩ : ℚ) (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12199_0_0v (by simp) n12199_0_0t2
private theorem n12199_0_0j3 : SpanFeatureComponent (atomOwner ⟨12199,by decide⟩) 140 (⟨12467437,17694720,by decide,by decide⟩ : ℚ) (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12199_0_0v (by simp) n12199_0_0t3
private theorem n12199_0_0j5 : SpanFeatureComponent (atomOwner ⟨12199,by decide⟩) 140 (⟨12467437,17694720,by decide,by decide⟩ : ℚ) (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12199_0_0v (by simp) n12199_0_0t5
private theorem n12199_0_0j6 : SpanFeatureComponent (atomOwner ⟨12199,by decide⟩) 140 (⟨12467437,17694720,by decide,by decide⟩ : ℚ) (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12199_0_0v (fun _ => activeSpan140) n12199_0_0t6
private theorem n12199_0_0j7 : SpanFeatureComponent (atomOwner ⟨12199,by decide⟩) 140 (⟨12467437,17694720,by decide,by decide⟩ : ℚ) (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12199_0_0v (by simp) n12199_0_0t7
private theorem n12199_0_0j8 : SpanFeatureComponent (atomOwner ⟨12199,by decide⟩) 140 (⟨12467437,17694720,by decide,by decide⟩ : ℚ) (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12199_0_0v (by simp) n12199_0_0t8
private theorem n12199_0_0j9 : SpanFeatureComponent (atomOwner ⟨12199,by decide⟩) 140 (⟨12467437,17694720,by decide,by decide⟩ : ℚ) (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12199_0_0v (by simp) n12199_0_0t9
private theorem n12199_0_0j4 : SpanFeatureComponent (atomOwner ⟨12199,by decide⟩) 140 (⟨12467437,17694720,by decide,by decide⟩ : ℚ) (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12199_valid endpointValue12200_valid endpointPass12199_4
private theorem n12199_0_0j10 : SpanFeatureComponent (atomOwner ⟨12199,by decide⟩) 140 (⟨12467437,17694720,by decide,by decide⟩ : ℚ) (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12199_valid endpointValue12200_valid endpointPass12199_10
theorem atomReplay12199 : Numerics.SpanFeatureBounds (atomOwner ⟨12199,by decide⟩) (atomSpan ⟨12199,by decide⟩) (atomLeft ⟨12199,by decide⟩) (atomRight ⟨12199,by decide⟩) := by
  have hs : atomSpan ⟨12199,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12199,by decide⟩ = (⟨12467437,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12199,by decide⟩ = (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12199_0_0j0
  · exact n12199_0_0j1
  · exact n12199_0_0j2
  · exact n12199_0_0j3
  · exact n12199_0_0j4
  · exact n12199_0_0j5
  · exact n12199_0_0j6
  · exact n12199_0_0j7
  · exact n12199_0_0j8
  · exact n12199_0_0j9
  · exact n12199_0_0j10
private theorem n12200_0_0j0 : SpanFeatureComponent (atomOwner ⟨12200,by decide⟩) 140 (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) (⟨18470867,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12200_0_0v (by simp) n12200_0_0t0
private theorem n12200_0_0j1 : SpanFeatureComponent (atomOwner ⟨12200,by decide⟩) 140 (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) (⟨18470867,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12200_0_0v (by simp) n12200_0_0t1
private theorem n12200_0_0j2 : SpanFeatureComponent (atomOwner ⟨12200,by decide⟩) 140 (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) (⟨18470867,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12200_0_0v (by simp) n12200_0_0t2
private theorem n12200_0_0j3 : SpanFeatureComponent (atomOwner ⟨12200,by decide⟩) 140 (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) (⟨18470867,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12200_0_0v (by simp) n12200_0_0t3
private theorem n12200_0_0j5 : SpanFeatureComponent (atomOwner ⟨12200,by decide⟩) 140 (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) (⟨18470867,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12200_0_0v (by simp) n12200_0_0t5
private theorem n12200_0_0j6 : SpanFeatureComponent (atomOwner ⟨12200,by decide⟩) 140 (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) (⟨18470867,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12200_0_0v (fun _ => activeSpan140) n12200_0_0t6
private theorem n12200_0_0j7 : SpanFeatureComponent (atomOwner ⟨12200,by decide⟩) 140 (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) (⟨18470867,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12200_0_0v (by simp) n12200_0_0t7
private theorem n12200_0_0j8 : SpanFeatureComponent (atomOwner ⟨12200,by decide⟩) 140 (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) (⟨18470867,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12200_0_0v (by simp) n12200_0_0t8
private theorem n12200_0_0j9 : SpanFeatureComponent (atomOwner ⟨12200,by decide⟩) 140 (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) (⟨18470867,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12200_0_0v (by simp) n12200_0_0t9
private theorem n12200_0_0j4 : SpanFeatureComponent (atomOwner ⟨12200,by decide⟩) 140 (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) (⟨18470867,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12200_valid endpointValue12201_valid endpointPass12200_4
private theorem n12200_0_0j10 : SpanFeatureComponent (atomOwner ⟨12200,by decide⟩) 140 (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) (⟨18470867,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12200_valid endpointValue12201_valid endpointPass12200_10
theorem atomReplay12200 : Numerics.SpanFeatureBounds (atomOwner ⟨12200,by decide⟩) (atomSpan ⟨12200,by decide⟩) (atomLeft ⟨12200,by decide⟩) (atomRight ⟨12200,by decide⟩) := by
  have hs : atomSpan ⟨12200,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12200,by decide⟩ = (⟨3989643931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12200,by decide⟩ = (⟨18470867,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12200_0_0j0
  · exact n12200_0_0j1
  · exact n12200_0_0j2
  · exact n12200_0_0j3
  · exact n12200_0_0j4
  · exact n12200_0_0j5
  · exact n12200_0_0j6
  · exact n12200_0_0j7
  · exact n12200_0_0j8
  · exact n12200_0_0j9
  · exact n12200_0_0j10
private theorem n12201_0_0j0 : SpanFeatureComponent (atomOwner ⟨12201,by decide⟩) 140 (⟨18470867,26214400,by decide,by decide⟩ : ℚ) (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12201_0_0v (by simp) n12201_0_0t0
private theorem n12201_0_0j1 : SpanFeatureComponent (atomOwner ⟨12201,by decide⟩) 140 (⟨18470867,26214400,by decide,by decide⟩ : ℚ) (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12201_0_0v (by simp) n12201_0_0t1
private theorem n12201_0_0j2 : SpanFeatureComponent (atomOwner ⟨12201,by decide⟩) 140 (⟨18470867,26214400,by decide,by decide⟩ : ℚ) (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12201_0_0v (by simp) n12201_0_0t2
private theorem n12201_0_0j3 : SpanFeatureComponent (atomOwner ⟨12201,by decide⟩) 140 (⟨18470867,26214400,by decide,by decide⟩ : ℚ) (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12201_0_0v (by simp) n12201_0_0t3
private theorem n12201_0_0j5 : SpanFeatureComponent (atomOwner ⟨12201,by decide⟩) 140 (⟨18470867,26214400,by decide,by decide⟩ : ℚ) (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12201_0_0v (by simp) n12201_0_0t5
private theorem n12201_0_0j6 : SpanFeatureComponent (atomOwner ⟨12201,by decide⟩) 140 (⟨18470867,26214400,by decide,by decide⟩ : ℚ) (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12201_0_0v (fun _ => activeSpan140) n12201_0_0t6
private theorem n12201_0_0j7 : SpanFeatureComponent (atomOwner ⟨12201,by decide⟩) 140 (⟨18470867,26214400,by decide,by decide⟩ : ℚ) (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12201_0_0v (by simp) n12201_0_0t7
private theorem n12201_0_0j8 : SpanFeatureComponent (atomOwner ⟨12201,by decide⟩) 140 (⟨18470867,26214400,by decide,by decide⟩ : ℚ) (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12201_0_0v (by simp) n12201_0_0t8
private theorem n12201_0_0j9 : SpanFeatureComponent (atomOwner ⟨12201,by decide⟩) 140 (⟨18470867,26214400,by decide,by decide⟩ : ℚ) (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12201_0_0v (by simp) n12201_0_0t9
private theorem n12201_0_0j4 : SpanFeatureComponent (atomOwner ⟨12201,by decide⟩) 140 (⟨18470867,26214400,by decide,by decide⟩ : ℚ) (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12201_valid endpointValue12202_valid endpointPass12201_4
private theorem n12201_0_0j10 : SpanFeatureComponent (atomOwner ⟨12201,by decide⟩) 140 (⟨18470867,26214400,by decide,by decide⟩ : ℚ) (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12201_valid endpointValue12202_valid endpointPass12201_10
theorem atomReplay12201 : Numerics.SpanFeatureBounds (atomOwner ⟨12201,by decide⟩) (atomSpan ⟨12201,by decide⟩) (atomLeft ⟨12201,by decide⟩) (atomRight ⟨12201,by decide⟩) := by
  have hs : atomSpan ⟨12201,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12201,by decide⟩ = (⟨18470867,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12201,by decide⟩ = (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12201_0_0j0
  · exact n12201_0_0j1
  · exact n12201_0_0j2
  · exact n12201_0_0j3
  · exact n12201_0_0j4
  · exact n12201_0_0j5
  · exact n12201_0_0j6
  · exact n12201_0_0j7
  · exact n12201_0_0j8
  · exact n12201_0_0j9
  · exact n12201_0_0j10
private theorem n12202_0_0j0 : SpanFeatureComponent (atomOwner ⟨12202,by decide⟩) 140 (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) (⟨761,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12202_0_0v (by simp) n12202_0_0t0
private theorem n12202_0_0j1 : SpanFeatureComponent (atomOwner ⟨12202,by decide⟩) 140 (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) (⟨761,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12202_0_0v (by simp) n12202_0_0t1
private theorem n12202_0_0j2 : SpanFeatureComponent (atomOwner ⟨12202,by decide⟩) 140 (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) (⟨761,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12202_0_0v (by simp) n12202_0_0t2
private theorem n12202_0_0j3 : SpanFeatureComponent (atomOwner ⟨12202,by decide⟩) 140 (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) (⟨761,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12202_0_0v (by simp) n12202_0_0t3
private theorem n12202_0_0j5 : SpanFeatureComponent (atomOwner ⟨12202,by decide⟩) 140 (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) (⟨761,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12202_0_0v (by simp) n12202_0_0t5
private theorem n12202_0_0j6 : SpanFeatureComponent (atomOwner ⟨12202,by decide⟩) 140 (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) (⟨761,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12202_0_0v (fun _ => activeSpan140) n12202_0_0t6
private theorem n12202_0_0j7 : SpanFeatureComponent (atomOwner ⟨12202,by decide⟩) 140 (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) (⟨761,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12202_0_0v (by simp) n12202_0_0t7
private theorem n12202_0_0j8 : SpanFeatureComponent (atomOwner ⟨12202,by decide⟩) 140 (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) (⟨761,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12202_0_0v (by simp) n12202_0_0t8
private theorem n12202_0_0j9 : SpanFeatureComponent (atomOwner ⟨12202,by decide⟩) 140 (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) (⟨761,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12202_0_0v (by simp) n12202_0_0t9
private theorem n12202_0_0j4 : SpanFeatureComponent (atomOwner ⟨12202,by decide⟩) 140 (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) (⟨761,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12202_valid endpointValue12203_valid endpointPass12202_4
private theorem n12202_0_0j10 : SpanFeatureComponent (atomOwner ⟨12202,by decide⟩) 140 (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) (⟨761,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12202_valid endpointValue12203_valid endpointPass12202_10
theorem atomReplay12202 : Numerics.SpanFeatureBounds (atomOwner ⟨12202,by decide⟩) (atomSpan ⟨12202,by decide⟩) (atomLeft ⟨12202,by decide⟩) (atomRight ⟨12202,by decide⟩) := by
  have hs : atomSpan ⟨12202,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12202,by decide⟩ = (⟨3989769857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12202,by decide⟩ = (⟨761,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12202_0_0j0
  · exact n12202_0_0j1
  · exact n12202_0_0j2
  · exact n12202_0_0j3
  · exact n12202_0_0j4
  · exact n12202_0_0j5
  · exact n12202_0_0j6
  · exact n12202_0_0j7
  · exact n12202_0_0j8
  · exact n12202_0_0j9
  · exact n12202_0_0j10
private theorem n12203_0_0j0 : SpanFeatureComponent (atomOwner ⟨12203,by decide⟩) 140 (⟨761,1080,by decide,by decide⟩ : ℚ) (⟨29554761,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12203_0_0v (by simp) n12203_0_0t0
private theorem n12203_0_0j1 : SpanFeatureComponent (atomOwner ⟨12203,by decide⟩) 140 (⟨761,1080,by decide,by decide⟩ : ℚ) (⟨29554761,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12203_0_0v (by simp) n12203_0_0t1
private theorem n12203_0_0j2 : SpanFeatureComponent (atomOwner ⟨12203,by decide⟩) 140 (⟨761,1080,by decide,by decide⟩ : ℚ) (⟨29554761,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12203_0_0v (by simp) n12203_0_0t2
private theorem n12203_0_0j3 : SpanFeatureComponent (atomOwner ⟨12203,by decide⟩) 140 (⟨761,1080,by decide,by decide⟩ : ℚ) (⟨29554761,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12203_0_0v (by simp) n12203_0_0t3
private theorem n12203_0_0j5 : SpanFeatureComponent (atomOwner ⟨12203,by decide⟩) 140 (⟨761,1080,by decide,by decide⟩ : ℚ) (⟨29554761,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12203_0_0v (by simp) n12203_0_0t5
private theorem n12203_0_0j6 : SpanFeatureComponent (atomOwner ⟨12203,by decide⟩) 140 (⟨761,1080,by decide,by decide⟩ : ℚ) (⟨29554761,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12203_0_0v (fun _ => activeSpan140) n12203_0_0t6
private theorem n12203_0_0j7 : SpanFeatureComponent (atomOwner ⟨12203,by decide⟩) 140 (⟨761,1080,by decide,by decide⟩ : ℚ) (⟨29554761,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12203_0_0v (by simp) n12203_0_0t7
private theorem n12203_0_0j8 : SpanFeatureComponent (atomOwner ⟨12203,by decide⟩) 140 (⟨761,1080,by decide,by decide⟩ : ℚ) (⟨29554761,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12203_0_0v (by simp) n12203_0_0t8
private theorem n12203_0_0j9 : SpanFeatureComponent (atomOwner ⟨12203,by decide⟩) 140 (⟨761,1080,by decide,by decide⟩ : ℚ) (⟨29554761,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12203_0_0v (by simp) n12203_0_0t9
private theorem n12203_0_0j4 : SpanFeatureComponent (atomOwner ⟨12203,by decide⟩) 140 (⟨761,1080,by decide,by decide⟩ : ℚ) (⟨29554761,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12203_valid endpointValue12204_valid endpointPass12203_4
private theorem n12203_0_0j10 : SpanFeatureComponent (atomOwner ⟨12203,by decide⟩) 140 (⟨761,1080,by decide,by decide⟩ : ℚ) (⟨29554761,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12203_valid endpointValue12204_valid endpointPass12203_10
theorem atomReplay12203 : Numerics.SpanFeatureBounds (atomOwner ⟨12203,by decide⟩) (atomSpan ⟨12203,by decide⟩) (atomLeft ⟨12203,by decide⟩) (atomRight ⟨12203,by decide⟩) := by
  have hs : atomSpan ⟨12203,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12203,by decide⟩ = (⟨761,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12203,by decide⟩ = (⟨29554761,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12203_0_0j0
  · exact n12203_0_0j1
  · exact n12203_0_0j2
  · exact n12203_0_0j3
  · exact n12203_0_0j4
  · exact n12203_0_0j5
  · exact n12203_0_0j6
  · exact n12203_0_0j7
  · exact n12203_0_0j8
  · exact n12203_0_0j9
  · exact n12203_0_0j10
private theorem n12204_0_0j0 : SpanFeatureComponent (atomOwner ⟨12204,by decide⟩) 140 (⟨29554761,41943040,by decide,by decide⟩ : ℚ) (⟨498744127,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12204_0_0v (by simp) n12204_0_0t0
private theorem n12204_0_0j1 : SpanFeatureComponent (atomOwner ⟨12204,by decide⟩) 140 (⟨29554761,41943040,by decide,by decide⟩ : ℚ) (⟨498744127,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12204_0_0v (by simp) n12204_0_0t1
private theorem n12204_0_0j2 : SpanFeatureComponent (atomOwner ⟨12204,by decide⟩) 140 (⟨29554761,41943040,by decide,by decide⟩ : ℚ) (⟨498744127,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12204_0_0v (by simp) n12204_0_0t2
private theorem n12204_0_0j3 : SpanFeatureComponent (atomOwner ⟨12204,by decide⟩) 140 (⟨29554761,41943040,by decide,by decide⟩ : ℚ) (⟨498744127,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12204_0_0v (by simp) n12204_0_0t3
private theorem n12204_0_0j5 : SpanFeatureComponent (atomOwner ⟨12204,by decide⟩) 140 (⟨29554761,41943040,by decide,by decide⟩ : ℚ) (⟨498744127,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12204_0_0v (by simp) n12204_0_0t5
private theorem n12204_0_0j6 : SpanFeatureComponent (atomOwner ⟨12204,by decide⟩) 140 (⟨29554761,41943040,by decide,by decide⟩ : ℚ) (⟨498744127,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12204_0_0v (fun _ => activeSpan140) n12204_0_0t6
private theorem n12204_0_0j7 : SpanFeatureComponent (atomOwner ⟨12204,by decide⟩) 140 (⟨29554761,41943040,by decide,by decide⟩ : ℚ) (⟨498744127,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12204_0_0v (by simp) n12204_0_0t7
private theorem n12204_0_0j8 : SpanFeatureComponent (atomOwner ⟨12204,by decide⟩) 140 (⟨29554761,41943040,by decide,by decide⟩ : ℚ) (⟨498744127,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12204_0_0v (by simp) n12204_0_0t8
private theorem n12204_0_0j9 : SpanFeatureComponent (atomOwner ⟨12204,by decide⟩) 140 (⟨29554761,41943040,by decide,by decide⟩ : ℚ) (⟨498744127,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12204_0_0v (by simp) n12204_0_0t9
private theorem n12204_0_0j4 : SpanFeatureComponent (atomOwner ⟨12204,by decide⟩) 140 (⟨29554761,41943040,by decide,by decide⟩ : ℚ) (⟨498744127,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12204_valid endpointValue12205_valid endpointPass12204_4
private theorem n12204_0_0j10 : SpanFeatureComponent (atomOwner ⟨12204,by decide⟩) 140 (⟨29554761,41943040,by decide,by decide⟩ : ℚ) (⟨498744127,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12204_valid endpointValue12205_valid endpointPass12204_10
theorem atomReplay12204 : Numerics.SpanFeatureBounds (atomOwner ⟨12204,by decide⟩) (atomSpan ⟨12204,by decide⟩) (atomLeft ⟨12204,by decide⟩) (atomRight ⟨12204,by decide⟩) := by
  have hs : atomSpan ⟨12204,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12204,by decide⟩ = (⟨29554761,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12204,by decide⟩ = (⟨498744127,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12204_0_0j0
  · exact n12204_0_0j1
  · exact n12204_0_0j2
  · exact n12204_0_0j3
  · exact n12204_0_0j4
  · exact n12204_0_0j5
  · exact n12204_0_0j6
  · exact n12204_0_0j7
  · exact n12204_0_0j8
  · exact n12204_0_0j9
  · exact n12204_0_0j10
private theorem n12205_0_0j0 : SpanFeatureComponent (atomOwner ⟨12205,by decide⟩) 140 (⟨498744127,707788800,by decide,by decide⟩ : ℚ) (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12205_0_0v (by simp) n12205_0_0t0
private theorem n12205_0_0j1 : SpanFeatureComponent (atomOwner ⟨12205,by decide⟩) 140 (⟨498744127,707788800,by decide,by decide⟩ : ℚ) (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12205_0_0v (by simp) n12205_0_0t1
private theorem n12205_0_0j2 : SpanFeatureComponent (atomOwner ⟨12205,by decide⟩) 140 (⟨498744127,707788800,by decide,by decide⟩ : ℚ) (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12205_0_0v (by simp) n12205_0_0t2
private theorem n12205_0_0j3 : SpanFeatureComponent (atomOwner ⟨12205,by decide⟩) 140 (⟨498744127,707788800,by decide,by decide⟩ : ℚ) (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12205_0_0v (by simp) n12205_0_0t3
private theorem n12205_0_0j5 : SpanFeatureComponent (atomOwner ⟨12205,by decide⟩) 140 (⟨498744127,707788800,by decide,by decide⟩ : ℚ) (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12205_0_0v (by simp) n12205_0_0t5
private theorem n12205_0_0j6 : SpanFeatureComponent (atomOwner ⟨12205,by decide⟩) 140 (⟨498744127,707788800,by decide,by decide⟩ : ℚ) (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12205_0_0v (fun _ => activeSpan140) n12205_0_0t6
private theorem n12205_0_0j7 : SpanFeatureComponent (atomOwner ⟨12205,by decide⟩) 140 (⟨498744127,707788800,by decide,by decide⟩ : ℚ) (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12205_0_0v (by simp) n12205_0_0t7
private theorem n12205_0_0j8 : SpanFeatureComponent (atomOwner ⟨12205,by decide⟩) 140 (⟨498744127,707788800,by decide,by decide⟩ : ℚ) (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12205_0_0v (by simp) n12205_0_0t8
private theorem n12205_0_0j9 : SpanFeatureComponent (atomOwner ⟨12205,by decide⟩) 140 (⟨498744127,707788800,by decide,by decide⟩ : ℚ) (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12205_0_0v (by simp) n12205_0_0t9
private theorem n12205_0_0j4 : SpanFeatureComponent (atomOwner ⟨12205,by decide⟩) 140 (⟨498744127,707788800,by decide,by decide⟩ : ℚ) (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12205_valid endpointValue12206_valid endpointPass12205_4
private theorem n12205_0_0j10 : SpanFeatureComponent (atomOwner ⟨12205,by decide⟩) 140 (⟨498744127,707788800,by decide,by decide⟩ : ℚ) (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12205_valid endpointValue12206_valid endpointPass12205_10
theorem atomReplay12205 : Numerics.SpanFeatureBounds (atomOwner ⟨12205,by decide⟩) (atomSpan ⟨12205,by decide⟩) (atomLeft ⟨12205,by decide⟩) (atomRight ⟨12205,by decide⟩) := by
  have hs : atomSpan ⟨12205,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12205,by decide⟩ = (⟨498744127,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12205,by decide⟩ = (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12205_0_0j0
  · exact n12205_0_0j1
  · exact n12205_0_0j2
  · exact n12205_0_0j3
  · exact n12205_0_0j4
  · exact n12205_0_0j5
  · exact n12205_0_0j6
  · exact n12205_0_0j7
  · exact n12205_0_0j8
  · exact n12205_0_0j9
  · exact n12205_0_0j10
private theorem n12206_0_0j0 : SpanFeatureComponent (atomOwner ⟨12206,by decide⟩) 140 (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) (⟨2309069,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12206_0_0v (by simp) n12206_0_0t0
private theorem n12206_0_0j1 : SpanFeatureComponent (atomOwner ⟨12206,by decide⟩) 140 (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) (⟨2309069,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12206_0_0v (by simp) n12206_0_0t1
private theorem n12206_0_0j2 : SpanFeatureComponent (atomOwner ⟨12206,by decide⟩) 140 (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) (⟨2309069,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12206_0_0v (by simp) n12206_0_0t2
private theorem n12206_0_0j3 : SpanFeatureComponent (atomOwner ⟨12206,by decide⟩) 140 (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) (⟨2309069,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12206_0_0v (by simp) n12206_0_0t3
private theorem n12206_0_0j5 : SpanFeatureComponent (atomOwner ⟨12206,by decide⟩) 140 (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) (⟨2309069,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12206_0_0v (by simp) n12206_0_0t5
private theorem n12206_0_0j6 : SpanFeatureComponent (atomOwner ⟨12206,by decide⟩) 140 (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) (⟨2309069,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12206_0_0v (fun _ => activeSpan140) n12206_0_0t6
private theorem n12206_0_0j7 : SpanFeatureComponent (atomOwner ⟨12206,by decide⟩) 140 (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) (⟨2309069,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12206_0_0v (by simp) n12206_0_0t7
private theorem n12206_0_0j8 : SpanFeatureComponent (atomOwner ⟨12206,by decide⟩) 140 (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) (⟨2309069,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12206_0_0v (by simp) n12206_0_0t8
private theorem n12206_0_0j9 : SpanFeatureComponent (atomOwner ⟨12206,by decide⟩) 140 (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) (⟨2309069,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12206_0_0v (by simp) n12206_0_0t9
private theorem n12206_0_0j4 : SpanFeatureComponent (atomOwner ⟨12206,by decide⟩) 140 (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) (⟨2309069,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12206_valid endpointValue12207_valid endpointPass12206_4
private theorem n12206_0_0j10 : SpanFeatureComponent (atomOwner ⟨12206,by decide⟩) 140 (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) (⟨2309069,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12206_valid endpointValue12207_valid endpointPass12206_10
theorem atomReplay12206 : Numerics.SpanFeatureBounds (atomOwner ⟨12206,by decide⟩) (atomSpan ⟨12206,by decide⟩) (atomLeft ⟨12206,by decide⟩) (atomRight ⟨12206,by decide⟩) := by
  have hs : atomSpan ⟨12206,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12206,by decide⟩ = (⟨3990012517,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12206,by decide⟩ = (⟨2309069,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12206_0_0j0
  · exact n12206_0_0j1
  · exact n12206_0_0j2
  · exact n12206_0_0j3
  · exact n12206_0_0j4
  · exact n12206_0_0j5
  · exact n12206_0_0j6
  · exact n12206_0_0j7
  · exact n12206_0_0j8
  · exact n12206_0_0j9
  · exact n12206_0_0j10
private theorem n12207_0_0j0 : SpanFeatureComponent (atomOwner ⟨12207,by decide⟩) 140 (⟨2309069,3276800,by decide,by decide⟩ : ℚ) (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12207_0_0v (by simp) n12207_0_0t0
private theorem n12207_0_0j1 : SpanFeatureComponent (atomOwner ⟨12207,by decide⟩) 140 (⟨2309069,3276800,by decide,by decide⟩ : ℚ) (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12207_0_0v (by simp) n12207_0_0t1
private theorem n12207_0_0j2 : SpanFeatureComponent (atomOwner ⟨12207,by decide⟩) 140 (⟨2309069,3276800,by decide,by decide⟩ : ℚ) (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12207_0_0v (by simp) n12207_0_0t2
private theorem n12207_0_0j3 : SpanFeatureComponent (atomOwner ⟨12207,by decide⟩) 140 (⟨2309069,3276800,by decide,by decide⟩ : ℚ) (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12207_0_0v (by simp) n12207_0_0t3
private theorem n12207_0_0j5 : SpanFeatureComponent (atomOwner ⟨12207,by decide⟩) 140 (⟨2309069,3276800,by decide,by decide⟩ : ℚ) (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12207_0_0v (by simp) n12207_0_0t5
private theorem n12207_0_0j6 : SpanFeatureComponent (atomOwner ⟨12207,by decide⟩) 140 (⟨2309069,3276800,by decide,by decide⟩ : ℚ) (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12207_0_0v (fun _ => activeSpan140) n12207_0_0t6
private theorem n12207_0_0j7 : SpanFeatureComponent (atomOwner ⟨12207,by decide⟩) 140 (⟨2309069,3276800,by decide,by decide⟩ : ℚ) (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12207_0_0v (by simp) n12207_0_0t7
private theorem n12207_0_0j8 : SpanFeatureComponent (atomOwner ⟨12207,by decide⟩) 140 (⟨2309069,3276800,by decide,by decide⟩ : ℚ) (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12207_0_0v (by simp) n12207_0_0t8
private theorem n12207_0_0j9 : SpanFeatureComponent (atomOwner ⟨12207,by decide⟩) 140 (⟨2309069,3276800,by decide,by decide⟩ : ℚ) (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12207_0_0v (by simp) n12207_0_0t9
private theorem n12207_0_0j4 : SpanFeatureComponent (atomOwner ⟨12207,by decide⟩) 140 (⟨2309069,3276800,by decide,by decide⟩ : ℚ) (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12207_valid endpointValue12208_valid endpointPass12207_4
private theorem n12207_0_0j10 : SpanFeatureComponent (atomOwner ⟨12207,by decide⟩) 140 (⟨2309069,3276800,by decide,by decide⟩ : ℚ) (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12207_valid endpointValue12208_valid endpointPass12207_10
theorem atomReplay12207 : Numerics.SpanFeatureBounds (atomOwner ⟨12207,by decide⟩) (atomSpan ⟨12207,by decide⟩) (atomLeft ⟨12207,by decide⟩) (atomRight ⟨12207,by decide⟩) := by
  have hs : atomSpan ⟨12207,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12207,by decide⟩ = (⟨2309069,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12207,by decide⟩ = (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12207_0_0j0
  · exact n12207_0_0j1
  · exact n12207_0_0j2
  · exact n12207_0_0j3
  · exact n12207_0_0j4
  · exact n12207_0_0j5
  · exact n12207_0_0j6
  · exact n12207_0_0j7
  · exact n12207_0_0j8
  · exact n12207_0_0j9
  · exact n12207_0_0j10
private theorem n12208_0_0j0 : SpanFeatureComponent (atomOwner ⟨12208,by decide⟩) 140 (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) (⟨99754657,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12208_0_0v (by simp) n12208_0_0t0
private theorem n12208_0_0j1 : SpanFeatureComponent (atomOwner ⟨12208,by decide⟩) 140 (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) (⟨99754657,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12208_0_0v (by simp) n12208_0_0t1
private theorem n12208_0_0j2 : SpanFeatureComponent (atomOwner ⟨12208,by decide⟩) 140 (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) (⟨99754657,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12208_0_0v (by simp) n12208_0_0t2
private theorem n12208_0_0j3 : SpanFeatureComponent (atomOwner ⟨12208,by decide⟩) 140 (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) (⟨99754657,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12208_0_0v (by simp) n12208_0_0t3
private theorem n12208_0_0j5 : SpanFeatureComponent (atomOwner ⟨12208,by decide⟩) 140 (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) (⟨99754657,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12208_0_0v (by simp) n12208_0_0t5
private theorem n12208_0_0j6 : SpanFeatureComponent (atomOwner ⟨12208,by decide⟩) 140 (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) (⟨99754657,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12208_0_0v (fun _ => activeSpan140) n12208_0_0t6
private theorem n12208_0_0j7 : SpanFeatureComponent (atomOwner ⟨12208,by decide⟩) 140 (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) (⟨99754657,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12208_0_0v (by simp) n12208_0_0t7
private theorem n12208_0_0j8 : SpanFeatureComponent (atomOwner ⟨12208,by decide⟩) 140 (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) (⟨99754657,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12208_0_0v (by simp) n12208_0_0t8
private theorem n12208_0_0j9 : SpanFeatureComponent (atomOwner ⟨12208,by decide⟩) 140 (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) (⟨99754657,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12208_0_0v (by simp) n12208_0_0t9
private theorem n12208_0_0j4 : SpanFeatureComponent (atomOwner ⟨12208,by decide⟩) 140 (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) (⟨99754657,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12208_valid endpointValue12209_valid endpointPass12208_4
private theorem n12208_0_0j10 : SpanFeatureComponent (atomOwner ⟨12208,by decide⟩) 140 (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) (⟨99754657,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12208_valid endpointValue12209_valid endpointPass12208_10
theorem atomReplay12208 : Numerics.SpanFeatureBounds (atomOwner ⟨12208,by decide⟩) (atomSpan ⟨12208,by decide⟩) (atomLeft ⟨12208,by decide⟩) (atomRight ⟨12208,by decide⟩) := by
  have hs : atomSpan ⟨12208,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12208,by decide⟩ = (⟨798025831,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12208,by decide⟩ = (⟨99754657,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12208_0_0j0
  · exact n12208_0_0j1
  · exact n12208_0_0j2
  · exact n12208_0_0j3
  · exact n12208_0_0j4
  · exact n12208_0_0j5
  · exact n12208_0_0j6
  · exact n12208_0_0j7
  · exact n12208_0_0j8
  · exact n12208_0_0j9
  · exact n12208_0_0j10
private theorem n12209_0_0j0 : SpanFeatureComponent (atomOwner ⟨12209,by decide⟩) 140 (⟨99754657,141557760,by decide,by decide⟩ : ℚ) (⟨147786763,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12209_0_0v (by simp) n12209_0_0t0
private theorem n12209_0_0j1 : SpanFeatureComponent (atomOwner ⟨12209,by decide⟩) 140 (⟨99754657,141557760,by decide,by decide⟩ : ℚ) (⟨147786763,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12209_0_0v (by simp) n12209_0_0t1
private theorem n12209_0_0j2 : SpanFeatureComponent (atomOwner ⟨12209,by decide⟩) 140 (⟨99754657,141557760,by decide,by decide⟩ : ℚ) (⟨147786763,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12209_0_0v (by simp) n12209_0_0t2
private theorem n12209_0_0j3 : SpanFeatureComponent (atomOwner ⟨12209,by decide⟩) 140 (⟨99754657,141557760,by decide,by decide⟩ : ℚ) (⟨147786763,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12209_0_0v (by simp) n12209_0_0t3
private theorem n12209_0_0j5 : SpanFeatureComponent (atomOwner ⟨12209,by decide⟩) 140 (⟨99754657,141557760,by decide,by decide⟩ : ℚ) (⟨147786763,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12209_0_0v (by simp) n12209_0_0t5
private theorem n12209_0_0j6 : SpanFeatureComponent (atomOwner ⟨12209,by decide⟩) 140 (⟨99754657,141557760,by decide,by decide⟩ : ℚ) (⟨147786763,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12209_0_0v (fun _ => activeSpan140) n12209_0_0t6
private theorem n12209_0_0j7 : SpanFeatureComponent (atomOwner ⟨12209,by decide⟩) 140 (⟨99754657,141557760,by decide,by decide⟩ : ℚ) (⟨147786763,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12209_0_0v (by simp) n12209_0_0t7
private theorem n12209_0_0j8 : SpanFeatureComponent (atomOwner ⟨12209,by decide⟩) 140 (⟨99754657,141557760,by decide,by decide⟩ : ℚ) (⟨147786763,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12209_0_0v (by simp) n12209_0_0t8
private theorem n12209_0_0j9 : SpanFeatureComponent (atomOwner ⟨12209,by decide⟩) 140 (⟨99754657,141557760,by decide,by decide⟩ : ℚ) (⟨147786763,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12209_0_0v (by simp) n12209_0_0t9
private theorem n12209_0_0j4 : SpanFeatureComponent (atomOwner ⟨12209,by decide⟩) 140 (⟨99754657,141557760,by decide,by decide⟩ : ℚ) (⟨147786763,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12209_valid endpointValue12210_valid endpointPass12209_4
private theorem n12209_0_0j10 : SpanFeatureComponent (atomOwner ⟨12209,by decide⟩) 140 (⟨99754657,141557760,by decide,by decide⟩ : ℚ) (⟨147786763,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12209_valid endpointValue12210_valid endpointPass12209_10
theorem atomReplay12209 : Numerics.SpanFeatureBounds (atomOwner ⟨12209,by decide⟩) (atomSpan ⟨12209,by decide⟩) (atomLeft ⟨12209,by decide⟩) (atomRight ⟨12209,by decide⟩) := by
  have hs : atomSpan ⟨12209,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12209,by decide⟩ = (⟨99754657,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12209,by decide⟩ = (⟨147786763,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12209_0_0j0
  · exact n12209_0_0j1
  · exact n12209_0_0j2
  · exact n12209_0_0j3
  · exact n12209_0_0j4
  · exact n12209_0_0j5
  · exact n12209_0_0j6
  · exact n12209_0_0j7
  · exact n12209_0_0j8
  · exact n12209_0_0j9
  · exact n12209_0_0j10
private theorem n12210_0_0j0 : SpanFeatureComponent (atomOwner ⟨12210,by decide⟩) 140 (⟨147786763,209715200,by decide,by decide⟩ : ℚ) (⟨7793551,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12210_0_0v (by simp) n12210_0_0t0
private theorem n12210_0_0j1 : SpanFeatureComponent (atomOwner ⟨12210,by decide⟩) 140 (⟨147786763,209715200,by decide,by decide⟩ : ℚ) (⟨7793551,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12210_0_0v (by simp) n12210_0_0t1
private theorem n12210_0_0j2 : SpanFeatureComponent (atomOwner ⟨12210,by decide⟩) 140 (⟨147786763,209715200,by decide,by decide⟩ : ℚ) (⟨7793551,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12210_0_0v (by simp) n12210_0_0t2
private theorem n12210_0_0j3 : SpanFeatureComponent (atomOwner ⟨12210,by decide⟩) 140 (⟨147786763,209715200,by decide,by decide⟩ : ℚ) (⟨7793551,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12210_0_0v (by simp) n12210_0_0t3
private theorem n12210_0_0j5 : SpanFeatureComponent (atomOwner ⟨12210,by decide⟩) 140 (⟨147786763,209715200,by decide,by decide⟩ : ℚ) (⟨7793551,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12210_0_0v (by simp) n12210_0_0t5
private theorem n12210_0_0j6 : SpanFeatureComponent (atomOwner ⟨12210,by decide⟩) 140 (⟨147786763,209715200,by decide,by decide⟩ : ℚ) (⟨7793551,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12210_0_0v (fun _ => activeSpan140) n12210_0_0t6
private theorem n12210_0_0j7 : SpanFeatureComponent (atomOwner ⟨12210,by decide⟩) 140 (⟨147786763,209715200,by decide,by decide⟩ : ℚ) (⟨7793551,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12210_0_0v (by simp) n12210_0_0t7
private theorem n12210_0_0j8 : SpanFeatureComponent (atomOwner ⟨12210,by decide⟩) 140 (⟨147786763,209715200,by decide,by decide⟩ : ℚ) (⟨7793551,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12210_0_0v (by simp) n12210_0_0t8
private theorem n12210_0_0j9 : SpanFeatureComponent (atomOwner ⟨12210,by decide⟩) 140 (⟨147786763,209715200,by decide,by decide⟩ : ℚ) (⟨7793551,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12210_0_0v (by simp) n12210_0_0t9
private theorem n12210_0_0j4 : SpanFeatureComponent (atomOwner ⟨12210,by decide⟩) 140 (⟨147786763,209715200,by decide,by decide⟩ : ℚ) (⟨7793551,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12210_valid endpointValue12211_valid endpointPass12210_4
private theorem n12210_0_0j10 : SpanFeatureComponent (atomOwner ⟨12210,by decide⟩) 140 (⟨147786763,209715200,by decide,by decide⟩ : ℚ) (⟨7793551,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12210_valid endpointValue12211_valid endpointPass12210_10
theorem atomReplay12210 : Numerics.SpanFeatureBounds (atomOwner ⟨12210,by decide⟩) (atomSpan ⟨12210,by decide⟩) (atomLeft ⟨12210,by decide⟩) (atomRight ⟨12210,by decide⟩) := by
  have hs : atomSpan ⟨12210,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12210,by decide⟩ = (⟨147786763,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12210,by decide⟩ = (⟨7793551,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12210_0_0j0
  · exact n12210_0_0j1
  · exact n12210_0_0j2
  · exact n12210_0_0j3
  · exact n12210_0_0j4
  · exact n12210_0_0j5
  · exact n12210_0_0j6
  · exact n12210_0_0j7
  · exact n12210_0_0j8
  · exact n12210_0_0j9
  · exact n12210_0_0j10
private theorem n12211_0_0j0 : SpanFeatureComponent (atomOwner ⟨12211,by decide⟩) 140 (⟨7793551,11059200,by decide,by decide⟩ : ℚ) (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12211_0_0v (by simp) n12211_0_0t0
private theorem n12211_0_0j1 : SpanFeatureComponent (atomOwner ⟨12211,by decide⟩) 140 (⟨7793551,11059200,by decide,by decide⟩ : ℚ) (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12211_0_0v (by simp) n12211_0_0t1
private theorem n12211_0_0j2 : SpanFeatureComponent (atomOwner ⟨12211,by decide⟩) 140 (⟨7793551,11059200,by decide,by decide⟩ : ℚ) (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12211_0_0v (by simp) n12211_0_0t2
private theorem n12211_0_0j3 : SpanFeatureComponent (atomOwner ⟨12211,by decide⟩) 140 (⟨7793551,11059200,by decide,by decide⟩ : ℚ) (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12211_0_0v (by simp) n12211_0_0t3
private theorem n12211_0_0j5 : SpanFeatureComponent (atomOwner ⟨12211,by decide⟩) 140 (⟨7793551,11059200,by decide,by decide⟩ : ℚ) (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12211_0_0v (by simp) n12211_0_0t5
private theorem n12211_0_0j6 : SpanFeatureComponent (atomOwner ⟨12211,by decide⟩) 140 (⟨7793551,11059200,by decide,by decide⟩ : ℚ) (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12211_0_0v (fun _ => activeSpan140) n12211_0_0t6
private theorem n12211_0_0j7 : SpanFeatureComponent (atomOwner ⟨12211,by decide⟩) 140 (⟨7793551,11059200,by decide,by decide⟩ : ℚ) (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12211_0_0v (by simp) n12211_0_0t7
private theorem n12211_0_0j8 : SpanFeatureComponent (atomOwner ⟨12211,by decide⟩) 140 (⟨7793551,11059200,by decide,by decide⟩ : ℚ) (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12211_0_0v (by simp) n12211_0_0t8
private theorem n12211_0_0j9 : SpanFeatureComponent (atomOwner ⟨12211,by decide⟩) 140 (⟨7793551,11059200,by decide,by decide⟩ : ℚ) (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12211_0_0v (by simp) n12211_0_0t9
private theorem n12211_0_0j4 : SpanFeatureComponent (atomOwner ⟨12211,by decide⟩) 140 (⟨7793551,11059200,by decide,by decide⟩ : ℚ) (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12211_valid endpointValue12212_valid endpointPass12211_4
private theorem n12211_0_0j10 : SpanFeatureComponent (atomOwner ⟨12211,by decide⟩) 140 (⟨7793551,11059200,by decide,by decide⟩ : ℚ) (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12211_valid endpointValue12212_valid endpointPass12211_10
theorem atomReplay12211 : Numerics.SpanFeatureBounds (atomOwner ⟨12211,by decide⟩) (atomSpan ⟨12211,by decide⟩) (atomLeft ⟨12211,by decide⟩) (atomRight ⟨12211,by decide⟩) := by
  have hs : atomSpan ⟨12211,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12211,by decide⟩ = (⟨7793551,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12211,by decide⟩ = (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12211_0_0j0
  · exact n12211_0_0j1
  · exact n12211_0_0j2
  · exact n12211_0_0j3
  · exact n12211_0_0j4
  · exact n12211_0_0j5
  · exact n12211_0_0j6
  · exact n12211_0_0j7
  · exact n12211_0_0j8
  · exact n12211_0_0j9
  · exact n12211_0_0j10
private theorem n12212_0_0j0 : SpanFeatureComponent (atomOwner ⟨12212,by decide⟩) 140 (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) (⟨3694821,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12212_0_0v (by simp) n12212_0_0t0
private theorem n12212_0_0j1 : SpanFeatureComponent (atomOwner ⟨12212,by decide⟩) 140 (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) (⟨3694821,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12212_0_0v (by simp) n12212_0_0t1
private theorem n12212_0_0j2 : SpanFeatureComponent (atomOwner ⟨12212,by decide⟩) 140 (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) (⟨3694821,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12212_0_0v (by simp) n12212_0_0t2
private theorem n12212_0_0j3 : SpanFeatureComponent (atomOwner ⟨12212,by decide⟩) 140 (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) (⟨3694821,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12212_0_0v (by simp) n12212_0_0t3
private theorem n12212_0_0j5 : SpanFeatureComponent (atomOwner ⟨12212,by decide⟩) 140 (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) (⟨3694821,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12212_0_0v (by simp) n12212_0_0t5
private theorem n12212_0_0j6 : SpanFeatureComponent (atomOwner ⟨12212,by decide⟩) 140 (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) (⟨3694821,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12212_0_0v (fun _ => activeSpan140) n12212_0_0t6
private theorem n12212_0_0j7 : SpanFeatureComponent (atomOwner ⟨12212,by decide⟩) 140 (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) (⟨3694821,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12212_0_0v (by simp) n12212_0_0t7
private theorem n12212_0_0j8 : SpanFeatureComponent (atomOwner ⟨12212,by decide⟩) 140 (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) (⟨3694821,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12212_0_0v (by simp) n12212_0_0t8
private theorem n12212_0_0j9 : SpanFeatureComponent (atomOwner ⟨12212,by decide⟩) 140 (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) (⟨3694821,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12212_0_0v (by simp) n12212_0_0t9
private theorem n12212_0_0j4 : SpanFeatureComponent (atomOwner ⟨12212,by decide⟩) 140 (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) (⟨3694821,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12212_valid endpointValue12213_valid endpointPass12212_4
private theorem n12212_0_0j10 : SpanFeatureComponent (atomOwner ⟨12212,by decide⟩) 140 (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) (⟨3694821,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12212_valid endpointValue12213_valid endpointPass12212_10
theorem atomReplay12212 : Numerics.SpanFeatureBounds (atomOwner ⟨12212,by decide⟩) (atomSpan ⟨12212,by decide⟩) (atomLeft ⟨12212,by decide⟩) (atomRight ⟨12212,by decide⟩) := by
  have hs : atomSpan ⟨12212,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12212,by decide⟩ = (⟨3990352807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12212,by decide⟩ = (⟨3694821,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12212_0_0j0
  · exact n12212_0_0j1
  · exact n12212_0_0j2
  · exact n12212_0_0j3
  · exact n12212_0_0j4
  · exact n12212_0_0j5
  · exact n12212_0_0j6
  · exact n12212_0_0j7
  · exact n12212_0_0j8
  · exact n12212_0_0j9
  · exact n12212_0_0j10
private theorem n12213_0_0j0 : SpanFeatureComponent (atomOwner ⟨12213,by decide⟩) 140 (⟨3694821,5242880,by decide,by decide⟩ : ℚ) (⟨159618389,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12213_0_0v (by simp) n12213_0_0t0
private theorem n12213_0_0j1 : SpanFeatureComponent (atomOwner ⟨12213,by decide⟩) 140 (⟨3694821,5242880,by decide,by decide⟩ : ℚ) (⟨159618389,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12213_0_0v (by simp) n12213_0_0t1
private theorem n12213_0_0j2 : SpanFeatureComponent (atomOwner ⟨12213,by decide⟩) 140 (⟨3694821,5242880,by decide,by decide⟩ : ℚ) (⟨159618389,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12213_0_0v (by simp) n12213_0_0t2
private theorem n12213_0_0j3 : SpanFeatureComponent (atomOwner ⟨12213,by decide⟩) 140 (⟨3694821,5242880,by decide,by decide⟩ : ℚ) (⟨159618389,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12213_0_0v (by simp) n12213_0_0t3
private theorem n12213_0_0j5 : SpanFeatureComponent (atomOwner ⟨12213,by decide⟩) 140 (⟨3694821,5242880,by decide,by decide⟩ : ℚ) (⟨159618389,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12213_0_0v (by simp) n12213_0_0t5
private theorem n12213_0_0j6 : SpanFeatureComponent (atomOwner ⟨12213,by decide⟩) 140 (⟨3694821,5242880,by decide,by decide⟩ : ℚ) (⟨159618389,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12213_0_0v (fun _ => activeSpan140) n12213_0_0t6
private theorem n12213_0_0j7 : SpanFeatureComponent (atomOwner ⟨12213,by decide⟩) 140 (⟨3694821,5242880,by decide,by decide⟩ : ℚ) (⟨159618389,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12213_0_0v (by simp) n12213_0_0t7
private theorem n12213_0_0j8 : SpanFeatureComponent (atomOwner ⟨12213,by decide⟩) 140 (⟨3694821,5242880,by decide,by decide⟩ : ℚ) (⟨159618389,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12213_0_0v (by simp) n12213_0_0t8
private theorem n12213_0_0j9 : SpanFeatureComponent (atomOwner ⟨12213,by decide⟩) 140 (⟨3694821,5242880,by decide,by decide⟩ : ℚ) (⟨159618389,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12213_0_0v (by simp) n12213_0_0t9
private theorem n12213_0_0j4 : SpanFeatureComponent (atomOwner ⟨12213,by decide⟩) 140 (⟨3694821,5242880,by decide,by decide⟩ : ℚ) (⟨159618389,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12213_valid endpointValue12214_valid endpointPass12213_4
private theorem n12213_0_0j10 : SpanFeatureComponent (atomOwner ⟨12213,by decide⟩) 140 (⟨3694821,5242880,by decide,by decide⟩ : ℚ) (⟨159618389,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12213_valid endpointValue12214_valid endpointPass12213_10
theorem atomReplay12213 : Numerics.SpanFeatureBounds (atomOwner ⟨12213,by decide⟩) (atomSpan ⟨12213,by decide⟩) (atomLeft ⟨12213,by decide⟩) (atomRight ⟨12213,by decide⟩) := by
  have hs : atomSpan ⟨12213,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12213,by decide⟩ = (⟨3694821,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12213,by decide⟩ = (⟨159618389,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12213_0_0j0
  · exact n12213_0_0j1
  · exact n12213_0_0j2
  · exact n12213_0_0j3
  · exact n12213_0_0j4
  · exact n12213_0_0j5
  · exact n12213_0_0j6
  · exact n12213_0_0j7
  · exact n12213_0_0j8
  · exact n12213_0_0j9
  · exact n12213_0_0j10
private theorem n12214_0_0j0 : SpanFeatureComponent (atomOwner ⟨12214,by decide⟩) 140 (⟨159618389,226492416,by decide,by decide⟩ : ℚ) (⟨62351749,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12214_0_0v (by simp) n12214_0_0t0
private theorem n12214_0_0j1 : SpanFeatureComponent (atomOwner ⟨12214,by decide⟩) 140 (⟨159618389,226492416,by decide,by decide⟩ : ℚ) (⟨62351749,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12214_0_0v (by simp) n12214_0_0t1
private theorem n12214_0_0j2 : SpanFeatureComponent (atomOwner ⟨12214,by decide⟩) 140 (⟨159618389,226492416,by decide,by decide⟩ : ℚ) (⟨62351749,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12214_0_0v (by simp) n12214_0_0t2
private theorem n12214_0_0j3 : SpanFeatureComponent (atomOwner ⟨12214,by decide⟩) 140 (⟨159618389,226492416,by decide,by decide⟩ : ℚ) (⟨62351749,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12214_0_0v (by simp) n12214_0_0t3
private theorem n12214_0_0j5 : SpanFeatureComponent (atomOwner ⟨12214,by decide⟩) 140 (⟨159618389,226492416,by decide,by decide⟩ : ℚ) (⟨62351749,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12214_0_0v (by simp) n12214_0_0t5
private theorem n12214_0_0j6 : SpanFeatureComponent (atomOwner ⟨12214,by decide⟩) 140 (⟨159618389,226492416,by decide,by decide⟩ : ℚ) (⟨62351749,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12214_0_0v (fun _ => activeSpan140) n12214_0_0t6
private theorem n12214_0_0j7 : SpanFeatureComponent (atomOwner ⟨12214,by decide⟩) 140 (⟨159618389,226492416,by decide,by decide⟩ : ℚ) (⟨62351749,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12214_0_0v (by simp) n12214_0_0t7
private theorem n12214_0_0j8 : SpanFeatureComponent (atomOwner ⟨12214,by decide⟩) 140 (⟨159618389,226492416,by decide,by decide⟩ : ℚ) (⟨62351749,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12214_0_0v (by simp) n12214_0_0t8
private theorem n12214_0_0j9 : SpanFeatureComponent (atomOwner ⟨12214,by decide⟩) 140 (⟨159618389,226492416,by decide,by decide⟩ : ℚ) (⟨62351749,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12214_0_0v (by simp) n12214_0_0t9
private theorem n12214_0_0j4 : SpanFeatureComponent (atomOwner ⟨12214,by decide⟩) 140 (⟨159618389,226492416,by decide,by decide⟩ : ℚ) (⟨62351749,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12214_valid endpointValue12215_valid endpointPass12214_4
private theorem n12214_0_0j10 : SpanFeatureComponent (atomOwner ⟨12214,by decide⟩) 140 (⟨159618389,226492416,by decide,by decide⟩ : ℚ) (⟨62351749,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12214_valid endpointValue12215_valid endpointPass12214_10
theorem atomReplay12214 : Numerics.SpanFeatureBounds (atomOwner ⟨12214,by decide⟩) (atomSpan ⟨12214,by decide⟩) (atomLeft ⟨12214,by decide⟩) (atomRight ⟨12214,by decide⟩) := by
  have hs : atomSpan ⟨12214,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12214,by decide⟩ = (⟨159618389,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12214,by decide⟩ = (⟨62351749,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12214_0_0j0
  · exact n12214_0_0j1
  · exact n12214_0_0j2
  · exact n12214_0_0j3
  · exact n12214_0_0j4
  · exact n12214_0_0j5
  · exact n12214_0_0j6
  · exact n12214_0_0j7
  · exact n12214_0_0j8
  · exact n12214_0_0j9
  · exact n12214_0_0j10
private theorem n12215_0_0j0 : SpanFeatureComponent (atomOwner ⟨12215,by decide⟩) 140 (⟨62351749,88473600,by decide,by decide⟩ : ℚ) (⟨147798641,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12215_0_0v (by simp) n12215_0_0t0
private theorem n12215_0_0j1 : SpanFeatureComponent (atomOwner ⟨12215,by decide⟩) 140 (⟨62351749,88473600,by decide,by decide⟩ : ℚ) (⟨147798641,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12215_0_0v (by simp) n12215_0_0t1
private theorem n12215_0_0j2 : SpanFeatureComponent (atomOwner ⟨12215,by decide⟩) 140 (⟨62351749,88473600,by decide,by decide⟩ : ℚ) (⟨147798641,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12215_0_0v (by simp) n12215_0_0t2
private theorem n12215_0_0j3 : SpanFeatureComponent (atomOwner ⟨12215,by decide⟩) 140 (⟨62351749,88473600,by decide,by decide⟩ : ℚ) (⟨147798641,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12215_0_0v (by simp) n12215_0_0t3
private theorem n12215_0_0j5 : SpanFeatureComponent (atomOwner ⟨12215,by decide⟩) 140 (⟨62351749,88473600,by decide,by decide⟩ : ℚ) (⟨147798641,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12215_0_0v (by simp) n12215_0_0t5
private theorem n12215_0_0j6 : SpanFeatureComponent (atomOwner ⟨12215,by decide⟩) 140 (⟨62351749,88473600,by decide,by decide⟩ : ℚ) (⟨147798641,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12215_0_0v (fun _ => activeSpan140) n12215_0_0t6
private theorem n12215_0_0j7 : SpanFeatureComponent (atomOwner ⟨12215,by decide⟩) 140 (⟨62351749,88473600,by decide,by decide⟩ : ℚ) (⟨147798641,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12215_0_0v (by simp) n12215_0_0t7
private theorem n12215_0_0j8 : SpanFeatureComponent (atomOwner ⟨12215,by decide⟩) 140 (⟨62351749,88473600,by decide,by decide⟩ : ℚ) (⟨147798641,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12215_0_0v (by simp) n12215_0_0t8
private theorem n12215_0_0j9 : SpanFeatureComponent (atomOwner ⟨12215,by decide⟩) 140 (⟨62351749,88473600,by decide,by decide⟩ : ℚ) (⟨147798641,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12215_0_0v (by simp) n12215_0_0t9
private theorem n12215_0_0j4 : SpanFeatureComponent (atomOwner ⟨12215,by decide⟩) 140 (⟨62351749,88473600,by decide,by decide⟩ : ℚ) (⟨147798641,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12215_valid endpointValue12216_valid endpointPass12215_4
private theorem n12215_0_0j10 : SpanFeatureComponent (atomOwner ⟨12215,by decide⟩) 140 (⟨62351749,88473600,by decide,by decide⟩ : ℚ) (⟨147798641,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12215_valid endpointValue12216_valid endpointPass12215_10
theorem atomReplay12215 : Numerics.SpanFeatureBounds (atomOwner ⟨12215,by decide⟩) (atomSpan ⟨12215,by decide⟩) (atomLeft ⟨12215,by decide⟩) (atomRight ⟨12215,by decide⟩) := by
  have hs : atomSpan ⟨12215,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12215,by decide⟩ = (⟨62351749,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12215,by decide⟩ = (⟨147798641,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12215_0_0j0
  · exact n12215_0_0j1
  · exact n12215_0_0j2
  · exact n12215_0_0j3
  · exact n12215_0_0j4
  · exact n12215_0_0j5
  · exact n12215_0_0j6
  · exact n12215_0_0j7
  · exact n12215_0_0j8
  · exact n12215_0_0j9
  · exact n12215_0_0j10
private theorem n12216_0_0j0 : SpanFeatureComponent (atomOwner ⟨12216,by decide⟩) 140 (⟨147798641,209715200,by decide,by decide⟩ : ℚ) (⟨498826729,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12216_0_0v (by simp) n12216_0_0t0
private theorem n12216_0_0j1 : SpanFeatureComponent (atomOwner ⟨12216,by decide⟩) 140 (⟨147798641,209715200,by decide,by decide⟩ : ℚ) (⟨498826729,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12216_0_0v (by simp) n12216_0_0t1
private theorem n12216_0_0j2 : SpanFeatureComponent (atomOwner ⟨12216,by decide⟩) 140 (⟨147798641,209715200,by decide,by decide⟩ : ℚ) (⟨498826729,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12216_0_0v (by simp) n12216_0_0t2
private theorem n12216_0_0j3 : SpanFeatureComponent (atomOwner ⟨12216,by decide⟩) 140 (⟨147798641,209715200,by decide,by decide⟩ : ℚ) (⟨498826729,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12216_0_0v (by simp) n12216_0_0t3
private theorem n12216_0_0j5 : SpanFeatureComponent (atomOwner ⟨12216,by decide⟩) 140 (⟨147798641,209715200,by decide,by decide⟩ : ℚ) (⟨498826729,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12216_0_0v (by simp) n12216_0_0t5
private theorem n12216_0_0j6 : SpanFeatureComponent (atomOwner ⟨12216,by decide⟩) 140 (⟨147798641,209715200,by decide,by decide⟩ : ℚ) (⟨498826729,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12216_0_0v (fun _ => activeSpan140) n12216_0_0t6
private theorem n12216_0_0j7 : SpanFeatureComponent (atomOwner ⟨12216,by decide⟩) 140 (⟨147798641,209715200,by decide,by decide⟩ : ℚ) (⟨498826729,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12216_0_0v (by simp) n12216_0_0t7
private theorem n12216_0_0j8 : SpanFeatureComponent (atomOwner ⟨12216,by decide⟩) 140 (⟨147798641,209715200,by decide,by decide⟩ : ℚ) (⟨498826729,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12216_0_0v (by simp) n12216_0_0t8
private theorem n12216_0_0j9 : SpanFeatureComponent (atomOwner ⟨12216,by decide⟩) 140 (⟨147798641,209715200,by decide,by decide⟩ : ℚ) (⟨498826729,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12216_0_0v (by simp) n12216_0_0t9
private theorem n12216_0_0j4 : SpanFeatureComponent (atomOwner ⟨12216,by decide⟩) 140 (⟨147798641,209715200,by decide,by decide⟩ : ℚ) (⟨498826729,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12216_valid endpointValue12217_valid endpointPass12216_4
private theorem n12216_0_0j10 : SpanFeatureComponent (atomOwner ⟨12216,by decide⟩) 140 (⟨147798641,209715200,by decide,by decide⟩ : ℚ) (⟨498826729,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12216_valid endpointValue12217_valid endpointPass12216_10
theorem atomReplay12216 : Numerics.SpanFeatureBounds (atomOwner ⟨12216,by decide⟩) (atomSpan ⟨12216,by decide⟩) (atomLeft ⟨12216,by decide⟩) (atomRight ⟨12216,by decide⟩) := by
  have hs : atomSpan ⟨12216,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12216,by decide⟩ = (⟨147798641,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12216,by decide⟩ = (⟨498826729,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12216_0_0j0
  · exact n12216_0_0j1
  · exact n12216_0_0j2
  · exact n12216_0_0j3
  · exact n12216_0_0j4
  · exact n12216_0_0j5
  · exact n12216_0_0j6
  · exact n12216_0_0j7
  · exact n12216_0_0j8
  · exact n12216_0_0j9
  · exact n12216_0_0j10
private theorem n12217_0_0j0 : SpanFeatureComponent (atomOwner ⟨12217,by decide⟩) 140 (⟨498826729,707788800,by decide,by decide⟩ : ℚ) (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12217_0_0v (by simp) n12217_0_0t0
private theorem n12217_0_0j1 : SpanFeatureComponent (atomOwner ⟨12217,by decide⟩) 140 (⟨498826729,707788800,by decide,by decide⟩ : ℚ) (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12217_0_0v (by simp) n12217_0_0t1
private theorem n12217_0_0j2 : SpanFeatureComponent (atomOwner ⟨12217,by decide⟩) 140 (⟨498826729,707788800,by decide,by decide⟩ : ℚ) (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12217_0_0v (by simp) n12217_0_0t2
private theorem n12217_0_0j3 : SpanFeatureComponent (atomOwner ⟨12217,by decide⟩) 140 (⟨498826729,707788800,by decide,by decide⟩ : ℚ) (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12217_0_0v (by simp) n12217_0_0t3
private theorem n12217_0_0j5 : SpanFeatureComponent (atomOwner ⟨12217,by decide⟩) 140 (⟨498826729,707788800,by decide,by decide⟩ : ℚ) (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12217_0_0v (by simp) n12217_0_0t5
private theorem n12217_0_0j6 : SpanFeatureComponent (atomOwner ⟨12217,by decide⟩) 140 (⟨498826729,707788800,by decide,by decide⟩ : ℚ) (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12217_0_0v (fun _ => activeSpan140) n12217_0_0t6
private theorem n12217_0_0j7 : SpanFeatureComponent (atomOwner ⟨12217,by decide⟩) 140 (⟨498826729,707788800,by decide,by decide⟩ : ℚ) (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12217_0_0v (by simp) n12217_0_0t7
private theorem n12217_0_0j8 : SpanFeatureComponent (atomOwner ⟨12217,by decide⟩) 140 (⟨498826729,707788800,by decide,by decide⟩ : ℚ) (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12217_0_0v (by simp) n12217_0_0t8
private theorem n12217_0_0j9 : SpanFeatureComponent (atomOwner ⟨12217,by decide⟩) 140 (⟨498826729,707788800,by decide,by decide⟩ : ℚ) (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12217_0_0v (by simp) n12217_0_0t9
private theorem n12217_0_0j4 : SpanFeatureComponent (atomOwner ⟨12217,by decide⟩) 140 (⟨498826729,707788800,by decide,by decide⟩ : ℚ) (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12217_valid endpointValue12218_valid endpointPass12217_4
private theorem n12217_0_0j10 : SpanFeatureComponent (atomOwner ⟨12217,by decide⟩) 140 (⟨498826729,707788800,by decide,by decide⟩ : ℚ) (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12217_valid endpointValue12218_valid endpointPass12217_10
theorem atomReplay12217 : Numerics.SpanFeatureBounds (atomOwner ⟨12217,by decide⟩) (atomSpan ⟨12217,by decide⟩) (atomLeft ⟨12217,by decide⟩) (atomRight ⟨12217,by decide⟩) := by
  have hs : atomSpan ⟨12217,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12217,by decide⟩ = (⟨498826729,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12217,by decide⟩ = (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12217_0_0j0
  · exact n12217_0_0j1
  · exact n12217_0_0j2
  · exact n12217_0_0j3
  · exact n12217_0_0j4
  · exact n12217_0_0j5
  · exact n12217_0_0j6
  · exact n12217_0_0j7
  · exact n12217_0_0j8
  · exact n12217_0_0j9
  · exact n12217_0_0j10
private theorem n12218_0_0j0 : SpanFeatureComponent (atomOwner ⟨12218,by decide⟩) 140 (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) (⟨7217,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12218_0_0v (by simp) n12218_0_0t0
private theorem n12218_0_0j1 : SpanFeatureComponent (atomOwner ⟨12218,by decide⟩) 140 (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) (⟨7217,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12218_0_0v (by simp) n12218_0_0t1
private theorem n12218_0_0j2 : SpanFeatureComponent (atomOwner ⟨12218,by decide⟩) 140 (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) (⟨7217,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12218_0_0v (by simp) n12218_0_0t2
private theorem n12218_0_0j3 : SpanFeatureComponent (atomOwner ⟨12218,by decide⟩) 140 (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) (⟨7217,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12218_0_0v (by simp) n12218_0_0t3
private theorem n12218_0_0j5 : SpanFeatureComponent (atomOwner ⟨12218,by decide⟩) 140 (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) (⟨7217,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12218_0_0v (by simp) n12218_0_0t5
private theorem n12218_0_0j6 : SpanFeatureComponent (atomOwner ⟨12218,by decide⟩) 140 (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) (⟨7217,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12218_0_0v (fun _ => activeSpan140) n12218_0_0t6
private theorem n12218_0_0j7 : SpanFeatureComponent (atomOwner ⟨12218,by decide⟩) 140 (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) (⟨7217,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12218_0_0v (by simp) n12218_0_0t7
private theorem n12218_0_0j8 : SpanFeatureComponent (atomOwner ⟨12218,by decide⟩) 140 (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) (⟨7217,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12218_0_0v (by simp) n12218_0_0t8
private theorem n12218_0_0j9 : SpanFeatureComponent (atomOwner ⟨12218,by decide⟩) 140 (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) (⟨7217,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12218_0_0v (by simp) n12218_0_0t9
private theorem n12218_0_0j4 : SpanFeatureComponent (atomOwner ⟨12218,by decide⟩) 140 (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) (⟨7217,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12218_valid endpointValue12219_valid endpointPass12218_4
private theorem n12218_0_0j10 : SpanFeatureComponent (atomOwner ⟨12218,by decide⟩) 140 (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) (⟨7217,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12218_valid endpointValue12219_valid endpointPass12218_10
theorem atomReplay12218 : Numerics.SpanFeatureBounds (atomOwner ⟨12218,by decide⟩) (atomSpan ⟨12218,by decide⟩) (atomLeft ⟨12218,by decide⟩) (atomRight ⟨12218,by decide⟩) := by
  have hs : atomSpan ⟨12218,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12218,by decide⟩ = (⟨798132701,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12218,by decide⟩ = (⟨7217,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12218_0_0j0
  · exact n12218_0_0j1
  · exact n12218_0_0j2
  · exact n12218_0_0j3
  · exact n12218_0_0j4
  · exact n12218_0_0j5
  · exact n12218_0_0j6
  · exact n12218_0_0j7
  · exact n12218_0_0j8
  · exact n12218_0_0j9
  · exact n12218_0_0j10
private theorem n12219_0_0j0 : SpanFeatureComponent (atomOwner ⟨12219,by decide⟩) 140 (⟨7217,10240,by decide,by decide⟩ : ℚ) (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12219_0_0v (by simp) n12219_0_0t0
private theorem n12219_0_0j1 : SpanFeatureComponent (atomOwner ⟨12219,by decide⟩) 140 (⟨7217,10240,by decide,by decide⟩ : ℚ) (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12219_0_0v (by simp) n12219_0_0t1
private theorem n12219_0_0j2 : SpanFeatureComponent (atomOwner ⟨12219,by decide⟩) 140 (⟨7217,10240,by decide,by decide⟩ : ℚ) (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12219_0_0v (by simp) n12219_0_0t2
private theorem n12219_0_0j3 : SpanFeatureComponent (atomOwner ⟨12219,by decide⟩) 140 (⟨7217,10240,by decide,by decide⟩ : ℚ) (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12219_0_0v (by simp) n12219_0_0t3
private theorem n12219_0_0j5 : SpanFeatureComponent (atomOwner ⟨12219,by decide⟩) 140 (⟨7217,10240,by decide,by decide⟩ : ℚ) (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12219_0_0v (by simp) n12219_0_0t5
private theorem n12219_0_0j6 : SpanFeatureComponent (atomOwner ⟨12219,by decide⟩) 140 (⟨7217,10240,by decide,by decide⟩ : ℚ) (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12219_0_0v (fun _ => activeSpan140) n12219_0_0t6
private theorem n12219_0_0j7 : SpanFeatureComponent (atomOwner ⟨12219,by decide⟩) 140 (⟨7217,10240,by decide,by decide⟩ : ℚ) (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12219_0_0v (by simp) n12219_0_0t7
private theorem n12219_0_0j8 : SpanFeatureComponent (atomOwner ⟨12219,by decide⟩) 140 (⟨7217,10240,by decide,by decide⟩ : ℚ) (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12219_0_0v (by simp) n12219_0_0t8
private theorem n12219_0_0j9 : SpanFeatureComponent (atomOwner ⟨12219,by decide⟩) 140 (⟨7217,10240,by decide,by decide⟩ : ℚ) (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12219_0_0v (by simp) n12219_0_0t9
private theorem n12219_0_0j4 : SpanFeatureComponent (atomOwner ⟨12219,by decide⟩) 140 (⟨7217,10240,by decide,by decide⟩ : ℚ) (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12219_valid endpointValue12220_valid endpointPass12219_4
private theorem n12219_0_0j10 : SpanFeatureComponent (atomOwner ⟨12219,by decide⟩) 140 (⟨7217,10240,by decide,by decide⟩ : ℚ) (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12219_valid endpointValue12220_valid endpointPass12219_10
theorem atomReplay12219 : Numerics.SpanFeatureBounds (atomOwner ⟨12219,by decide⟩) (atomSpan ⟨12219,by decide⟩) (atomLeft ⟨12219,by decide⟩) (atomRight ⟨12219,by decide⟩) := by
  have hs : atomSpan ⟨12219,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12219,by decide⟩ = (⟨7217,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12219,by decide⟩ = (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12219_0_0j0
  · exact n12219_0_0j1
  · exact n12219_0_0j2
  · exact n12219_0_0j3
  · exact n12219_0_0j4
  · exact n12219_0_0j5
  · exact n12219_0_0j6
  · exact n12219_0_0j7
  · exact n12219_0_0j8
  · exact n12219_0_0j9
  · exact n12219_0_0j10
private theorem n12220_0_0j0 : SpanFeatureComponent (atomOwner ⟨12220,by decide⟩) 140 (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) (⟨498850919,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12220_0_0v (by simp) n12220_0_0t0
private theorem n12220_0_0j1 : SpanFeatureComponent (atomOwner ⟨12220,by decide⟩) 140 (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) (⟨498850919,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12220_0_0v (by simp) n12220_0_0t1
private theorem n12220_0_0j2 : SpanFeatureComponent (atomOwner ⟨12220,by decide⟩) 140 (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) (⟨498850919,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12220_0_0v (by simp) n12220_0_0t2
private theorem n12220_0_0j3 : SpanFeatureComponent (atomOwner ⟨12220,by decide⟩) 140 (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) (⟨498850919,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12220_0_0v (by simp) n12220_0_0t3
private theorem n12220_0_0j5 : SpanFeatureComponent (atomOwner ⟨12220,by decide⟩) 140 (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) (⟨498850919,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12220_0_0v (by simp) n12220_0_0t5
private theorem n12220_0_0j6 : SpanFeatureComponent (atomOwner ⟨12220,by decide⟩) 140 (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) (⟨498850919,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12220_0_0v (fun _ => activeSpan140) n12220_0_0t6
private theorem n12220_0_0j7 : SpanFeatureComponent (atomOwner ⟨12220,by decide⟩) 140 (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) (⟨498850919,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12220_0_0v (by simp) n12220_0_0t7
private theorem n12220_0_0j8 : SpanFeatureComponent (atomOwner ⟨12220,by decide⟩) 140 (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) (⟨498850919,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12220_0_0v (by simp) n12220_0_0t8
private theorem n12220_0_0j9 : SpanFeatureComponent (atomOwner ⟨12220,by decide⟩) 140 (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) (⟨498850919,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12220_0_0v (by simp) n12220_0_0t9
private theorem n12220_0_0j4 : SpanFeatureComponent (atomOwner ⟨12220,by decide⟩) 140 (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) (⟨498850919,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12220_valid endpointValue12221_valid endpointPass12220_4
private theorem n12220_0_0j10 : SpanFeatureComponent (atomOwner ⟨12220,by decide⟩) 140 (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) (⟨498850919,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12220_valid endpointValue12221_valid endpointPass12220_10
theorem atomReplay12220 : Numerics.SpanFeatureBounds (atomOwner ⟨12220,by decide⟩) (atomSpan ⟨12220,by decide⟩) (atomLeft ⟨12220,by decide⟩) (atomRight ⟨12220,by decide⟩) := by
  have hs : atomSpan ⟨12220,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12220,by decide⟩ = (⟨3990760271,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12220,by decide⟩ = (⟨498850919,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12220_0_0j0
  · exact n12220_0_0j1
  · exact n12220_0_0j2
  · exact n12220_0_0j3
  · exact n12220_0_0j4
  · exact n12220_0_0j5
  · exact n12220_0_0j6
  · exact n12220_0_0j7
  · exact n12220_0_0j8
  · exact n12220_0_0j9
  · exact n12220_0_0j10
private theorem n12221_0_0j0 : SpanFeatureComponent (atomOwner ⟨12221,by decide⟩) 140 (⟨498850919,707788800,by decide,by decide⟩ : ℚ) (⟨147809391,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12221_0_0v (by simp) n12221_0_0t0
private theorem n12221_0_0j1 : SpanFeatureComponent (atomOwner ⟨12221,by decide⟩) 140 (⟨498850919,707788800,by decide,by decide⟩ : ℚ) (⟨147809391,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12221_0_0v (by simp) n12221_0_0t1
private theorem n12221_0_0j2 : SpanFeatureComponent (atomOwner ⟨12221,by decide⟩) 140 (⟨498850919,707788800,by decide,by decide⟩ : ℚ) (⟨147809391,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12221_0_0v (by simp) n12221_0_0t2
private theorem n12221_0_0j3 : SpanFeatureComponent (atomOwner ⟨12221,by decide⟩) 140 (⟨498850919,707788800,by decide,by decide⟩ : ℚ) (⟨147809391,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12221_0_0v (by simp) n12221_0_0t3
private theorem n12221_0_0j5 : SpanFeatureComponent (atomOwner ⟨12221,by decide⟩) 140 (⟨498850919,707788800,by decide,by decide⟩ : ℚ) (⟨147809391,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12221_0_0v (by simp) n12221_0_0t5
private theorem n12221_0_0j6 : SpanFeatureComponent (atomOwner ⟨12221,by decide⟩) 140 (⟨498850919,707788800,by decide,by decide⟩ : ℚ) (⟨147809391,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12221_0_0v (fun _ => activeSpan140) n12221_0_0t6
private theorem n12221_0_0j7 : SpanFeatureComponent (atomOwner ⟨12221,by decide⟩) 140 (⟨498850919,707788800,by decide,by decide⟩ : ℚ) (⟨147809391,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12221_0_0v (by simp) n12221_0_0t7
private theorem n12221_0_0j8 : SpanFeatureComponent (atomOwner ⟨12221,by decide⟩) 140 (⟨498850919,707788800,by decide,by decide⟩ : ℚ) (⟨147809391,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12221_0_0v (by simp) n12221_0_0t8
private theorem n12221_0_0j9 : SpanFeatureComponent (atomOwner ⟨12221,by decide⟩) 140 (⟨498850919,707788800,by decide,by decide⟩ : ℚ) (⟨147809391,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12221_0_0v (by simp) n12221_0_0t9
private theorem n12221_0_0j4 : SpanFeatureComponent (atomOwner ⟨12221,by decide⟩) 140 (⟨498850919,707788800,by decide,by decide⟩ : ℚ) (⟨147809391,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12221_valid endpointValue12222_valid endpointPass12221_4
private theorem n12221_0_0j10 : SpanFeatureComponent (atomOwner ⟨12221,by decide⟩) 140 (⟨498850919,707788800,by decide,by decide⟩ : ℚ) (⟨147809391,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12221_valid endpointValue12222_valid endpointPass12221_10
theorem atomReplay12221 : Numerics.SpanFeatureBounds (atomOwner ⟨12221,by decide⟩) (atomSpan ⟨12221,by decide⟩) (atomLeft ⟨12221,by decide⟩) (atomRight ⟨12221,by decide⟩) := by
  have hs : atomSpan ⟨12221,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12221,by decide⟩ = (⟨498850919,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12221,by decide⟩ = (⟨147809391,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12221_0_0j0
  · exact n12221_0_0j1
  · exact n12221_0_0j2
  · exact n12221_0_0j3
  · exact n12221_0_0j4
  · exact n12221_0_0j5
  · exact n12221_0_0j6
  · exact n12221_0_0j7
  · exact n12221_0_0j8
  · exact n12221_0_0j9
  · exact n12221_0_0j10
private theorem n12222_0_0j0 : SpanFeatureComponent (atomOwner ⟨12222,by decide⟩) 140 (⟨147809391,209715200,by decide,by decide⟩ : ℚ) (⟨12471559,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12222_0_0v (by simp) n12222_0_0t0
private theorem n12222_0_0j1 : SpanFeatureComponent (atomOwner ⟨12222,by decide⟩) 140 (⟨147809391,209715200,by decide,by decide⟩ : ℚ) (⟨12471559,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12222_0_0v (by simp) n12222_0_0t1
private theorem n12222_0_0j2 : SpanFeatureComponent (atomOwner ⟨12222,by decide⟩) 140 (⟨147809391,209715200,by decide,by decide⟩ : ℚ) (⟨12471559,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12222_0_0v (by simp) n12222_0_0t2
private theorem n12222_0_0j3 : SpanFeatureComponent (atomOwner ⟨12222,by decide⟩) 140 (⟨147809391,209715200,by decide,by decide⟩ : ℚ) (⟨12471559,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12222_0_0v (by simp) n12222_0_0t3
private theorem n12222_0_0j5 : SpanFeatureComponent (atomOwner ⟨12222,by decide⟩) 140 (⟨147809391,209715200,by decide,by decide⟩ : ℚ) (⟨12471559,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12222_0_0v (by simp) n12222_0_0t5
private theorem n12222_0_0j6 : SpanFeatureComponent (atomOwner ⟨12222,by decide⟩) 140 (⟨147809391,209715200,by decide,by decide⟩ : ℚ) (⟨12471559,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12222_0_0v (fun _ => activeSpan140) n12222_0_0t6
private theorem n12222_0_0j7 : SpanFeatureComponent (atomOwner ⟨12222,by decide⟩) 140 (⟨147809391,209715200,by decide,by decide⟩ : ℚ) (⟨12471559,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12222_0_0v (by simp) n12222_0_0t7
private theorem n12222_0_0j8 : SpanFeatureComponent (atomOwner ⟨12222,by decide⟩) 140 (⟨147809391,209715200,by decide,by decide⟩ : ℚ) (⟨12471559,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12222_0_0v (by simp) n12222_0_0t8
private theorem n12222_0_0j9 : SpanFeatureComponent (atomOwner ⟨12222,by decide⟩) 140 (⟨147809391,209715200,by decide,by decide⟩ : ℚ) (⟨12471559,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12222_0_0v (by simp) n12222_0_0t9
private theorem n12222_0_0j4 : SpanFeatureComponent (atomOwner ⟨12222,by decide⟩) 140 (⟨147809391,209715200,by decide,by decide⟩ : ℚ) (⟨12471559,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12222_valid endpointValue12223_valid endpointPass12222_4
private theorem n12222_0_0j10 : SpanFeatureComponent (atomOwner ⟨12222,by decide⟩) 140 (⟨147809391,209715200,by decide,by decide⟩ : ℚ) (⟨12471559,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12222_valid endpointValue12223_valid endpointPass12222_10
theorem atomReplay12222 : Numerics.SpanFeatureBounds (atomOwner ⟨12222,by decide⟩) (atomSpan ⟨12222,by decide⟩) (atomLeft ⟨12222,by decide⟩) (atomRight ⟨12222,by decide⟩) := by
  have hs : atomSpan ⟨12222,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12222,by decide⟩ = (⟨147809391,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12222,by decide⟩ = (⟨12471559,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12222_0_0j0
  · exact n12222_0_0j1
  · exact n12222_0_0j2
  · exact n12222_0_0j3
  · exact n12222_0_0j4
  · exact n12222_0_0j5
  · exact n12222_0_0j6
  · exact n12222_0_0j7
  · exact n12222_0_0j8
  · exact n12222_0_0j9
  · exact n12222_0_0j10
private theorem n12223_0_0j0 : SpanFeatureComponent (atomOwner ⟨12223,by decide⟩) 140 (⟨12471559,17694720,by decide,by decide⟩ : ℚ) (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12223_0_0v (by simp) n12223_0_0t0
private theorem n12223_0_0j1 : SpanFeatureComponent (atomOwner ⟨12223,by decide⟩) 140 (⟨12471559,17694720,by decide,by decide⟩ : ℚ) (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12223_0_0v (by simp) n12223_0_0t1
private theorem n12223_0_0j2 : SpanFeatureComponent (atomOwner ⟨12223,by decide⟩) 140 (⟨12471559,17694720,by decide,by decide⟩ : ℚ) (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12223_0_0v (by simp) n12223_0_0t2
private theorem n12223_0_0j3 : SpanFeatureComponent (atomOwner ⟨12223,by decide⟩) 140 (⟨12471559,17694720,by decide,by decide⟩ : ℚ) (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12223_0_0v (by simp) n12223_0_0t3
private theorem n12223_0_0j5 : SpanFeatureComponent (atomOwner ⟨12223,by decide⟩) 140 (⟨12471559,17694720,by decide,by decide⟩ : ℚ) (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12223_0_0v (by simp) n12223_0_0t5
private theorem n12223_0_0j6 : SpanFeatureComponent (atomOwner ⟨12223,by decide⟩) 140 (⟨12471559,17694720,by decide,by decide⟩ : ℚ) (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12223_0_0v (fun _ => activeSpan140) n12223_0_0t6
private theorem n12223_0_0j7 : SpanFeatureComponent (atomOwner ⟨12223,by decide⟩) 140 (⟨12471559,17694720,by decide,by decide⟩ : ℚ) (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12223_0_0v (by simp) n12223_0_0t7
private theorem n12223_0_0j8 : SpanFeatureComponent (atomOwner ⟨12223,by decide⟩) 140 (⟨12471559,17694720,by decide,by decide⟩ : ℚ) (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12223_0_0v (by simp) n12223_0_0t8
private theorem n12223_0_0j9 : SpanFeatureComponent (atomOwner ⟨12223,by decide⟩) 140 (⟨12471559,17694720,by decide,by decide⟩ : ℚ) (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12223_0_0v (by simp) n12223_0_0t9
private theorem n12223_0_0j4 : SpanFeatureComponent (atomOwner ⟨12223,by decide⟩) 140 (⟨12471559,17694720,by decide,by decide⟩ : ℚ) (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12223_valid endpointValue12224_valid endpointPass12223_4
private theorem n12223_0_0j10 : SpanFeatureComponent (atomOwner ⟨12223,by decide⟩) 140 (⟨12471559,17694720,by decide,by decide⟩ : ℚ) (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12223_valid endpointValue12224_valid endpointPass12223_10
theorem atomReplay12223 : Numerics.SpanFeatureBounds (atomOwner ⟨12223,by decide⟩) (atomSpan ⟨12223,by decide⟩) (atomLeft ⟨12223,by decide⟩) (atomRight ⟨12223,by decide⟩) := by
  have hs : atomSpan ⟨12223,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12223,by decide⟩ = (⟨12471559,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12223,by decide⟩ = (⟨798188663,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12223_0_0j0
  · exact n12223_0_0j1
  · exact n12223_0_0j2
  · exact n12223_0_0j3
  · exact n12223_0_0j4
  · exact n12223_0_0j5
  · exact n12223_0_0j6
  · exact n12223_0_0j7
  · exact n12223_0_0j8
  · exact n12223_0_0j9
  · exact n12223_0_0j10

theorem replayPart381 : CoversIndices AtomReplayed 12192 12224 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12192 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12192
  · intro h
    exact atomReplay12193
  · intro h
    exact atomReplay12194
  · intro h
    exact atomReplay12195
  · intro h
    exact atomReplay12196
  · intro h
    exact atomReplay12197
  · intro h
    exact atomReplay12198
  · intro h
    exact atomReplay12199
  · intro h
    exact atomReplay12200
  · intro h
    exact atomReplay12201
  · intro h
    exact atomReplay12202
  · intro h
    exact atomReplay12203
  · intro h
    exact atomReplay12204
  · intro h
    exact atomReplay12205
  · intro h
    exact atomReplay12206
  · intro h
    exact atomReplay12207
  · intro h
    exact atomReplay12208
  · intro h
    exact atomReplay12209
  · intro h
    exact atomReplay12210
  · intro h
    exact atomReplay12211
  · intro h
    exact atomReplay12212
  · intro h
    exact atomReplay12213
  · intro h
    exact atomReplay12214
  · intro h
    exact atomReplay12215
  · intro h
    exact atomReplay12216
  · intro h
    exact atomReplay12217
  · intro h
    exact atomReplay12218
  · intro h
    exact atomReplay12219
  · intro h
    exact atomReplay12220
  · intro h
    exact atomReplay12221
  · intro h
    exact atomReplay12222
  · intro h
    exact atomReplay12223
end Frankl.CertificateFeature
