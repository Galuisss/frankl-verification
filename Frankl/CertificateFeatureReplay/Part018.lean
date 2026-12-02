import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part018
import Frankl.CertificateFeatureReplay.Part016
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part001
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n576_0_0j0 : SpanFeatureComponent (atomOwner ⟨576,by decide⟩) 2 (⟨3049,276480,by decide,by decide⟩ : ℚ) (⟨4571,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n576_0_0v (by simp) n576_0_0t0
private theorem n576_0_0j1 : SpanFeatureComponent (atomOwner ⟨576,by decide⟩) 2 (⟨3049,276480,by decide,by decide⟩ : ℚ) (⟨4571,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n576_0_0v (by simp) n576_0_0t1
private theorem n576_0_0j2 : SpanFeatureComponent (atomOwner ⟨576,by decide⟩) 2 (⟨3049,276480,by decide,by decide⟩ : ℚ) (⟨4571,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n576_0_0v (by simp) n576_0_0t2
private theorem n576_0_0j3 : SpanFeatureComponent (atomOwner ⟨576,by decide⟩) 2 (⟨3049,276480,by decide,by decide⟩ : ℚ) (⟨4571,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n576_0_0v (by simp) n576_0_0t3
private theorem n576_0_0j5 : SpanFeatureComponent (atomOwner ⟨576,by decide⟩) 2 (⟨3049,276480,by decide,by decide⟩ : ℚ) (⟨4571,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n576_0_0v (by simp) n576_0_0t5
private theorem n576_0_0j6 : SpanFeatureComponent (atomOwner ⟨576,by decide⟩) 2 (⟨3049,276480,by decide,by decide⟩ : ℚ) (⟨4571,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n576_0_0v (fun _ => activeSpan2) n576_0_0t6
private theorem n576_0_0j7 : SpanFeatureComponent (atomOwner ⟨576,by decide⟩) 2 (⟨3049,276480,by decide,by decide⟩ : ℚ) (⟨4571,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n576_0_0v (by simp) n576_0_0t7
private theorem n576_0_0j8 : SpanFeatureComponent (atomOwner ⟨576,by decide⟩) 2 (⟨3049,276480,by decide,by decide⟩ : ℚ) (⟨4571,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n576_0_0v (by simp) n576_0_0t8
private theorem n576_0_0j9 : SpanFeatureComponent (atomOwner ⟨576,by decide⟩) 2 (⟨3049,276480,by decide,by decide⟩ : ℚ) (⟨4571,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n576_0_0v (by simp) n576_0_0t9
private theorem n576_0_0j4 : SpanFeatureComponent (atomOwner ⟨576,by decide⟩) 2 (⟨3049,276480,by decide,by decide⟩ : ℚ) (⟨4571,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue576_valid endpointValue577_valid endpointPass576_4
private theorem n576_0_0j10 : SpanFeatureComponent (atomOwner ⟨576,by decide⟩) 2 (⟨3049,276480,by decide,by decide⟩ : ℚ) (⟨4571,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue576_valid endpointValue577_valid endpointPass576_10
theorem atomReplay576 : Numerics.SpanFeatureBounds (atomOwner ⟨576,by decide⟩) (atomSpan ⟨576,by decide⟩) (atomLeft ⟨576,by decide⟩) (atomRight ⟨576,by decide⟩) := by
  have hs : atomSpan ⟨576,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨576,by decide⟩ = (⟨3049,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨576,by decide⟩ = (⟨4571,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n576_0_0j0
  · exact n576_0_0j1
  · exact n576_0_0j2
  · exact n576_0_0j3
  · exact n576_0_0j4
  · exact n576_0_0j5
  · exact n576_0_0j6
  · exact n576_0_0j7
  · exact n576_0_0j8
  · exact n576_0_0j9
  · exact n576_0_0j10
private theorem n577_0_0j0 : SpanFeatureComponent (atomOwner ⟨577,by decide⟩) 2 (⟨4571,409600,by decide,by decide⟩ : ℚ) (⟨61,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n577_0_0v (by simp) n577_0_0t0
private theorem n577_0_0j1 : SpanFeatureComponent (atomOwner ⟨577,by decide⟩) 2 (⟨4571,409600,by decide,by decide⟩ : ℚ) (⟨61,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n577_0_0v (by simp) n577_0_0t1
private theorem n577_0_0j2 : SpanFeatureComponent (atomOwner ⟨577,by decide⟩) 2 (⟨4571,409600,by decide,by decide⟩ : ℚ) (⟨61,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n577_0_0v (by simp) n577_0_0t2
private theorem n577_0_0j3 : SpanFeatureComponent (atomOwner ⟨577,by decide⟩) 2 (⟨4571,409600,by decide,by decide⟩ : ℚ) (⟨61,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n577_0_0v (by simp) n577_0_0t3
private theorem n577_0_0j5 : SpanFeatureComponent (atomOwner ⟨577,by decide⟩) 2 (⟨4571,409600,by decide,by decide⟩ : ℚ) (⟨61,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n577_0_0v (by simp) n577_0_0t5
private theorem n577_0_0j6 : SpanFeatureComponent (atomOwner ⟨577,by decide⟩) 2 (⟨4571,409600,by decide,by decide⟩ : ℚ) (⟨61,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n577_0_0v (fun _ => activeSpan2) n577_0_0t6
private theorem n577_0_0j7 : SpanFeatureComponent (atomOwner ⟨577,by decide⟩) 2 (⟨4571,409600,by decide,by decide⟩ : ℚ) (⟨61,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n577_0_0v (by simp) n577_0_0t7
private theorem n577_0_0j8 : SpanFeatureComponent (atomOwner ⟨577,by decide⟩) 2 (⟨4571,409600,by decide,by decide⟩ : ℚ) (⟨61,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n577_0_0v (by simp) n577_0_0t8
private theorem n577_0_0j9 : SpanFeatureComponent (atomOwner ⟨577,by decide⟩) 2 (⟨4571,409600,by decide,by decide⟩ : ℚ) (⟨61,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n577_0_0v (by simp) n577_0_0t9
private theorem n577_0_0j4 : SpanFeatureComponent (atomOwner ⟨577,by decide⟩) 2 (⟨4571,409600,by decide,by decide⟩ : ℚ) (⟨61,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue577_valid endpointValue578_valid endpointPass577_4
private theorem n577_0_0j10 : SpanFeatureComponent (atomOwner ⟨577,by decide⟩) 2 (⟨4571,409600,by decide,by decide⟩ : ℚ) (⟨61,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue577_valid endpointValue578_valid endpointPass577_10
theorem atomReplay577 : Numerics.SpanFeatureBounds (atomOwner ⟨577,by decide⟩) (atomSpan ⟨577,by decide⟩) (atomLeft ⟨577,by decide⟩) (atomRight ⟨577,by decide⟩) := by
  have hs : atomSpan ⟨577,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨577,by decide⟩ = (⟨4571,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨577,by decide⟩ = (⟨61,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n577_0_0j0
  · exact n577_0_0j1
  · exact n577_0_0j2
  · exact n577_0_0j3
  · exact n577_0_0j4
  · exact n577_0_0j5
  · exact n577_0_0j6
  · exact n577_0_0j7
  · exact n577_0_0j8
  · exact n577_0_0j9
  · exact n577_0_0j10
private theorem n578_0_0j0 : SpanFeatureComponent (atomOwner ⟨578,by decide⟩) 2 (⟨61,5400,by decide,by decide⟩ : ℚ) (⟨126487,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n578_0_0v (by simp) n578_0_0t0
private theorem n578_0_0j1 : SpanFeatureComponent (atomOwner ⟨578,by decide⟩) 2 (⟨61,5400,by decide,by decide⟩ : ℚ) (⟨126487,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n578_0_0v (by simp) n578_0_0t1
private theorem n578_0_0j2 : SpanFeatureComponent (atomOwner ⟨578,by decide⟩) 2 (⟨61,5400,by decide,by decide⟩ : ℚ) (⟨126487,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n578_0_0v (by simp) n578_0_0t2
private theorem n578_0_0j3 : SpanFeatureComponent (atomOwner ⟨578,by decide⟩) 2 (⟨61,5400,by decide,by decide⟩ : ℚ) (⟨126487,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n578_0_0v (by simp) n578_0_0t3
private theorem n578_0_0j5 : SpanFeatureComponent (atomOwner ⟨578,by decide⟩) 2 (⟨61,5400,by decide,by decide⟩ : ℚ) (⟨126487,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n578_0_0v (by simp) n578_0_0t5
private theorem n578_0_0j6 : SpanFeatureComponent (atomOwner ⟨578,by decide⟩) 2 (⟨61,5400,by decide,by decide⟩ : ℚ) (⟨126487,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n578_0_0v (fun _ => activeSpan2) n578_0_0t6
private theorem n578_0_0j7 : SpanFeatureComponent (atomOwner ⟨578,by decide⟩) 2 (⟨61,5400,by decide,by decide⟩ : ℚ) (⟨126487,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n578_0_0v (by simp) n578_0_0t7
private theorem n578_0_0j8 : SpanFeatureComponent (atomOwner ⟨578,by decide⟩) 2 (⟨61,5400,by decide,by decide⟩ : ℚ) (⟨126487,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n578_0_0v (by simp) n578_0_0t8
private theorem n578_0_0j9 : SpanFeatureComponent (atomOwner ⟨578,by decide⟩) 2 (⟨61,5400,by decide,by decide⟩ : ℚ) (⟨126487,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n578_0_0v (by simp) n578_0_0t9
private theorem n578_0_0j4 : SpanFeatureComponent (atomOwner ⟨578,by decide⟩) 2 (⟨61,5400,by decide,by decide⟩ : ℚ) (⟨126487,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue578_valid endpointValue579_valid endpointPass578_4
private theorem n578_0_0j10 : SpanFeatureComponent (atomOwner ⟨578,by decide⟩) 2 (⟨61,5400,by decide,by decide⟩ : ℚ) (⟨126487,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue578_valid endpointValue579_valid endpointPass578_10
theorem atomReplay578 : Numerics.SpanFeatureBounds (atomOwner ⟨578,by decide⟩) (atomSpan ⟨578,by decide⟩) (atomLeft ⟨578,by decide⟩) (atomRight ⟨578,by decide⟩) := by
  have hs : atomSpan ⟨578,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨578,by decide⟩ = (⟨61,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨578,by decide⟩ = (⟨126487,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n578_0_0j0
  · exact n578_0_0j1
  · exact n578_0_0j2
  · exact n578_0_0j3
  · exact n578_0_0j4
  · exact n578_0_0j5
  · exact n578_0_0j6
  · exact n578_0_0j7
  · exact n578_0_0j8
  · exact n578_0_0j9
  · exact n578_0_0j10
private theorem n579_0_0j0 : SpanFeatureComponent (atomOwner ⟨579,by decide⟩) 2 (⟨126487,11059200,by decide,by decide⟩ : ℚ) (⟨593,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n579_0_0v (by simp) n579_0_0t0
private theorem n579_0_0j1 : SpanFeatureComponent (atomOwner ⟨579,by decide⟩) 2 (⟨126487,11059200,by decide,by decide⟩ : ℚ) (⟨593,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n579_0_0v (by simp) n579_0_0t1
private theorem n579_0_0j2 : SpanFeatureComponent (atomOwner ⟨579,by decide⟩) 2 (⟨126487,11059200,by decide,by decide⟩ : ℚ) (⟨593,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n579_0_0v (by simp) n579_0_0t2
private theorem n579_0_0j3 : SpanFeatureComponent (atomOwner ⟨579,by decide⟩) 2 (⟨126487,11059200,by decide,by decide⟩ : ℚ) (⟨593,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n579_0_0v (by simp) n579_0_0t3
private theorem n579_0_0j5 : SpanFeatureComponent (atomOwner ⟨579,by decide⟩) 2 (⟨126487,11059200,by decide,by decide⟩ : ℚ) (⟨593,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n579_0_0v (by simp) n579_0_0t5
private theorem n579_0_0j6 : SpanFeatureComponent (atomOwner ⟨579,by decide⟩) 2 (⟨126487,11059200,by decide,by decide⟩ : ℚ) (⟨593,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n579_0_0v (fun _ => activeSpan2) n579_0_0t6
private theorem n579_0_0j7 : SpanFeatureComponent (atomOwner ⟨579,by decide⟩) 2 (⟨126487,11059200,by decide,by decide⟩ : ℚ) (⟨593,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n579_0_0v (by simp) n579_0_0t7
private theorem n579_0_0j8 : SpanFeatureComponent (atomOwner ⟨579,by decide⟩) 2 (⟨126487,11059200,by decide,by decide⟩ : ℚ) (⟨593,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n579_0_0v (by simp) n579_0_0t8
private theorem n579_0_0j9 : SpanFeatureComponent (atomOwner ⟨579,by decide⟩) 2 (⟨126487,11059200,by decide,by decide⟩ : ℚ) (⟨593,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n579_0_0v (by simp) n579_0_0t9
private theorem n579_0_0j4 : SpanFeatureComponent (atomOwner ⟨579,by decide⟩) 2 (⟨126487,11059200,by decide,by decide⟩ : ℚ) (⟨593,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue579_valid endpointValue580_valid endpointPass579_4
private theorem n579_0_0j10 : SpanFeatureComponent (atomOwner ⟨579,by decide⟩) 2 (⟨126487,11059200,by decide,by decide⟩ : ℚ) (⟨593,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue579_valid endpointValue580_valid endpointPass579_10
theorem atomReplay579 : Numerics.SpanFeatureBounds (atomOwner ⟨579,by decide⟩) (atomSpan ⟨579,by decide⟩) (atomLeft ⟨579,by decide⟩) (atomRight ⟨579,by decide⟩) := by
  have hs : atomSpan ⟨579,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨579,by decide⟩ = (⟨126487,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨579,by decide⟩ = (⟨593,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n579_0_0j0
  · exact n579_0_0j1
  · exact n579_0_0j2
  · exact n579_0_0j3
  · exact n579_0_0j4
  · exact n579_0_0j5
  · exact n579_0_0j6
  · exact n579_0_0j7
  · exact n579_0_0j8
  · exact n579_0_0j9
  · exact n579_0_0j10
private theorem n580_0_0j0 : SpanFeatureComponent (atomOwner ⟨580,by decide⟩) 2 (⟨593,51200,by decide,by decide⟩ : ℚ) (⟨5189,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n580_0_0v (by simp) n580_0_0t0
private theorem n580_0_0j1 : SpanFeatureComponent (atomOwner ⟨580,by decide⟩) 2 (⟨593,51200,by decide,by decide⟩ : ℚ) (⟨5189,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n580_0_0v (by simp) n580_0_0t1
private theorem n580_0_0j2 : SpanFeatureComponent (atomOwner ⟨580,by decide⟩) 2 (⟨593,51200,by decide,by decide⟩ : ℚ) (⟨5189,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n580_0_0v (by simp) n580_0_0t2
private theorem n580_0_0j3 : SpanFeatureComponent (atomOwner ⟨580,by decide⟩) 2 (⟨593,51200,by decide,by decide⟩ : ℚ) (⟨5189,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n580_0_0v (by simp) n580_0_0t3
private theorem n580_0_0j5 : SpanFeatureComponent (atomOwner ⟨580,by decide⟩) 2 (⟨593,51200,by decide,by decide⟩ : ℚ) (⟨5189,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n580_0_0v (by simp) n580_0_0t5
private theorem n580_0_0j6 : SpanFeatureComponent (atomOwner ⟨580,by decide⟩) 2 (⟨593,51200,by decide,by decide⟩ : ℚ) (⟨5189,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n580_0_0v (fun _ => activeSpan2) n580_0_0t6
private theorem n580_0_0j7 : SpanFeatureComponent (atomOwner ⟨580,by decide⟩) 2 (⟨593,51200,by decide,by decide⟩ : ℚ) (⟨5189,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n580_0_0v (by simp) n580_0_0t7
private theorem n580_0_0j8 : SpanFeatureComponent (atomOwner ⟨580,by decide⟩) 2 (⟨593,51200,by decide,by decide⟩ : ℚ) (⟨5189,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n580_0_0v (by simp) n580_0_0t8
private theorem n580_0_0j9 : SpanFeatureComponent (atomOwner ⟨580,by decide⟩) 2 (⟨593,51200,by decide,by decide⟩ : ℚ) (⟨5189,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n580_0_0v (by simp) n580_0_0t9
private theorem n580_0_0j4 : SpanFeatureComponent (atomOwner ⟨580,by decide⟩) 2 (⟨593,51200,by decide,by decide⟩ : ℚ) (⟨5189,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue580_valid endpointValue581_valid endpointPass580_4
private theorem n580_0_0j10 : SpanFeatureComponent (atomOwner ⟨580,by decide⟩) 2 (⟨593,51200,by decide,by decide⟩ : ℚ) (⟨5189,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue580_valid endpointValue581_valid endpointPass580_10
theorem atomReplay580 : Numerics.SpanFeatureBounds (atomOwner ⟨580,by decide⟩) (atomSpan ⟨580,by decide⟩) (atomLeft ⟨580,by decide⟩) (atomRight ⟨580,by decide⟩) := by
  have hs : atomSpan ⟨580,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨580,by decide⟩ = (⟨593,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨580,by decide⟩ = (⟨5189,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n580_0_0j0
  · exact n580_0_0j1
  · exact n580_0_0j2
  · exact n580_0_0j3
  · exact n580_0_0j4
  · exact n580_0_0j5
  · exact n580_0_0j6
  · exact n580_0_0j7
  · exact n580_0_0j8
  · exact n580_0_0j9
  · exact n580_0_0j10
private theorem n581_0_0j0 : SpanFeatureComponent (atomOwner ⟨581,by decide⟩) 2 (⟨5189,442368,by decide,by decide⟩ : ℚ) (⟨2053,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n581_0_0v (by simp) n581_0_0t0
private theorem n581_0_0j1 : SpanFeatureComponent (atomOwner ⟨581,by decide⟩) 2 (⟨5189,442368,by decide,by decide⟩ : ℚ) (⟨2053,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n581_0_0v (by simp) n581_0_0t1
private theorem n581_0_0j2 : SpanFeatureComponent (atomOwner ⟨581,by decide⟩) 2 (⟨5189,442368,by decide,by decide⟩ : ℚ) (⟨2053,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n581_0_0v (by simp) n581_0_0t2
private theorem n581_0_0j3 : SpanFeatureComponent (atomOwner ⟨581,by decide⟩) 2 (⟨5189,442368,by decide,by decide⟩ : ℚ) (⟨2053,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n581_0_0v (by simp) n581_0_0t3
private theorem n581_0_0j5 : SpanFeatureComponent (atomOwner ⟨581,by decide⟩) 2 (⟨5189,442368,by decide,by decide⟩ : ℚ) (⟨2053,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n581_0_0v (by simp) n581_0_0t5
private theorem n581_0_0j6 : SpanFeatureComponent (atomOwner ⟨581,by decide⟩) 2 (⟨5189,442368,by decide,by decide⟩ : ℚ) (⟨2053,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n581_0_0v (fun _ => activeSpan2) n581_0_0t6
private theorem n581_0_0j7 : SpanFeatureComponent (atomOwner ⟨581,by decide⟩) 2 (⟨5189,442368,by decide,by decide⟩ : ℚ) (⟨2053,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n581_0_0v (by simp) n581_0_0t7
private theorem n581_0_0j8 : SpanFeatureComponent (atomOwner ⟨581,by decide⟩) 2 (⟨5189,442368,by decide,by decide⟩ : ℚ) (⟨2053,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n581_0_0v (by simp) n581_0_0t8
private theorem n581_0_0j9 : SpanFeatureComponent (atomOwner ⟨581,by decide⟩) 2 (⟨5189,442368,by decide,by decide⟩ : ℚ) (⟨2053,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n581_0_0v (by simp) n581_0_0t9
private theorem n581_0_0j4 : SpanFeatureComponent (atomOwner ⟨581,by decide⟩) 2 (⟨5189,442368,by decide,by decide⟩ : ℚ) (⟨2053,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue581_valid endpointValue582_valid endpointPass581_4
private theorem n581_0_0j10 : SpanFeatureComponent (atomOwner ⟨581,by decide⟩) 2 (⟨5189,442368,by decide,by decide⟩ : ℚ) (⟨2053,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue581_valid endpointValue582_valid endpointPass581_10
theorem atomReplay581 : Numerics.SpanFeatureBounds (atomOwner ⟨581,by decide⟩) (atomSpan ⟨581,by decide⟩) (atomLeft ⟨581,by decide⟩) (atomRight ⟨581,by decide⟩) := by
  have hs : atomSpan ⟨581,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨581,by decide⟩ = (⟨5189,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨581,by decide⟩ = (⟨2053,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n581_0_0j0
  · exact n581_0_0j1
  · exact n581_0_0j2
  · exact n581_0_0j3
  · exact n581_0_0j4
  · exact n581_0_0j5
  · exact n581_0_0j6
  · exact n581_0_0j7
  · exact n581_0_0j8
  · exact n581_0_0j9
  · exact n581_0_0j10
private theorem n582_0_0j0 : SpanFeatureComponent (atomOwner ⟨582,by decide⟩) 2 (⟨2053,172800,by decide,by decide⟩ : ℚ) (⟨4929,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n582_0_0v (by simp) n582_0_0t0
private theorem n582_0_0j1 : SpanFeatureComponent (atomOwner ⟨582,by decide⟩) 2 (⟨2053,172800,by decide,by decide⟩ : ℚ) (⟨4929,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n582_0_0v (by simp) n582_0_0t1
private theorem n582_0_0j2 : SpanFeatureComponent (atomOwner ⟨582,by decide⟩) 2 (⟨2053,172800,by decide,by decide⟩ : ℚ) (⟨4929,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n582_0_0v (by simp) n582_0_0t2
private theorem n582_0_0j3 : SpanFeatureComponent (atomOwner ⟨582,by decide⟩) 2 (⟨2053,172800,by decide,by decide⟩ : ℚ) (⟨4929,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n582_0_0v (by simp) n582_0_0t3
private theorem n582_0_0j5 : SpanFeatureComponent (atomOwner ⟨582,by decide⟩) 2 (⟨2053,172800,by decide,by decide⟩ : ℚ) (⟨4929,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n582_0_0v (by simp) n582_0_0t5
private theorem n582_0_0j6 : SpanFeatureComponent (atomOwner ⟨582,by decide⟩) 2 (⟨2053,172800,by decide,by decide⟩ : ℚ) (⟨4929,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n582_0_0v (fun _ => activeSpan2) n582_0_0t6
private theorem n582_0_0j7 : SpanFeatureComponent (atomOwner ⟨582,by decide⟩) 2 (⟨2053,172800,by decide,by decide⟩ : ℚ) (⟨4929,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n582_0_0v (by simp) n582_0_0t7
private theorem n582_0_0j8 : SpanFeatureComponent (atomOwner ⟨582,by decide⟩) 2 (⟨2053,172800,by decide,by decide⟩ : ℚ) (⟨4929,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n582_0_0v (by simp) n582_0_0t8
private theorem n582_0_0j9 : SpanFeatureComponent (atomOwner ⟨582,by decide⟩) 2 (⟨2053,172800,by decide,by decide⟩ : ℚ) (⟨4929,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n582_0_0v (by simp) n582_0_0t9
private theorem n582_0_0j4 : SpanFeatureComponent (atomOwner ⟨582,by decide⟩) 2 (⟨2053,172800,by decide,by decide⟩ : ℚ) (⟨4929,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue582_valid endpointValue583_valid endpointPass582_4
private theorem n582_0_0j10 : SpanFeatureComponent (atomOwner ⟨582,by decide⟩) 2 (⟨2053,172800,by decide,by decide⟩ : ℚ) (⟨4929,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue582_valid endpointValue583_valid endpointPass582_10
theorem atomReplay582 : Numerics.SpanFeatureBounds (atomOwner ⟨582,by decide⟩) (atomSpan ⟨582,by decide⟩) (atomLeft ⟨582,by decide⟩) (atomRight ⟨582,by decide⟩) := by
  have hs : atomSpan ⟨582,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨582,by decide⟩ = (⟨2053,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨582,by decide⟩ = (⟨4929,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n582_0_0j0
  · exact n582_0_0j1
  · exact n582_0_0j2
  · exact n582_0_0j3
  · exact n582_0_0j4
  · exact n582_0_0j5
  · exact n582_0_0j6
  · exact n582_0_0j7
  · exact n582_0_0j8
  · exact n582_0_0j9
  · exact n582_0_0j10
private theorem n583_0_0j0 : SpanFeatureComponent (atomOwner ⟨583,by decide⟩) 2 (⟨4929,409600,by decide,by decide⟩ : ℚ) (⟨16849,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n583_0_0v (by simp) n583_0_0t0
private theorem n583_0_0j1 : SpanFeatureComponent (atomOwner ⟨583,by decide⟩) 2 (⟨4929,409600,by decide,by decide⟩ : ℚ) (⟨16849,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n583_0_0v (by simp) n583_0_0t1
private theorem n583_0_0j2 : SpanFeatureComponent (atomOwner ⟨583,by decide⟩) 2 (⟨4929,409600,by decide,by decide⟩ : ℚ) (⟨16849,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n583_0_0v (by simp) n583_0_0t2
private theorem n583_0_0j3 : SpanFeatureComponent (atomOwner ⟨583,by decide⟩) 2 (⟨4929,409600,by decide,by decide⟩ : ℚ) (⟨16849,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n583_0_0v (by simp) n583_0_0t3
private theorem n583_0_0j5 : SpanFeatureComponent (atomOwner ⟨583,by decide⟩) 2 (⟨4929,409600,by decide,by decide⟩ : ℚ) (⟨16849,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n583_0_0v (by simp) n583_0_0t5
private theorem n583_0_0j6 : SpanFeatureComponent (atomOwner ⟨583,by decide⟩) 2 (⟨4929,409600,by decide,by decide⟩ : ℚ) (⟨16849,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n583_0_0v (fun _ => activeSpan2) n583_0_0t6
private theorem n583_0_0j7 : SpanFeatureComponent (atomOwner ⟨583,by decide⟩) 2 (⟨4929,409600,by decide,by decide⟩ : ℚ) (⟨16849,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n583_0_0v (by simp) n583_0_0t7
private theorem n583_0_0j8 : SpanFeatureComponent (atomOwner ⟨583,by decide⟩) 2 (⟨4929,409600,by decide,by decide⟩ : ℚ) (⟨16849,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n583_0_0v (by simp) n583_0_0t8
private theorem n583_0_0j9 : SpanFeatureComponent (atomOwner ⟨583,by decide⟩) 2 (⟨4929,409600,by decide,by decide⟩ : ℚ) (⟨16849,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n583_0_0v (by simp) n583_0_0t9
private theorem n583_0_0j4 : SpanFeatureComponent (atomOwner ⟨583,by decide⟩) 2 (⟨4929,409600,by decide,by decide⟩ : ℚ) (⟨16849,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue583_valid endpointValue584_valid endpointPass583_4
private theorem n583_0_0j10 : SpanFeatureComponent (atomOwner ⟨583,by decide⟩) 2 (⟨4929,409600,by decide,by decide⟩ : ℚ) (⟨16849,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue583_valid endpointValue584_valid endpointPass583_10
theorem atomReplay583 : Numerics.SpanFeatureBounds (atomOwner ⟨583,by decide⟩) (atomSpan ⟨583,by decide⟩) (atomLeft ⟨583,by decide⟩) (atomRight ⟨583,by decide⟩) := by
  have hs : atomSpan ⟨583,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨583,by decide⟩ = (⟨4929,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨583,by decide⟩ = (⟨16849,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n583_0_0j0
  · exact n583_0_0j1
  · exact n583_0_0j2
  · exact n583_0_0j3
  · exact n583_0_0j4
  · exact n583_0_0j5
  · exact n583_0_0j6
  · exact n583_0_0j7
  · exact n583_0_0j8
  · exact n583_0_0j9
  · exact n583_0_0j10
private theorem n584_0_0j0 : SpanFeatureComponent (atomOwner ⟨584,by decide⟩) 2 (⟨16849,1382400,by decide,by decide⟩ : ℚ) (⟨136513,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n584_0_0v (by simp) n584_0_0t0
private theorem n584_0_0j1 : SpanFeatureComponent (atomOwner ⟨584,by decide⟩) 2 (⟨16849,1382400,by decide,by decide⟩ : ℚ) (⟨136513,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n584_0_0v (by simp) n584_0_0t1
private theorem n584_0_0j2 : SpanFeatureComponent (atomOwner ⟨584,by decide⟩) 2 (⟨16849,1382400,by decide,by decide⟩ : ℚ) (⟨136513,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n584_0_0v (by simp) n584_0_0t2
private theorem n584_0_0j3 : SpanFeatureComponent (atomOwner ⟨584,by decide⟩) 2 (⟨16849,1382400,by decide,by decide⟩ : ℚ) (⟨136513,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n584_0_0v (by simp) n584_0_0t3
private theorem n584_0_0j5 : SpanFeatureComponent (atomOwner ⟨584,by decide⟩) 2 (⟨16849,1382400,by decide,by decide⟩ : ℚ) (⟨136513,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n584_0_0v (by simp) n584_0_0t5
private theorem n584_0_0j6 : SpanFeatureComponent (atomOwner ⟨584,by decide⟩) 2 (⟨16849,1382400,by decide,by decide⟩ : ℚ) (⟨136513,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n584_0_0v (fun _ => activeSpan2) n584_0_0t6
private theorem n584_0_0j7 : SpanFeatureComponent (atomOwner ⟨584,by decide⟩) 2 (⟨16849,1382400,by decide,by decide⟩ : ℚ) (⟨136513,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n584_0_0v (by simp) n584_0_0t7
private theorem n584_0_0j8 : SpanFeatureComponent (atomOwner ⟨584,by decide⟩) 2 (⟨16849,1382400,by decide,by decide⟩ : ℚ) (⟨136513,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n584_0_0v (by simp) n584_0_0t8
private theorem n584_0_0j9 : SpanFeatureComponent (atomOwner ⟨584,by decide⟩) 2 (⟨16849,1382400,by decide,by decide⟩ : ℚ) (⟨136513,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n584_0_0v (by simp) n584_0_0t9
private theorem n584_0_0j4 : SpanFeatureComponent (atomOwner ⟨584,by decide⟩) 2 (⟨16849,1382400,by decide,by decide⟩ : ℚ) (⟨136513,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue584_valid endpointValue585_valid endpointPass584_4
private theorem n584_0_0j10 : SpanFeatureComponent (atomOwner ⟨584,by decide⟩) 2 (⟨16849,1382400,by decide,by decide⟩ : ℚ) (⟨136513,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue584_valid endpointValue585_valid endpointPass584_10
theorem atomReplay584 : Numerics.SpanFeatureBounds (atomOwner ⟨584,by decide⟩) (atomSpan ⟨584,by decide⟩) (atomLeft ⟨584,by decide⟩) (atomRight ⟨584,by decide⟩) := by
  have hs : atomSpan ⟨584,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨584,by decide⟩ = (⟨16849,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨584,by decide⟩ = (⟨136513,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n584_0_0j0
  · exact n584_0_0j1
  · exact n584_0_0j2
  · exact n584_0_0j3
  · exact n584_0_0j4
  · exact n584_0_0j5
  · exact n584_0_0j6
  · exact n584_0_0j7
  · exact n584_0_0j8
  · exact n584_0_0j9
  · exact n584_0_0j10
private theorem n585_0_0j0 : SpanFeatureComponent (atomOwner ⟨585,by decide⟩) 2 (⟨136513,11059200,by decide,by decide⟩ : ℚ) (⟨1,80,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n585_0_0v (by simp) n585_0_0t0
private theorem n585_0_0j1 : SpanFeatureComponent (atomOwner ⟨585,by decide⟩) 2 (⟨136513,11059200,by decide,by decide⟩ : ℚ) (⟨1,80,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n585_0_0v (by simp) n585_0_0t1
private theorem n585_0_0j2 : SpanFeatureComponent (atomOwner ⟨585,by decide⟩) 2 (⟨136513,11059200,by decide,by decide⟩ : ℚ) (⟨1,80,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n585_0_0v (by simp) n585_0_0t2
private theorem n585_0_0j3 : SpanFeatureComponent (atomOwner ⟨585,by decide⟩) 2 (⟨136513,11059200,by decide,by decide⟩ : ℚ) (⟨1,80,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n585_0_0v (by simp) n585_0_0t3
private theorem n585_0_0j5 : SpanFeatureComponent (atomOwner ⟨585,by decide⟩) 2 (⟨136513,11059200,by decide,by decide⟩ : ℚ) (⟨1,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n585_0_0v (by simp) n585_0_0t5
private theorem n585_0_0j6 : SpanFeatureComponent (atomOwner ⟨585,by decide⟩) 2 (⟨136513,11059200,by decide,by decide⟩ : ℚ) (⟨1,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n585_0_0v (fun _ => activeSpan2) n585_0_0t6
private theorem n585_0_0j7 : SpanFeatureComponent (atomOwner ⟨585,by decide⟩) 2 (⟨136513,11059200,by decide,by decide⟩ : ℚ) (⟨1,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n585_0_0v (by simp) n585_0_0t7
private theorem n585_0_0j8 : SpanFeatureComponent (atomOwner ⟨585,by decide⟩) 2 (⟨136513,11059200,by decide,by decide⟩ : ℚ) (⟨1,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n585_0_0v (by simp) n585_0_0t8
private theorem n585_0_0j9 : SpanFeatureComponent (atomOwner ⟨585,by decide⟩) 2 (⟨136513,11059200,by decide,by decide⟩ : ℚ) (⟨1,80,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n585_0_0v (by simp) n585_0_0t9
private theorem n585_0_0j4 : SpanFeatureComponent (atomOwner ⟨585,by decide⟩) 2 (⟨136513,11059200,by decide,by decide⟩ : ℚ) (⟨1,80,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue585_valid endpointValue586_valid endpointPass585_4
private theorem n585_0_0j10 : SpanFeatureComponent (atomOwner ⟨585,by decide⟩) 2 (⟨136513,11059200,by decide,by decide⟩ : ℚ) (⟨1,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue585_valid endpointValue586_valid endpointPass585_10
theorem atomReplay585 : Numerics.SpanFeatureBounds (atomOwner ⟨585,by decide⟩) (atomSpan ⟨585,by decide⟩) (atomLeft ⟨585,by decide⟩) (atomRight ⟨585,by decide⟩) := by
  have hs : atomSpan ⟨585,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨585,by decide⟩ = (⟨136513,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨585,by decide⟩ = (⟨1,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n585_0_0j0
  · exact n585_0_0j1
  · exact n585_0_0j2
  · exact n585_0_0j3
  · exact n585_0_0j4
  · exact n585_0_0j5
  · exact n585_0_0j6
  · exact n585_0_0j7
  · exact n585_0_0j8
  · exact n585_0_0j9
  · exact n585_0_0j10
private theorem n586_0_0j0 : SpanFeatureComponent (atomOwner ⟨586,by decide⟩) 2 (⟨1,80,by decide,by decide⟩ : ℚ) (⟨139967,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n586_0_0v (by simp) n586_0_0t0
private theorem n586_0_0j1 : SpanFeatureComponent (atomOwner ⟨586,by decide⟩) 2 (⟨1,80,by decide,by decide⟩ : ℚ) (⟨139967,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n586_0_0v (by simp) n586_0_0t1
private theorem n586_0_0j2 : SpanFeatureComponent (atomOwner ⟨586,by decide⟩) 2 (⟨1,80,by decide,by decide⟩ : ℚ) (⟨139967,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n586_0_0v (by simp) n586_0_0t2
private theorem n586_0_0j3 : SpanFeatureComponent (atomOwner ⟨586,by decide⟩) 2 (⟨1,80,by decide,by decide⟩ : ℚ) (⟨139967,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n586_0_0v (by simp) n586_0_0t3
private theorem n586_0_0j5 : SpanFeatureComponent (atomOwner ⟨586,by decide⟩) 2 (⟨1,80,by decide,by decide⟩ : ℚ) (⟨139967,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n586_0_0v (by simp) n586_0_0t5
private theorem n586_0_0j6 : SpanFeatureComponent (atomOwner ⟨586,by decide⟩) 2 (⟨1,80,by decide,by decide⟩ : ℚ) (⟨139967,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n586_0_0v (fun _ => activeSpan2) n586_0_0t6
private theorem n586_0_0j7 : SpanFeatureComponent (atomOwner ⟨586,by decide⟩) 2 (⟨1,80,by decide,by decide⟩ : ℚ) (⟨139967,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n586_0_0v (by simp) n586_0_0t7
private theorem n586_0_0j8 : SpanFeatureComponent (atomOwner ⟨586,by decide⟩) 2 (⟨1,80,by decide,by decide⟩ : ℚ) (⟨139967,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n586_0_0v (by simp) n586_0_0t8
private theorem n586_0_0j9 : SpanFeatureComponent (atomOwner ⟨586,by decide⟩) 2 (⟨1,80,by decide,by decide⟩ : ℚ) (⟨139967,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n586_0_0v (by simp) n586_0_0t9
private theorem n586_0_0j4 : SpanFeatureComponent (atomOwner ⟨586,by decide⟩) 2 (⟨1,80,by decide,by decide⟩ : ℚ) (⟨139967,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue586_valid endpointValue587_valid endpointPass586_4
private theorem n586_0_0j10 : SpanFeatureComponent (atomOwner ⟨586,by decide⟩) 2 (⟨1,80,by decide,by decide⟩ : ℚ) (⟨139967,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue586_valid endpointValue587_valid endpointPass586_10
theorem atomReplay586 : Numerics.SpanFeatureBounds (atomOwner ⟨586,by decide⟩) (atomSpan ⟨586,by decide⟩) (atomLeft ⟨586,by decide⟩) (atomRight ⟨586,by decide⟩) := by
  have hs : atomSpan ⟨586,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨586,by decide⟩ = (⟨1,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨586,by decide⟩ = (⟨139967,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n586_0_0j0
  · exact n586_0_0j1
  · exact n586_0_0j2
  · exact n586_0_0j3
  · exact n586_0_0j4
  · exact n586_0_0j5
  · exact n586_0_0j6
  · exact n586_0_0j7
  · exact n586_0_0j8
  · exact n586_0_0j9
  · exact n586_0_0j10
private theorem n587_0_0j0 : SpanFeatureComponent (atomOwner ⟨587,by decide⟩) 2 (⟨139967,11059200,by decide,by decide⟩ : ℚ) (⟨17711,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n587_0_0v (by simp) n587_0_0t0
private theorem n587_0_0j1 : SpanFeatureComponent (atomOwner ⟨587,by decide⟩) 2 (⟨139967,11059200,by decide,by decide⟩ : ℚ) (⟨17711,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n587_0_0v (by simp) n587_0_0t1
private theorem n587_0_0j2 : SpanFeatureComponent (atomOwner ⟨587,by decide⟩) 2 (⟨139967,11059200,by decide,by decide⟩ : ℚ) (⟨17711,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n587_0_0v (by simp) n587_0_0t2
private theorem n587_0_0j3 : SpanFeatureComponent (atomOwner ⟨587,by decide⟩) 2 (⟨139967,11059200,by decide,by decide⟩ : ℚ) (⟨17711,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n587_0_0v (by simp) n587_0_0t3
private theorem n587_0_0j5 : SpanFeatureComponent (atomOwner ⟨587,by decide⟩) 2 (⟨139967,11059200,by decide,by decide⟩ : ℚ) (⟨17711,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n587_0_0v (by simp) n587_0_0t5
private theorem n587_0_0j6 : SpanFeatureComponent (atomOwner ⟨587,by decide⟩) 2 (⟨139967,11059200,by decide,by decide⟩ : ℚ) (⟨17711,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n587_0_0v (fun _ => activeSpan2) n587_0_0t6
private theorem n587_0_0j7 : SpanFeatureComponent (atomOwner ⟨587,by decide⟩) 2 (⟨139967,11059200,by decide,by decide⟩ : ℚ) (⟨17711,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n587_0_0v (by simp) n587_0_0t7
private theorem n587_0_0j8 : SpanFeatureComponent (atomOwner ⟨587,by decide⟩) 2 (⟨139967,11059200,by decide,by decide⟩ : ℚ) (⟨17711,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n587_0_0v (by simp) n587_0_0t8
private theorem n587_0_0j9 : SpanFeatureComponent (atomOwner ⟨587,by decide⟩) 2 (⟨139967,11059200,by decide,by decide⟩ : ℚ) (⟨17711,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n587_0_0v (by simp) n587_0_0t9
private theorem n587_0_0j4 : SpanFeatureComponent (atomOwner ⟨587,by decide⟩) 2 (⟨139967,11059200,by decide,by decide⟩ : ℚ) (⟨17711,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue587_valid endpointValue588_valid endpointPass587_4
private theorem n587_0_0j10 : SpanFeatureComponent (atomOwner ⟨587,by decide⟩) 2 (⟨139967,11059200,by decide,by decide⟩ : ℚ) (⟨17711,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue587_valid endpointValue588_valid endpointPass587_10
theorem atomReplay587 : Numerics.SpanFeatureBounds (atomOwner ⟨587,by decide⟩) (atomSpan ⟨587,by decide⟩) (atomLeft ⟨587,by decide⟩) (atomRight ⟨587,by decide⟩) := by
  have hs : atomSpan ⟨587,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨587,by decide⟩ = (⟨139967,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨587,by decide⟩ = (⟨17711,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n587_0_0j0
  · exact n587_0_0j1
  · exact n587_0_0j2
  · exact n587_0_0j3
  · exact n587_0_0j4
  · exact n587_0_0j5
  · exact n587_0_0j6
  · exact n587_0_0j7
  · exact n587_0_0j8
  · exact n587_0_0j9
  · exact n587_0_0j10
private theorem n588_0_0j0 : SpanFeatureComponent (atomOwner ⟨588,by decide⟩) 2 (⟨17711,1382400,by decide,by decide⟩ : ℚ) (⟨5311,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n588_0_0v (by simp) n588_0_0t0
private theorem n588_0_0j1 : SpanFeatureComponent (atomOwner ⟨588,by decide⟩) 2 (⟨17711,1382400,by decide,by decide⟩ : ℚ) (⟨5311,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n588_0_0v (by simp) n588_0_0t1
private theorem n588_0_0j2 : SpanFeatureComponent (atomOwner ⟨588,by decide⟩) 2 (⟨17711,1382400,by decide,by decide⟩ : ℚ) (⟨5311,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n588_0_0v (by simp) n588_0_0t2
private theorem n588_0_0j3 : SpanFeatureComponent (atomOwner ⟨588,by decide⟩) 2 (⟨17711,1382400,by decide,by decide⟩ : ℚ) (⟨5311,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n588_0_0v (by simp) n588_0_0t3
private theorem n588_0_0j5 : SpanFeatureComponent (atomOwner ⟨588,by decide⟩) 2 (⟨17711,1382400,by decide,by decide⟩ : ℚ) (⟨5311,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n588_0_0v (by simp) n588_0_0t5
private theorem n588_0_0j6 : SpanFeatureComponent (atomOwner ⟨588,by decide⟩) 2 (⟨17711,1382400,by decide,by decide⟩ : ℚ) (⟨5311,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n588_0_0v (fun _ => activeSpan2) n588_0_0t6
private theorem n588_0_0j7 : SpanFeatureComponent (atomOwner ⟨588,by decide⟩) 2 (⟨17711,1382400,by decide,by decide⟩ : ℚ) (⟨5311,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n588_0_0v (by simp) n588_0_0t7
private theorem n588_0_0j8 : SpanFeatureComponent (atomOwner ⟨588,by decide⟩) 2 (⟨17711,1382400,by decide,by decide⟩ : ℚ) (⟨5311,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n588_0_0v (by simp) n588_0_0t8
private theorem n588_0_0j9 : SpanFeatureComponent (atomOwner ⟨588,by decide⟩) 2 (⟨17711,1382400,by decide,by decide⟩ : ℚ) (⟨5311,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n588_0_0v (by simp) n588_0_0t9
private theorem n588_0_0j4 : SpanFeatureComponent (atomOwner ⟨588,by decide⟩) 2 (⟨17711,1382400,by decide,by decide⟩ : ℚ) (⟨5311,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue588_valid endpointValue589_valid endpointPass588_4
private theorem n588_0_0j10 : SpanFeatureComponent (atomOwner ⟨588,by decide⟩) 2 (⟨17711,1382400,by decide,by decide⟩ : ℚ) (⟨5311,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue588_valid endpointValue589_valid endpointPass588_10
theorem atomReplay588 : Numerics.SpanFeatureBounds (atomOwner ⟨588,by decide⟩) (atomSpan ⟨588,by decide⟩) (atomLeft ⟨588,by decide⟩) (atomRight ⟨588,by decide⟩) := by
  have hs : atomSpan ⟨588,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨588,by decide⟩ = (⟨17711,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨588,by decide⟩ = (⟨5311,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n588_0_0j0
  · exact n588_0_0j1
  · exact n588_0_0j2
  · exact n588_0_0j3
  · exact n588_0_0j4
  · exact n588_0_0j5
  · exact n588_0_0j6
  · exact n588_0_0j7
  · exact n588_0_0j8
  · exact n588_0_0j9
  · exact n588_0_0j10
private theorem n589_0_0j0 : SpanFeatureComponent (atomOwner ⟨589,by decide⟩) 2 (⟨5311,409600,by decide,by decide⟩ : ℚ) (⟨2267,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n589_0_0v (by simp) n589_0_0t0
private theorem n589_0_0j1 : SpanFeatureComponent (atomOwner ⟨589,by decide⟩) 2 (⟨5311,409600,by decide,by decide⟩ : ℚ) (⟨2267,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n589_0_0v (by simp) n589_0_0t1
private theorem n589_0_0j2 : SpanFeatureComponent (atomOwner ⟨589,by decide⟩) 2 (⟨5311,409600,by decide,by decide⟩ : ℚ) (⟨2267,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n589_0_0v (by simp) n589_0_0t2
private theorem n589_0_0j3 : SpanFeatureComponent (atomOwner ⟨589,by decide⟩) 2 (⟨5311,409600,by decide,by decide⟩ : ℚ) (⟨2267,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n589_0_0v (by simp) n589_0_0t3
private theorem n589_0_0j5 : SpanFeatureComponent (atomOwner ⟨589,by decide⟩) 2 (⟨5311,409600,by decide,by decide⟩ : ℚ) (⟨2267,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n589_0_0v (by simp) n589_0_0t5
private theorem n589_0_0j6 : SpanFeatureComponent (atomOwner ⟨589,by decide⟩) 2 (⟨5311,409600,by decide,by decide⟩ : ℚ) (⟨2267,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n589_0_0v (fun _ => activeSpan2) n589_0_0t6
private theorem n589_0_0j7 : SpanFeatureComponent (atomOwner ⟨589,by decide⟩) 2 (⟨5311,409600,by decide,by decide⟩ : ℚ) (⟨2267,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n589_0_0v (by simp) n589_0_0t7
private theorem n589_0_0j8 : SpanFeatureComponent (atomOwner ⟨589,by decide⟩) 2 (⟨5311,409600,by decide,by decide⟩ : ℚ) (⟨2267,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n589_0_0v (by simp) n589_0_0t8
private theorem n589_0_0j9 : SpanFeatureComponent (atomOwner ⟨589,by decide⟩) 2 (⟨5311,409600,by decide,by decide⟩ : ℚ) (⟨2267,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n589_0_0v (by simp) n589_0_0t9
private theorem n589_0_0j4 : SpanFeatureComponent (atomOwner ⟨589,by decide⟩) 2 (⟨5311,409600,by decide,by decide⟩ : ℚ) (⟨2267,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue589_valid endpointValue590_valid endpointPass589_4
private theorem n589_0_0j10 : SpanFeatureComponent (atomOwner ⟨589,by decide⟩) 2 (⟨5311,409600,by decide,by decide⟩ : ℚ) (⟨2267,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue589_valid endpointValue590_valid endpointPass589_10
theorem atomReplay589 : Numerics.SpanFeatureBounds (atomOwner ⟨589,by decide⟩) (atomSpan ⟨589,by decide⟩) (atomLeft ⟨589,by decide⟩) (atomRight ⟨589,by decide⟩) := by
  have hs : atomSpan ⟨589,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨589,by decide⟩ = (⟨5311,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨589,by decide⟩ = (⟨2267,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n589_0_0j0
  · exact n589_0_0j1
  · exact n589_0_0j2
  · exact n589_0_0j3
  · exact n589_0_0j4
  · exact n589_0_0j5
  · exact n589_0_0j6
  · exact n589_0_0j7
  · exact n589_0_0j8
  · exact n589_0_0j9
  · exact n589_0_0j10
private theorem n590_0_0j0 : SpanFeatureComponent (atomOwner ⟨590,by decide⟩) 2 (⟨2267,172800,by decide,by decide⟩ : ℚ) (⟨29351,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n590_0_0v (by simp) n590_0_0t0
private theorem n590_0_0j1 : SpanFeatureComponent (atomOwner ⟨590,by decide⟩) 2 (⟨2267,172800,by decide,by decide⟩ : ℚ) (⟨29351,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n590_0_0v (by simp) n590_0_0t1
private theorem n590_0_0j2 : SpanFeatureComponent (atomOwner ⟨590,by decide⟩) 2 (⟨2267,172800,by decide,by decide⟩ : ℚ) (⟨29351,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n590_0_0v (by simp) n590_0_0t2
private theorem n590_0_0j3 : SpanFeatureComponent (atomOwner ⟨590,by decide⟩) 2 (⟨2267,172800,by decide,by decide⟩ : ℚ) (⟨29351,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n590_0_0v (by simp) n590_0_0t3
private theorem n590_0_0j5 : SpanFeatureComponent (atomOwner ⟨590,by decide⟩) 2 (⟨2267,172800,by decide,by decide⟩ : ℚ) (⟨29351,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n590_0_0v (by simp) n590_0_0t5
private theorem n590_0_0j6 : SpanFeatureComponent (atomOwner ⟨590,by decide⟩) 2 (⟨2267,172800,by decide,by decide⟩ : ℚ) (⟨29351,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n590_0_0v (fun _ => activeSpan2) n590_0_0t6
private theorem n590_0_0j7 : SpanFeatureComponent (atomOwner ⟨590,by decide⟩) 2 (⟨2267,172800,by decide,by decide⟩ : ℚ) (⟨29351,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n590_0_0v (by simp) n590_0_0t7
private theorem n590_0_0j8 : SpanFeatureComponent (atomOwner ⟨590,by decide⟩) 2 (⟨2267,172800,by decide,by decide⟩ : ℚ) (⟨29351,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n590_0_0v (by simp) n590_0_0t8
private theorem n590_0_0j9 : SpanFeatureComponent (atomOwner ⟨590,by decide⟩) 2 (⟨2267,172800,by decide,by decide⟩ : ℚ) (⟨29351,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n590_0_0v (by simp) n590_0_0t9
private theorem n590_0_0j4 : SpanFeatureComponent (atomOwner ⟨590,by decide⟩) 2 (⟨2267,172800,by decide,by decide⟩ : ℚ) (⟨29351,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue590_valid endpointValue591_valid endpointPass590_4
private theorem n590_0_0j10 : SpanFeatureComponent (atomOwner ⟨590,by decide⟩) 2 (⟨2267,172800,by decide,by decide⟩ : ℚ) (⟨29351,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue590_valid endpointValue591_valid endpointPass590_10
theorem atomReplay590 : Numerics.SpanFeatureBounds (atomOwner ⟨590,by decide⟩) (atomSpan ⟨590,by decide⟩) (atomLeft ⟨590,by decide⟩) (atomRight ⟨590,by decide⟩) := by
  have hs : atomSpan ⟨590,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨590,by decide⟩ = (⟨2267,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨590,by decide⟩ = (⟨29351,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n590_0_0j0
  · exact n590_0_0j1
  · exact n590_0_0j2
  · exact n590_0_0j3
  · exact n590_0_0j4
  · exact n590_0_0j5
  · exact n590_0_0j6
  · exact n590_0_0j7
  · exact n590_0_0j8
  · exact n590_0_0j9
  · exact n590_0_0j10
private theorem n591_0_0j0 : SpanFeatureComponent (atomOwner ⟨591,by decide⟩) 2 (⟨29351,2211840,by decide,by decide⟩ : ℚ) (⟨687,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n591_0_0v (by simp) n591_0_0t0
private theorem n591_0_0j1 : SpanFeatureComponent (atomOwner ⟨591,by decide⟩) 2 (⟨29351,2211840,by decide,by decide⟩ : ℚ) (⟨687,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n591_0_0v (by simp) n591_0_0t1
private theorem n591_0_0j2 : SpanFeatureComponent (atomOwner ⟨591,by decide⟩) 2 (⟨29351,2211840,by decide,by decide⟩ : ℚ) (⟨687,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n591_0_0v (by simp) n591_0_0t2
private theorem n591_0_0j3 : SpanFeatureComponent (atomOwner ⟨591,by decide⟩) 2 (⟨29351,2211840,by decide,by decide⟩ : ℚ) (⟨687,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n591_0_0v (by simp) n591_0_0t3
private theorem n591_0_0j5 : SpanFeatureComponent (atomOwner ⟨591,by decide⟩) 2 (⟨29351,2211840,by decide,by decide⟩ : ℚ) (⟨687,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n591_0_0v (by simp) n591_0_0t5
private theorem n591_0_0j6 : SpanFeatureComponent (atomOwner ⟨591,by decide⟩) 2 (⟨29351,2211840,by decide,by decide⟩ : ℚ) (⟨687,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n591_0_0v (fun _ => activeSpan2) n591_0_0t6
private theorem n591_0_0j7 : SpanFeatureComponent (atomOwner ⟨591,by decide⟩) 2 (⟨29351,2211840,by decide,by decide⟩ : ℚ) (⟨687,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n591_0_0v (by simp) n591_0_0t7
private theorem n591_0_0j8 : SpanFeatureComponent (atomOwner ⟨591,by decide⟩) 2 (⟨29351,2211840,by decide,by decide⟩ : ℚ) (⟨687,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n591_0_0v (by simp) n591_0_0t8
private theorem n591_0_0j9 : SpanFeatureComponent (atomOwner ⟨591,by decide⟩) 2 (⟨29351,2211840,by decide,by decide⟩ : ℚ) (⟨687,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n591_0_0v (by simp) n591_0_0t9
private theorem n591_0_0j4 : SpanFeatureComponent (atomOwner ⟨591,by decide⟩) 2 (⟨29351,2211840,by decide,by decide⟩ : ℚ) (⟨687,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue591_valid endpointValue592_valid endpointPass591_4
private theorem n591_0_0j10 : SpanFeatureComponent (atomOwner ⟨591,by decide⟩) 2 (⟨29351,2211840,by decide,by decide⟩ : ℚ) (⟨687,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue591_valid endpointValue592_valid endpointPass591_10
theorem atomReplay591 : Numerics.SpanFeatureBounds (atomOwner ⟨591,by decide⟩) (atomSpan ⟨591,by decide⟩) (atomLeft ⟨591,by decide⟩) (atomRight ⟨591,by decide⟩) := by
  have hs : atomSpan ⟨591,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨591,by decide⟩ = (⟨29351,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨591,by decide⟩ = (⟨687,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n591_0_0j0
  · exact n591_0_0j1
  · exact n591_0_0j2
  · exact n591_0_0j3
  · exact n591_0_0j4
  · exact n591_0_0j5
  · exact n591_0_0j6
  · exact n591_0_0j7
  · exact n591_0_0j8
  · exact n591_0_0j9
  · exact n591_0_0j10
private theorem n592_0_0j0 : SpanFeatureComponent (atomOwner ⟨592,by decide⟩) 2 (⟨687,51200,by decide,by decide⟩ : ℚ) (⟨149993,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n592_0_0v (by simp) n592_0_0t0
private theorem n592_0_0j1 : SpanFeatureComponent (atomOwner ⟨592,by decide⟩) 2 (⟨687,51200,by decide,by decide⟩ : ℚ) (⟨149993,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n592_0_0v (by simp) n592_0_0t1
private theorem n592_0_0j2 : SpanFeatureComponent (atomOwner ⟨592,by decide⟩) 2 (⟨687,51200,by decide,by decide⟩ : ℚ) (⟨149993,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n592_0_0v (by simp) n592_0_0t2
private theorem n592_0_0j3 : SpanFeatureComponent (atomOwner ⟨592,by decide⟩) 2 (⟨687,51200,by decide,by decide⟩ : ℚ) (⟨149993,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n592_0_0v (by simp) n592_0_0t3
private theorem n592_0_0j5 : SpanFeatureComponent (atomOwner ⟨592,by decide⟩) 2 (⟨687,51200,by decide,by decide⟩ : ℚ) (⟨149993,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n592_0_0v (by simp) n592_0_0t5
private theorem n592_0_0j6 : SpanFeatureComponent (atomOwner ⟨592,by decide⟩) 2 (⟨687,51200,by decide,by decide⟩ : ℚ) (⟨149993,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n592_0_0v (fun _ => activeSpan2) n592_0_0t6
private theorem n592_0_0j7 : SpanFeatureComponent (atomOwner ⟨592,by decide⟩) 2 (⟨687,51200,by decide,by decide⟩ : ℚ) (⟨149993,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n592_0_0v (by simp) n592_0_0t7
private theorem n592_0_0j8 : SpanFeatureComponent (atomOwner ⟨592,by decide⟩) 2 (⟨687,51200,by decide,by decide⟩ : ℚ) (⟨149993,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n592_0_0v (by simp) n592_0_0t8
private theorem n592_0_0j9 : SpanFeatureComponent (atomOwner ⟨592,by decide⟩) 2 (⟨687,51200,by decide,by decide⟩ : ℚ) (⟨149993,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n592_0_0v (by simp) n592_0_0t9
private theorem n592_0_0j4 : SpanFeatureComponent (atomOwner ⟨592,by decide⟩) 2 (⟨687,51200,by decide,by decide⟩ : ℚ) (⟨149993,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue592_valid endpointValue593_valid endpointPass592_4
private theorem n592_0_0j10 : SpanFeatureComponent (atomOwner ⟨592,by decide⟩) 2 (⟨687,51200,by decide,by decide⟩ : ℚ) (⟨149993,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue592_valid endpointValue593_valid endpointPass592_10
theorem atomReplay592 : Numerics.SpanFeatureBounds (atomOwner ⟨592,by decide⟩) (atomSpan ⟨592,by decide⟩) (atomLeft ⟨592,by decide⟩) (atomRight ⟨592,by decide⟩) := by
  have hs : atomSpan ⟨592,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨592,by decide⟩ = (⟨687,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨592,by decide⟩ = (⟨149993,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n592_0_0j0
  · exact n592_0_0j1
  · exact n592_0_0j2
  · exact n592_0_0j3
  · exact n592_0_0j4
  · exact n592_0_0j5
  · exact n592_0_0j6
  · exact n592_0_0j7
  · exact n592_0_0j8
  · exact n592_0_0j9
  · exact n592_0_0j10
private theorem n593_0_0j0 : SpanFeatureComponent (atomOwner ⟨593,by decide⟩) 2 (⟨149993,11059200,by decide,by decide⟩ : ℚ) (⟨37,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n593_0_0v (by simp) n593_0_0t0
private theorem n593_0_0j1 : SpanFeatureComponent (atomOwner ⟨593,by decide⟩) 2 (⟨149993,11059200,by decide,by decide⟩ : ℚ) (⟨37,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n593_0_0v (by simp) n593_0_0t1
private theorem n593_0_0j2 : SpanFeatureComponent (atomOwner ⟨593,by decide⟩) 2 (⟨149993,11059200,by decide,by decide⟩ : ℚ) (⟨37,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n593_0_0v (by simp) n593_0_0t2
private theorem n593_0_0j3 : SpanFeatureComponent (atomOwner ⟨593,by decide⟩) 2 (⟨149993,11059200,by decide,by decide⟩ : ℚ) (⟨37,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n593_0_0v (by simp) n593_0_0t3
private theorem n593_0_0j5 : SpanFeatureComponent (atomOwner ⟨593,by decide⟩) 2 (⟨149993,11059200,by decide,by decide⟩ : ℚ) (⟨37,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n593_0_0v (by simp) n593_0_0t5
private theorem n593_0_0j6 : SpanFeatureComponent (atomOwner ⟨593,by decide⟩) 2 (⟨149993,11059200,by decide,by decide⟩ : ℚ) (⟨37,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n593_0_0v (fun _ => activeSpan2) n593_0_0t6
private theorem n593_0_0j7 : SpanFeatureComponent (atomOwner ⟨593,by decide⟩) 2 (⟨149993,11059200,by decide,by decide⟩ : ℚ) (⟨37,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n593_0_0v (by simp) n593_0_0t7
private theorem n593_0_0j8 : SpanFeatureComponent (atomOwner ⟨593,by decide⟩) 2 (⟨149993,11059200,by decide,by decide⟩ : ℚ) (⟨37,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n593_0_0v (by simp) n593_0_0t8
private theorem n593_0_0j9 : SpanFeatureComponent (atomOwner ⟨593,by decide⟩) 2 (⟨149993,11059200,by decide,by decide⟩ : ℚ) (⟨37,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n593_0_0v (by simp) n593_0_0t9
private theorem n593_0_0j4 : SpanFeatureComponent (atomOwner ⟨593,by decide⟩) 2 (⟨149993,11059200,by decide,by decide⟩ : ℚ) (⟨37,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue593_valid endpointValue594_valid endpointPass593_4
private theorem n593_0_0j10 : SpanFeatureComponent (atomOwner ⟨593,by decide⟩) 2 (⟨149993,11059200,by decide,by decide⟩ : ℚ) (⟨37,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue593_valid endpointValue594_valid endpointPass593_10
theorem atomReplay593 : Numerics.SpanFeatureBounds (atomOwner ⟨593,by decide⟩) (atomSpan ⟨593,by decide⟩) (atomLeft ⟨593,by decide⟩) (atomRight ⟨593,by decide⟩) := by
  have hs : atomSpan ⟨593,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨593,by decide⟩ = (⟨149993,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨593,by decide⟩ = (⟨37,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n593_0_0j0
  · exact n593_0_0j1
  · exact n593_0_0j2
  · exact n593_0_0j3
  · exact n593_0_0j4
  · exact n593_0_0j5
  · exact n593_0_0j6
  · exact n593_0_0j7
  · exact n593_0_0j8
  · exact n593_0_0j9
  · exact n593_0_0j10
private theorem n594_0_0j0 : SpanFeatureComponent (atomOwner ⟨594,by decide⟩) 2 (⟨37,2700,by decide,by decide⟩ : ℚ) (⟨5669,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n594_0_0v (by simp) n594_0_0t0
private theorem n594_0_0j1 : SpanFeatureComponent (atomOwner ⟨594,by decide⟩) 2 (⟨37,2700,by decide,by decide⟩ : ℚ) (⟨5669,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n594_0_0v (by simp) n594_0_0t1
private theorem n594_0_0j2 : SpanFeatureComponent (atomOwner ⟨594,by decide⟩) 2 (⟨37,2700,by decide,by decide⟩ : ℚ) (⟨5669,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n594_0_0v (by simp) n594_0_0t2
private theorem n594_0_0j3 : SpanFeatureComponent (atomOwner ⟨594,by decide⟩) 2 (⟨37,2700,by decide,by decide⟩ : ℚ) (⟨5669,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n594_0_0v (by simp) n594_0_0t3
private theorem n594_0_0j5 : SpanFeatureComponent (atomOwner ⟨594,by decide⟩) 2 (⟨37,2700,by decide,by decide⟩ : ℚ) (⟨5669,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n594_0_0v (by simp) n594_0_0t5
private theorem n594_0_0j6 : SpanFeatureComponent (atomOwner ⟨594,by decide⟩) 2 (⟨37,2700,by decide,by decide⟩ : ℚ) (⟨5669,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n594_0_0v (fun _ => activeSpan2) n594_0_0t6
private theorem n594_0_0j7 : SpanFeatureComponent (atomOwner ⟨594,by decide⟩) 2 (⟨37,2700,by decide,by decide⟩ : ℚ) (⟨5669,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n594_0_0v (by simp) n594_0_0t7
private theorem n594_0_0j8 : SpanFeatureComponent (atomOwner ⟨594,by decide⟩) 2 (⟨37,2700,by decide,by decide⟩ : ℚ) (⟨5669,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n594_0_0v (by simp) n594_0_0t8
private theorem n594_0_0j9 : SpanFeatureComponent (atomOwner ⟨594,by decide⟩) 2 (⟨37,2700,by decide,by decide⟩ : ℚ) (⟨5669,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n594_0_0v (by simp) n594_0_0t9
private theorem n594_0_0j4 : SpanFeatureComponent (atomOwner ⟨594,by decide⟩) 2 (⟨37,2700,by decide,by decide⟩ : ℚ) (⟨5669,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue594_valid endpointValue595_valid endpointPass594_4
private theorem n594_0_0j10 : SpanFeatureComponent (atomOwner ⟨594,by decide⟩) 2 (⟨37,2700,by decide,by decide⟩ : ℚ) (⟨5669,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue594_valid endpointValue595_valid endpointPass594_10
theorem atomReplay594 : Numerics.SpanFeatureBounds (atomOwner ⟨594,by decide⟩) (atomSpan ⟨594,by decide⟩) (atomLeft ⟨594,by decide⟩) (atomRight ⟨594,by decide⟩) := by
  have hs : atomSpan ⟨594,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨594,by decide⟩ = (⟨37,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨594,by decide⟩ = (⟨5669,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n594_0_0j0
  · exact n594_0_0j1
  · exact n594_0_0j2
  · exact n594_0_0j3
  · exact n594_0_0j4
  · exact n594_0_0j5
  · exact n594_0_0j6
  · exact n594_0_0j7
  · exact n594_0_0j8
  · exact n594_0_0j9
  · exact n594_0_0j10
private theorem n595_0_0j0 : SpanFeatureComponent (atomOwner ⟨595,by decide⟩) 2 (⟨5669,409600,by decide,by decide⟩ : ℚ) (⟨3863,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n595_0_0v (by simp) n595_0_0t0
private theorem n595_0_0j1 : SpanFeatureComponent (atomOwner ⟨595,by decide⟩) 2 (⟨5669,409600,by decide,by decide⟩ : ℚ) (⟨3863,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n595_0_0v (by simp) n595_0_0t1
private theorem n595_0_0j2 : SpanFeatureComponent (atomOwner ⟨595,by decide⟩) 2 (⟨5669,409600,by decide,by decide⟩ : ℚ) (⟨3863,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n595_0_0v (by simp) n595_0_0t2
private theorem n595_0_0j3 : SpanFeatureComponent (atomOwner ⟨595,by decide⟩) 2 (⟨5669,409600,by decide,by decide⟩ : ℚ) (⟨3863,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n595_0_0v (by simp) n595_0_0t3
private theorem n595_0_0j5 : SpanFeatureComponent (atomOwner ⟨595,by decide⟩) 2 (⟨5669,409600,by decide,by decide⟩ : ℚ) (⟨3863,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n595_0_0v (by simp) n595_0_0t5
private theorem n595_0_0j6 : SpanFeatureComponent (atomOwner ⟨595,by decide⟩) 2 (⟨5669,409600,by decide,by decide⟩ : ℚ) (⟨3863,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n595_0_0v (fun _ => activeSpan2) n595_0_0t6
private theorem n595_0_0j7 : SpanFeatureComponent (atomOwner ⟨595,by decide⟩) 2 (⟨5669,409600,by decide,by decide⟩ : ℚ) (⟨3863,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n595_0_0v (by simp) n595_0_0t7
private theorem n595_0_0j8 : SpanFeatureComponent (atomOwner ⟨595,by decide⟩) 2 (⟨5669,409600,by decide,by decide⟩ : ℚ) (⟨3863,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n595_0_0v (by simp) n595_0_0t8
private theorem n595_0_0j9 : SpanFeatureComponent (atomOwner ⟨595,by decide⟩) 2 (⟨5669,409600,by decide,by decide⟩ : ℚ) (⟨3863,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n595_0_0v (by simp) n595_0_0t9
private theorem n595_0_0j4 : SpanFeatureComponent (atomOwner ⟨595,by decide⟩) 2 (⟨5669,409600,by decide,by decide⟩ : ℚ) (⟨3863,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue595_valid endpointValue596_valid endpointPass595_4
private theorem n595_0_0j10 : SpanFeatureComponent (atomOwner ⟨595,by decide⟩) 2 (⟨5669,409600,by decide,by decide⟩ : ℚ) (⟨3863,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue595_valid endpointValue596_valid endpointPass595_10
theorem atomReplay595 : Numerics.SpanFeatureBounds (atomOwner ⟨595,by decide⟩) (atomSpan ⟨595,by decide⟩) (atomLeft ⟨595,by decide⟩) (atomRight ⟨595,by decide⟩) := by
  have hs : atomSpan ⟨595,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨595,by decide⟩ = (⟨5669,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨595,by decide⟩ = (⟨3863,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n595_0_0j0
  · exact n595_0_0j1
  · exact n595_0_0j2
  · exact n595_0_0j3
  · exact n595_0_0j4
  · exact n595_0_0j5
  · exact n595_0_0j6
  · exact n595_0_0j7
  · exact n595_0_0j8
  · exact n595_0_0j9
  · exact n595_0_0j10
private theorem n596_0_0j0 : SpanFeatureComponent (atomOwner ⟨596,by decide⟩) 2 (⟨3863,276480,by decide,by decide⟩ : ℚ) (⟨91,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n596_0_0v (by simp) n596_0_0t0
private theorem n596_0_0j1 : SpanFeatureComponent (atomOwner ⟨596,by decide⟩) 2 (⟨3863,276480,by decide,by decide⟩ : ℚ) (⟨91,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n596_0_0v (by simp) n596_0_0t1
private theorem n596_0_0j2 : SpanFeatureComponent (atomOwner ⟨596,by decide⟩) 2 (⟨3863,276480,by decide,by decide⟩ : ℚ) (⟨91,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n596_0_0v (by simp) n596_0_0t2
private theorem n596_0_0j3 : SpanFeatureComponent (atomOwner ⟨596,by decide⟩) 2 (⟨3863,276480,by decide,by decide⟩ : ℚ) (⟨91,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n596_0_0v (by simp) n596_0_0t3
private theorem n596_0_0j5 : SpanFeatureComponent (atomOwner ⟨596,by decide⟩) 2 (⟨3863,276480,by decide,by decide⟩ : ℚ) (⟨91,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n596_0_0v (by simp) n596_0_0t5
private theorem n596_0_0j6 : SpanFeatureComponent (atomOwner ⟨596,by decide⟩) 2 (⟨3863,276480,by decide,by decide⟩ : ℚ) (⟨91,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n596_0_0v (fun _ => activeSpan2) n596_0_0t6
private theorem n596_0_0j7 : SpanFeatureComponent (atomOwner ⟨596,by decide⟩) 2 (⟨3863,276480,by decide,by decide⟩ : ℚ) (⟨91,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n596_0_0v (by simp) n596_0_0t7
private theorem n596_0_0j8 : SpanFeatureComponent (atomOwner ⟨596,by decide⟩) 2 (⟨3863,276480,by decide,by decide⟩ : ℚ) (⟨91,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n596_0_0v (by simp) n596_0_0t8
private theorem n596_0_0j9 : SpanFeatureComponent (atomOwner ⟨596,by decide⟩) 2 (⟨3863,276480,by decide,by decide⟩ : ℚ) (⟨91,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n596_0_0v (by simp) n596_0_0t9
private theorem n596_0_0j4 : SpanFeatureComponent (atomOwner ⟨596,by decide⟩) 2 (⟨3863,276480,by decide,by decide⟩ : ℚ) (⟨91,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue596_valid endpointValue597_valid endpointPass596_4
private theorem n596_0_0j10 : SpanFeatureComponent (atomOwner ⟨596,by decide⟩) 2 (⟨3863,276480,by decide,by decide⟩ : ℚ) (⟨91,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue596_valid endpointValue597_valid endpointPass596_10
theorem atomReplay596 : Numerics.SpanFeatureBounds (atomOwner ⟨596,by decide⟩) (atomSpan ⟨596,by decide⟩) (atomLeft ⟨596,by decide⟩) (atomRight ⟨596,by decide⟩) := by
  have hs : atomSpan ⟨596,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨596,by decide⟩ = (⟨3863,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨596,by decide⟩ = (⟨91,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n596_0_0j0
  · exact n596_0_0j1
  · exact n596_0_0j2
  · exact n596_0_0j3
  · exact n596_0_0j4
  · exact n596_0_0j5
  · exact n596_0_0j6
  · exact n596_0_0j7
  · exact n596_0_0j8
  · exact n596_0_0j9
  · exact n596_0_0j10
private theorem n597_0_0j0 : SpanFeatureComponent (atomOwner ⟨597,by decide⟩) 2 (⟨91,6400,by decide,by decide⟩ : ℚ) (⟨19961,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n597_0_0v (by simp) n597_0_0t0
private theorem n597_0_0j1 : SpanFeatureComponent (atomOwner ⟨597,by decide⟩) 2 (⟨91,6400,by decide,by decide⟩ : ℚ) (⟨19961,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n597_0_0v (by simp) n597_0_0t1
private theorem n597_0_0j2 : SpanFeatureComponent (atomOwner ⟨597,by decide⟩) 2 (⟨91,6400,by decide,by decide⟩ : ℚ) (⟨19961,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n597_0_0v (by simp) n597_0_0t2
private theorem n597_0_0j3 : SpanFeatureComponent (atomOwner ⟨597,by decide⟩) 2 (⟨91,6400,by decide,by decide⟩ : ℚ) (⟨19961,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n597_0_0v (by simp) n597_0_0t3
private theorem n597_0_0j5 : SpanFeatureComponent (atomOwner ⟨597,by decide⟩) 2 (⟨91,6400,by decide,by decide⟩ : ℚ) (⟨19961,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n597_0_0v (by simp) n597_0_0t5
private theorem n597_0_0j6 : SpanFeatureComponent (atomOwner ⟨597,by decide⟩) 2 (⟨91,6400,by decide,by decide⟩ : ℚ) (⟨19961,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n597_0_0v (fun _ => activeSpan2) n597_0_0t6
private theorem n597_0_0j7 : SpanFeatureComponent (atomOwner ⟨597,by decide⟩) 2 (⟨91,6400,by decide,by decide⟩ : ℚ) (⟨19961,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n597_0_0v (by simp) n597_0_0t7
private theorem n597_0_0j8 : SpanFeatureComponent (atomOwner ⟨597,by decide⟩) 2 (⟨91,6400,by decide,by decide⟩ : ℚ) (⟨19961,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n597_0_0v (by simp) n597_0_0t8
private theorem n597_0_0j9 : SpanFeatureComponent (atomOwner ⟨597,by decide⟩) 2 (⟨91,6400,by decide,by decide⟩ : ℚ) (⟨19961,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n597_0_0v (by simp) n597_0_0t9
private theorem n597_0_0j4 : SpanFeatureComponent (atomOwner ⟨597,by decide⟩) 2 (⟨91,6400,by decide,by decide⟩ : ℚ) (⟨19961,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue597_valid endpointValue598_valid endpointPass597_4
private theorem n597_0_0j10 : SpanFeatureComponent (atomOwner ⟨597,by decide⟩) 2 (⟨91,6400,by decide,by decide⟩ : ℚ) (⟨19961,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue597_valid endpointValue598_valid endpointPass597_10
theorem atomReplay597 : Numerics.SpanFeatureBounds (atomOwner ⟨597,by decide⟩) (atomSpan ⟨597,by decide⟩) (atomLeft ⟨597,by decide⟩) (atomRight ⟨597,by decide⟩) := by
  have hs : atomSpan ⟨597,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨597,by decide⟩ = (⟨91,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨597,by decide⟩ = (⟨19961,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n597_0_0j0
  · exact n597_0_0j1
  · exact n597_0_0j2
  · exact n597_0_0j3
  · exact n597_0_0j4
  · exact n597_0_0j5
  · exact n597_0_0j6
  · exact n597_0_0j7
  · exact n597_0_0j8
  · exact n597_0_0j9
  · exact n597_0_0j10
private theorem n598_0_0j0 : SpanFeatureComponent (atomOwner ⟨598,by decide⟩) 2 (⟨19961,1382400,by decide,by decide⟩ : ℚ) (⟨79,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n598_0_0v (by simp) n598_0_0t0
private theorem n598_0_0j1 : SpanFeatureComponent (atomOwner ⟨598,by decide⟩) 2 (⟨19961,1382400,by decide,by decide⟩ : ℚ) (⟨79,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n598_0_0v (by simp) n598_0_0t1
private theorem n598_0_0j2 : SpanFeatureComponent (atomOwner ⟨598,by decide⟩) 2 (⟨19961,1382400,by decide,by decide⟩ : ℚ) (⟨79,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n598_0_0v (by simp) n598_0_0t2
private theorem n598_0_0j3 : SpanFeatureComponent (atomOwner ⟨598,by decide⟩) 2 (⟨19961,1382400,by decide,by decide⟩ : ℚ) (⟨79,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n598_0_0v (by simp) n598_0_0t3
private theorem n598_0_0j5 : SpanFeatureComponent (atomOwner ⟨598,by decide⟩) 2 (⟨19961,1382400,by decide,by decide⟩ : ℚ) (⟨79,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n598_0_0v (by simp) n598_0_0t5
private theorem n598_0_0j6 : SpanFeatureComponent (atomOwner ⟨598,by decide⟩) 2 (⟨19961,1382400,by decide,by decide⟩ : ℚ) (⟨79,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n598_0_0v (fun _ => activeSpan2) n598_0_0t6
private theorem n598_0_0j7 : SpanFeatureComponent (atomOwner ⟨598,by decide⟩) 2 (⟨19961,1382400,by decide,by decide⟩ : ℚ) (⟨79,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n598_0_0v (by simp) n598_0_0t7
private theorem n598_0_0j8 : SpanFeatureComponent (atomOwner ⟨598,by decide⟩) 2 (⟨19961,1382400,by decide,by decide⟩ : ℚ) (⟨79,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n598_0_0v (by simp) n598_0_0t8
private theorem n598_0_0j9 : SpanFeatureComponent (atomOwner ⟨598,by decide⟩) 2 (⟨19961,1382400,by decide,by decide⟩ : ℚ) (⟨79,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n598_0_0v (by simp) n598_0_0t9
private theorem n598_0_0j4 : SpanFeatureComponent (atomOwner ⟨598,by decide⟩) 2 (⟨19961,1382400,by decide,by decide⟩ : ℚ) (⟨79,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue598_valid endpointValue599_valid endpointPass598_4
private theorem n598_0_0j10 : SpanFeatureComponent (atomOwner ⟨598,by decide⟩) 2 (⟨19961,1382400,by decide,by decide⟩ : ℚ) (⟨79,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue598_valid endpointValue599_valid endpointPass598_10
theorem atomReplay598 : Numerics.SpanFeatureBounds (atomOwner ⟨598,by decide⟩) (atomSpan ⟨598,by decide⟩) (atomLeft ⟨598,by decide⟩) (atomRight ⟨598,by decide⟩) := by
  have hs : atomSpan ⟨598,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨598,by decide⟩ = (⟨19961,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨598,by decide⟩ = (⟨79,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n598_0_0j0
  · exact n598_0_0j1
  · exact n598_0_0j2
  · exact n598_0_0j3
  · exact n598_0_0j4
  · exact n598_0_0j5
  · exact n598_0_0j6
  · exact n598_0_0j7
  · exact n598_0_0j8
  · exact n598_0_0j9
  · exact n598_0_0j10
private theorem n599_0_0j0 : SpanFeatureComponent (atomOwner ⟨599,by decide⟩) 2 (⟨79,5400,by decide,by decide⟩ : ℚ) (⟨103,6912,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n599_0_0v (by simp) n599_0_0t0
private theorem n599_0_0j1 : SpanFeatureComponent (atomOwner ⟨599,by decide⟩) 2 (⟨79,5400,by decide,by decide⟩ : ℚ) (⟨103,6912,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n599_0_0v (by simp) n599_0_0t1
private theorem n599_0_0j2 : SpanFeatureComponent (atomOwner ⟨599,by decide⟩) 2 (⟨79,5400,by decide,by decide⟩ : ℚ) (⟨103,6912,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n599_0_0v (by simp) n599_0_0t2
private theorem n599_0_0j3 : SpanFeatureComponent (atomOwner ⟨599,by decide⟩) 2 (⟨79,5400,by decide,by decide⟩ : ℚ) (⟨103,6912,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n599_0_0v (by simp) n599_0_0t3
private theorem n599_0_0j5 : SpanFeatureComponent (atomOwner ⟨599,by decide⟩) 2 (⟨79,5400,by decide,by decide⟩ : ℚ) (⟨103,6912,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n599_0_0v (by simp) n599_0_0t5
private theorem n599_0_0j6 : SpanFeatureComponent (atomOwner ⟨599,by decide⟩) 2 (⟨79,5400,by decide,by decide⟩ : ℚ) (⟨103,6912,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n599_0_0v (fun _ => activeSpan2) n599_0_0t6
private theorem n599_0_0j7 : SpanFeatureComponent (atomOwner ⟨599,by decide⟩) 2 (⟨79,5400,by decide,by decide⟩ : ℚ) (⟨103,6912,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n599_0_0v (by simp) n599_0_0t7
private theorem n599_0_0j8 : SpanFeatureComponent (atomOwner ⟨599,by decide⟩) 2 (⟨79,5400,by decide,by decide⟩ : ℚ) (⟨103,6912,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n599_0_0v (by simp) n599_0_0t8
private theorem n599_0_0j9 : SpanFeatureComponent (atomOwner ⟨599,by decide⟩) 2 (⟨79,5400,by decide,by decide⟩ : ℚ) (⟨103,6912,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n599_0_0v (by simp) n599_0_0t9
private theorem n599_0_0j4 : SpanFeatureComponent (atomOwner ⟨599,by decide⟩) 2 (⟨79,5400,by decide,by decide⟩ : ℚ) (⟨103,6912,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue599_valid endpointValue600_valid endpointPass599_4
private theorem n599_0_0j10 : SpanFeatureComponent (atomOwner ⟨599,by decide⟩) 2 (⟨79,5400,by decide,by decide⟩ : ℚ) (⟨103,6912,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue599_valid endpointValue600_valid endpointPass599_10
theorem atomReplay599 : Numerics.SpanFeatureBounds (atomOwner ⟨599,by decide⟩) (atomSpan ⟨599,by decide⟩) (atomLeft ⟨599,by decide⟩) (atomRight ⟨599,by decide⟩) := by
  have hs : atomSpan ⟨599,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨599,by decide⟩ = (⟨79,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨599,by decide⟩ = (⟨103,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n599_0_0j0
  · exact n599_0_0j1
  · exact n599_0_0j2
  · exact n599_0_0j3
  · exact n599_0_0j4
  · exact n599_0_0j5
  · exact n599_0_0j6
  · exact n599_0_0j7
  · exact n599_0_0j8
  · exact n599_0_0j9
  · exact n599_0_0j10
private theorem n600_0_0j0 : SpanFeatureComponent (atomOwner ⟨600,by decide⟩) 2 (⟨103,6912,by decide,by decide⟩ : ℚ) (⟨3,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n600_0_0v (by simp) n600_0_0t0
private theorem n600_0_0j1 : SpanFeatureComponent (atomOwner ⟨600,by decide⟩) 2 (⟨103,6912,by decide,by decide⟩ : ℚ) (⟨3,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n600_0_0v (by simp) n600_0_0t1
private theorem n600_0_0j2 : SpanFeatureComponent (atomOwner ⟨600,by decide⟩) 2 (⟨103,6912,by decide,by decide⟩ : ℚ) (⟨3,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n600_0_0v (by simp) n600_0_0t2
private theorem n600_0_0j3 : SpanFeatureComponent (atomOwner ⟨600,by decide⟩) 2 (⟨103,6912,by decide,by decide⟩ : ℚ) (⟨3,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n600_0_0v (by simp) n600_0_0t3
private theorem n600_0_0j5 : SpanFeatureComponent (atomOwner ⟨600,by decide⟩) 2 (⟨103,6912,by decide,by decide⟩ : ℚ) (⟨3,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n600_0_0v (by simp) n600_0_0t5
private theorem n600_0_0j6 : SpanFeatureComponent (atomOwner ⟨600,by decide⟩) 2 (⟨103,6912,by decide,by decide⟩ : ℚ) (⟨3,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes2) n600_0_0v (fun _ => activeSpan2) n600_0_0t6
private theorem n600_0_0j7 : SpanFeatureComponent (atomOwner ⟨600,by decide⟩) 2 (⟨103,6912,by decide,by decide⟩ : ℚ) (⟨3,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n600_0_0v (by simp) n600_0_0t7
private theorem n600_0_0j8 : SpanFeatureComponent (atomOwner ⟨600,by decide⟩) 2 (⟨103,6912,by decide,by decide⟩ : ℚ) (⟨3,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n600_0_0v (by simp) n600_0_0t8
private theorem n600_0_0j9 : SpanFeatureComponent (atomOwner ⟨600,by decide⟩) 2 (⟨103,6912,by decide,by decide⟩ : ℚ) (⟨3,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n600_0_0v (by simp) n600_0_0t9
private theorem n600_0_0j4 : SpanFeatureComponent (atomOwner ⟨600,by decide⟩) 2 (⟨103,6912,by decide,by decide⟩ : ℚ) (⟨3,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion9.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue600_valid endpointValue601_valid endpointPass600_4
private theorem n600_0_0j10 : SpanFeatureComponent (atomOwner ⟨600,by decide⟩) 2 (⟨103,6912,by decide,by decide⟩ : ℚ) (⟨3,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion230.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue600_valid endpointValue601_valid endpointPass600_10
theorem atomReplay600 : Numerics.SpanFeatureBounds (atomOwner ⟨600,by decide⟩) (atomSpan ⟨600,by decide⟩) (atomLeft ⟨600,by decide⟩) (atomRight ⟨600,by decide⟩) := by
  have hs : atomSpan ⟨600,by decide⟩ = 2 := by decide +kernel
  have hl : atomLeft ⟨600,by decide⟩ = (⟨103,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨600,by decide⟩ = (⟨3,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n600_0_0j0
  · exact n600_0_0j1
  · exact n600_0_0j2
  · exact n600_0_0j3
  · exact n600_0_0j4
  · exact n600_0_0j5
  · exact n600_0_0j6
  · exact n600_0_0j7
  · exact n600_0_0j8
  · exact n600_0_0j9
  · exact n600_0_0j10
private theorem n601_0_0j0 : SpanFeatureComponent (atomOwner ⟨601,by decide⟩) 3 (⟨3,200,by decide,by decide⟩ : ℚ) (⟨2609,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n601_0_0v (by simp) n601_0_0t0
private theorem n601_0_0j1 : SpanFeatureComponent (atomOwner ⟨601,by decide⟩) 3 (⟨3,200,by decide,by decide⟩ : ℚ) (⟨2609,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n601_0_0v (by simp) n601_0_0t1
private theorem n601_0_0j2 : SpanFeatureComponent (atomOwner ⟨601,by decide⟩) 3 (⟨3,200,by decide,by decide⟩ : ℚ) (⟨2609,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n601_0_0v (by simp) n601_0_0t2
private theorem n601_0_0j3 : SpanFeatureComponent (atomOwner ⟨601,by decide⟩) 3 (⟨3,200,by decide,by decide⟩ : ℚ) (⟨2609,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n601_0_0v (by simp) n601_0_0t3
private theorem n601_0_0j5 : SpanFeatureComponent (atomOwner ⟨601,by decide⟩) 3 (⟨3,200,by decide,by decide⟩ : ℚ) (⟨2609,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n601_0_0v (by simp) n601_0_0t5
private theorem n601_0_0j6 : SpanFeatureComponent (atomOwner ⟨601,by decide⟩) 3 (⟨3,200,by decide,by decide⟩ : ℚ) (⟨2609,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n601_0_0v (fun _ => activeSpan3) n601_0_0t6
private theorem n601_0_0j7 : SpanFeatureComponent (atomOwner ⟨601,by decide⟩) 3 (⟨3,200,by decide,by decide⟩ : ℚ) (⟨2609,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n601_0_0v (by simp) n601_0_0t7
private theorem n601_0_0j8 : SpanFeatureComponent (atomOwner ⟨601,by decide⟩) 3 (⟨3,200,by decide,by decide⟩ : ℚ) (⟨2609,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n601_0_0v (by simp) n601_0_0t8
private theorem n601_0_0j9 : SpanFeatureComponent (atomOwner ⟨601,by decide⟩) 3 (⟨3,200,by decide,by decide⟩ : ℚ) (⟨2609,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n601_0_0v (by simp) n601_0_0t9
private theorem n601_0_0j4 : SpanFeatureComponent (atomOwner ⟨601,by decide⟩) 3 (⟨3,200,by decide,by decide⟩ : ℚ) (⟨2609,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue601_valid endpointValue602_valid endpointPass601_4
private theorem n601_0_0j10 : SpanFeatureComponent (atomOwner ⟨601,by decide⟩) 3 (⟨3,200,by decide,by decide⟩ : ℚ) (⟨2609,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue601_valid endpointValue602_valid endpointPass601_10
theorem atomReplay601 : Numerics.SpanFeatureBounds (atomOwner ⟨601,by decide⟩) (atomSpan ⟨601,by decide⟩) (atomLeft ⟨601,by decide⟩) (atomRight ⟨601,by decide⟩) := by
  have hs : atomSpan ⟨601,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨601,by decide⟩ = (⟨3,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨601,by decide⟩ = (⟨2609,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n601_0_0j0
  · exact n601_0_0j1
  · exact n601_0_0j2
  · exact n601_0_0j3
  · exact n601_0_0j4
  · exact n601_0_0j5
  · exact n601_0_0j6
  · exact n601_0_0j7
  · exact n601_0_0j8
  · exact n601_0_0j9
  · exact n601_0_0j10
private theorem n602_0_0j0 : SpanFeatureComponent (atomOwner ⟨602,by decide⟩) 3 (⟨2609,172800,by decide,by decide⟩ : ℚ) (⟨83,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n602_0_0v (by simp) n602_0_0t0
private theorem n602_0_0j1 : SpanFeatureComponent (atomOwner ⟨602,by decide⟩) 3 (⟨2609,172800,by decide,by decide⟩ : ℚ) (⟨83,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n602_0_0v (by simp) n602_0_0t1
private theorem n602_0_0j2 : SpanFeatureComponent (atomOwner ⟨602,by decide⟩) 3 (⟨2609,172800,by decide,by decide⟩ : ℚ) (⟨83,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n602_0_0v (by simp) n602_0_0t2
private theorem n602_0_0j3 : SpanFeatureComponent (atomOwner ⟨602,by decide⟩) 3 (⟨2609,172800,by decide,by decide⟩ : ℚ) (⟨83,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n602_0_0v (by simp) n602_0_0t3
private theorem n602_0_0j5 : SpanFeatureComponent (atomOwner ⟨602,by decide⟩) 3 (⟨2609,172800,by decide,by decide⟩ : ℚ) (⟨83,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n602_0_0v (by simp) n602_0_0t5
private theorem n602_0_0j6 : SpanFeatureComponent (atomOwner ⟨602,by decide⟩) 3 (⟨2609,172800,by decide,by decide⟩ : ℚ) (⟨83,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n602_0_0v (fun _ => activeSpan3) n602_0_0t6
private theorem n602_0_0j7 : SpanFeatureComponent (atomOwner ⟨602,by decide⟩) 3 (⟨2609,172800,by decide,by decide⟩ : ℚ) (⟨83,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n602_0_0v (by simp) n602_0_0t7
private theorem n602_0_0j8 : SpanFeatureComponent (atomOwner ⟨602,by decide⟩) 3 (⟨2609,172800,by decide,by decide⟩ : ℚ) (⟨83,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n602_0_0v (by simp) n602_0_0t8
private theorem n602_0_0j9 : SpanFeatureComponent (atomOwner ⟨602,by decide⟩) 3 (⟨2609,172800,by decide,by decide⟩ : ℚ) (⟨83,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n602_0_0v (by simp) n602_0_0t9
private theorem n602_0_0j4 : SpanFeatureComponent (atomOwner ⟨602,by decide⟩) 3 (⟨2609,172800,by decide,by decide⟩ : ℚ) (⟨83,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue602_valid endpointValue603_valid endpointPass602_4
private theorem n602_0_0j10 : SpanFeatureComponent (atomOwner ⟨602,by decide⟩) 3 (⟨2609,172800,by decide,by decide⟩ : ℚ) (⟨83,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue602_valid endpointValue603_valid endpointPass602_10
theorem atomReplay602 : Numerics.SpanFeatureBounds (atomOwner ⟨602,by decide⟩) (atomSpan ⟨602,by decide⟩) (atomLeft ⟨602,by decide⟩) (atomRight ⟨602,by decide⟩) := by
  have hs : atomSpan ⟨602,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨602,by decide⟩ = (⟨2609,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨602,by decide⟩ = (⟨83,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n602_0_0j0
  · exact n602_0_0j1
  · exact n602_0_0j2
  · exact n602_0_0j3
  · exact n602_0_0j4
  · exact n602_0_0j5
  · exact n602_0_0j6
  · exact n602_0_0j7
  · exact n602_0_0j8
  · exact n602_0_0j9
  · exact n602_0_0j10
private theorem n603_0_0j0 : SpanFeatureComponent (atomOwner ⟨603,by decide⟩) 3 (⟨83,5400,by decide,by decide⟩ : ℚ) (⟨21511,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n603_0_0v (by simp) n603_0_0t0
private theorem n603_0_0j1 : SpanFeatureComponent (atomOwner ⟨603,by decide⟩) 3 (⟨83,5400,by decide,by decide⟩ : ℚ) (⟨21511,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n603_0_0v (by simp) n603_0_0t1
private theorem n603_0_0j2 : SpanFeatureComponent (atomOwner ⟨603,by decide⟩) 3 (⟨83,5400,by decide,by decide⟩ : ℚ) (⟨21511,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n603_0_0v (by simp) n603_0_0t2
private theorem n603_0_0j3 : SpanFeatureComponent (atomOwner ⟨603,by decide⟩) 3 (⟨83,5400,by decide,by decide⟩ : ℚ) (⟨21511,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n603_0_0v (by simp) n603_0_0t3
private theorem n603_0_0j5 : SpanFeatureComponent (atomOwner ⟨603,by decide⟩) 3 (⟨83,5400,by decide,by decide⟩ : ℚ) (⟨21511,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n603_0_0v (by simp) n603_0_0t5
private theorem n603_0_0j6 : SpanFeatureComponent (atomOwner ⟨603,by decide⟩) 3 (⟨83,5400,by decide,by decide⟩ : ℚ) (⟨21511,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n603_0_0v (fun _ => activeSpan3) n603_0_0t6
private theorem n603_0_0j7 : SpanFeatureComponent (atomOwner ⟨603,by decide⟩) 3 (⟨83,5400,by decide,by decide⟩ : ℚ) (⟨21511,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n603_0_0v (by simp) n603_0_0t7
private theorem n603_0_0j8 : SpanFeatureComponent (atomOwner ⟨603,by decide⟩) 3 (⟨83,5400,by decide,by decide⟩ : ℚ) (⟨21511,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n603_0_0v (by simp) n603_0_0t8
private theorem n603_0_0j9 : SpanFeatureComponent (atomOwner ⟨603,by decide⟩) 3 (⟨83,5400,by decide,by decide⟩ : ℚ) (⟨21511,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n603_0_0v (by simp) n603_0_0t9
private theorem n603_0_0j4 : SpanFeatureComponent (atomOwner ⟨603,by decide⟩) 3 (⟨83,5400,by decide,by decide⟩ : ℚ) (⟨21511,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue603_valid endpointValue604_valid endpointPass603_4
private theorem n603_0_0j10 : SpanFeatureComponent (atomOwner ⟨603,by decide⟩) 3 (⟨83,5400,by decide,by decide⟩ : ℚ) (⟨21511,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue603_valid endpointValue604_valid endpointPass603_10
theorem atomReplay603 : Numerics.SpanFeatureBounds (atomOwner ⟨603,by decide⟩) (atomSpan ⟨603,by decide⟩) (atomLeft ⟨603,by decide⟩) (atomRight ⟨603,by decide⟩) := by
  have hs : atomSpan ⟨603,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨603,by decide⟩ = (⟨83,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨603,by decide⟩ = (⟨21511,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n603_0_0j0
  · exact n603_0_0j1
  · exact n603_0_0j2
  · exact n603_0_0j3
  · exact n603_0_0j4
  · exact n603_0_0j5
  · exact n603_0_0j6
  · exact n603_0_0j7
  · exact n603_0_0j8
  · exact n603_0_0j9
  · exact n603_0_0j10
private theorem n604_0_0j0 : SpanFeatureComponent (atomOwner ⟨604,by decide⟩) 3 (⟨21511,1382400,by decide,by decide⟩ : ℚ) (⟨101,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n604_0_0v (by simp) n604_0_0t0
private theorem n604_0_0j1 : SpanFeatureComponent (atomOwner ⟨604,by decide⟩) 3 (⟨21511,1382400,by decide,by decide⟩ : ℚ) (⟨101,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n604_0_0v (by simp) n604_0_0t1
private theorem n604_0_0j2 : SpanFeatureComponent (atomOwner ⟨604,by decide⟩) 3 (⟨21511,1382400,by decide,by decide⟩ : ℚ) (⟨101,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n604_0_0v (by simp) n604_0_0t2
private theorem n604_0_0j3 : SpanFeatureComponent (atomOwner ⟨604,by decide⟩) 3 (⟨21511,1382400,by decide,by decide⟩ : ℚ) (⟨101,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n604_0_0v (by simp) n604_0_0t3
private theorem n604_0_0j5 : SpanFeatureComponent (atomOwner ⟨604,by decide⟩) 3 (⟨21511,1382400,by decide,by decide⟩ : ℚ) (⟨101,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n604_0_0v (by simp) n604_0_0t5
private theorem n604_0_0j6 : SpanFeatureComponent (atomOwner ⟨604,by decide⟩) 3 (⟨21511,1382400,by decide,by decide⟩ : ℚ) (⟨101,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n604_0_0v (fun _ => activeSpan3) n604_0_0t6
private theorem n604_0_0j7 : SpanFeatureComponent (atomOwner ⟨604,by decide⟩) 3 (⟨21511,1382400,by decide,by decide⟩ : ℚ) (⟨101,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n604_0_0v (by simp) n604_0_0t7
private theorem n604_0_0j8 : SpanFeatureComponent (atomOwner ⟨604,by decide⟩) 3 (⟨21511,1382400,by decide,by decide⟩ : ℚ) (⟨101,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n604_0_0v (by simp) n604_0_0t8
private theorem n604_0_0j9 : SpanFeatureComponent (atomOwner ⟨604,by decide⟩) 3 (⟨21511,1382400,by decide,by decide⟩ : ℚ) (⟨101,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n604_0_0v (by simp) n604_0_0t9
private theorem n604_0_0j4 : SpanFeatureComponent (atomOwner ⟨604,by decide⟩) 3 (⟨21511,1382400,by decide,by decide⟩ : ℚ) (⟨101,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue604_valid endpointValue605_valid endpointPass604_4
private theorem n604_0_0j10 : SpanFeatureComponent (atomOwner ⟨604,by decide⟩) 3 (⟨21511,1382400,by decide,by decide⟩ : ℚ) (⟨101,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue604_valid endpointValue605_valid endpointPass604_10
theorem atomReplay604 : Numerics.SpanFeatureBounds (atomOwner ⟨604,by decide⟩) (atomSpan ⟨604,by decide⟩) (atomLeft ⟨604,by decide⟩) (atomRight ⟨604,by decide⟩) := by
  have hs : atomSpan ⟨604,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨604,by decide⟩ = (⟨21511,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨604,by decide⟩ = (⟨101,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n604_0_0j0
  · exact n604_0_0j1
  · exact n604_0_0j2
  · exact n604_0_0j3
  · exact n604_0_0j4
  · exact n604_0_0j5
  · exact n604_0_0j6
  · exact n604_0_0j7
  · exact n604_0_0j8
  · exact n604_0_0j9
  · exact n604_0_0j10
private theorem n605_0_0j0 : SpanFeatureComponent (atomOwner ⟨605,by decide⟩) 3 (⟨101,6400,by decide,by decide⟩ : ℚ) (⟨22157,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n605_0_0v (by simp) n605_0_0t0
private theorem n605_0_0j1 : SpanFeatureComponent (atomOwner ⟨605,by decide⟩) 3 (⟨101,6400,by decide,by decide⟩ : ℚ) (⟨22157,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n605_0_0v (by simp) n605_0_0t1
private theorem n605_0_0j2 : SpanFeatureComponent (atomOwner ⟨605,by decide⟩) 3 (⟨101,6400,by decide,by decide⟩ : ℚ) (⟨22157,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n605_0_0v (by simp) n605_0_0t2
private theorem n605_0_0j3 : SpanFeatureComponent (atomOwner ⟨605,by decide⟩) 3 (⟨101,6400,by decide,by decide⟩ : ℚ) (⟨22157,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n605_0_0v (by simp) n605_0_0t3
private theorem n605_0_0j5 : SpanFeatureComponent (atomOwner ⟨605,by decide⟩) 3 (⟨101,6400,by decide,by decide⟩ : ℚ) (⟨22157,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n605_0_0v (by simp) n605_0_0t5
private theorem n605_0_0j6 : SpanFeatureComponent (atomOwner ⟨605,by decide⟩) 3 (⟨101,6400,by decide,by decide⟩ : ℚ) (⟨22157,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n605_0_0v (fun _ => activeSpan3) n605_0_0t6
private theorem n605_0_0j7 : SpanFeatureComponent (atomOwner ⟨605,by decide⟩) 3 (⟨101,6400,by decide,by decide⟩ : ℚ) (⟨22157,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n605_0_0v (by simp) n605_0_0t7
private theorem n605_0_0j8 : SpanFeatureComponent (atomOwner ⟨605,by decide⟩) 3 (⟨101,6400,by decide,by decide⟩ : ℚ) (⟨22157,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n605_0_0v (by simp) n605_0_0t8
private theorem n605_0_0j9 : SpanFeatureComponent (atomOwner ⟨605,by decide⟩) 3 (⟨101,6400,by decide,by decide⟩ : ℚ) (⟨22157,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n605_0_0v (by simp) n605_0_0t9
private theorem n605_0_0j4 : SpanFeatureComponent (atomOwner ⟨605,by decide⟩) 3 (⟨101,6400,by decide,by decide⟩ : ℚ) (⟨22157,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue605_valid endpointValue606_valid endpointPass605_4
private theorem n605_0_0j10 : SpanFeatureComponent (atomOwner ⟨605,by decide⟩) 3 (⟨101,6400,by decide,by decide⟩ : ℚ) (⟨22157,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue605_valid endpointValue606_valid endpointPass605_10
theorem atomReplay605 : Numerics.SpanFeatureBounds (atomOwner ⟨605,by decide⟩) (atomSpan ⟨605,by decide⟩) (atomLeft ⟨605,by decide⟩) (atomRight ⟨605,by decide⟩) := by
  have hs : atomSpan ⟨605,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨605,by decide⟩ = (⟨101,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨605,by decide⟩ = (⟨22157,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n605_0_0j0
  · exact n605_0_0j1
  · exact n605_0_0j2
  · exact n605_0_0j3
  · exact n605_0_0j4
  · exact n605_0_0j5
  · exact n605_0_0j6
  · exact n605_0_0j7
  · exact n605_0_0j8
  · exact n605_0_0j9
  · exact n605_0_0j10
private theorem n606_0_0j0 : SpanFeatureComponent (atomOwner ⟨606,by decide⟩) 3 (⟨22157,1382400,by decide,by decide⟩ : ℚ) (⟨11,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n606_0_0v (by simp) n606_0_0t0
private theorem n606_0_0j1 : SpanFeatureComponent (atomOwner ⟨606,by decide⟩) 3 (⟨22157,1382400,by decide,by decide⟩ : ℚ) (⟨11,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n606_0_0v (by simp) n606_0_0t1
private theorem n606_0_0j2 : SpanFeatureComponent (atomOwner ⟨606,by decide⟩) 3 (⟨22157,1382400,by decide,by decide⟩ : ℚ) (⟨11,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n606_0_0v (by simp) n606_0_0t2
private theorem n606_0_0j3 : SpanFeatureComponent (atomOwner ⟨606,by decide⟩) 3 (⟨22157,1382400,by decide,by decide⟩ : ℚ) (⟨11,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n606_0_0v (by simp) n606_0_0t3
private theorem n606_0_0j5 : SpanFeatureComponent (atomOwner ⟨606,by decide⟩) 3 (⟨22157,1382400,by decide,by decide⟩ : ℚ) (⟨11,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n606_0_0v (by simp) n606_0_0t5
private theorem n606_0_0j6 : SpanFeatureComponent (atomOwner ⟨606,by decide⟩) 3 (⟨22157,1382400,by decide,by decide⟩ : ℚ) (⟨11,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n606_0_0v (fun _ => activeSpan3) n606_0_0t6
private theorem n606_0_0j7 : SpanFeatureComponent (atomOwner ⟨606,by decide⟩) 3 (⟨22157,1382400,by decide,by decide⟩ : ℚ) (⟨11,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n606_0_0v (by simp) n606_0_0t7
private theorem n606_0_0j8 : SpanFeatureComponent (atomOwner ⟨606,by decide⟩) 3 (⟨22157,1382400,by decide,by decide⟩ : ℚ) (⟨11,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n606_0_0v (by simp) n606_0_0t8
private theorem n606_0_0j9 : SpanFeatureComponent (atomOwner ⟨606,by decide⟩) 3 (⟨22157,1382400,by decide,by decide⟩ : ℚ) (⟨11,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n606_0_0v (by simp) n606_0_0t9
private theorem n606_0_0j4 : SpanFeatureComponent (atomOwner ⟨606,by decide⟩) 3 (⟨22157,1382400,by decide,by decide⟩ : ℚ) (⟨11,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue606_valid endpointValue607_valid endpointPass606_4
private theorem n606_0_0j10 : SpanFeatureComponent (atomOwner ⟨606,by decide⟩) 3 (⟨22157,1382400,by decide,by decide⟩ : ℚ) (⟨11,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue606_valid endpointValue607_valid endpointPass606_10
theorem atomReplay606 : Numerics.SpanFeatureBounds (atomOwner ⟨606,by decide⟩) (atomSpan ⟨606,by decide⟩) (atomLeft ⟨606,by decide⟩) (atomRight ⟨606,by decide⟩) := by
  have hs : atomSpan ⟨606,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨606,by decide⟩ = (⟨22157,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨606,by decide⟩ = (⟨11,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n606_0_0j0
  · exact n606_0_0j1
  · exact n606_0_0j2
  · exact n606_0_0j3
  · exact n606_0_0j4
  · exact n606_0_0j5
  · exact n606_0_0j6
  · exact n606_0_0j7
  · exact n606_0_0j8
  · exact n606_0_0j9
  · exact n606_0_0j10
private theorem n607_0_0j0 : SpanFeatureComponent (atomOwner ⟨607,by decide⟩) 3 (⟨11,675,by decide,by decide⟩ : ℚ) (⟨849,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n607_0_0v (by simp) n607_0_0t0
private theorem n607_0_0j1 : SpanFeatureComponent (atomOwner ⟨607,by decide⟩) 3 (⟨11,675,by decide,by decide⟩ : ℚ) (⟨849,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n607_0_0v (by simp) n607_0_0t1
private theorem n607_0_0j2 : SpanFeatureComponent (atomOwner ⟨607,by decide⟩) 3 (⟨11,675,by decide,by decide⟩ : ℚ) (⟨849,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n607_0_0v (by simp) n607_0_0t2
private theorem n607_0_0j3 : SpanFeatureComponent (atomOwner ⟨607,by decide⟩) 3 (⟨11,675,by decide,by decide⟩ : ℚ) (⟨849,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n607_0_0v (by simp) n607_0_0t3
private theorem n607_0_0j5 : SpanFeatureComponent (atomOwner ⟨607,by decide⟩) 3 (⟨11,675,by decide,by decide⟩ : ℚ) (⟨849,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n607_0_0v (by simp) n607_0_0t5
private theorem n607_0_0j6 : SpanFeatureComponent (atomOwner ⟨607,by decide⟩) 3 (⟨11,675,by decide,by decide⟩ : ℚ) (⟨849,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes3) n607_0_0v (fun _ => activeSpan3) n607_0_0t6
private theorem n607_0_0j7 : SpanFeatureComponent (atomOwner ⟨607,by decide⟩) 3 (⟨11,675,by decide,by decide⟩ : ℚ) (⟨849,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n607_0_0v (by simp) n607_0_0t7
private theorem n607_0_0j8 : SpanFeatureComponent (atomOwner ⟨607,by decide⟩) 3 (⟨11,675,by decide,by decide⟩ : ℚ) (⟨849,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n607_0_0v (by simp) n607_0_0t8
private theorem n607_0_0j9 : SpanFeatureComponent (atomOwner ⟨607,by decide⟩) 3 (⟨11,675,by decide,by decide⟩ : ℚ) (⟨849,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n607_0_0v (by simp) n607_0_0t9
private theorem n607_0_0j4 : SpanFeatureComponent (atomOwner ⟨607,by decide⟩) 3 (⟨11,675,by decide,by decide⟩ : ℚ) (⟨849,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion10.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue607_valid endpointValue608_valid endpointPass607_4
private theorem n607_0_0j10 : SpanFeatureComponent (atomOwner ⟨607,by decide⟩) 3 (⟨11,675,by decide,by decide⟩ : ℚ) (⟨849,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion231.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue607_valid endpointValue608_valid endpointPass607_10
theorem atomReplay607 : Numerics.SpanFeatureBounds (atomOwner ⟨607,by decide⟩) (atomSpan ⟨607,by decide⟩) (atomLeft ⟨607,by decide⟩) (atomRight ⟨607,by decide⟩) := by
  have hs : atomSpan ⟨607,by decide⟩ = 3 := by decide +kernel
  have hl : atomLeft ⟨607,by decide⟩ = (⟨11,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨607,by decide⟩ = (⟨849,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n607_0_0j0
  · exact n607_0_0j1
  · exact n607_0_0j2
  · exact n607_0_0j3
  · exact n607_0_0j4
  · exact n607_0_0j5
  · exact n607_0_0j6
  · exact n607_0_0j7
  · exact n607_0_0j8
  · exact n607_0_0j9
  · exact n607_0_0j10

theorem replayPart18 : CoversIndices AtomReplayed 576 608 := by
  refine coversIndices_of_fin (P := AtomReplayed) 576 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay576
  · intro h
    exact atomReplay577
  · intro h
    exact atomReplay578
  · intro h
    exact atomReplay579
  · intro h
    exact atomReplay580
  · intro h
    exact atomReplay581
  · intro h
    exact atomReplay582
  · intro h
    exact atomReplay583
  · intro h
    exact atomReplay584
  · intro h
    exact atomReplay585
  · intro h
    exact atomReplay586
  · intro h
    exact atomReplay587
  · intro h
    exact atomReplay588
  · intro h
    exact atomReplay589
  · intro h
    exact atomReplay590
  · intro h
    exact atomReplay591
  · intro h
    exact atomReplay592
  · intro h
    exact atomReplay593
  · intro h
    exact atomReplay594
  · intro h
    exact atomReplay595
  · intro h
    exact atomReplay596
  · intro h
    exact atomReplay597
  · intro h
    exact atomReplay598
  · intro h
    exact atomReplay599
  · intro h
    exact atomReplay600
  · intro h
    exact atomReplay601
  · intro h
    exact atomReplay602
  · intro h
    exact atomReplay603
  · intro h
    exact atomReplay604
  · intro h
    exact atomReplay605
  · intro h
    exact atomReplay606
  · intro h
    exact atomReplay607
end Frankl.CertificateFeature
