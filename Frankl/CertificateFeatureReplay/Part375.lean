import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part375
import Frankl.CertificateFeatureReplay.Part373
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12000_0_0j0 : SpanFeatureComponent (atomOwner ⟨12000,by decide⟩) 140 (⟨147386243,209715200,by decide,by decide⟩ : ℚ) (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12000_0_0v (by simp) n12000_0_0t0
private theorem n12000_0_0j1 : SpanFeatureComponent (atomOwner ⟨12000,by decide⟩) 140 (⟨147386243,209715200,by decide,by decide⟩ : ℚ) (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12000_0_0v (by simp) n12000_0_0t1
private theorem n12000_0_0j2 : SpanFeatureComponent (atomOwner ⟨12000,by decide⟩) 140 (⟨147386243,209715200,by decide,by decide⟩ : ℚ) (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12000_0_0v (by simp) n12000_0_0t2
private theorem n12000_0_0j3 : SpanFeatureComponent (atomOwner ⟨12000,by decide⟩) 140 (⟨147386243,209715200,by decide,by decide⟩ : ℚ) (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12000_0_0v (by simp) n12000_0_0t3
private theorem n12000_0_0j5 : SpanFeatureComponent (atomOwner ⟨12000,by decide⟩) 140 (⟨147386243,209715200,by decide,by decide⟩ : ℚ) (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12000_0_0v (by simp) n12000_0_0t5
private theorem n12000_0_0j6 : SpanFeatureComponent (atomOwner ⟨12000,by decide⟩) 140 (⟨147386243,209715200,by decide,by decide⟩ : ℚ) (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12000_0_0v (fun _ => activeSpan140) n12000_0_0t6
private theorem n12000_0_0j7 : SpanFeatureComponent (atomOwner ⟨12000,by decide⟩) 140 (⟨147386243,209715200,by decide,by decide⟩ : ℚ) (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12000_0_0v (by simp) n12000_0_0t7
private theorem n12000_0_0j8 : SpanFeatureComponent (atomOwner ⟨12000,by decide⟩) 140 (⟨147386243,209715200,by decide,by decide⟩ : ℚ) (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12000_0_0v (by simp) n12000_0_0t8
private theorem n12000_0_0j9 : SpanFeatureComponent (atomOwner ⟨12000,by decide⟩) 140 (⟨147386243,209715200,by decide,by decide⟩ : ℚ) (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12000_0_0v (by simp) n12000_0_0t9
private theorem n12000_0_0j4 : SpanFeatureComponent (atomOwner ⟨12000,by decide⟩) 140 (⟨147386243,209715200,by decide,by decide⟩ : ℚ) (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12000_valid endpointValue12001_valid endpointPass12000_4
private theorem n12000_0_0j10 : SpanFeatureComponent (atomOwner ⟨12000,by decide⟩) 140 (⟨147386243,209715200,by decide,by decide⟩ : ℚ) (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12000_valid endpointValue12001_valid endpointPass12000_10
theorem atomReplay12000 : Numerics.SpanFeatureBounds (atomOwner ⟨12000,by decide⟩) (atomSpan ⟨12000,by decide⟩) (atomLeft ⟨12000,by decide⟩) (atomRight ⟨12000,by decide⟩) := by
  have hs : atomSpan ⟨12000,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12000,by decide⟩ = (⟨147386243,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12000,by decide⟩ = (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12000_0_0j0
  · exact n12000_0_0j1
  · exact n12000_0_0j2
  · exact n12000_0_0j3
  · exact n12000_0_0j4
  · exact n12000_0_0j5
  · exact n12000_0_0j6
  · exact n12000_0_0j7
  · exact n12000_0_0j8
  · exact n12000_0_0j9
  · exact n12000_0_0j10
private theorem n12001_0_0j0 : SpanFeatureComponent (atomOwner ⟨12001,by decide⟩) 140 (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) (⟨971567,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12001_0_0v (by simp) n12001_0_0t0
private theorem n12001_0_0j1 : SpanFeatureComponent (atomOwner ⟨12001,by decide⟩) 140 (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) (⟨971567,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12001_0_0v (by simp) n12001_0_0t1
private theorem n12001_0_0j2 : SpanFeatureComponent (atomOwner ⟨12001,by decide⟩) 140 (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) (⟨971567,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12001_0_0v (by simp) n12001_0_0t2
private theorem n12001_0_0j3 : SpanFeatureComponent (atomOwner ⟨12001,by decide⟩) 140 (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) (⟨971567,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12001_0_0v (by simp) n12001_0_0t3
private theorem n12001_0_0j5 : SpanFeatureComponent (atomOwner ⟨12001,by decide⟩) 140 (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) (⟨971567,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12001_0_0v (by simp) n12001_0_0t5
private theorem n12001_0_0j6 : SpanFeatureComponent (atomOwner ⟨12001,by decide⟩) 140 (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) (⟨971567,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12001_0_0v (fun _ => activeSpan140) n12001_0_0t6
private theorem n12001_0_0j7 : SpanFeatureComponent (atomOwner ⟨12001,by decide⟩) 140 (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) (⟨971567,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12001_0_0v (by simp) n12001_0_0t7
private theorem n12001_0_0j8 : SpanFeatureComponent (atomOwner ⟨12001,by decide⟩) 140 (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) (⟨971567,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12001_0_0v (by simp) n12001_0_0t8
private theorem n12001_0_0j9 : SpanFeatureComponent (atomOwner ⟨12001,by decide⟩) 140 (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) (⟨971567,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12001_0_0v (by simp) n12001_0_0t9
private theorem n12001_0_0j4 : SpanFeatureComponent (atomOwner ⟨12001,by decide⟩) 140 (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) (⟨971567,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12001_valid endpointValue12002_valid endpointPass12001_4
private theorem n12001_0_0j10 : SpanFeatureComponent (atomOwner ⟨12001,by decide⟩) 140 (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) (⟨971567,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12001_valid endpointValue12002_valid endpointPass12001_10
theorem atomReplay12001 : Numerics.SpanFeatureBounds (atomOwner ⟨12001,by decide⟩) (atomSpan ⟨12001,by decide⟩) (atomLeft ⟨12001,by decide⟩) (atomRight ⟨12001,by decide⟩) := by
  have hs : atomSpan ⟨12001,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12001,by decide⟩ = (⟨6367173613,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12001,by decide⟩ = (⟨971567,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12001_0_0j0
  · exact n12001_0_0j1
  · exact n12001_0_0j2
  · exact n12001_0_0j3
  · exact n12001_0_0j4
  · exact n12001_0_0j5
  · exact n12001_0_0j6
  · exact n12001_0_0j7
  · exact n12001_0_0j8
  · exact n12001_0_0j9
  · exact n12001_0_0j10
private theorem n12002_0_0j0 : SpanFeatureComponent (atomOwner ⟨12002,by decide⟩) 140 (⟨971567,1382400,by decide,by decide⟩ : ℚ) (⟨235827753,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12002_0_0v (by simp) n12002_0_0t0
private theorem n12002_0_0j1 : SpanFeatureComponent (atomOwner ⟨12002,by decide⟩) 140 (⟨971567,1382400,by decide,by decide⟩ : ℚ) (⟨235827753,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12002_0_0v (by simp) n12002_0_0t1
private theorem n12002_0_0j2 : SpanFeatureComponent (atomOwner ⟨12002,by decide⟩) 140 (⟨971567,1382400,by decide,by decide⟩ : ℚ) (⟨235827753,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12002_0_0v (by simp) n12002_0_0t2
private theorem n12002_0_0j3 : SpanFeatureComponent (atomOwner ⟨12002,by decide⟩) 140 (⟨971567,1382400,by decide,by decide⟩ : ℚ) (⟨235827753,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12002_0_0v (by simp) n12002_0_0t3
private theorem n12002_0_0j5 : SpanFeatureComponent (atomOwner ⟨12002,by decide⟩) 140 (⟨971567,1382400,by decide,by decide⟩ : ℚ) (⟨235827753,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12002_0_0v (by simp) n12002_0_0t5
private theorem n12002_0_0j6 : SpanFeatureComponent (atomOwner ⟨12002,by decide⟩) 140 (⟨971567,1382400,by decide,by decide⟩ : ℚ) (⟨235827753,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12002_0_0v (fun _ => activeSpan140) n12002_0_0t6
private theorem n12002_0_0j7 : SpanFeatureComponent (atomOwner ⟨12002,by decide⟩) 140 (⟨971567,1382400,by decide,by decide⟩ : ℚ) (⟨235827753,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12002_0_0v (by simp) n12002_0_0t7
private theorem n12002_0_0j8 : SpanFeatureComponent (atomOwner ⟨12002,by decide⟩) 140 (⟨971567,1382400,by decide,by decide⟩ : ℚ) (⟨235827753,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12002_0_0v (by simp) n12002_0_0t8
private theorem n12002_0_0j9 : SpanFeatureComponent (atomOwner ⟨12002,by decide⟩) 140 (⟨971567,1382400,by decide,by decide⟩ : ℚ) (⟨235827753,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12002_0_0v (by simp) n12002_0_0t9
private theorem n12002_0_0j4 : SpanFeatureComponent (atomOwner ⟨12002,by decide⟩) 140 (⟨971567,1382400,by decide,by decide⟩ : ℚ) (⟨235827753,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12002_valid endpointValue12003_valid endpointPass12002_4
private theorem n12002_0_0j10 : SpanFeatureComponent (atomOwner ⟨12002,by decide⟩) 140 (⟨971567,1382400,by decide,by decide⟩ : ℚ) (⟨235827753,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12002_valid endpointValue12003_valid endpointPass12002_10
theorem atomReplay12002 : Numerics.SpanFeatureBounds (atomOwner ⟨12002,by decide⟩) (atomSpan ⟨12002,by decide⟩) (atomLeft ⟨12002,by decide⟩) (atomRight ⟨12002,by decide⟩) := by
  have hs : atomSpan ⟨12002,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12002,by decide⟩ = (⟨971567,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12002,by decide⟩ = (⟨235827753,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12002_0_0j0
  · exact n12002_0_0j1
  · exact n12002_0_0j2
  · exact n12002_0_0j3
  · exact n12002_0_0j4
  · exact n12002_0_0j5
  · exact n12002_0_0j6
  · exact n12002_0_0j7
  · exact n12002_0_0j8
  · exact n12002_0_0j9
  · exact n12002_0_0j10
private theorem n12003_0_0j0 : SpanFeatureComponent (atomOwner ⟨12003,by decide⟩) 140 (⟨235827753,335544320,by decide,by decide⟩ : ℚ) (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12003_0_0v (by simp) n12003_0_0t0
private theorem n12003_0_0j1 : SpanFeatureComponent (atomOwner ⟨12003,by decide⟩) 140 (⟨235827753,335544320,by decide,by decide⟩ : ℚ) (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12003_0_0v (by simp) n12003_0_0t1
private theorem n12003_0_0j2 : SpanFeatureComponent (atomOwner ⟨12003,by decide⟩) 140 (⟨235827753,335544320,by decide,by decide⟩ : ℚ) (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12003_0_0v (by simp) n12003_0_0t2
private theorem n12003_0_0j3 : SpanFeatureComponent (atomOwner ⟨12003,by decide⟩) 140 (⟨235827753,335544320,by decide,by decide⟩ : ℚ) (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12003_0_0v (by simp) n12003_0_0t3
private theorem n12003_0_0j5 : SpanFeatureComponent (atomOwner ⟨12003,by decide⟩) 140 (⟨235827753,335544320,by decide,by decide⟩ : ℚ) (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12003_0_0v (by simp) n12003_0_0t5
private theorem n12003_0_0j6 : SpanFeatureComponent (atomOwner ⟨12003,by decide⟩) 140 (⟨235827753,335544320,by decide,by decide⟩ : ℚ) (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12003_0_0v (fun _ => activeSpan140) n12003_0_0t6
private theorem n12003_0_0j7 : SpanFeatureComponent (atomOwner ⟨12003,by decide⟩) 140 (⟨235827753,335544320,by decide,by decide⟩ : ℚ) (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12003_0_0v (by simp) n12003_0_0t7
private theorem n12003_0_0j8 : SpanFeatureComponent (atomOwner ⟨12003,by decide⟩) 140 (⟨235827753,335544320,by decide,by decide⟩ : ℚ) (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12003_0_0v (by simp) n12003_0_0t8
private theorem n12003_0_0j9 : SpanFeatureComponent (atomOwner ⟨12003,by decide⟩) 140 (⟨235827753,335544320,by decide,by decide⟩ : ℚ) (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12003_0_0v (by simp) n12003_0_0t9
private theorem n12003_0_0j4 : SpanFeatureComponent (atomOwner ⟨12003,by decide⟩) 140 (⟨235827753,335544320,by decide,by decide⟩ : ℚ) (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12003_valid endpointValue12004_valid endpointPass12003_4
private theorem n12003_0_0j10 : SpanFeatureComponent (atomOwner ⟨12003,by decide⟩) 140 (⟨235827753,335544320,by decide,by decide⟩ : ℚ) (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12003_valid endpointValue12004_valid endpointPass12003_10
theorem atomReplay12003 : Numerics.SpanFeatureBounds (atomOwner ⟨12003,by decide⟩) (atomSpan ⟨12003,by decide⟩) (atomLeft ⟨12003,by decide⟩) (atomRight ⟨12003,by decide⟩) := by
  have hs : atomSpan ⟨12003,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12003,by decide⟩ = (⟨235827753,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12003,by decide⟩ = (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12003_0_0j0
  · exact n12003_0_0j1
  · exact n12003_0_0j2
  · exact n12003_0_0j3
  · exact n12003_0_0j4
  · exact n12003_0_0j5
  · exact n12003_0_0j6
  · exact n12003_0_0j7
  · exact n12003_0_0j8
  · exact n12003_0_0j9
  · exact n12003_0_0j10
private theorem n12004_0_0j0 : SpanFeatureComponent (atomOwner ⟨12004,by decide⟩) 140 (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12004_0_0v (by simp) n12004_0_0t0
private theorem n12004_0_0j1 : SpanFeatureComponent (atomOwner ⟨12004,by decide⟩) 140 (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12004_0_0v (by simp) n12004_0_0t1
private theorem n12004_0_0j2 : SpanFeatureComponent (atomOwner ⟨12004,by decide⟩) 140 (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12004_0_0v (by simp) n12004_0_0t2
private theorem n12004_0_0j3 : SpanFeatureComponent (atomOwner ⟨12004,by decide⟩) 140 (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12004_0_0v (by simp) n12004_0_0t3
private theorem n12004_0_0j5 : SpanFeatureComponent (atomOwner ⟨12004,by decide⟩) 140 (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12004_0_0v (by simp) n12004_0_0t5
private theorem n12004_0_0j6 : SpanFeatureComponent (atomOwner ⟨12004,by decide⟩) 140 (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12004_0_0v (fun _ => activeSpan140) n12004_0_0t6
private theorem n12004_0_0j7 : SpanFeatureComponent (atomOwner ⟨12004,by decide⟩) 140 (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12004_0_0v (by simp) n12004_0_0t7
private theorem n12004_0_0j8 : SpanFeatureComponent (atomOwner ⟨12004,by decide⟩) 140 (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12004_0_0v (by simp) n12004_0_0t8
private theorem n12004_0_0j9 : SpanFeatureComponent (atomOwner ⟨12004,by decide⟩) 140 (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12004_0_0v (by simp) n12004_0_0t9
private theorem n12004_0_0j4 : SpanFeatureComponent (atomOwner ⟨12004,by decide⟩) 140 (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12004_valid endpointValue12005_valid endpointPass12004_4
private theorem n12004_0_0j10 : SpanFeatureComponent (atomOwner ⟨12004,by decide⟩) 140 (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12004_valid endpointValue12005_valid endpointPass12004_10
theorem atomReplay12004 : Numerics.SpanFeatureBounds (atomOwner ⟨12004,by decide⟩) (atomSpan ⟨12004,by decide⟩) (atomLeft ⟨12004,by decide⟩) (atomRight ⟨12004,by decide⟩) := by
  have hs : atomSpan ⟨12004,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12004,by decide⟩ = (⟨3979648207,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12004,by decide⟩ = (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12004_0_0j0
  · exact n12004_0_0j1
  · exact n12004_0_0j2
  · exact n12004_0_0j3
  · exact n12004_0_0j4
  · exact n12004_0_0j5
  · exact n12004_0_0j6
  · exact n12004_0_0j7
  · exact n12004_0_0j8
  · exact n12004_0_0j9
  · exact n12004_0_0j10
private theorem n12005_0_0j0 : SpanFeatureComponent (atomOwner ⟨12005,by decide⟩) 140 (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) (⟨3684961,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12005_0_0v (by simp) n12005_0_0t0
private theorem n12005_0_0j1 : SpanFeatureComponent (atomOwner ⟨12005,by decide⟩) 140 (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) (⟨3684961,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12005_0_0v (by simp) n12005_0_0t1
private theorem n12005_0_0j2 : SpanFeatureComponent (atomOwner ⟨12005,by decide⟩) 140 (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) (⟨3684961,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12005_0_0v (by simp) n12005_0_0t2
private theorem n12005_0_0j3 : SpanFeatureComponent (atomOwner ⟨12005,by decide⟩) 140 (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) (⟨3684961,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12005_0_0v (by simp) n12005_0_0t3
private theorem n12005_0_0j5 : SpanFeatureComponent (atomOwner ⟨12005,by decide⟩) 140 (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) (⟨3684961,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12005_0_0v (by simp) n12005_0_0t5
private theorem n12005_0_0j6 : SpanFeatureComponent (atomOwner ⟨12005,by decide⟩) 140 (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) (⟨3684961,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12005_0_0v (fun _ => activeSpan140) n12005_0_0t6
private theorem n12005_0_0j7 : SpanFeatureComponent (atomOwner ⟨12005,by decide⟩) 140 (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) (⟨3684961,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12005_0_0v (by simp) n12005_0_0t7
private theorem n12005_0_0j8 : SpanFeatureComponent (atomOwner ⟨12005,by decide⟩) 140 (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) (⟨3684961,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12005_0_0v (by simp) n12005_0_0t8
private theorem n12005_0_0j9 : SpanFeatureComponent (atomOwner ⟨12005,by decide⟩) 140 (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) (⟨3684961,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12005_0_0v (by simp) n12005_0_0t9
private theorem n12005_0_0j4 : SpanFeatureComponent (atomOwner ⟨12005,by decide⟩) 140 (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) (⟨3684961,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12005_valid endpointValue12006_valid endpointPass12005_4
private theorem n12005_0_0j10 : SpanFeatureComponent (atomOwner ⟨12005,by decide⟩) 140 (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) (⟨3684961,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12005_valid endpointValue12006_valid endpointPass12005_10
theorem atomReplay12005 : Numerics.SpanFeatureBounds (atomOwner ⟨12005,by decide⟩) (atomSpan ⟨12005,by decide⟩) (atomLeft ⟨12005,by decide⟩) (atomRight ⟨12005,by decide⟩) := by
  have hs : atomSpan ⟨12005,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12005,by decide⟩ = (⟨31837624453,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12005,by decide⟩ = (⟨3684961,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12005_0_0j0
  · exact n12005_0_0j1
  · exact n12005_0_0j2
  · exact n12005_0_0j3
  · exact n12005_0_0j4
  · exact n12005_0_0j5
  · exact n12005_0_0j6
  · exact n12005_0_0j7
  · exact n12005_0_0j8
  · exact n12005_0_0j9
  · exact n12005_0_0j10
private theorem n12006_0_0j0 : SpanFeatureComponent (atomOwner ⟨12006,by decide⟩) 140 (⟨3684961,5242880,by decide,by decide⟩ : ℚ) (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12006_0_0v (by simp) n12006_0_0t0
private theorem n12006_0_0j1 : SpanFeatureComponent (atomOwner ⟨12006,by decide⟩) 140 (⟨3684961,5242880,by decide,by decide⟩ : ℚ) (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12006_0_0v (by simp) n12006_0_0t1
private theorem n12006_0_0j2 : SpanFeatureComponent (atomOwner ⟨12006,by decide⟩) 140 (⟨3684961,5242880,by decide,by decide⟩ : ℚ) (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12006_0_0v (by simp) n12006_0_0t2
private theorem n12006_0_0j3 : SpanFeatureComponent (atomOwner ⟨12006,by decide⟩) 140 (⟨3684961,5242880,by decide,by decide⟩ : ℚ) (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12006_0_0v (by simp) n12006_0_0t3
private theorem n12006_0_0j5 : SpanFeatureComponent (atomOwner ⟨12006,by decide⟩) 140 (⟨3684961,5242880,by decide,by decide⟩ : ℚ) (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12006_0_0v (by simp) n12006_0_0t5
private theorem n12006_0_0j6 : SpanFeatureComponent (atomOwner ⟨12006,by decide⟩) 140 (⟨3684961,5242880,by decide,by decide⟩ : ℚ) (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12006_0_0v (fun _ => activeSpan140) n12006_0_0t6
private theorem n12006_0_0j7 : SpanFeatureComponent (atomOwner ⟨12006,by decide⟩) 140 (⟨3684961,5242880,by decide,by decide⟩ : ℚ) (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12006_0_0v (by simp) n12006_0_0t7
private theorem n12006_0_0j8 : SpanFeatureComponent (atomOwner ⟨12006,by decide⟩) 140 (⟨3684961,5242880,by decide,by decide⟩ : ℚ) (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12006_0_0v (by simp) n12006_0_0t8
private theorem n12006_0_0j9 : SpanFeatureComponent (atomOwner ⟨12006,by decide⟩) 140 (⟨3684961,5242880,by decide,by decide⟩ : ℚ) (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12006_0_0v (by simp) n12006_0_0t9
private theorem n12006_0_0j4 : SpanFeatureComponent (atomOwner ⟨12006,by decide⟩) 140 (⟨3684961,5242880,by decide,by decide⟩ : ℚ) (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12006_valid endpointValue12007_valid endpointPass12006_4
private theorem n12006_0_0j10 : SpanFeatureComponent (atomOwner ⟨12006,by decide⟩) 140 (⟨3684961,5242880,by decide,by decide⟩ : ℚ) (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12006_valid endpointValue12007_valid endpointPass12006_10
theorem atomReplay12006 : Numerics.SpanFeatureBounds (atomOwner ⟨12006,by decide⟩) (atomSpan ⟨12006,by decide⟩) (atomLeft ⟨12006,by decide⟩) (atomRight ⟨12006,by decide⟩) := by
  have hs : atomSpan ⟨12006,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12006,by decide⟩ = (⟨3684961,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12006,by decide⟩ = (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12006_0_0j0
  · exact n12006_0_0j1
  · exact n12006_0_0j2
  · exact n12006_0_0j3
  · exact n12006_0_0j4
  · exact n12006_0_0j5
  · exact n12006_0_0j6
  · exact n12006_0_0j7
  · exact n12006_0_0j8
  · exact n12006_0_0j9
  · exact n12006_0_0j10
private theorem n12007_0_0j0 : SpanFeatureComponent (atomOwner ⟨12007,by decide⟩) 140 (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12007_0_0v (by simp) n12007_0_0t0
private theorem n12007_0_0j1 : SpanFeatureComponent (atomOwner ⟨12007,by decide⟩) 140 (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12007_0_0v (by simp) n12007_0_0t1
private theorem n12007_0_0j2 : SpanFeatureComponent (atomOwner ⟨12007,by decide⟩) 140 (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12007_0_0v (by simp) n12007_0_0t2
private theorem n12007_0_0j3 : SpanFeatureComponent (atomOwner ⟨12007,by decide⟩) 140 (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12007_0_0v (by simp) n12007_0_0t3
private theorem n12007_0_0j5 : SpanFeatureComponent (atomOwner ⟨12007,by decide⟩) 140 (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12007_0_0v (by simp) n12007_0_0t5
private theorem n12007_0_0j6 : SpanFeatureComponent (atomOwner ⟨12007,by decide⟩) 140 (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12007_0_0v (fun _ => activeSpan140) n12007_0_0t6
private theorem n12007_0_0j7 : SpanFeatureComponent (atomOwner ⟨12007,by decide⟩) 140 (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12007_0_0v (by simp) n12007_0_0t7
private theorem n12007_0_0j8 : SpanFeatureComponent (atomOwner ⟨12007,by decide⟩) 140 (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12007_0_0v (by simp) n12007_0_0t8
private theorem n12007_0_0j9 : SpanFeatureComponent (atomOwner ⟨12007,by decide⟩) 140 (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12007_0_0v (by simp) n12007_0_0t9
private theorem n12007_0_0j4 : SpanFeatureComponent (atomOwner ⟨12007,by decide⟩) 140 (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12007_valid endpointValue12008_valid endpointPass12007_4
private theorem n12007_0_0j10 : SpanFeatureComponent (atomOwner ⟨12007,by decide⟩) 140 (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12007_valid endpointValue12008_valid endpointPass12007_10
theorem atomReplay12007 : Numerics.SpanFeatureBounds (atomOwner ⟨12007,by decide⟩) (atomSpan ⟨12007,by decide⟩) (atomLeft ⟨12007,by decide⟩) (atomRight ⟨12007,by decide⟩) := by
  have hs : atomSpan ⟨12007,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12007,by decide⟩ = (⟨31838501411,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12007,by decide⟩ = (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12007_0_0j0
  · exact n12007_0_0j1
  · exact n12007_0_0j2
  · exact n12007_0_0j3
  · exact n12007_0_0j4
  · exact n12007_0_0j5
  · exact n12007_0_0j6
  · exact n12007_0_0j7
  · exact n12007_0_0j8
  · exact n12007_0_0j9
  · exact n12007_0_0j10
private theorem n12008_0_0j0 : SpanFeatureComponent (atomOwner ⟨12008,by decide⟩) 140 (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12008_0_0v (by simp) n12008_0_0t0
private theorem n12008_0_0j1 : SpanFeatureComponent (atomOwner ⟨12008,by decide⟩) 140 (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12008_0_0v (by simp) n12008_0_0t1
private theorem n12008_0_0j2 : SpanFeatureComponent (atomOwner ⟨12008,by decide⟩) 140 (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12008_0_0v (by simp) n12008_0_0t2
private theorem n12008_0_0j3 : SpanFeatureComponent (atomOwner ⟨12008,by decide⟩) 140 (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12008_0_0v (by simp) n12008_0_0t3
private theorem n12008_0_0j5 : SpanFeatureComponent (atomOwner ⟨12008,by decide⟩) 140 (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12008_0_0v (by simp) n12008_0_0t5
private theorem n12008_0_0j6 : SpanFeatureComponent (atomOwner ⟨12008,by decide⟩) 140 (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12008_0_0v (fun _ => activeSpan140) n12008_0_0t6
private theorem n12008_0_0j7 : SpanFeatureComponent (atomOwner ⟨12008,by decide⟩) 140 (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12008_0_0v (by simp) n12008_0_0t7
private theorem n12008_0_0j8 : SpanFeatureComponent (atomOwner ⟨12008,by decide⟩) 140 (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12008_0_0v (by simp) n12008_0_0t8
private theorem n12008_0_0j9 : SpanFeatureComponent (atomOwner ⟨12008,by decide⟩) 140 (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12008_0_0v (by simp) n12008_0_0t9
private theorem n12008_0_0j4 : SpanFeatureComponent (atomOwner ⟨12008,by decide⟩) 140 (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12008_valid endpointValue12009_valid endpointPass12008_4
private theorem n12008_0_0j10 : SpanFeatureComponent (atomOwner ⟨12008,by decide⟩) 140 (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12008_valid endpointValue12009_valid endpointPass12008_10
theorem atomReplay12008 : Numerics.SpanFeatureBounds (atomOwner ⟨12008,by decide⟩) (atomSpan ⟨12008,by decide⟩) (atomLeft ⟨12008,by decide⟩) (atomRight ⟨12008,by decide⟩) := by
  have hs : atomSpan ⟨12008,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12008,by decide⟩ = (⟨795973489,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12008,by decide⟩ = (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12008_0_0j0
  · exact n12008_0_0j1
  · exact n12008_0_0j2
  · exact n12008_0_0j3
  · exact n12008_0_0j4
  · exact n12008_0_0j5
  · exact n12008_0_0j6
  · exact n12008_0_0j7
  · exact n12008_0_0j8
  · exact n12008_0_0j9
  · exact n12008_0_0j10
private theorem n12009_0_0j0 : SpanFeatureComponent (atomOwner ⟨12009,by decide⟩) 140 (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) (⟨62187139,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12009_0_0v (by simp) n12009_0_0t0
private theorem n12009_0_0j1 : SpanFeatureComponent (atomOwner ⟨12009,by decide⟩) 140 (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) (⟨62187139,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12009_0_0v (by simp) n12009_0_0t1
private theorem n12009_0_0j2 : SpanFeatureComponent (atomOwner ⟨12009,by decide⟩) 140 (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) (⟨62187139,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12009_0_0v (by simp) n12009_0_0t2
private theorem n12009_0_0j3 : SpanFeatureComponent (atomOwner ⟨12009,by decide⟩) 140 (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) (⟨62187139,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12009_0_0v (by simp) n12009_0_0t3
private theorem n12009_0_0j5 : SpanFeatureComponent (atomOwner ⟨12009,by decide⟩) 140 (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) (⟨62187139,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12009_0_0v (by simp) n12009_0_0t5
private theorem n12009_0_0j6 : SpanFeatureComponent (atomOwner ⟨12009,by decide⟩) 140 (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) (⟨62187139,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12009_0_0v (fun _ => activeSpan140) n12009_0_0t6
private theorem n12009_0_0j7 : SpanFeatureComponent (atomOwner ⟨12009,by decide⟩) 140 (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) (⟨62187139,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12009_0_0v (by simp) n12009_0_0t7
private theorem n12009_0_0j8 : SpanFeatureComponent (atomOwner ⟨12009,by decide⟩) 140 (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) (⟨62187139,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12009_0_0v (by simp) n12009_0_0t8
private theorem n12009_0_0j9 : SpanFeatureComponent (atomOwner ⟨12009,by decide⟩) 140 (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) (⟨62187139,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12009_0_0v (by simp) n12009_0_0t9
private theorem n12009_0_0j4 : SpanFeatureComponent (atomOwner ⟨12009,by decide⟩) 140 (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) (⟨62187139,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12009_valid endpointValue12010_valid endpointPass12009_4
private theorem n12009_0_0j10 : SpanFeatureComponent (atomOwner ⟨12009,by decide⟩) 140 (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) (⟨62187139,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12009_valid endpointValue12010_valid endpointPass12009_10
theorem atomReplay12009 : Numerics.SpanFeatureBounds (atomOwner ⟨12009,by decide⟩) (atomSpan ⟨12009,by decide⟩) (atomLeft ⟨12009,by decide⟩) (atomRight ⟨12009,by decide⟩) := by
  have hs : atomSpan ⟨12009,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12009,by decide⟩ = (⟨1179236203,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12009,by decide⟩ = (⟨62187139,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12009_0_0j0
  · exact n12009_0_0j1
  · exact n12009_0_0j2
  · exact n12009_0_0j3
  · exact n12009_0_0j4
  · exact n12009_0_0j5
  · exact n12009_0_0j6
  · exact n12009_0_0j7
  · exact n12009_0_0j8
  · exact n12009_0_0j9
  · exact n12009_0_0j10
private theorem n12010_0_0j0 : SpanFeatureComponent (atomOwner ⟨12010,by decide⟩) 140 (⟨62187139,88473600,by decide,by decide⟩ : ℚ) (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12010_0_0v (by simp) n12010_0_0t0
private theorem n12010_0_0j1 : SpanFeatureComponent (atomOwner ⟨12010,by decide⟩) 140 (⟨62187139,88473600,by decide,by decide⟩ : ℚ) (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12010_0_0v (by simp) n12010_0_0t1
private theorem n12010_0_0j2 : SpanFeatureComponent (atomOwner ⟨12010,by decide⟩) 140 (⟨62187139,88473600,by decide,by decide⟩ : ℚ) (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12010_0_0v (by simp) n12010_0_0t2
private theorem n12010_0_0j3 : SpanFeatureComponent (atomOwner ⟨12010,by decide⟩) 140 (⟨62187139,88473600,by decide,by decide⟩ : ℚ) (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12010_0_0v (by simp) n12010_0_0t3
private theorem n12010_0_0j5 : SpanFeatureComponent (atomOwner ⟨12010,by decide⟩) 140 (⟨62187139,88473600,by decide,by decide⟩ : ℚ) (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12010_0_0v (by simp) n12010_0_0t5
private theorem n12010_0_0j6 : SpanFeatureComponent (atomOwner ⟨12010,by decide⟩) 140 (⟨62187139,88473600,by decide,by decide⟩ : ℚ) (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12010_0_0v (fun _ => activeSpan140) n12010_0_0t6
private theorem n12010_0_0j7 : SpanFeatureComponent (atomOwner ⟨12010,by decide⟩) 140 (⟨62187139,88473600,by decide,by decide⟩ : ℚ) (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12010_0_0v (by simp) n12010_0_0t7
private theorem n12010_0_0j8 : SpanFeatureComponent (atomOwner ⟨12010,by decide⟩) 140 (⟨62187139,88473600,by decide,by decide⟩ : ℚ) (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12010_0_0v (by simp) n12010_0_0t8
private theorem n12010_0_0j9 : SpanFeatureComponent (atomOwner ⟨12010,by decide⟩) 140 (⟨62187139,88473600,by decide,by decide⟩ : ℚ) (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12010_0_0v (by simp) n12010_0_0t9
private theorem n12010_0_0j4 : SpanFeatureComponent (atomOwner ⟨12010,by decide⟩) 140 (⟨62187139,88473600,by decide,by decide⟩ : ℚ) (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12010_valid endpointValue12011_valid endpointPass12010_4
private theorem n12010_0_0j10 : SpanFeatureComponent (atomOwner ⟨12010,by decide⟩) 140 (⟨62187139,88473600,by decide,by decide⟩ : ℚ) (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12010_valid endpointValue12011_valid endpointPass12010_10
theorem atomReplay12010 : Numerics.SpanFeatureBounds (atomOwner ⟨12010,by decide⟩) (atomSpan ⟨12010,by decide⟩) (atomLeft ⟨12010,by decide⟩) (atomRight ⟨12010,by decide⟩) := by
  have hs : atomSpan ⟨12010,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12010,by decide⟩ = (⟨62187139,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12010,by decide⟩ = (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12010_0_0j0
  · exact n12010_0_0j1
  · exact n12010_0_0j2
  · exact n12010_0_0j3
  · exact n12010_0_0j4
  · exact n12010_0_0j5
  · exact n12010_0_0j6
  · exact n12010_0_0j7
  · exact n12010_0_0j8
  · exact n12010_0_0j9
  · exact n12010_0_0j10
private theorem n12011_0_0j0 : SpanFeatureComponent (atomOwner ⟨12011,by decide⟩) 140 (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) (⟨147410601,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12011_0_0v (by simp) n12011_0_0t0
private theorem n12011_0_0j1 : SpanFeatureComponent (atomOwner ⟨12011,by decide⟩) 140 (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) (⟨147410601,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12011_0_0v (by simp) n12011_0_0t1
private theorem n12011_0_0j2 : SpanFeatureComponent (atomOwner ⟨12011,by decide⟩) 140 (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) (⟨147410601,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12011_0_0v (by simp) n12011_0_0t2
private theorem n12011_0_0j3 : SpanFeatureComponent (atomOwner ⟨12011,by decide⟩) 140 (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) (⟨147410601,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12011_0_0v (by simp) n12011_0_0t3
private theorem n12011_0_0j5 : SpanFeatureComponent (atomOwner ⟨12011,by decide⟩) 140 (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) (⟨147410601,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12011_0_0v (by simp) n12011_0_0t5
private theorem n12011_0_0j6 : SpanFeatureComponent (atomOwner ⟨12011,by decide⟩) 140 (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) (⟨147410601,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12011_0_0v (fun _ => activeSpan140) n12011_0_0t6
private theorem n12011_0_0j7 : SpanFeatureComponent (atomOwner ⟨12011,by decide⟩) 140 (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) (⟨147410601,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12011_0_0v (by simp) n12011_0_0t7
private theorem n12011_0_0j8 : SpanFeatureComponent (atomOwner ⟨12011,by decide⟩) 140 (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) (⟨147410601,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12011_0_0v (by simp) n12011_0_0t8
private theorem n12011_0_0j9 : SpanFeatureComponent (atomOwner ⟨12011,by decide⟩) 140 (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) (⟨147410601,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12011_0_0v (by simp) n12011_0_0t9
private theorem n12011_0_0j4 : SpanFeatureComponent (atomOwner ⟨12011,by decide⟩) 140 (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) (⟨147410601,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12011_valid endpointValue12012_valid endpointPass12011_4
private theorem n12011_0_0j10 : SpanFeatureComponent (atomOwner ⟨12011,by decide⟩) 140 (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) (⟨147410601,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12011_valid endpointValue12012_valid endpointPass12011_10
theorem atomReplay12011 : Numerics.SpanFeatureBounds (atomOwner ⟨12011,by decide⟩) (atomSpan ⟨12011,by decide⟩) (atomLeft ⟨12011,by decide⟩) (atomRight ⟨12011,by decide⟩) := by
  have hs : atomSpan ⟨12011,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12011,by decide⟩ = (⟨6368050523,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12011,by decide⟩ = (⟨147410601,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12011_0_0j0
  · exact n12011_0_0j1
  · exact n12011_0_0j2
  · exact n12011_0_0j3
  · exact n12011_0_0j4
  · exact n12011_0_0j5
  · exact n12011_0_0j6
  · exact n12011_0_0j7
  · exact n12011_0_0j8
  · exact n12011_0_0j9
  · exact n12011_0_0j10
private theorem n12012_0_0j0 : SpanFeatureComponent (atomOwner ⟨12012,by decide⟩) 140 (⟨147410601,209715200,by decide,by decide⟩ : ℚ) (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12012_0_0v (by simp) n12012_0_0t0
private theorem n12012_0_0j1 : SpanFeatureComponent (atomOwner ⟨12012,by decide⟩) 140 (⟨147410601,209715200,by decide,by decide⟩ : ℚ) (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12012_0_0v (by simp) n12012_0_0t1
private theorem n12012_0_0j2 : SpanFeatureComponent (atomOwner ⟨12012,by decide⟩) 140 (⟨147410601,209715200,by decide,by decide⟩ : ℚ) (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12012_0_0v (by simp) n12012_0_0t2
private theorem n12012_0_0j3 : SpanFeatureComponent (atomOwner ⟨12012,by decide⟩) 140 (⟨147410601,209715200,by decide,by decide⟩ : ℚ) (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12012_0_0v (by simp) n12012_0_0t3
private theorem n12012_0_0j5 : SpanFeatureComponent (atomOwner ⟨12012,by decide⟩) 140 (⟨147410601,209715200,by decide,by decide⟩ : ℚ) (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12012_0_0v (by simp) n12012_0_0t5
private theorem n12012_0_0j6 : SpanFeatureComponent (atomOwner ⟨12012,by decide⟩) 140 (⟨147410601,209715200,by decide,by decide⟩ : ℚ) (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12012_0_0v (fun _ => activeSpan140) n12012_0_0t6
private theorem n12012_0_0j7 : SpanFeatureComponent (atomOwner ⟨12012,by decide⟩) 140 (⟨147410601,209715200,by decide,by decide⟩ : ℚ) (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12012_0_0v (by simp) n12012_0_0t7
private theorem n12012_0_0j8 : SpanFeatureComponent (atomOwner ⟨12012,by decide⟩) 140 (⟨147410601,209715200,by decide,by decide⟩ : ℚ) (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12012_0_0v (by simp) n12012_0_0t8
private theorem n12012_0_0j9 : SpanFeatureComponent (atomOwner ⟨12012,by decide⟩) 140 (⟨147410601,209715200,by decide,by decide⟩ : ℚ) (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12012_0_0v (by simp) n12012_0_0t9
private theorem n12012_0_0j4 : SpanFeatureComponent (atomOwner ⟨12012,by decide⟩) 140 (⟨147410601,209715200,by decide,by decide⟩ : ℚ) (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12012_valid endpointValue12013_valid endpointPass12012_4
private theorem n12012_0_0j10 : SpanFeatureComponent (atomOwner ⟨12012,by decide⟩) 140 (⟨147410601,209715200,by decide,by decide⟩ : ℚ) (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12012_valid endpointValue12013_valid endpointPass12012_10
theorem atomReplay12012 : Numerics.SpanFeatureBounds (atomOwner ⟨12012,by decide⟩) (atomSpan ⟨12012,by decide⟩) (atomLeft ⟨12012,by decide⟩) (atomRight ⟨12012,by decide⟩) := by
  have hs : atomSpan ⟨12012,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12012,by decide⟩ = (⟨147410601,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12012,by decide⟩ = (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12012_0_0j0
  · exact n12012_0_0j1
  · exact n12012_0_0j2
  · exact n12012_0_0j3
  · exact n12012_0_0j4
  · exact n12012_0_0j5
  · exact n12012_0_0j6
  · exact n12012_0_0j7
  · exact n12012_0_0j8
  · exact n12012_0_0j9
  · exact n12012_0_0j10
private theorem n12013_0_0j0 : SpanFeatureComponent (atomOwner ⟨12013,by decide⟩) 140 (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) (⟨497524429,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12013_0_0v (by simp) n12013_0_0t0
private theorem n12013_0_0j1 : SpanFeatureComponent (atomOwner ⟨12013,by decide⟩) 140 (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) (⟨497524429,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12013_0_0v (by simp) n12013_0_0t1
private theorem n12013_0_0j2 : SpanFeatureComponent (atomOwner ⟨12013,by decide⟩) 140 (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) (⟨497524429,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12013_0_0v (by simp) n12013_0_0t2
private theorem n12013_0_0j3 : SpanFeatureComponent (atomOwner ⟨12013,by decide⟩) 140 (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) (⟨497524429,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12013_0_0v (by simp) n12013_0_0t3
private theorem n12013_0_0j5 : SpanFeatureComponent (atomOwner ⟨12013,by decide⟩) 140 (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) (⟨497524429,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12013_0_0v (by simp) n12013_0_0t5
private theorem n12013_0_0j6 : SpanFeatureComponent (atomOwner ⟨12013,by decide⟩) 140 (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) (⟨497524429,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12013_0_0v (fun _ => activeSpan140) n12013_0_0t6
private theorem n12013_0_0j7 : SpanFeatureComponent (atomOwner ⟨12013,by decide⟩) 140 (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) (⟨497524429,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12013_0_0v (by simp) n12013_0_0t7
private theorem n12013_0_0j8 : SpanFeatureComponent (atomOwner ⟨12013,by decide⟩) 140 (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) (⟨497524429,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12013_0_0v (by simp) n12013_0_0t8
private theorem n12013_0_0j9 : SpanFeatureComponent (atomOwner ⟨12013,by decide⟩) 140 (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) (⟨497524429,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12013_0_0v (by simp) n12013_0_0t9
private theorem n12013_0_0j4 : SpanFeatureComponent (atomOwner ⟨12013,by decide⟩) 140 (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) (⟨497524429,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12013_valid endpointValue12014_valid endpointPass12013_4
private theorem n12013_0_0j10 : SpanFeatureComponent (atomOwner ⟨12013,by decide⟩) 140 (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) (⟨497524429,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12013_valid endpointValue12014_valid endpointPass12013_10
theorem atomReplay12013 : Numerics.SpanFeatureBounds (atomOwner ⟨12013,by decide⟩) (atomSpan ⟨12013,by decide⟩) (atomLeft ⟨12013,by decide⟩) (atomRight ⟨12013,by decide⟩) := by
  have hs : atomSpan ⟨12013,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12013,by decide⟩ = (⟨6368225353,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12013,by decide⟩ = (⟨497524429,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12013_0_0j0
  · exact n12013_0_0j1
  · exact n12013_0_0j2
  · exact n12013_0_0j3
  · exact n12013_0_0j4
  · exact n12013_0_0j5
  · exact n12013_0_0j6
  · exact n12013_0_0j7
  · exact n12013_0_0j8
  · exact n12013_0_0j9
  · exact n12013_0_0j10
private theorem n12014_0_0j0 : SpanFeatureComponent (atomOwner ⟨12014,by decide⟩) 140 (⟨497524429,707788800,by decide,by decide⟩ : ℚ) (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12014_0_0v (by simp) n12014_0_0t0
private theorem n12014_0_0j1 : SpanFeatureComponent (atomOwner ⟨12014,by decide⟩) 140 (⟨497524429,707788800,by decide,by decide⟩ : ℚ) (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12014_0_0v (by simp) n12014_0_0t1
private theorem n12014_0_0j2 : SpanFeatureComponent (atomOwner ⟨12014,by decide⟩) 140 (⟨497524429,707788800,by decide,by decide⟩ : ℚ) (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12014_0_0v (by simp) n12014_0_0t2
private theorem n12014_0_0j3 : SpanFeatureComponent (atomOwner ⟨12014,by decide⟩) 140 (⟨497524429,707788800,by decide,by decide⟩ : ℚ) (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12014_0_0v (by simp) n12014_0_0t3
private theorem n12014_0_0j5 : SpanFeatureComponent (atomOwner ⟨12014,by decide⟩) 140 (⟨497524429,707788800,by decide,by decide⟩ : ℚ) (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12014_0_0v (by simp) n12014_0_0t5
private theorem n12014_0_0j6 : SpanFeatureComponent (atomOwner ⟨12014,by decide⟩) 140 (⟨497524429,707788800,by decide,by decide⟩ : ℚ) (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12014_0_0v (fun _ => activeSpan140) n12014_0_0t6
private theorem n12014_0_0j7 : SpanFeatureComponent (atomOwner ⟨12014,by decide⟩) 140 (⟨497524429,707788800,by decide,by decide⟩ : ℚ) (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12014_0_0v (by simp) n12014_0_0t7
private theorem n12014_0_0j8 : SpanFeatureComponent (atomOwner ⟨12014,by decide⟩) 140 (⟨497524429,707788800,by decide,by decide⟩ : ℚ) (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12014_0_0v (by simp) n12014_0_0t8
private theorem n12014_0_0j9 : SpanFeatureComponent (atomOwner ⟨12014,by decide⟩) 140 (⟨497524429,707788800,by decide,by decide⟩ : ℚ) (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12014_0_0v (by simp) n12014_0_0t9
private theorem n12014_0_0j4 : SpanFeatureComponent (atomOwner ⟨12014,by decide⟩) 140 (⟨497524429,707788800,by decide,by decide⟩ : ℚ) (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12014_valid endpointValue12015_valid endpointPass12014_4
private theorem n12014_0_0j10 : SpanFeatureComponent (atomOwner ⟨12014,by decide⟩) 140 (⟨497524429,707788800,by decide,by decide⟩ : ℚ) (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12014_valid endpointValue12015_valid endpointPass12014_10
theorem atomReplay12014 : Numerics.SpanFeatureBounds (atomOwner ⟨12014,by decide⟩) (atomSpan ⟨12014,by decide⟩) (atomLeft ⟨12014,by decide⟩) (atomRight ⟨12014,by decide⟩) := by
  have hs : atomSpan ⟨12014,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12014,by decide⟩ = (⟨497524429,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12014,by decide⟩ = (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12014_0_0j0
  · exact n12014_0_0j1
  · exact n12014_0_0j2
  · exact n12014_0_0j3
  · exact n12014_0_0j4
  · exact n12014_0_0j5
  · exact n12014_0_0j6
  · exact n12014_0_0j7
  · exact n12014_0_0j8
  · exact n12014_0_0j9
  · exact n12014_0_0j10
private theorem n12015_0_0j0 : SpanFeatureComponent (atomOwner ⟨12015,by decide⟩) 140 (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12015_0_0v (by simp) n12015_0_0t0
private theorem n12015_0_0j1 : SpanFeatureComponent (atomOwner ⟨12015,by decide⟩) 140 (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12015_0_0v (by simp) n12015_0_0t1
private theorem n12015_0_0j2 : SpanFeatureComponent (atomOwner ⟨12015,by decide⟩) 140 (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12015_0_0v (by simp) n12015_0_0t2
private theorem n12015_0_0j3 : SpanFeatureComponent (atomOwner ⟨12015,by decide⟩) 140 (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12015_0_0v (by simp) n12015_0_0t3
private theorem n12015_0_0j5 : SpanFeatureComponent (atomOwner ⟨12015,by decide⟩) 140 (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12015_0_0v (by simp) n12015_0_0t5
private theorem n12015_0_0j6 : SpanFeatureComponent (atomOwner ⟨12015,by decide⟩) 140 (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12015_0_0v (fun _ => activeSpan140) n12015_0_0t6
private theorem n12015_0_0j7 : SpanFeatureComponent (atomOwner ⟨12015,by decide⟩) 140 (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12015_0_0v (by simp) n12015_0_0t7
private theorem n12015_0_0j8 : SpanFeatureComponent (atomOwner ⟨12015,by decide⟩) 140 (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12015_0_0v (by simp) n12015_0_0t8
private theorem n12015_0_0j9 : SpanFeatureComponent (atomOwner ⟨12015,by decide⟩) 140 (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12015_0_0v (by simp) n12015_0_0t9
private theorem n12015_0_0j4 : SpanFeatureComponent (atomOwner ⟨12015,by decide⟩) 140 (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12015_valid endpointValue12016_valid endpointPass12015_4
private theorem n12015_0_0j10 : SpanFeatureComponent (atomOwner ⟨12015,by decide⟩) 140 (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12015_valid endpointValue12016_valid endpointPass12015_10
theorem atomReplay12015 : Numerics.SpanFeatureBounds (atomOwner ⟨12015,by decide⟩) (atomSpan ⟨12015,by decide⟩) (atomLeft ⟨12015,by decide⟩) (atomRight ⟨12015,by decide⟩) := by
  have hs : atomSpan ⟨12015,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12015,by decide⟩ = (⟨1179333329,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12015,by decide⟩ = (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12015_0_0j0
  · exact n12015_0_0j1
  · exact n12015_0_0j2
  · exact n12015_0_0j3
  · exact n12015_0_0j4
  · exact n12015_0_0j5
  · exact n12015_0_0j6
  · exact n12015_0_0j7
  · exact n12015_0_0j8
  · exact n12015_0_0j9
  · exact n12015_0_0j10
private theorem n12016_0_0j0 : SpanFeatureComponent (atomOwner ⟨12016,by decide⟩) 140 (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12016_0_0v (by simp) n12016_0_0t0
private theorem n12016_0_0j1 : SpanFeatureComponent (atomOwner ⟨12016,by decide⟩) 140 (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12016_0_0v (by simp) n12016_0_0t1
private theorem n12016_0_0j2 : SpanFeatureComponent (atomOwner ⟨12016,by decide⟩) 140 (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12016_0_0v (by simp) n12016_0_0t2
private theorem n12016_0_0j3 : SpanFeatureComponent (atomOwner ⟨12016,by decide⟩) 140 (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12016_0_0v (by simp) n12016_0_0t3
private theorem n12016_0_0j5 : SpanFeatureComponent (atomOwner ⟨12016,by decide⟩) 140 (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12016_0_0v (by simp) n12016_0_0t5
private theorem n12016_0_0j6 : SpanFeatureComponent (atomOwner ⟨12016,by decide⟩) 140 (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12016_0_0v (fun _ => activeSpan140) n12016_0_0t6
private theorem n12016_0_0j7 : SpanFeatureComponent (atomOwner ⟨12016,by decide⟩) 140 (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12016_0_0v (by simp) n12016_0_0t7
private theorem n12016_0_0j8 : SpanFeatureComponent (atomOwner ⟨12016,by decide⟩) 140 (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12016_0_0v (by simp) n12016_0_0t8
private theorem n12016_0_0j9 : SpanFeatureComponent (atomOwner ⟨12016,by decide⟩) 140 (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12016_0_0v (by simp) n12016_0_0t9
private theorem n12016_0_0j4 : SpanFeatureComponent (atomOwner ⟨12016,by decide⟩) 140 (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12016_valid endpointValue12017_valid endpointPass12016_4
private theorem n12016_0_0j10 : SpanFeatureComponent (atomOwner ⟨12016,by decide⟩) 140 (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12016_valid endpointValue12017_valid endpointPass12016_10
theorem atomReplay12016 : Numerics.SpanFeatureBounds (atomOwner ⟨12016,by decide⟩) (atomSpan ⟨12016,by decide⟩) (atomLeft ⟨12016,by decide⟩) (atomRight ⟨12016,by decide⟩) := by
  have hs : atomSpan ⟨12016,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12016,by decide⟩ = (⟨796060901,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12016,by decide⟩ = (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12016_0_0j0
  · exact n12016_0_0j1
  · exact n12016_0_0j2
  · exact n12016_0_0j3
  · exact n12016_0_0j4
  · exact n12016_0_0j5
  · exact n12016_0_0j6
  · exact n12016_0_0j7
  · exact n12016_0_0j8
  · exact n12016_0_0j9
  · exact n12016_0_0j10
private theorem n12017_0_0j0 : SpanFeatureComponent (atomOwner ⟨12017,by decide⟩) 140 (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) (⟨57587,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12017_0_0v (by simp) n12017_0_0t0
private theorem n12017_0_0j1 : SpanFeatureComponent (atomOwner ⟨12017,by decide⟩) 140 (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) (⟨57587,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12017_0_0v (by simp) n12017_0_0t1
private theorem n12017_0_0j2 : SpanFeatureComponent (atomOwner ⟨12017,by decide⟩) 140 (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) (⟨57587,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12017_0_0v (by simp) n12017_0_0t2
private theorem n12017_0_0j3 : SpanFeatureComponent (atomOwner ⟨12017,by decide⟩) 140 (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) (⟨57587,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12017_0_0v (by simp) n12017_0_0t3
private theorem n12017_0_0j5 : SpanFeatureComponent (atomOwner ⟨12017,by decide⟩) 140 (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) (⟨57587,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12017_0_0v (by simp) n12017_0_0t5
private theorem n12017_0_0j6 : SpanFeatureComponent (atomOwner ⟨12017,by decide⟩) 140 (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) (⟨57587,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12017_0_0v (fun _ => activeSpan140) n12017_0_0t6
private theorem n12017_0_0j7 : SpanFeatureComponent (atomOwner ⟨12017,by decide⟩) 140 (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) (⟨57587,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12017_0_0v (by simp) n12017_0_0t7
private theorem n12017_0_0j8 : SpanFeatureComponent (atomOwner ⟨12017,by decide⟩) 140 (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) (⟨57587,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12017_0_0v (by simp) n12017_0_0t8
private theorem n12017_0_0j9 : SpanFeatureComponent (atomOwner ⟨12017,by decide⟩) 140 (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) (⟨57587,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12017_0_0v (by simp) n12017_0_0t9
private theorem n12017_0_0j4 : SpanFeatureComponent (atomOwner ⟨12017,by decide⟩) 140 (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) (⟨57587,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12017_valid endpointValue12018_valid endpointPass12017_4
private theorem n12017_0_0j10 : SpanFeatureComponent (atomOwner ⟨12017,by decide⟩) 140 (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) (⟨57587,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12017_valid endpointValue12018_valid endpointPass12017_10
theorem atomReplay12017 : Numerics.SpanFeatureBounds (atomOwner ⟨12017,by decide⟩) (atomSpan ⟨12017,by decide⟩) (atomLeft ⟨12017,by decide⟩) (atomRight ⟨12017,by decide⟩) := by
  have hs : atomSpan ⟨12017,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12017,by decide⟩ = (⟨31842871921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12017,by decide⟩ = (⟨57587,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12017_0_0j0
  · exact n12017_0_0j1
  · exact n12017_0_0j2
  · exact n12017_0_0j3
  · exact n12017_0_0j4
  · exact n12017_0_0j5
  · exact n12017_0_0j6
  · exact n12017_0_0j7
  · exact n12017_0_0j8
  · exact n12017_0_0j9
  · exact n12017_0_0j10
private theorem n12018_0_0j0 : SpanFeatureComponent (atomOwner ⟨12018,by decide⟩) 140 (⟨57587,81920,by decide,by decide⟩ : ℚ) (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12018_0_0v (by simp) n12018_0_0t0
private theorem n12018_0_0j1 : SpanFeatureComponent (atomOwner ⟨12018,by decide⟩) 140 (⟨57587,81920,by decide,by decide⟩ : ℚ) (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12018_0_0v (by simp) n12018_0_0t1
private theorem n12018_0_0j2 : SpanFeatureComponent (atomOwner ⟨12018,by decide⟩) 140 (⟨57587,81920,by decide,by decide⟩ : ℚ) (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12018_0_0v (by simp) n12018_0_0t2
private theorem n12018_0_0j3 : SpanFeatureComponent (atomOwner ⟨12018,by decide⟩) 140 (⟨57587,81920,by decide,by decide⟩ : ℚ) (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12018_0_0v (by simp) n12018_0_0t3
private theorem n12018_0_0j5 : SpanFeatureComponent (atomOwner ⟨12018,by decide⟩) 140 (⟨57587,81920,by decide,by decide⟩ : ℚ) (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12018_0_0v (by simp) n12018_0_0t5
private theorem n12018_0_0j6 : SpanFeatureComponent (atomOwner ⟨12018,by decide⟩) 140 (⟨57587,81920,by decide,by decide⟩ : ℚ) (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12018_0_0v (fun _ => activeSpan140) n12018_0_0t6
private theorem n12018_0_0j7 : SpanFeatureComponent (atomOwner ⟨12018,by decide⟩) 140 (⟨57587,81920,by decide,by decide⟩ : ℚ) (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12018_0_0v (by simp) n12018_0_0t7
private theorem n12018_0_0j8 : SpanFeatureComponent (atomOwner ⟨12018,by decide⟩) 140 (⟨57587,81920,by decide,by decide⟩ : ℚ) (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12018_0_0v (by simp) n12018_0_0t8
private theorem n12018_0_0j9 : SpanFeatureComponent (atomOwner ⟨12018,by decide⟩) 140 (⟨57587,81920,by decide,by decide⟩ : ℚ) (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12018_0_0v (by simp) n12018_0_0t9
private theorem n12018_0_0j4 : SpanFeatureComponent (atomOwner ⟨12018,by decide⟩) 140 (⟨57587,81920,by decide,by decide⟩ : ℚ) (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12018_valid endpointValue12019_valid endpointPass12018_4
private theorem n12018_0_0j10 : SpanFeatureComponent (atomOwner ⟨12018,by decide⟩) 140 (⟨57587,81920,by decide,by decide⟩ : ℚ) (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12018_valid endpointValue12019_valid endpointPass12018_10
theorem atomReplay12018 : Numerics.SpanFeatureBounds (atomOwner ⟨12018,by decide⟩) (atomSpan ⟨12018,by decide⟩) (atomLeft ⟨12018,by decide⟩) (atomRight ⟨12018,by decide⟩) := by
  have hs : atomSpan ⟨12018,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12018,by decide⟩ = (⟨57587,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12018,by decide⟩ = (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12018_0_0j0
  · exact n12018_0_0j1
  · exact n12018_0_0j2
  · exact n12018_0_0j3
  · exact n12018_0_0j4
  · exact n12018_0_0j5
  · exact n12018_0_0j6
  · exact n12018_0_0j7
  · exact n12018_0_0j8
  · exact n12018_0_0j9
  · exact n12018_0_0j10
private theorem n12019_0_0j0 : SpanFeatureComponent (atomOwner ⟨12019,by decide⟩) 140 (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12019_0_0v (by simp) n12019_0_0t0
private theorem n12019_0_0j1 : SpanFeatureComponent (atomOwner ⟨12019,by decide⟩) 140 (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12019_0_0v (by simp) n12019_0_0t1
private theorem n12019_0_0j2 : SpanFeatureComponent (atomOwner ⟨12019,by decide⟩) 140 (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12019_0_0v (by simp) n12019_0_0t2
private theorem n12019_0_0j3 : SpanFeatureComponent (atomOwner ⟨12019,by decide⟩) 140 (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12019_0_0v (by simp) n12019_0_0t3
private theorem n12019_0_0j5 : SpanFeatureComponent (atomOwner ⟨12019,by decide⟩) 140 (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12019_0_0v (by simp) n12019_0_0t5
private theorem n12019_0_0j6 : SpanFeatureComponent (atomOwner ⟨12019,by decide⟩) 140 (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12019_0_0v (fun _ => activeSpan140) n12019_0_0t6
private theorem n12019_0_0j7 : SpanFeatureComponent (atomOwner ⟨12019,by decide⟩) 140 (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12019_0_0v (by simp) n12019_0_0t7
private theorem n12019_0_0j8 : SpanFeatureComponent (atomOwner ⟨12019,by decide⟩) 140 (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12019_0_0v (by simp) n12019_0_0t8
private theorem n12019_0_0j9 : SpanFeatureComponent (atomOwner ⟨12019,by decide⟩) 140 (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12019_0_0v (by simp) n12019_0_0t9
private theorem n12019_0_0j4 : SpanFeatureComponent (atomOwner ⟨12019,by decide⟩) 140 (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12019_valid endpointValue12020_valid endpointPass12019_4
private theorem n12019_0_0j10 : SpanFeatureComponent (atomOwner ⟨12019,by decide⟩) 140 (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12019_valid endpointValue12020_valid endpointPass12019_10
theorem atomReplay12019 : Numerics.SpanFeatureBounds (atomOwner ⟨12019,by decide⟩) (atomSpan ⟨12019,by decide⟩) (atomLeft ⟨12019,by decide⟩) (atomRight ⟨12019,by decide⟩) := by
  have hs : atomSpan ⟨12019,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12019,by decide⟩ = (⟨31843742831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12019,by decide⟩ = (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12019_0_0j0
  · exact n12019_0_0j1
  · exact n12019_0_0j2
  · exact n12019_0_0j3
  · exact n12019_0_0j4
  · exact n12019_0_0j5
  · exact n12019_0_0j6
  · exact n12019_0_0j7
  · exact n12019_0_0j8
  · exact n12019_0_0j9
  · exact n12019_0_0j10
private theorem n12020_0_0j0 : SpanFeatureComponent (atomOwner ⟨12020,by decide⟩) 140 (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) (⟨235886019,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12020_0_0v (by simp) n12020_0_0t0
private theorem n12020_0_0j1 : SpanFeatureComponent (atomOwner ⟨12020,by decide⟩) 140 (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) (⟨235886019,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12020_0_0v (by simp) n12020_0_0t1
private theorem n12020_0_0j2 : SpanFeatureComponent (atomOwner ⟨12020,by decide⟩) 140 (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) (⟨235886019,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12020_0_0v (by simp) n12020_0_0t2
private theorem n12020_0_0j3 : SpanFeatureComponent (atomOwner ⟨12020,by decide⟩) 140 (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) (⟨235886019,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12020_0_0v (by simp) n12020_0_0t3
private theorem n12020_0_0j5 : SpanFeatureComponent (atomOwner ⟨12020,by decide⟩) 140 (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) (⟨235886019,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12020_0_0v (by simp) n12020_0_0t5
private theorem n12020_0_0j6 : SpanFeatureComponent (atomOwner ⟨12020,by decide⟩) 140 (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) (⟨235886019,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12020_0_0v (fun _ => activeSpan140) n12020_0_0t6
private theorem n12020_0_0j7 : SpanFeatureComponent (atomOwner ⟨12020,by decide⟩) 140 (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) (⟨235886019,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12020_0_0v (by simp) n12020_0_0t7
private theorem n12020_0_0j8 : SpanFeatureComponent (atomOwner ⟨12020,by decide⟩) 140 (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) (⟨235886019,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12020_0_0v (by simp) n12020_0_0t8
private theorem n12020_0_0j9 : SpanFeatureComponent (atomOwner ⟨12020,by decide⟩) 140 (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) (⟨235886019,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12020_0_0v (by simp) n12020_0_0t9
private theorem n12020_0_0j4 : SpanFeatureComponent (atomOwner ⟨12020,by decide⟩) 140 (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) (⟨235886019,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12020_valid endpointValue12021_valid endpointPass12020_4
private theorem n12020_0_0j10 : SpanFeatureComponent (atomOwner ⟨12020,by decide⟩) 140 (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) (⟨235886019,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12020_valid endpointValue12021_valid endpointPass12020_10
theorem atomReplay12020 : Numerics.SpanFeatureBounds (atomOwner ⟨12020,by decide⟩) (atomSpan ⟨12020,by decide⟩) (atomLeft ⟨12020,by decide⟩) (atomRight ⟨12020,by decide⟩) := by
  have hs : atomSpan ⟨12020,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12020,by decide⟩ = (⟨3980522231,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12020,by decide⟩ = (⟨235886019,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12020_0_0j0
  · exact n12020_0_0j1
  · exact n12020_0_0j2
  · exact n12020_0_0j3
  · exact n12020_0_0j4
  · exact n12020_0_0j5
  · exact n12020_0_0j6
  · exact n12020_0_0j7
  · exact n12020_0_0j8
  · exact n12020_0_0j9
  · exact n12020_0_0j10
private theorem n12021_0_0j0 : SpanFeatureComponent (atomOwner ⟨12021,by decide⟩) 140 (⟨235886019,335544320,by decide,by decide⟩ : ℚ) (⟨497578859,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12021_0_0v (by simp) n12021_0_0t0
private theorem n12021_0_0j1 : SpanFeatureComponent (atomOwner ⟨12021,by decide⟩) 140 (⟨235886019,335544320,by decide,by decide⟩ : ℚ) (⟨497578859,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12021_0_0v (by simp) n12021_0_0t1
private theorem n12021_0_0j2 : SpanFeatureComponent (atomOwner ⟨12021,by decide⟩) 140 (⟨235886019,335544320,by decide,by decide⟩ : ℚ) (⟨497578859,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12021_0_0v (by simp) n12021_0_0t2
private theorem n12021_0_0j3 : SpanFeatureComponent (atomOwner ⟨12021,by decide⟩) 140 (⟨235886019,335544320,by decide,by decide⟩ : ℚ) (⟨497578859,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12021_0_0v (by simp) n12021_0_0t3
private theorem n12021_0_0j5 : SpanFeatureComponent (atomOwner ⟨12021,by decide⟩) 140 (⟨235886019,335544320,by decide,by decide⟩ : ℚ) (⟨497578859,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12021_0_0v (by simp) n12021_0_0t5
private theorem n12021_0_0j6 : SpanFeatureComponent (atomOwner ⟨12021,by decide⟩) 140 (⟨235886019,335544320,by decide,by decide⟩ : ℚ) (⟨497578859,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12021_0_0v (fun _ => activeSpan140) n12021_0_0t6
private theorem n12021_0_0j7 : SpanFeatureComponent (atomOwner ⟨12021,by decide⟩) 140 (⟨235886019,335544320,by decide,by decide⟩ : ℚ) (⟨497578859,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12021_0_0v (by simp) n12021_0_0t7
private theorem n12021_0_0j8 : SpanFeatureComponent (atomOwner ⟨12021,by decide⟩) 140 (⟨235886019,335544320,by decide,by decide⟩ : ℚ) (⟨497578859,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12021_0_0v (by simp) n12021_0_0t8
private theorem n12021_0_0j9 : SpanFeatureComponent (atomOwner ⟨12021,by decide⟩) 140 (⟨235886019,335544320,by decide,by decide⟩ : ℚ) (⟨497578859,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12021_0_0v (by simp) n12021_0_0t9
private theorem n12021_0_0j4 : SpanFeatureComponent (atomOwner ⟨12021,by decide⟩) 140 (⟨235886019,335544320,by decide,by decide⟩ : ℚ) (⟨497578859,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12021_valid endpointValue12022_valid endpointPass12021_4
private theorem n12021_0_0j10 : SpanFeatureComponent (atomOwner ⟨12021,by decide⟩) 140 (⟨235886019,335544320,by decide,by decide⟩ : ℚ) (⟨497578859,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12021_valid endpointValue12022_valid endpointPass12021_10
theorem atomReplay12021 : Numerics.SpanFeatureBounds (atomOwner ⟨12021,by decide⟩) (atomSpan ⟨12021,by decide⟩) (atomLeft ⟨12021,by decide⟩) (atomRight ⟨12021,by decide⟩) := by
  have hs : atomSpan ⟨12021,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12021,by decide⟩ = (⟨235886019,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12021,by decide⟩ = (⟨497578859,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12021_0_0j0
  · exact n12021_0_0j1
  · exact n12021_0_0j2
  · exact n12021_0_0j3
  · exact n12021_0_0j4
  · exact n12021_0_0j5
  · exact n12021_0_0j6
  · exact n12021_0_0j7
  · exact n12021_0_0j8
  · exact n12021_0_0j9
  · exact n12021_0_0j10
private theorem n12022_0_0j0 : SpanFeatureComponent (atomOwner ⟨12022,by decide⟩) 140 (⟨497578859,707788800,by decide,by decide⟩ : ℚ) (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12022_0_0v (by simp) n12022_0_0t0
private theorem n12022_0_0j1 : SpanFeatureComponent (atomOwner ⟨12022,by decide⟩) 140 (⟨497578859,707788800,by decide,by decide⟩ : ℚ) (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12022_0_0v (by simp) n12022_0_0t1
private theorem n12022_0_0j2 : SpanFeatureComponent (atomOwner ⟨12022,by decide⟩) 140 (⟨497578859,707788800,by decide,by decide⟩ : ℚ) (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12022_0_0v (by simp) n12022_0_0t2
private theorem n12022_0_0j3 : SpanFeatureComponent (atomOwner ⟨12022,by decide⟩) 140 (⟨497578859,707788800,by decide,by decide⟩ : ℚ) (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12022_0_0v (by simp) n12022_0_0t3
private theorem n12022_0_0j5 : SpanFeatureComponent (atomOwner ⟨12022,by decide⟩) 140 (⟨497578859,707788800,by decide,by decide⟩ : ℚ) (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12022_0_0v (by simp) n12022_0_0t5
private theorem n12022_0_0j6 : SpanFeatureComponent (atomOwner ⟨12022,by decide⟩) 140 (⟨497578859,707788800,by decide,by decide⟩ : ℚ) (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12022_0_0v (fun _ => activeSpan140) n12022_0_0t6
private theorem n12022_0_0j7 : SpanFeatureComponent (atomOwner ⟨12022,by decide⟩) 140 (⟨497578859,707788800,by decide,by decide⟩ : ℚ) (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12022_0_0v (by simp) n12022_0_0t7
private theorem n12022_0_0j8 : SpanFeatureComponent (atomOwner ⟨12022,by decide⟩) 140 (⟨497578859,707788800,by decide,by decide⟩ : ℚ) (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12022_0_0v (by simp) n12022_0_0t8
private theorem n12022_0_0j9 : SpanFeatureComponent (atomOwner ⟨12022,by decide⟩) 140 (⟨497578859,707788800,by decide,by decide⟩ : ℚ) (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12022_0_0v (by simp) n12022_0_0t9
private theorem n12022_0_0j4 : SpanFeatureComponent (atomOwner ⟨12022,by decide⟩) 140 (⟨497578859,707788800,by decide,by decide⟩ : ℚ) (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12022_valid endpointValue12023_valid endpointPass12022_4
private theorem n12022_0_0j10 : SpanFeatureComponent (atomOwner ⟨12022,by decide⟩) 140 (⟨497578859,707788800,by decide,by decide⟩ : ℚ) (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12022_valid endpointValue12023_valid endpointPass12022_10
theorem atomReplay12022 : Numerics.SpanFeatureBounds (atomOwner ⟨12022,by decide⟩) (atomSpan ⟨12022,by decide⟩) (atomLeft ⟨12022,by decide⟩) (atomRight ⟨12022,by decide⟩) := by
  have hs : atomSpan ⟨12022,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12022,by decide⟩ = (⟨497578859,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12022,by decide⟩ = (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12022_0_0j0
  · exact n12022_0_0j1
  · exact n12022_0_0j2
  · exact n12022_0_0j3
  · exact n12022_0_0j4
  · exact n12022_0_0j5
  · exact n12022_0_0j6
  · exact n12022_0_0j7
  · exact n12022_0_0j8
  · exact n12022_0_0j9
  · exact n12022_0_0j10
private theorem n12023_0_0j0 : SpanFeatureComponent (atomOwner ⟨12023,by decide⟩) 140 (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) (⟨147434791,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12023_0_0v (by simp) n12023_0_0t0
private theorem n12023_0_0j1 : SpanFeatureComponent (atomOwner ⟨12023,by decide⟩) 140 (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) (⟨147434791,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12023_0_0v (by simp) n12023_0_0t1
private theorem n12023_0_0j2 : SpanFeatureComponent (atomOwner ⟨12023,by decide⟩) 140 (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) (⟨147434791,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12023_0_0v (by simp) n12023_0_0t2
private theorem n12023_0_0j3 : SpanFeatureComponent (atomOwner ⟨12023,by decide⟩) 140 (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) (⟨147434791,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12023_0_0v (by simp) n12023_0_0t3
private theorem n12023_0_0j5 : SpanFeatureComponent (atomOwner ⟨12023,by decide⟩) 140 (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) (⟨147434791,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12023_0_0v (by simp) n12023_0_0t5
private theorem n12023_0_0j6 : SpanFeatureComponent (atomOwner ⟨12023,by decide⟩) 140 (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) (⟨147434791,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12023_0_0v (fun _ => activeSpan140) n12023_0_0t6
private theorem n12023_0_0j7 : SpanFeatureComponent (atomOwner ⟨12023,by decide⟩) 140 (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) (⟨147434791,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12023_0_0v (by simp) n12023_0_0t7
private theorem n12023_0_0j8 : SpanFeatureComponent (atomOwner ⟨12023,by decide⟩) 140 (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) (⟨147434791,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12023_0_0v (by simp) n12023_0_0t8
private theorem n12023_0_0j9 : SpanFeatureComponent (atomOwner ⟨12023,by decide⟩) 140 (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) (⟨147434791,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12023_0_0v (by simp) n12023_0_0t9
private theorem n12023_0_0j4 : SpanFeatureComponent (atomOwner ⟨12023,by decide⟩) 140 (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) (⟨147434791,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12023_valid endpointValue12024_valid endpointPass12023_4
private theorem n12023_0_0j10 : SpanFeatureComponent (atomOwner ⟨12023,by decide⟩) 140 (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) (⟨147434791,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12023_valid endpointValue12024_valid endpointPass12023_10
theorem atomReplay12023 : Numerics.SpanFeatureBounds (atomOwner ⟨12023,by decide⟩) (atomSpan ⟨12023,by decide⟩) (atomLeft ⟨12023,by decide⟩) (atomRight ⟨12023,by decide⟩) := by
  have hs : atomSpan ⟨12023,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12023,by decide⟩ = (⟨1273819243,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12023,by decide⟩ = (⟨147434791,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12023_0_0j0
  · exact n12023_0_0j1
  · exact n12023_0_0j2
  · exact n12023_0_0j3
  · exact n12023_0_0j4
  · exact n12023_0_0j5
  · exact n12023_0_0j6
  · exact n12023_0_0j7
  · exact n12023_0_0j8
  · exact n12023_0_0j9
  · exact n12023_0_0j10
private theorem n12024_0_0j0 : SpanFeatureComponent (atomOwner ⟨12024,by decide⟩) 140 (⟨147434791,209715200,by decide,by decide⟩ : ℚ) (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12024_0_0v (by simp) n12024_0_0t0
private theorem n12024_0_0j1 : SpanFeatureComponent (atomOwner ⟨12024,by decide⟩) 140 (⟨147434791,209715200,by decide,by decide⟩ : ℚ) (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12024_0_0v (by simp) n12024_0_0t1
private theorem n12024_0_0j2 : SpanFeatureComponent (atomOwner ⟨12024,by decide⟩) 140 (⟨147434791,209715200,by decide,by decide⟩ : ℚ) (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12024_0_0v (by simp) n12024_0_0t2
private theorem n12024_0_0j3 : SpanFeatureComponent (atomOwner ⟨12024,by decide⟩) 140 (⟨147434791,209715200,by decide,by decide⟩ : ℚ) (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12024_0_0v (by simp) n12024_0_0t3
private theorem n12024_0_0j5 : SpanFeatureComponent (atomOwner ⟨12024,by decide⟩) 140 (⟨147434791,209715200,by decide,by decide⟩ : ℚ) (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12024_0_0v (by simp) n12024_0_0t5
private theorem n12024_0_0j6 : SpanFeatureComponent (atomOwner ⟨12024,by decide⟩) 140 (⟨147434791,209715200,by decide,by decide⟩ : ℚ) (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12024_0_0v (fun _ => activeSpan140) n12024_0_0t6
private theorem n12024_0_0j7 : SpanFeatureComponent (atomOwner ⟨12024,by decide⟩) 140 (⟨147434791,209715200,by decide,by decide⟩ : ℚ) (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12024_0_0v (by simp) n12024_0_0t7
private theorem n12024_0_0j8 : SpanFeatureComponent (atomOwner ⟨12024,by decide⟩) 140 (⟨147434791,209715200,by decide,by decide⟩ : ℚ) (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12024_0_0v (by simp) n12024_0_0t8
private theorem n12024_0_0j9 : SpanFeatureComponent (atomOwner ⟨12024,by decide⟩) 140 (⟨147434791,209715200,by decide,by decide⟩ : ℚ) (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12024_0_0v (by simp) n12024_0_0t9
private theorem n12024_0_0j4 : SpanFeatureComponent (atomOwner ⟨12024,by decide⟩) 140 (⟨147434791,209715200,by decide,by decide⟩ : ℚ) (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12024_valid endpointValue12025_valid endpointPass12024_4
private theorem n12024_0_0j10 : SpanFeatureComponent (atomOwner ⟨12024,by decide⟩) 140 (⟨147434791,209715200,by decide,by decide⟩ : ℚ) (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12024_valid endpointValue12025_valid endpointPass12024_10
theorem atomReplay12024 : Numerics.SpanFeatureBounds (atomOwner ⟨12024,by decide⟩) (atomSpan ⟨12024,by decide⟩) (atomLeft ⟨12024,by decide⟩) (atomRight ⟨12024,by decide⟩) := by
  have hs : atomSpan ⟨12024,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12024,by decide⟩ = (⟨147434791,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12024,by decide⟩ = (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12024_0_0j0
  · exact n12024_0_0j1
  · exact n12024_0_0j2
  · exact n12024_0_0j3
  · exact n12024_0_0j4
  · exact n12024_0_0j5
  · exact n12024_0_0j6
  · exact n12024_0_0j7
  · exact n12024_0_0j8
  · exact n12024_0_0j9
  · exact n12024_0_0j10
private theorem n12025_0_0j0 : SpanFeatureComponent (atomOwner ⟨12025,by decide⟩) 140 (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) (⟨12440149,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12025_0_0v (by simp) n12025_0_0t0
private theorem n12025_0_0j1 : SpanFeatureComponent (atomOwner ⟨12025,by decide⟩) 140 (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) (⟨12440149,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12025_0_0v (by simp) n12025_0_0t1
private theorem n12025_0_0j2 : SpanFeatureComponent (atomOwner ⟨12025,by decide⟩) 140 (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) (⟨12440149,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12025_0_0v (by simp) n12025_0_0t2
private theorem n12025_0_0j3 : SpanFeatureComponent (atomOwner ⟨12025,by decide⟩) 140 (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) (⟨12440149,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12025_0_0v (by simp) n12025_0_0t3
private theorem n12025_0_0j5 : SpanFeatureComponent (atomOwner ⟨12025,by decide⟩) 140 (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) (⟨12440149,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12025_0_0v (by simp) n12025_0_0t5
private theorem n12025_0_0j6 : SpanFeatureComponent (atomOwner ⟨12025,by decide⟩) 140 (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) (⟨12440149,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12025_0_0v (fun _ => activeSpan140) n12025_0_0t6
private theorem n12025_0_0j7 : SpanFeatureComponent (atomOwner ⟨12025,by decide⟩) 140 (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) (⟨12440149,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12025_0_0v (by simp) n12025_0_0t7
private theorem n12025_0_0j8 : SpanFeatureComponent (atomOwner ⟨12025,by decide⟩) 140 (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) (⟨12440149,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12025_0_0v (by simp) n12025_0_0t8
private theorem n12025_0_0j9 : SpanFeatureComponent (atomOwner ⟨12025,by decide⟩) 140 (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) (⟨12440149,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12025_0_0v (by simp) n12025_0_0t9
private theorem n12025_0_0j4 : SpanFeatureComponent (atomOwner ⟨12025,by decide⟩) 140 (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) (⟨12440149,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12025_valid endpointValue12026_valid endpointPass12025_4
private theorem n12025_0_0j10 : SpanFeatureComponent (atomOwner ⟨12025,by decide⟩) 140 (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) (⟨12440149,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12025_valid endpointValue12026_valid endpointPass12025_10
theorem atomReplay12025 : Numerics.SpanFeatureBounds (atomOwner ⟨12025,by decide⟩) (atomSpan ⟨12025,by decide⟩) (atomLeft ⟨12025,by decide⟩) (atomRight ⟨12025,by decide⟩) := by
  have hs : atomSpan ⟨12025,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12025,by decide⟩ = (⟨31846348313,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12025,by decide⟩ = (⟨12440149,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12025_0_0j0
  · exact n12025_0_0j1
  · exact n12025_0_0j2
  · exact n12025_0_0j3
  · exact n12025_0_0j4
  · exact n12025_0_0j5
  · exact n12025_0_0j6
  · exact n12025_0_0j7
  · exact n12025_0_0j8
  · exact n12025_0_0j9
  · exact n12025_0_0j10
private theorem n12026_0_0j0 : SpanFeatureComponent (atomOwner ⟨12026,by decide⟩) 140 (⟨12440149,17694720,by decide,by decide⟩ : ℚ) (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12026_0_0v (by simp) n12026_0_0t0
private theorem n12026_0_0j1 : SpanFeatureComponent (atomOwner ⟨12026,by decide⟩) 140 (⟨12440149,17694720,by decide,by decide⟩ : ℚ) (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12026_0_0v (by simp) n12026_0_0t1
private theorem n12026_0_0j2 : SpanFeatureComponent (atomOwner ⟨12026,by decide⟩) 140 (⟨12440149,17694720,by decide,by decide⟩ : ℚ) (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12026_0_0v (by simp) n12026_0_0t2
private theorem n12026_0_0j3 : SpanFeatureComponent (atomOwner ⟨12026,by decide⟩) 140 (⟨12440149,17694720,by decide,by decide⟩ : ℚ) (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12026_0_0v (by simp) n12026_0_0t3
private theorem n12026_0_0j5 : SpanFeatureComponent (atomOwner ⟨12026,by decide⟩) 140 (⟨12440149,17694720,by decide,by decide⟩ : ℚ) (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12026_0_0v (by simp) n12026_0_0t5
private theorem n12026_0_0j6 : SpanFeatureComponent (atomOwner ⟨12026,by decide⟩) 140 (⟨12440149,17694720,by decide,by decide⟩ : ℚ) (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12026_0_0v (fun _ => activeSpan140) n12026_0_0t6
private theorem n12026_0_0j7 : SpanFeatureComponent (atomOwner ⟨12026,by decide⟩) 140 (⟨12440149,17694720,by decide,by decide⟩ : ℚ) (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12026_0_0v (by simp) n12026_0_0t7
private theorem n12026_0_0j8 : SpanFeatureComponent (atomOwner ⟨12026,by decide⟩) 140 (⟨12440149,17694720,by decide,by decide⟩ : ℚ) (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12026_0_0v (by simp) n12026_0_0t8
private theorem n12026_0_0j9 : SpanFeatureComponent (atomOwner ⟨12026,by decide⟩) 140 (⟨12440149,17694720,by decide,by decide⟩ : ℚ) (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12026_0_0v (by simp) n12026_0_0t9
private theorem n12026_0_0j4 : SpanFeatureComponent (atomOwner ⟨12026,by decide⟩) 140 (⟨12440149,17694720,by decide,by decide⟩ : ℚ) (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12026_valid endpointValue12027_valid endpointPass12026_4
private theorem n12026_0_0j10 : SpanFeatureComponent (atomOwner ⟨12026,by decide⟩) 140 (⟨12440149,17694720,by decide,by decide⟩ : ℚ) (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12026_valid endpointValue12027_valid endpointPass12026_10
theorem atomReplay12026 : Numerics.SpanFeatureBounds (atomOwner ⟨12026,by decide⟩) (atomSpan ⟨12026,by decide⟩) (atomLeft ⟨12026,by decide⟩) (atomRight ⟨12026,by decide⟩) := by
  have hs : atomSpan ⟨12026,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12026,by decide⟩ = (⟨12440149,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12026,by decide⟩ = (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12026_0_0j0
  · exact n12026_0_0j1
  · exact n12026_0_0j2
  · exact n12026_0_0j3
  · exact n12026_0_0j4
  · exact n12026_0_0j5
  · exact n12026_0_0j6
  · exact n12026_0_0j7
  · exact n12026_0_0j8
  · exact n12026_0_0j9
  · exact n12026_0_0j10
private theorem n12027_0_0j0 : SpanFeatureComponent (atomOwner ⟨12027,by decide⟩) 140 (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12027_0_0v (by simp) n12027_0_0t0
private theorem n12027_0_0j1 : SpanFeatureComponent (atomOwner ⟨12027,by decide⟩) 140 (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12027_0_0v (by simp) n12027_0_0t1
private theorem n12027_0_0j2 : SpanFeatureComponent (atomOwner ⟨12027,by decide⟩) 140 (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12027_0_0v (by simp) n12027_0_0t2
private theorem n12027_0_0j3 : SpanFeatureComponent (atomOwner ⟨12027,by decide⟩) 140 (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12027_0_0v (by simp) n12027_0_0t3
private theorem n12027_0_0j5 : SpanFeatureComponent (atomOwner ⟨12027,by decide⟩) 140 (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12027_0_0v (by simp) n12027_0_0t5
private theorem n12027_0_0j6 : SpanFeatureComponent (atomOwner ⟨12027,by decide⟩) 140 (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12027_0_0v (fun _ => activeSpan140) n12027_0_0t6
private theorem n12027_0_0j7 : SpanFeatureComponent (atomOwner ⟨12027,by decide⟩) 140 (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12027_0_0v (by simp) n12027_0_0t7
private theorem n12027_0_0j8 : SpanFeatureComponent (atomOwner ⟨12027,by decide⟩) 140 (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12027_0_0v (by simp) n12027_0_0t8
private theorem n12027_0_0j9 : SpanFeatureComponent (atomOwner ⟨12027,by decide⟩) 140 (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12027_0_0v (by simp) n12027_0_0t9
private theorem n12027_0_0j4 : SpanFeatureComponent (atomOwner ⟨12027,by decide⟩) 140 (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12027_valid endpointValue12028_valid endpointPass12027_4
private theorem n12027_0_0j10 : SpanFeatureComponent (atomOwner ⟨12027,by decide⟩) 140 (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12027_valid endpointValue12028_valid endpointPass12027_10
theorem atomReplay12027 : Numerics.SpanFeatureBounds (atomOwner ⟨12027,by decide⟩) (atomSpan ⟨12027,by decide⟩) (atomLeft ⟨12027,by decide⟩) (atomRight ⟨12027,by decide⟩) := by
  have hs : atomSpan ⟨12027,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12027,by decide⟩ = (⟨1179526453,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12027,by decide⟩ = (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12027_0_0j0
  · exact n12027_0_0j1
  · exact n12027_0_0j2
  · exact n12027_0_0j3
  · exact n12027_0_0j4
  · exact n12027_0_0j5
  · exact n12027_0_0j6
  · exact n12027_0_0j7
  · exact n12027_0_0j8
  · exact n12027_0_0j9
  · exact n12027_0_0j10
private theorem n12028_0_0j0 : SpanFeatureComponent (atomOwner ⟨12028,by decide⟩) 140 (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12028_0_0v (by simp) n12028_0_0t0
private theorem n12028_0_0j1 : SpanFeatureComponent (atomOwner ⟨12028,by decide⟩) 140 (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12028_0_0v (by simp) n12028_0_0t1
private theorem n12028_0_0j2 : SpanFeatureComponent (atomOwner ⟨12028,by decide⟩) 140 (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12028_0_0v (by simp) n12028_0_0t2
private theorem n12028_0_0j3 : SpanFeatureComponent (atomOwner ⟨12028,by decide⟩) 140 (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12028_0_0v (by simp) n12028_0_0t3
private theorem n12028_0_0j5 : SpanFeatureComponent (atomOwner ⟨12028,by decide⟩) 140 (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12028_0_0v (by simp) n12028_0_0t5
private theorem n12028_0_0j6 : SpanFeatureComponent (atomOwner ⟨12028,by decide⟩) 140 (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12028_0_0v (fun _ => activeSpan140) n12028_0_0t6
private theorem n12028_0_0j7 : SpanFeatureComponent (atomOwner ⟨12028,by decide⟩) 140 (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12028_0_0v (by simp) n12028_0_0t7
private theorem n12028_0_0j8 : SpanFeatureComponent (atomOwner ⟨12028,by decide⟩) 140 (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12028_0_0v (by simp) n12028_0_0t8
private theorem n12028_0_0j9 : SpanFeatureComponent (atomOwner ⟨12028,by decide⟩) 140 (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12028_0_0v (by simp) n12028_0_0t9
private theorem n12028_0_0j4 : SpanFeatureComponent (atomOwner ⟨12028,by decide⟩) 140 (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12028_valid endpointValue12029_valid endpointPass12028_4
private theorem n12028_0_0j10 : SpanFeatureComponent (atomOwner ⟨12028,by decide⟩) 140 (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12028_valid endpointValue12029_valid endpointPass12028_10
theorem atomReplay12028 : Numerics.SpanFeatureBounds (atomOwner ⟨12028,by decide⟩) (atomSpan ⟨12028,by decide⟩) (atomLeft ⟨12028,by decide⟩) (atomRight ⟨12028,by decide⟩) := by
  have hs : atomSpan ⟨12028,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12028,by decide⟩ = (⟨796191167,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12028,by decide⟩ = (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12028_0_0j0
  · exact n12028_0_0j1
  · exact n12028_0_0j2
  · exact n12028_0_0j3
  · exact n12028_0_0j4
  · exact n12028_0_0j5
  · exact n12028_0_0j6
  · exact n12028_0_0j7
  · exact n12028_0_0j8
  · exact n12028_0_0j9
  · exact n12028_0_0j10
private theorem n12029_0_0j0 : SpanFeatureComponent (atomOwner ⟨12029,by decide⟩) 140 (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) (⟨18430851,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12029_0_0v (by simp) n12029_0_0t0
private theorem n12029_0_0j1 : SpanFeatureComponent (atomOwner ⟨12029,by decide⟩) 140 (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) (⟨18430851,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12029_0_0v (by simp) n12029_0_0t1
private theorem n12029_0_0j2 : SpanFeatureComponent (atomOwner ⟨12029,by decide⟩) 140 (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) (⟨18430851,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12029_0_0v (by simp) n12029_0_0t2
private theorem n12029_0_0j3 : SpanFeatureComponent (atomOwner ⟨12029,by decide⟩) 140 (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) (⟨18430851,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12029_0_0v (by simp) n12029_0_0t3
private theorem n12029_0_0j5 : SpanFeatureComponent (atomOwner ⟨12029,by decide⟩) 140 (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) (⟨18430851,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12029_0_0v (by simp) n12029_0_0t5
private theorem n12029_0_0j6 : SpanFeatureComponent (atomOwner ⟨12029,by decide⟩) 140 (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) (⟨18430851,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12029_0_0v (fun _ => activeSpan140) n12029_0_0t6
private theorem n12029_0_0j7 : SpanFeatureComponent (atomOwner ⟨12029,by decide⟩) 140 (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) (⟨18430851,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12029_0_0v (by simp) n12029_0_0t7
private theorem n12029_0_0j8 : SpanFeatureComponent (atomOwner ⟨12029,by decide⟩) 140 (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) (⟨18430851,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12029_0_0v (by simp) n12029_0_0t8
private theorem n12029_0_0j9 : SpanFeatureComponent (atomOwner ⟨12029,by decide⟩) 140 (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) (⟨18430851,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12029_0_0v (by simp) n12029_0_0t9
private theorem n12029_0_0j4 : SpanFeatureComponent (atomOwner ⟨12029,by decide⟩) 140 (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) (⟨18430851,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12029_valid endpointValue12030_valid endpointPass12029_4
private theorem n12029_0_0j10 : SpanFeatureComponent (atomOwner ⟨12029,by decide⟩) 140 (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) (⟨18430851,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12029_valid endpointValue12030_valid endpointPass12029_10
theorem atomReplay12029 : Numerics.SpanFeatureBounds (atomOwner ⟨12029,by decide⟩) (atomSpan ⟨12029,by decide⟩) (atomLeft ⟨12029,by decide⟩) (atomRight ⟨12029,by decide⟩) := by
  have hs : atomSpan ⟨12029,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12029,by decide⟩ = (⟨31848078781,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12029,by decide⟩ = (⟨18430851,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12029_0_0j0
  · exact n12029_0_0j1
  · exact n12029_0_0j2
  · exact n12029_0_0j3
  · exact n12029_0_0j4
  · exact n12029_0_0j5
  · exact n12029_0_0j6
  · exact n12029_0_0j7
  · exact n12029_0_0j8
  · exact n12029_0_0j9
  · exact n12029_0_0j10
private theorem n12030_0_0j0 : SpanFeatureComponent (atomOwner ⟨12030,by decide⟩) 140 (⟨18430851,26214400,by decide,by decide⟩ : ℚ) (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12030_0_0v (by simp) n12030_0_0t0
private theorem n12030_0_0j1 : SpanFeatureComponent (atomOwner ⟨12030,by decide⟩) 140 (⟨18430851,26214400,by decide,by decide⟩ : ℚ) (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12030_0_0v (by simp) n12030_0_0t1
private theorem n12030_0_0j2 : SpanFeatureComponent (atomOwner ⟨12030,by decide⟩) 140 (⟨18430851,26214400,by decide,by decide⟩ : ℚ) (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12030_0_0v (by simp) n12030_0_0t2
private theorem n12030_0_0j3 : SpanFeatureComponent (atomOwner ⟨12030,by decide⟩) 140 (⟨18430851,26214400,by decide,by decide⟩ : ℚ) (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12030_0_0v (by simp) n12030_0_0t3
private theorem n12030_0_0j5 : SpanFeatureComponent (atomOwner ⟨12030,by decide⟩) 140 (⟨18430851,26214400,by decide,by decide⟩ : ℚ) (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12030_0_0v (by simp) n12030_0_0t5
private theorem n12030_0_0j6 : SpanFeatureComponent (atomOwner ⟨12030,by decide⟩) 140 (⟨18430851,26214400,by decide,by decide⟩ : ℚ) (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12030_0_0v (fun _ => activeSpan140) n12030_0_0t6
private theorem n12030_0_0j7 : SpanFeatureComponent (atomOwner ⟨12030,by decide⟩) 140 (⟨18430851,26214400,by decide,by decide⟩ : ℚ) (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12030_0_0v (by simp) n12030_0_0t7
private theorem n12030_0_0j8 : SpanFeatureComponent (atomOwner ⟨12030,by decide⟩) 140 (⟨18430851,26214400,by decide,by decide⟩ : ℚ) (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12030_0_0v (by simp) n12030_0_0t8
private theorem n12030_0_0j9 : SpanFeatureComponent (atomOwner ⟨12030,by decide⟩) 140 (⟨18430851,26214400,by decide,by decide⟩ : ℚ) (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12030_0_0v (by simp) n12030_0_0t9
private theorem n12030_0_0j4 : SpanFeatureComponent (atomOwner ⟨12030,by decide⟩) 140 (⟨18430851,26214400,by decide,by decide⟩ : ℚ) (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12030_valid endpointValue12031_valid endpointPass12030_4
private theorem n12030_0_0j10 : SpanFeatureComponent (atomOwner ⟨12030,by decide⟩) 140 (⟨18430851,26214400,by decide,by decide⟩ : ℚ) (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12030_valid endpointValue12031_valid endpointPass12030_10
theorem atomReplay12030 : Numerics.SpanFeatureBounds (atomOwner ⟨12030,by decide⟩) (atomSpan ⟨12030,by decide⟩) (atomLeft ⟨12030,by decide⟩) (atomRight ⟨12030,by decide⟩) := by
  have hs : atomSpan ⟨12030,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12030,by decide⟩ = (⟨18430851,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12030,by decide⟩ = (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12030_0_0j0
  · exact n12030_0_0j1
  · exact n12030_0_0j2
  · exact n12030_0_0j3
  · exact n12030_0_0j4
  · exact n12030_0_0j5
  · exact n12030_0_0j6
  · exact n12030_0_0j7
  · exact n12030_0_0j8
  · exact n12030_0_0j9
  · exact n12030_0_0j10
private theorem n12031_0_0j0 : SpanFeatureComponent (atomOwner ⟨12031,by decide⟩) 140 (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12031_0_0v (by simp) n12031_0_0t0
private theorem n12031_0_0j1 : SpanFeatureComponent (atomOwner ⟨12031,by decide⟩) 140 (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12031_0_0v (by simp) n12031_0_0t1
private theorem n12031_0_0j2 : SpanFeatureComponent (atomOwner ⟨12031,by decide⟩) 140 (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12031_0_0v (by simp) n12031_0_0t2
private theorem n12031_0_0j3 : SpanFeatureComponent (atomOwner ⟨12031,by decide⟩) 140 (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12031_0_0v (by simp) n12031_0_0t3
private theorem n12031_0_0j5 : SpanFeatureComponent (atomOwner ⟨12031,by decide⟩) 140 (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12031_0_0v (by simp) n12031_0_0t5
private theorem n12031_0_0j6 : SpanFeatureComponent (atomOwner ⟨12031,by decide⟩) 140 (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n12031_0_0v (fun _ => activeSpan140) n12031_0_0t6
private theorem n12031_0_0j7 : SpanFeatureComponent (atomOwner ⟨12031,by decide⟩) 140 (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12031_0_0v (by simp) n12031_0_0t7
private theorem n12031_0_0j8 : SpanFeatureComponent (atomOwner ⟨12031,by decide⟩) 140 (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12031_0_0v (by simp) n12031_0_0t8
private theorem n12031_0_0j9 : SpanFeatureComponent (atomOwner ⟨12031,by decide⟩) 140 (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12031_0_0v (by simp) n12031_0_0t9
private theorem n12031_0_0j4 : SpanFeatureComponent (atomOwner ⟨12031,by decide⟩) 140 (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12031_valid endpointValue12032_valid endpointPass12031_4
private theorem n12031_0_0j10 : SpanFeatureComponent (atomOwner ⟨12031,by decide⟩) 140 (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12031_valid endpointValue12032_valid endpointPass12031_10
theorem atomReplay12031 : Numerics.SpanFeatureBounds (atomOwner ⟨12031,by decide⟩) (atomSpan ⟨12031,by decide⟩) (atomLeft ⟨12031,by decide⟩) (atomRight ⟨12031,by decide⟩) := by
  have hs : atomSpan ⟨12031,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨12031,by decide⟩ = (⟨6369788383,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12031,by decide⟩ = (⟨3981171617,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12031_0_0j0
  · exact n12031_0_0j1
  · exact n12031_0_0j2
  · exact n12031_0_0j3
  · exact n12031_0_0j4
  · exact n12031_0_0j5
  · exact n12031_0_0j6
  · exact n12031_0_0j7
  · exact n12031_0_0j8
  · exact n12031_0_0j9
  · exact n12031_0_0j10

theorem replayPart375 : CoversIndices AtomReplayed 12000 12032 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12000 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12000
  · intro h
    exact atomReplay12001
  · intro h
    exact atomReplay12002
  · intro h
    exact atomReplay12003
  · intro h
    exact atomReplay12004
  · intro h
    exact atomReplay12005
  · intro h
    exact atomReplay12006
  · intro h
    exact atomReplay12007
  · intro h
    exact atomReplay12008
  · intro h
    exact atomReplay12009
  · intro h
    exact atomReplay12010
  · intro h
    exact atomReplay12011
  · intro h
    exact atomReplay12012
  · intro h
    exact atomReplay12013
  · intro h
    exact atomReplay12014
  · intro h
    exact atomReplay12015
  · intro h
    exact atomReplay12016
  · intro h
    exact atomReplay12017
  · intro h
    exact atomReplay12018
  · intro h
    exact atomReplay12019
  · intro h
    exact atomReplay12020
  · intro h
    exact atomReplay12021
  · intro h
    exact atomReplay12022
  · intro h
    exact atomReplay12023
  · intro h
    exact atomReplay12024
  · intro h
    exact atomReplay12025
  · intro h
    exact atomReplay12026
  · intro h
    exact atomReplay12027
  · intro h
    exact atomReplay12028
  · intro h
    exact atomReplay12029
  · intro h
    exact atomReplay12030
  · intro h
    exact atomReplay12031
end Frankl.CertificateFeature
