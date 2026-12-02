import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part292
import Frankl.CertificateFeatureReplay.Part290
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9344_0_0j0 : SpanFeatureComponent (atomOwner ⟨9344,by decide⟩) 135 (⟨59906429,88473600,by decide,by decide⟩ : ℚ) (⟨227203921,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9344_0_0v (by simp) n9344_0_0t0
private theorem n9344_0_0j1 : SpanFeatureComponent (atomOwner ⟨9344,by decide⟩) 135 (⟨59906429,88473600,by decide,by decide⟩ : ℚ) (⟨227203921,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9344_0_0v (by simp) n9344_0_0t1
private theorem n9344_0_0j2 : SpanFeatureComponent (atomOwner ⟨9344,by decide⟩) 135 (⟨59906429,88473600,by decide,by decide⟩ : ℚ) (⟨227203921,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9344_0_0v (by simp) n9344_0_0t2
private theorem n9344_0_0j3 : SpanFeatureComponent (atomOwner ⟨9344,by decide⟩) 135 (⟨59906429,88473600,by decide,by decide⟩ : ℚ) (⟨227203921,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9344_0_0v (by simp) n9344_0_0t3
private theorem n9344_0_0j5 : SpanFeatureComponent (atomOwner ⟨9344,by decide⟩) 135 (⟨59906429,88473600,by decide,by decide⟩ : ℚ) (⟨227203921,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9344_0_0v (by simp) n9344_0_0t5
private theorem n9344_0_0j6 : SpanFeatureComponent (atomOwner ⟨9344,by decide⟩) 135 (⟨59906429,88473600,by decide,by decide⟩ : ℚ) (⟨227203921,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9344_0_0v (fun _ => activeSpan135) n9344_0_0t6
private theorem n9344_0_0j7 : SpanFeatureComponent (atomOwner ⟨9344,by decide⟩) 135 (⟨59906429,88473600,by decide,by decide⟩ : ℚ) (⟨227203921,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9344_0_0v (by simp) n9344_0_0t7
private theorem n9344_0_0j8 : SpanFeatureComponent (atomOwner ⟨9344,by decide⟩) 135 (⟨59906429,88473600,by decide,by decide⟩ : ℚ) (⟨227203921,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9344_0_0v (by simp) n9344_0_0t8
private theorem n9344_0_0j9 : SpanFeatureComponent (atomOwner ⟨9344,by decide⟩) 135 (⟨59906429,88473600,by decide,by decide⟩ : ℚ) (⟨227203921,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9344_0_0v (by simp) n9344_0_0t9
private theorem n9344_0_0j4 : SpanFeatureComponent (atomOwner ⟨9344,by decide⟩) 135 (⟨59906429,88473600,by decide,by decide⟩ : ℚ) (⟨227203921,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9344_valid endpointValue9345_valid endpointPass9344_4
private theorem n9344_0_0j10 : SpanFeatureComponent (atomOwner ⟨9344,by decide⟩) 135 (⟨59906429,88473600,by decide,by decide⟩ : ℚ) (⟨227203921,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9344_valid endpointValue9345_valid endpointPass9344_10
theorem atomReplay9344 : Numerics.SpanFeatureBounds (atomOwner ⟨9344,by decide⟩) (atomSpan ⟨9344,by decide⟩) (atomLeft ⟨9344,by decide⟩) (atomRight ⟨9344,by decide⟩) := by
  have hs : atomSpan ⟨9344,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9344,by decide⟩ = (⟨59906429,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9344,by decide⟩ = (⟨227203921,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9344_0_0j0
  · exact n9344_0_0j1
  · exact n9344_0_0j2
  · exact n9344_0_0j3
  · exact n9344_0_0j4
  · exact n9344_0_0j5
  · exact n9344_0_0j6
  · exact n9344_0_0j7
  · exact n9344_0_0j8
  · exact n9344_0_0j9
  · exact n9344_0_0j10
private theorem n9345_0_0j0 : SpanFeatureComponent (atomOwner ⟨9345,by decide⟩) 135 (⟨227203921,335544320,by decide,by decide⟩ : ℚ) (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9345_0_0v (by simp) n9345_0_0t0
private theorem n9345_0_0j1 : SpanFeatureComponent (atomOwner ⟨9345,by decide⟩) 135 (⟨227203921,335544320,by decide,by decide⟩ : ℚ) (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9345_0_0v (by simp) n9345_0_0t1
private theorem n9345_0_0j2 : SpanFeatureComponent (atomOwner ⟨9345,by decide⟩) 135 (⟨227203921,335544320,by decide,by decide⟩ : ℚ) (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9345_0_0v (by simp) n9345_0_0t2
private theorem n9345_0_0j3 : SpanFeatureComponent (atomOwner ⟨9345,by decide⟩) 135 (⟨227203921,335544320,by decide,by decide⟩ : ℚ) (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9345_0_0v (by simp) n9345_0_0t3
private theorem n9345_0_0j5 : SpanFeatureComponent (atomOwner ⟨9345,by decide⟩) 135 (⟨227203921,335544320,by decide,by decide⟩ : ℚ) (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9345_0_0v (by simp) n9345_0_0t5
private theorem n9345_0_0j6 : SpanFeatureComponent (atomOwner ⟨9345,by decide⟩) 135 (⟨227203921,335544320,by decide,by decide⟩ : ℚ) (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9345_0_0v (fun _ => activeSpan135) n9345_0_0t6
private theorem n9345_0_0j7 : SpanFeatureComponent (atomOwner ⟨9345,by decide⟩) 135 (⟨227203921,335544320,by decide,by decide⟩ : ℚ) (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9345_0_0v (by simp) n9345_0_0t7
private theorem n9345_0_0j8 : SpanFeatureComponent (atomOwner ⟨9345,by decide⟩) 135 (⟨227203921,335544320,by decide,by decide⟩ : ℚ) (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9345_0_0v (by simp) n9345_0_0t8
private theorem n9345_0_0j9 : SpanFeatureComponent (atomOwner ⟨9345,by decide⟩) 135 (⟨227203921,335544320,by decide,by decide⟩ : ℚ) (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9345_0_0v (by simp) n9345_0_0t9
private theorem n9345_0_0j4 : SpanFeatureComponent (atomOwner ⟨9345,by decide⟩) 135 (⟨227203921,335544320,by decide,by decide⟩ : ℚ) (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9345_valid endpointValue9346_valid endpointPass9345_4
private theorem n9345_0_0j10 : SpanFeatureComponent (atomOwner ⟨9345,by decide⟩) 135 (⟨227203921,335544320,by decide,by decide⟩ : ℚ) (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9345_valid endpointValue9346_valid endpointPass9345_10
theorem atomReplay9345 : Numerics.SpanFeatureBounds (atomOwner ⟨9345,by decide⟩) (atomSpan ⟨9345,by decide⟩) (atomLeft ⟨9345,by decide⟩) (atomRight ⟨9345,by decide⟩) := by
  have hs : atomSpan ⟨9345,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9345,by decide⟩ = (⟨227203921,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9345,by decide⟩ = (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9345_0_0j0
  · exact n9345_0_0j1
  · exact n9345_0_0j2
  · exact n9345_0_0j3
  · exact n9345_0_0j4
  · exact n9345_0_0j5
  · exact n9345_0_0j6
  · exact n9345_0_0j7
  · exact n9345_0_0j8
  · exact n9345_0_0j9
  · exact n9345_0_0j10
private theorem n9346_0_0j0 : SpanFeatureComponent (atomOwner ⟨9346,by decide⟩) 135 (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9346_0_0v (by simp) n9346_0_0t0
private theorem n9346_0_0j1 : SpanFeatureComponent (atomOwner ⟨9346,by decide⟩) 135 (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9346_0_0v (by simp) n9346_0_0t1
private theorem n9346_0_0j2 : SpanFeatureComponent (atomOwner ⟨9346,by decide⟩) 135 (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9346_0_0v (by simp) n9346_0_0t2
private theorem n9346_0_0j3 : SpanFeatureComponent (atomOwner ⟨9346,by decide⟩) 135 (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9346_0_0v (by simp) n9346_0_0t3
private theorem n9346_0_0j5 : SpanFeatureComponent (atomOwner ⟨9346,by decide⟩) 135 (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9346_0_0v (by simp) n9346_0_0t5
private theorem n9346_0_0j6 : SpanFeatureComponent (atomOwner ⟨9346,by decide⟩) 135 (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9346_0_0v (fun _ => activeSpan135) n9346_0_0t6
private theorem n9346_0_0j7 : SpanFeatureComponent (atomOwner ⟨9346,by decide⟩) 135 (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9346_0_0v (by simp) n9346_0_0t7
private theorem n9346_0_0j8 : SpanFeatureComponent (atomOwner ⟨9346,by decide⟩) 135 (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9346_0_0v (by simp) n9346_0_0t8
private theorem n9346_0_0j9 : SpanFeatureComponent (atomOwner ⟨9346,by decide⟩) 135 (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9346_0_0v (by simp) n9346_0_0t9
private theorem n9346_0_0j4 : SpanFeatureComponent (atomOwner ⟨9346,by decide⟩) 135 (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9346_valid endpointValue9347_valid endpointPass9346_4
private theorem n9346_0_0j10 : SpanFeatureComponent (atomOwner ⟨9346,by decide⟩) 135 (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9346_valid endpointValue9347_valid endpointPass9346_10
theorem atomReplay9346 : Numerics.SpanFeatureBounds (atomOwner ⟨9346,by decide⟩) (atomSpan ⟨9346,by decide⟩) (atomLeft ⟨9346,by decide⟩) (atomRight ⟨9346,by decide⟩) := by
  have hs : atomSpan ⟨9346,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9346,by decide⟩ = (⟨3834120907,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9346,by decide⟩ = (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9346_0_0j0
  · exact n9346_0_0j1
  · exact n9346_0_0j2
  · exact n9346_0_0j3
  · exact n9346_0_0j4
  · exact n9346_0_0j5
  · exact n9346_0_0j6
  · exact n9346_0_0j7
  · exact n9346_0_0j8
  · exact n9346_0_0j9
  · exact n9346_0_0j10
private theorem n9347_0_0j0 : SpanFeatureComponent (atomOwner ⟨9347,by decide⟩) 135 (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) (⟨17751067,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9347_0_0v (by simp) n9347_0_0t0
private theorem n9347_0_0j1 : SpanFeatureComponent (atomOwner ⟨9347,by decide⟩) 135 (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) (⟨17751067,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9347_0_0v (by simp) n9347_0_0t1
private theorem n9347_0_0j2 : SpanFeatureComponent (atomOwner ⟨9347,by decide⟩) 135 (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) (⟨17751067,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9347_0_0v (by simp) n9347_0_0t2
private theorem n9347_0_0j3 : SpanFeatureComponent (atomOwner ⟨9347,by decide⟩) 135 (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) (⟨17751067,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9347_0_0v (by simp) n9347_0_0t3
private theorem n9347_0_0j5 : SpanFeatureComponent (atomOwner ⟨9347,by decide⟩) 135 (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) (⟨17751067,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9347_0_0v (by simp) n9347_0_0t5
private theorem n9347_0_0j6 : SpanFeatureComponent (atomOwner ⟨9347,by decide⟩) 135 (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) (⟨17751067,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9347_0_0v (fun _ => activeSpan135) n9347_0_0t6
private theorem n9347_0_0j7 : SpanFeatureComponent (atomOwner ⟨9347,by decide⟩) 135 (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) (⟨17751067,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9347_0_0v (by simp) n9347_0_0t7
private theorem n9347_0_0j8 : SpanFeatureComponent (atomOwner ⟨9347,by decide⟩) 135 (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) (⟨17751067,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9347_0_0v (by simp) n9347_0_0t8
private theorem n9347_0_0j9 : SpanFeatureComponent (atomOwner ⟨9347,by decide⟩) 135 (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) (⟨17751067,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9347_0_0v (by simp) n9347_0_0t9
private theorem n9347_0_0j4 : SpanFeatureComponent (atomOwner ⟨9347,by decide⟩) 135 (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) (⟨17751067,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9347_valid endpointValue9348_valid endpointPass9347_4
private theorem n9347_0_0j10 : SpanFeatureComponent (atomOwner ⟨9347,by decide⟩) 135 (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) (⟨17751067,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9347_valid endpointValue9348_valid endpointPass9347_10
theorem atomReplay9347 : Numerics.SpanFeatureBounds (atomOwner ⟨9347,by decide⟩) (atomSpan ⟨9347,by decide⟩) (atomLeft ⟨9347,by decide⟩) (atomRight ⟨9347,by decide⟩) := by
  have hs : atomSpan ⟨9347,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9347,by decide⟩ = (⟨6134681081,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9347,by decide⟩ = (⟨17751067,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9347_0_0j0
  · exact n9347_0_0j1
  · exact n9347_0_0j2
  · exact n9347_0_0j3
  · exact n9347_0_0j4
  · exact n9347_0_0j5
  · exact n9347_0_0j6
  · exact n9347_0_0j7
  · exact n9347_0_0j8
  · exact n9347_0_0j9
  · exact n9347_0_0j10
private theorem n9348_0_0j0 : SpanFeatureComponent (atomOwner ⟨9348,by decide⟩) 135 (⟨17751067,26214400,by decide,by decide⟩ : ℚ) (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9348_0_0v (by simp) n9348_0_0t0
private theorem n9348_0_0j1 : SpanFeatureComponent (atomOwner ⟨9348,by decide⟩) 135 (⟨17751067,26214400,by decide,by decide⟩ : ℚ) (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9348_0_0v (by simp) n9348_0_0t1
private theorem n9348_0_0j2 : SpanFeatureComponent (atomOwner ⟨9348,by decide⟩) 135 (⟨17751067,26214400,by decide,by decide⟩ : ℚ) (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9348_0_0v (by simp) n9348_0_0t2
private theorem n9348_0_0j3 : SpanFeatureComponent (atomOwner ⟨9348,by decide⟩) 135 (⟨17751067,26214400,by decide,by decide⟩ : ℚ) (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9348_0_0v (by simp) n9348_0_0t3
private theorem n9348_0_0j5 : SpanFeatureComponent (atomOwner ⟨9348,by decide⟩) 135 (⟨17751067,26214400,by decide,by decide⟩ : ℚ) (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9348_0_0v (by simp) n9348_0_0t5
private theorem n9348_0_0j6 : SpanFeatureComponent (atomOwner ⟨9348,by decide⟩) 135 (⟨17751067,26214400,by decide,by decide⟩ : ℚ) (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9348_0_0v (fun _ => activeSpan135) n9348_0_0t6
private theorem n9348_0_0j7 : SpanFeatureComponent (atomOwner ⟨9348,by decide⟩) 135 (⟨17751067,26214400,by decide,by decide⟩ : ℚ) (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9348_0_0v (by simp) n9348_0_0t7
private theorem n9348_0_0j8 : SpanFeatureComponent (atomOwner ⟨9348,by decide⟩) 135 (⟨17751067,26214400,by decide,by decide⟩ : ℚ) (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9348_0_0v (by simp) n9348_0_0t8
private theorem n9348_0_0j9 : SpanFeatureComponent (atomOwner ⟨9348,by decide⟩) 135 (⟨17751067,26214400,by decide,by decide⟩ : ℚ) (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9348_0_0v (by simp) n9348_0_0t9
private theorem n9348_0_0j4 : SpanFeatureComponent (atomOwner ⟨9348,by decide⟩) 135 (⟨17751067,26214400,by decide,by decide⟩ : ℚ) (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9348_valid endpointValue9349_valid endpointPass9348_4
private theorem n9348_0_0j10 : SpanFeatureComponent (atomOwner ⟨9348,by decide⟩) 135 (⟨17751067,26214400,by decide,by decide⟩ : ℚ) (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9348_valid endpointValue9349_valid endpointPass9348_10
theorem atomReplay9348 : Numerics.SpanFeatureBounds (atomOwner ⟨9348,by decide⟩) (atomSpan ⟨9348,by decide⟩) (atomLeft ⟨9348,by decide⟩) (atomRight ⟨9348,by decide⟩) := by
  have hs : atomSpan ⟨9348,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9348,by decide⟩ = (⟨17751067,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9348,by decide⟩ = (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9348_0_0j0
  · exact n9348_0_0j1
  · exact n9348_0_0j2
  · exact n9348_0_0j3
  · exact n9348_0_0j4
  · exact n9348_0_0j5
  · exact n9348_0_0j6
  · exact n9348_0_0j7
  · exact n9348_0_0j8
  · exact n9348_0_0j9
  · exact n9348_0_0j10
private theorem n9349_0_0j0 : SpanFeatureComponent (atomOwner ⟨9349,by decide⟩) 135 (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9349_0_0v (by simp) n9349_0_0t0
private theorem n9349_0_0j1 : SpanFeatureComponent (atomOwner ⟨9349,by decide⟩) 135 (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9349_0_0v (by simp) n9349_0_0t1
private theorem n9349_0_0j2 : SpanFeatureComponent (atomOwner ⟨9349,by decide⟩) 135 (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9349_0_0v (by simp) n9349_0_0t2
private theorem n9349_0_0j3 : SpanFeatureComponent (atomOwner ⟨9349,by decide⟩) 135 (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9349_0_0v (by simp) n9349_0_0t3
private theorem n9349_0_0j5 : SpanFeatureComponent (atomOwner ⟨9349,by decide⟩) 135 (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9349_0_0v (by simp) n9349_0_0t5
private theorem n9349_0_0j6 : SpanFeatureComponent (atomOwner ⟨9349,by decide⟩) 135 (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9349_0_0v (fun _ => activeSpan135) n9349_0_0t6
private theorem n9349_0_0j7 : SpanFeatureComponent (atomOwner ⟨9349,by decide⟩) 135 (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9349_0_0v (by simp) n9349_0_0t7
private theorem n9349_0_0j8 : SpanFeatureComponent (atomOwner ⟨9349,by decide⟩) 135 (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9349_0_0v (by simp) n9349_0_0t8
private theorem n9349_0_0j9 : SpanFeatureComponent (atomOwner ⟨9349,by decide⟩) 135 (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9349_0_0v (by simp) n9349_0_0t9
private theorem n9349_0_0j4 : SpanFeatureComponent (atomOwner ⟨9349,by decide⟩) 135 (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9349_valid endpointValue9350_valid endpointPass9349_4
private theorem n9349_0_0j10 : SpanFeatureComponent (atomOwner ⟨9349,by decide⟩) 135 (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9349_valid endpointValue9350_valid endpointPass9349_10
theorem atomReplay9349 : Numerics.SpanFeatureBounds (atomOwner ⟨9349,by decide⟩) (atomSpan ⟨9349,by decide⟩) (atomLeft ⟨9349,by decide⟩) (atomRight ⟨9349,by decide⟩) := by
  have hs : atomSpan ⟨9349,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9349,by decide⟩ = (⟨30674282363,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9349,by decide⟩ = (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9349_0_0j0
  · exact n9349_0_0j1
  · exact n9349_0_0j2
  · exact n9349_0_0j3
  · exact n9349_0_0j4
  · exact n9349_0_0j5
  · exact n9349_0_0j6
  · exact n9349_0_0j7
  · exact n9349_0_0j8
  · exact n9349_0_0j9
  · exact n9349_0_0j10
private theorem n9350_0_0j0 : SpanFeatureComponent (atomOwner ⟨9350,by decide⟩) 135 (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9350_0_0v (by simp) n9350_0_0t0
private theorem n9350_0_0j1 : SpanFeatureComponent (atomOwner ⟨9350,by decide⟩) 135 (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9350_0_0v (by simp) n9350_0_0t1
private theorem n9350_0_0j2 : SpanFeatureComponent (atomOwner ⟨9350,by decide⟩) 135 (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9350_0_0v (by simp) n9350_0_0t2
private theorem n9350_0_0j3 : SpanFeatureComponent (atomOwner ⟨9350,by decide⟩) 135 (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9350_0_0v (by simp) n9350_0_0t3
private theorem n9350_0_0j5 : SpanFeatureComponent (atomOwner ⟨9350,by decide⟩) 135 (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9350_0_0v (by simp) n9350_0_0t5
private theorem n9350_0_0j6 : SpanFeatureComponent (atomOwner ⟨9350,by decide⟩) 135 (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9350_0_0v (fun _ => activeSpan135) n9350_0_0t6
private theorem n9350_0_0j7 : SpanFeatureComponent (atomOwner ⟨9350,by decide⟩) 135 (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9350_0_0v (by simp) n9350_0_0t7
private theorem n9350_0_0j8 : SpanFeatureComponent (atomOwner ⟨9350,by decide⟩) 135 (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9350_0_0v (by simp) n9350_0_0t8
private theorem n9350_0_0j9 : SpanFeatureComponent (atomOwner ⟨9350,by decide⟩) 135 (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9350_0_0v (by simp) n9350_0_0t9
private theorem n9350_0_0j4 : SpanFeatureComponent (atomOwner ⟨9350,by decide⟩) 135 (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9350_valid endpointValue9351_valid endpointPass9350_4
private theorem n9350_0_0j10 : SpanFeatureComponent (atomOwner ⟨9350,by decide⟩) 135 (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9350_valid endpointValue9351_valid endpointPass9350_10
theorem atomReplay9350 : Numerics.SpanFeatureBounds (atomOwner ⟨9350,by decide⟩) (atomSpan ⟨9350,by decide⟩) (atomLeft ⟨9350,by decide⟩) (atomRight ⟨9350,by decide⟩) := by
  have hs : atomSpan ⟨9350,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9350,by decide⟩ = (⟨766868029,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9350,by decide⟩ = (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9350_0_0j0
  · exact n9350_0_0j1
  · exact n9350_0_0j2
  · exact n9350_0_0j3
  · exact n9350_0_0j4
  · exact n9350_0_0j5
  · exact n9350_0_0j6
  · exact n9350_0_0j7
  · exact n9350_0_0j8
  · exact n9350_0_0j9
  · exact n9350_0_0j10
private theorem n9351_0_0j0 : SpanFeatureComponent (atomOwner ⟨9351,by decide⟩) 135 (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) (⟨187229,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9351_0_0v (by simp) n9351_0_0t0
private theorem n9351_0_0j1 : SpanFeatureComponent (atomOwner ⟨9351,by decide⟩) 135 (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) (⟨187229,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9351_0_0v (by simp) n9351_0_0t1
private theorem n9351_0_0j2 : SpanFeatureComponent (atomOwner ⟨9351,by decide⟩) 135 (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) (⟨187229,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9351_0_0v (by simp) n9351_0_0t2
private theorem n9351_0_0j3 : SpanFeatureComponent (atomOwner ⟨9351,by decide⟩) 135 (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) (⟨187229,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9351_0_0v (by simp) n9351_0_0t3
private theorem n9351_0_0j5 : SpanFeatureComponent (atomOwner ⟨9351,by decide⟩) 135 (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) (⟨187229,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9351_0_0v (by simp) n9351_0_0t5
private theorem n9351_0_0j6 : SpanFeatureComponent (atomOwner ⟨9351,by decide⟩) 135 (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) (⟨187229,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9351_0_0v (fun _ => activeSpan135) n9351_0_0t6
private theorem n9351_0_0j7 : SpanFeatureComponent (atomOwner ⟨9351,by decide⟩) 135 (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) (⟨187229,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9351_0_0v (by simp) n9351_0_0t7
private theorem n9351_0_0j8 : SpanFeatureComponent (atomOwner ⟨9351,by decide⟩) 135 (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) (⟨187229,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9351_0_0v (by simp) n9351_0_0t8
private theorem n9351_0_0j9 : SpanFeatureComponent (atomOwner ⟨9351,by decide⟩) 135 (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) (⟨187229,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9351_0_0v (by simp) n9351_0_0t9
private theorem n9351_0_0j4 : SpanFeatureComponent (atomOwner ⟨9351,by decide⟩) 135 (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) (⟨187229,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9351_valid endpointValue9352_valid endpointPass9351_4
private theorem n9351_0_0j10 : SpanFeatureComponent (atomOwner ⟨9351,by decide⟩) 135 (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) (⟨187229,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9351_valid endpointValue9352_valid endpointPass9351_10
theorem atomReplay9351 : Numerics.SpanFeatureBounds (atomOwner ⟨9351,by decide⟩) (atomSpan ⟨9351,by decide⟩) (atomLeft ⟨9351,by decide⟩) (atomRight ⟨9351,by decide⟩) := by
  have hs : atomSpan ⟨9351,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9351,by decide⟩ = (⟨1136117043,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9351,by decide⟩ = (⟨187229,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9351_0_0j0
  · exact n9351_0_0j1
  · exact n9351_0_0j2
  · exact n9351_0_0j3
  · exact n9351_0_0j4
  · exact n9351_0_0j5
  · exact n9351_0_0j6
  · exact n9351_0_0j7
  · exact n9351_0_0j8
  · exact n9351_0_0j9
  · exact n9351_0_0j10
private theorem n9352_0_0j0 : SpanFeatureComponent (atomOwner ⟨9352,by decide⟩) 135 (⟨187229,276480,by decide,by decide⟩ : ℚ) (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9352_0_0v (by simp) n9352_0_0t0
private theorem n9352_0_0j1 : SpanFeatureComponent (atomOwner ⟨9352,by decide⟩) 135 (⟨187229,276480,by decide,by decide⟩ : ℚ) (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9352_0_0v (by simp) n9352_0_0t1
private theorem n9352_0_0j2 : SpanFeatureComponent (atomOwner ⟨9352,by decide⟩) 135 (⟨187229,276480,by decide,by decide⟩ : ℚ) (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9352_0_0v (by simp) n9352_0_0t2
private theorem n9352_0_0j3 : SpanFeatureComponent (atomOwner ⟨9352,by decide⟩) 135 (⟨187229,276480,by decide,by decide⟩ : ℚ) (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9352_0_0v (by simp) n9352_0_0t3
private theorem n9352_0_0j5 : SpanFeatureComponent (atomOwner ⟨9352,by decide⟩) 135 (⟨187229,276480,by decide,by decide⟩ : ℚ) (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9352_0_0v (by simp) n9352_0_0t5
private theorem n9352_0_0j6 : SpanFeatureComponent (atomOwner ⟨9352,by decide⟩) 135 (⟨187229,276480,by decide,by decide⟩ : ℚ) (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9352_0_0v (fun _ => activeSpan135) n9352_0_0t6
private theorem n9352_0_0j7 : SpanFeatureComponent (atomOwner ⟨9352,by decide⟩) 135 (⟨187229,276480,by decide,by decide⟩ : ℚ) (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9352_0_0v (by simp) n9352_0_0t7
private theorem n9352_0_0j8 : SpanFeatureComponent (atomOwner ⟨9352,by decide⟩) 135 (⟨187229,276480,by decide,by decide⟩ : ℚ) (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9352_0_0v (by simp) n9352_0_0t8
private theorem n9352_0_0j9 : SpanFeatureComponent (atomOwner ⟨9352,by decide⟩) 135 (⟨187229,276480,by decide,by decide⟩ : ℚ) (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9352_0_0v (by simp) n9352_0_0t9
private theorem n9352_0_0j4 : SpanFeatureComponent (atomOwner ⟨9352,by decide⟩) 135 (⟨187229,276480,by decide,by decide⟩ : ℚ) (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9352_valid endpointValue9353_valid endpointPass9352_4
private theorem n9352_0_0j10 : SpanFeatureComponent (atomOwner ⟨9352,by decide⟩) 135 (⟨187229,276480,by decide,by decide⟩ : ℚ) (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9352_valid endpointValue9353_valid endpointPass9352_10
theorem atomReplay9352 : Numerics.SpanFeatureBounds (atomOwner ⟨9352,by decide⟩) (atomSpan ⟨9352,by decide⟩) (atomLeft ⟨9352,by decide⟩) (atomRight ⟨9352,by decide⟩) := by
  have hs : atomSpan ⟨9352,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9352,by decide⟩ = (⟨187229,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9352,by decide⟩ = (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9352_0_0j0
  · exact n9352_0_0j1
  · exact n9352_0_0j2
  · exact n9352_0_0j3
  · exact n9352_0_0j4
  · exact n9352_0_0j5
  · exact n9352_0_0j6
  · exact n9352_0_0j7
  · exact n9352_0_0j8
  · exact n9352_0_0j9
  · exact n9352_0_0j10
private theorem n9353_0_0j0 : SpanFeatureComponent (atomOwner ⟨9353,by decide⟩) 135 (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) (⟨142020733,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9353_0_0v (by simp) n9353_0_0t0
private theorem n9353_0_0j1 : SpanFeatureComponent (atomOwner ⟨9353,by decide⟩) 135 (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) (⟨142020733,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9353_0_0v (by simp) n9353_0_0t1
private theorem n9353_0_0j2 : SpanFeatureComponent (atomOwner ⟨9353,by decide⟩) 135 (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) (⟨142020733,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9353_0_0v (by simp) n9353_0_0t2
private theorem n9353_0_0j3 : SpanFeatureComponent (atomOwner ⟨9353,by decide⟩) 135 (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) (⟨142020733,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9353_0_0v (by simp) n9353_0_0t3
private theorem n9353_0_0j5 : SpanFeatureComponent (atomOwner ⟨9353,by decide⟩) 135 (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) (⟨142020733,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9353_0_0v (by simp) n9353_0_0t5
private theorem n9353_0_0j6 : SpanFeatureComponent (atomOwner ⟨9353,by decide⟩) 135 (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) (⟨142020733,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9353_0_0v (fun _ => activeSpan135) n9353_0_0t6
private theorem n9353_0_0j7 : SpanFeatureComponent (atomOwner ⟨9353,by decide⟩) 135 (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) (⟨142020733,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9353_0_0v (by simp) n9353_0_0t7
private theorem n9353_0_0j8 : SpanFeatureComponent (atomOwner ⟨9353,by decide⟩) 135 (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) (⟨142020733,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9353_0_0v (by simp) n9353_0_0t8
private theorem n9353_0_0j9 : SpanFeatureComponent (atomOwner ⟨9353,by decide⟩) 135 (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) (⟨142020733,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9353_0_0v (by simp) n9353_0_0t9
private theorem n9353_0_0j4 : SpanFeatureComponent (atomOwner ⟨9353,by decide⟩) 135 (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) (⟨142020733,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9353_valid endpointValue9354_valid endpointPass9353_4
private theorem n9353_0_0j10 : SpanFeatureComponent (atomOwner ⟨9353,by decide⟩) 135 (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) (⟨142020733,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9353_valid endpointValue9354_valid endpointPass9353_10
theorem atomReplay9353 : Numerics.SpanFeatureBounds (atomOwner ⟨9353,by decide⟩) (atomSpan ⟨9353,by decide⟩) (atomLeft ⟨9353,by decide⟩) (atomRight ⟨9353,by decide⟩) := by
  have hs : atomSpan ⟨9353,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9353,by decide⟩ = (⟨30676038751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9353,by decide⟩ = (⟨142020733,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9353_0_0j0
  · exact n9353_0_0j1
  · exact n9353_0_0j2
  · exact n9353_0_0j3
  · exact n9353_0_0j4
  · exact n9353_0_0j5
  · exact n9353_0_0j6
  · exact n9353_0_0j7
  · exact n9353_0_0j8
  · exact n9353_0_0j9
  · exact n9353_0_0j10
private theorem n9354_0_0j0 : SpanFeatureComponent (atomOwner ⟨9354,by decide⟩) 135 (⟨142020733,209715200,by decide,by decide⟩ : ℚ) (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9354_0_0v (by simp) n9354_0_0t0
private theorem n9354_0_0j1 : SpanFeatureComponent (atomOwner ⟨9354,by decide⟩) 135 (⟨142020733,209715200,by decide,by decide⟩ : ℚ) (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9354_0_0v (by simp) n9354_0_0t1
private theorem n9354_0_0j2 : SpanFeatureComponent (atomOwner ⟨9354,by decide⟩) 135 (⟨142020733,209715200,by decide,by decide⟩ : ℚ) (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9354_0_0v (by simp) n9354_0_0t2
private theorem n9354_0_0j3 : SpanFeatureComponent (atomOwner ⟨9354,by decide⟩) 135 (⟨142020733,209715200,by decide,by decide⟩ : ℚ) (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9354_0_0v (by simp) n9354_0_0t3
private theorem n9354_0_0j5 : SpanFeatureComponent (atomOwner ⟨9354,by decide⟩) 135 (⟨142020733,209715200,by decide,by decide⟩ : ℚ) (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9354_0_0v (by simp) n9354_0_0t5
private theorem n9354_0_0j6 : SpanFeatureComponent (atomOwner ⟨9354,by decide⟩) 135 (⟨142020733,209715200,by decide,by decide⟩ : ℚ) (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9354_0_0v (fun _ => activeSpan135) n9354_0_0t6
private theorem n9354_0_0j7 : SpanFeatureComponent (atomOwner ⟨9354,by decide⟩) 135 (⟨142020733,209715200,by decide,by decide⟩ : ℚ) (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9354_0_0v (by simp) n9354_0_0t7
private theorem n9354_0_0j8 : SpanFeatureComponent (atomOwner ⟨9354,by decide⟩) 135 (⟨142020733,209715200,by decide,by decide⟩ : ℚ) (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9354_0_0v (by simp) n9354_0_0t8
private theorem n9354_0_0j9 : SpanFeatureComponent (atomOwner ⟨9354,by decide⟩) 135 (⟨142020733,209715200,by decide,by decide⟩ : ℚ) (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9354_0_0v (by simp) n9354_0_0t9
private theorem n9354_0_0j4 : SpanFeatureComponent (atomOwner ⟨9354,by decide⟩) 135 (⟨142020733,209715200,by decide,by decide⟩ : ℚ) (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9354_valid endpointValue9355_valid endpointPass9354_4
private theorem n9354_0_0j10 : SpanFeatureComponent (atomOwner ⟨9354,by decide⟩) 135 (⟨142020733,209715200,by decide,by decide⟩ : ℚ) (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9354_valid endpointValue9355_valid endpointPass9354_10
theorem atomReplay9354 : Numerics.SpanFeatureBounds (atomOwner ⟨9354,by decide⟩) (atomSpan ⟨9354,by decide⟩) (atomLeft ⟨9354,by decide⟩) (atomRight ⟨9354,by decide⟩) := by
  have hs : atomSpan ⟨9354,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9354,by decide⟩ = (⟨142020733,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9354,by decide⟩ = (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9354_0_0j0
  · exact n9354_0_0j1
  · exact n9354_0_0j2
  · exact n9354_0_0j3
  · exact n9354_0_0j4
  · exact n9354_0_0j5
  · exact n9354_0_0j6
  · exact n9354_0_0j7
  · exact n9354_0_0j8
  · exact n9354_0_0j9
  · exact n9354_0_0j10
private theorem n9355_0_0j0 : SpanFeatureComponent (atomOwner ⟨9355,by decide⟩) 135 (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) (⟨479333719,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9355_0_0v (by simp) n9355_0_0t0
private theorem n9355_0_0j1 : SpanFeatureComponent (atomOwner ⟨9355,by decide⟩) 135 (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) (⟨479333719,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9355_0_0v (by simp) n9355_0_0t1
private theorem n9355_0_0j2 : SpanFeatureComponent (atomOwner ⟨9355,by decide⟩) 135 (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) (⟨479333719,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9355_0_0v (by simp) n9355_0_0t2
private theorem n9355_0_0j3 : SpanFeatureComponent (atomOwner ⟨9355,by decide⟩) 135 (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) (⟨479333719,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9355_0_0v (by simp) n9355_0_0t3
private theorem n9355_0_0j5 : SpanFeatureComponent (atomOwner ⟨9355,by decide⟩) 135 (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) (⟨479333719,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9355_0_0v (by simp) n9355_0_0t5
private theorem n9355_0_0j6 : SpanFeatureComponent (atomOwner ⟨9355,by decide⟩) 135 (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) (⟨479333719,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9355_0_0v (fun _ => activeSpan135) n9355_0_0t6
private theorem n9355_0_0j7 : SpanFeatureComponent (atomOwner ⟨9355,by decide⟩) 135 (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) (⟨479333719,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9355_0_0v (by simp) n9355_0_0t7
private theorem n9355_0_0j8 : SpanFeatureComponent (atomOwner ⟨9355,by decide⟩) 135 (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) (⟨479333719,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9355_0_0v (by simp) n9355_0_0t8
private theorem n9355_0_0j9 : SpanFeatureComponent (atomOwner ⟨9355,by decide⟩) 135 (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) (⟨479333719,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9355_0_0v (by simp) n9355_0_0t9
private theorem n9355_0_0j4 : SpanFeatureComponent (atomOwner ⟨9355,by decide⟩) 135 (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) (⟨479333719,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9355_valid endpointValue9356_valid endpointPass9355_4
private theorem n9355_0_0j10 : SpanFeatureComponent (atomOwner ⟨9355,by decide⟩) 135 (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) (⟨479333719,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9355_valid endpointValue9356_valid endpointPass9355_10
theorem atomReplay9355 : Numerics.SpanFeatureBounds (atomOwner ⟨9355,by decide⟩) (atomSpan ⟨9355,by decide⟩) (atomLeft ⟨9355,by decide⟩) (atomRight ⟨9355,by decide⟩) := by
  have hs : atomSpan ⟨9355,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9355,by decide⟩ = (⟨6135383617,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9355,by decide⟩ = (⟨479333719,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9355_0_0j0
  · exact n9355_0_0j1
  · exact n9355_0_0j2
  · exact n9355_0_0j3
  · exact n9355_0_0j4
  · exact n9355_0_0j5
  · exact n9355_0_0j6
  · exact n9355_0_0j7
  · exact n9355_0_0j8
  · exact n9355_0_0j9
  · exact n9355_0_0j10
private theorem n9356_0_0j0 : SpanFeatureComponent (atomOwner ⟨9356,by decide⟩) 135 (⟨479333719,707788800,by decide,by decide⟩ : ℚ) (⟨227242949,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9356_0_0v (by simp) n9356_0_0t0
private theorem n9356_0_0j1 : SpanFeatureComponent (atomOwner ⟨9356,by decide⟩) 135 (⟨479333719,707788800,by decide,by decide⟩ : ℚ) (⟨227242949,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9356_0_0v (by simp) n9356_0_0t1
private theorem n9356_0_0j2 : SpanFeatureComponent (atomOwner ⟨9356,by decide⟩) 135 (⟨479333719,707788800,by decide,by decide⟩ : ℚ) (⟨227242949,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9356_0_0v (by simp) n9356_0_0t2
private theorem n9356_0_0j3 : SpanFeatureComponent (atomOwner ⟨9356,by decide⟩) 135 (⟨479333719,707788800,by decide,by decide⟩ : ℚ) (⟨227242949,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9356_0_0v (by simp) n9356_0_0t3
private theorem n9356_0_0j5 : SpanFeatureComponent (atomOwner ⟨9356,by decide⟩) 135 (⟨479333719,707788800,by decide,by decide⟩ : ℚ) (⟨227242949,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9356_0_0v (by simp) n9356_0_0t5
private theorem n9356_0_0j6 : SpanFeatureComponent (atomOwner ⟨9356,by decide⟩) 135 (⟨479333719,707788800,by decide,by decide⟩ : ℚ) (⟨227242949,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9356_0_0v (fun _ => activeSpan135) n9356_0_0t6
private theorem n9356_0_0j7 : SpanFeatureComponent (atomOwner ⟨9356,by decide⟩) 135 (⟨479333719,707788800,by decide,by decide⟩ : ℚ) (⟨227242949,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9356_0_0v (by simp) n9356_0_0t7
private theorem n9356_0_0j8 : SpanFeatureComponent (atomOwner ⟨9356,by decide⟩) 135 (⟨479333719,707788800,by decide,by decide⟩ : ℚ) (⟨227242949,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9356_0_0v (by simp) n9356_0_0t8
private theorem n9356_0_0j9 : SpanFeatureComponent (atomOwner ⟨9356,by decide⟩) 135 (⟨479333719,707788800,by decide,by decide⟩ : ℚ) (⟨227242949,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9356_0_0v (by simp) n9356_0_0t9
private theorem n9356_0_0j4 : SpanFeatureComponent (atomOwner ⟨9356,by decide⟩) 135 (⟨479333719,707788800,by decide,by decide⟩ : ℚ) (⟨227242949,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9356_valid endpointValue9357_valid endpointPass9356_4
private theorem n9356_0_0j10 : SpanFeatureComponent (atomOwner ⟨9356,by decide⟩) 135 (⟨479333719,707788800,by decide,by decide⟩ : ℚ) (⟨227242949,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9356_valid endpointValue9357_valid endpointPass9356_10
theorem atomReplay9356 : Numerics.SpanFeatureBounds (atomOwner ⟨9356,by decide⟩) (atomSpan ⟨9356,by decide⟩) (atomLeft ⟨9356,by decide⟩) (atomRight ⟨9356,by decide⟩) := by
  have hs : atomSpan ⟨9356,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9356,by decide⟩ = (⟨479333719,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9356,by decide⟩ = (⟨227242949,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9356_0_0j0
  · exact n9356_0_0j1
  · exact n9356_0_0j2
  · exact n9356_0_0j3
  · exact n9356_0_0j4
  · exact n9356_0_0j5
  · exact n9356_0_0j6
  · exact n9356_0_0j7
  · exact n9356_0_0j8
  · exact n9356_0_0j9
  · exact n9356_0_0j10
private theorem n9357_0_0j0 : SpanFeatureComponent (atomOwner ⟨9357,by decide⟩) 135 (⟨227242949,335544320,by decide,by decide⟩ : ℚ) (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9357_0_0v (by simp) n9357_0_0t0
private theorem n9357_0_0j1 : SpanFeatureComponent (atomOwner ⟨9357,by decide⟩) 135 (⟨227242949,335544320,by decide,by decide⟩ : ℚ) (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9357_0_0v (by simp) n9357_0_0t1
private theorem n9357_0_0j2 : SpanFeatureComponent (atomOwner ⟨9357,by decide⟩) 135 (⟨227242949,335544320,by decide,by decide⟩ : ℚ) (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9357_0_0v (by simp) n9357_0_0t2
private theorem n9357_0_0j3 : SpanFeatureComponent (atomOwner ⟨9357,by decide⟩) 135 (⟨227242949,335544320,by decide,by decide⟩ : ℚ) (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9357_0_0v (by simp) n9357_0_0t3
private theorem n9357_0_0j5 : SpanFeatureComponent (atomOwner ⟨9357,by decide⟩) 135 (⟨227242949,335544320,by decide,by decide⟩ : ℚ) (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9357_0_0v (by simp) n9357_0_0t5
private theorem n9357_0_0j6 : SpanFeatureComponent (atomOwner ⟨9357,by decide⟩) 135 (⟨227242949,335544320,by decide,by decide⟩ : ℚ) (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9357_0_0v (fun _ => activeSpan135) n9357_0_0t6
private theorem n9357_0_0j7 : SpanFeatureComponent (atomOwner ⟨9357,by decide⟩) 135 (⟨227242949,335544320,by decide,by decide⟩ : ℚ) (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9357_0_0v (by simp) n9357_0_0t7
private theorem n9357_0_0j8 : SpanFeatureComponent (atomOwner ⟨9357,by decide⟩) 135 (⟨227242949,335544320,by decide,by decide⟩ : ℚ) (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9357_0_0v (by simp) n9357_0_0t8
private theorem n9357_0_0j9 : SpanFeatureComponent (atomOwner ⟨9357,by decide⟩) 135 (⟨227242949,335544320,by decide,by decide⟩ : ℚ) (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9357_0_0v (by simp) n9357_0_0t9
private theorem n9357_0_0j4 : SpanFeatureComponent (atomOwner ⟨9357,by decide⟩) 135 (⟨227242949,335544320,by decide,by decide⟩ : ℚ) (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9357_valid endpointValue9358_valid endpointPass9357_4
private theorem n9357_0_0j10 : SpanFeatureComponent (atomOwner ⟨9357,by decide⟩) 135 (⟨227242949,335544320,by decide,by decide⟩ : ℚ) (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9357_valid endpointValue9358_valid endpointPass9357_10
theorem atomReplay9357 : Numerics.SpanFeatureBounds (atomOwner ⟨9357,by decide⟩) (atomSpan ⟨9357,by decide⟩) (atomLeft ⟨9357,by decide⟩) (atomRight ⟨9357,by decide⟩) := by
  have hs : atomSpan ⟨9357,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9357,by decide⟩ = (⟨227242949,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9357,by decide⟩ = (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9357_0_0j0
  · exact n9357_0_0j1
  · exact n9357_0_0j2
  · exact n9357_0_0j3
  · exact n9357_0_0j4
  · exact n9357_0_0j5
  · exact n9357_0_0j6
  · exact n9357_0_0j7
  · exact n9357_0_0j8
  · exact n9357_0_0j9
  · exact n9357_0_0j10
private theorem n9358_0_0j0 : SpanFeatureComponent (atomOwner ⟨9358,by decide⟩) 135 (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9358_0_0v (by simp) n9358_0_0t0
private theorem n9358_0_0j1 : SpanFeatureComponent (atomOwner ⟨9358,by decide⟩) 135 (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9358_0_0v (by simp) n9358_0_0t1
private theorem n9358_0_0j2 : SpanFeatureComponent (atomOwner ⟨9358,by decide⟩) 135 (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9358_0_0v (by simp) n9358_0_0t2
private theorem n9358_0_0j3 : SpanFeatureComponent (atomOwner ⟨9358,by decide⟩) 135 (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9358_0_0v (by simp) n9358_0_0t3
private theorem n9358_0_0j5 : SpanFeatureComponent (atomOwner ⟨9358,by decide⟩) 135 (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9358_0_0v (by simp) n9358_0_0t5
private theorem n9358_0_0j6 : SpanFeatureComponent (atomOwner ⟨9358,by decide⟩) 135 (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9358_0_0v (fun _ => activeSpan135) n9358_0_0t6
private theorem n9358_0_0j7 : SpanFeatureComponent (atomOwner ⟨9358,by decide⟩) 135 (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9358_0_0v (by simp) n9358_0_0t7
private theorem n9358_0_0j8 : SpanFeatureComponent (atomOwner ⟨9358,by decide⟩) 135 (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9358_0_0v (by simp) n9358_0_0t8
private theorem n9358_0_0j9 : SpanFeatureComponent (atomOwner ⟨9358,by decide⟩) 135 (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9358_0_0v (by simp) n9358_0_0t9
private theorem n9358_0_0j4 : SpanFeatureComponent (atomOwner ⟨9358,by decide⟩) 135 (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9358_valid endpointValue9359_valid endpointPass9358_4
private theorem n9358_0_0j10 : SpanFeatureComponent (atomOwner ⟨9358,by decide⟩) 135 (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9358_valid endpointValue9359_valid endpointPass9358_10
theorem atomReplay9358 : Numerics.SpanFeatureBounds (atomOwner ⟨9358,by decide⟩) (atomSpan ⟨9358,by decide⟩) (atomLeft ⟨9358,by decide⟩) (atomRight ⟨9358,by decide⟩) := by
  have hs : atomSpan ⟨9358,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9358,by decide⟩ = (⟨3834779797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9358,by decide⟩ = (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9358_0_0j0
  · exact n9358_0_0j1
  · exact n9358_0_0j2
  · exact n9358_0_0j3
  · exact n9358_0_0j4
  · exact n9358_0_0j5
  · exact n9358_0_0j6
  · exact n9358_0_0j7
  · exact n9358_0_0j8
  · exact n9358_0_0j9
  · exact n9358_0_0j10
private theorem n9359_0_0j0 : SpanFeatureComponent (atomOwner ⟨9359,by decide⟩) 135 (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) (⟨443853,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9359_0_0v (by simp) n9359_0_0t0
private theorem n9359_0_0j1 : SpanFeatureComponent (atomOwner ⟨9359,by decide⟩) 135 (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) (⟨443853,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9359_0_0v (by simp) n9359_0_0t1
private theorem n9359_0_0j2 : SpanFeatureComponent (atomOwner ⟨9359,by decide⟩) 135 (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) (⟨443853,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9359_0_0v (by simp) n9359_0_0t2
private theorem n9359_0_0j3 : SpanFeatureComponent (atomOwner ⟨9359,by decide⟩) 135 (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) (⟨443853,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9359_0_0v (by simp) n9359_0_0t3
private theorem n9359_0_0j5 : SpanFeatureComponent (atomOwner ⟨9359,by decide⟩) 135 (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) (⟨443853,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9359_0_0v (by simp) n9359_0_0t5
private theorem n9359_0_0j6 : SpanFeatureComponent (atomOwner ⟨9359,by decide⟩) 135 (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) (⟨443853,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9359_0_0v (fun _ => activeSpan135) n9359_0_0t6
private theorem n9359_0_0j7 : SpanFeatureComponent (atomOwner ⟨9359,by decide⟩) 135 (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) (⟨443853,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9359_0_0v (by simp) n9359_0_0t7
private theorem n9359_0_0j8 : SpanFeatureComponent (atomOwner ⟨9359,by decide⟩) 135 (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) (⟨443853,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9359_0_0v (by simp) n9359_0_0t8
private theorem n9359_0_0j9 : SpanFeatureComponent (atomOwner ⟨9359,by decide⟩) 135 (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) (⟨443853,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9359_0_0v (by simp) n9359_0_0t9
private theorem n9359_0_0j4 : SpanFeatureComponent (atomOwner ⟨9359,by decide⟩) 135 (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) (⟨443853,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9359_valid endpointValue9360_valid endpointPass9359_4
private theorem n9359_0_0j10 : SpanFeatureComponent (atomOwner ⟨9359,by decide⟩) 135 (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) (⟨443853,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9359_valid endpointValue9360_valid endpointPass9359_10
theorem atomReplay9359 : Numerics.SpanFeatureBounds (atomOwner ⟨9359,by decide⟩) (atomSpan ⟨9359,by decide⟩) (atomLeft ⟨9359,by decide⟩) (atomRight ⟨9359,by decide⟩) := by
  have hs : atomSpan ⟨9359,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9359,by decide⟩ = (⟨30678678793,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9359,by decide⟩ = (⟨443853,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9359_0_0j0
  · exact n9359_0_0j1
  · exact n9359_0_0j2
  · exact n9359_0_0j3
  · exact n9359_0_0j4
  · exact n9359_0_0j5
  · exact n9359_0_0j6
  · exact n9359_0_0j7
  · exact n9359_0_0j8
  · exact n9359_0_0j9
  · exact n9359_0_0j10
private theorem n9360_0_0j0 : SpanFeatureComponent (atomOwner ⟨9360,by decide⟩) 135 (⟨443853,655360,by decide,by decide⟩ : ℚ) (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9360_0_0v (by simp) n9360_0_0t0
private theorem n9360_0_0j1 : SpanFeatureComponent (atomOwner ⟨9360,by decide⟩) 135 (⟨443853,655360,by decide,by decide⟩ : ℚ) (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9360_0_0v (by simp) n9360_0_0t1
private theorem n9360_0_0j2 : SpanFeatureComponent (atomOwner ⟨9360,by decide⟩) 135 (⟨443853,655360,by decide,by decide⟩ : ℚ) (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9360_0_0v (by simp) n9360_0_0t2
private theorem n9360_0_0j3 : SpanFeatureComponent (atomOwner ⟨9360,by decide⟩) 135 (⟨443853,655360,by decide,by decide⟩ : ℚ) (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9360_0_0v (by simp) n9360_0_0t3
private theorem n9360_0_0j5 : SpanFeatureComponent (atomOwner ⟨9360,by decide⟩) 135 (⟨443853,655360,by decide,by decide⟩ : ℚ) (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9360_0_0v (by simp) n9360_0_0t5
private theorem n9360_0_0j6 : SpanFeatureComponent (atomOwner ⟨9360,by decide⟩) 135 (⟨443853,655360,by decide,by decide⟩ : ℚ) (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9360_0_0v (fun _ => activeSpan135) n9360_0_0t6
private theorem n9360_0_0j7 : SpanFeatureComponent (atomOwner ⟨9360,by decide⟩) 135 (⟨443853,655360,by decide,by decide⟩ : ℚ) (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9360_0_0v (by simp) n9360_0_0t7
private theorem n9360_0_0j8 : SpanFeatureComponent (atomOwner ⟨9360,by decide⟩) 135 (⟨443853,655360,by decide,by decide⟩ : ℚ) (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9360_0_0v (by simp) n9360_0_0t8
private theorem n9360_0_0j9 : SpanFeatureComponent (atomOwner ⟨9360,by decide⟩) 135 (⟨443853,655360,by decide,by decide⟩ : ℚ) (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9360_0_0v (by simp) n9360_0_0t9
private theorem n9360_0_0j4 : SpanFeatureComponent (atomOwner ⟨9360,by decide⟩) 135 (⟨443853,655360,by decide,by decide⟩ : ℚ) (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9360_valid endpointValue9361_valid endpointPass9360_4
private theorem n9360_0_0j10 : SpanFeatureComponent (atomOwner ⟨9360,by decide⟩) 135 (⟨443853,655360,by decide,by decide⟩ : ℚ) (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9360_valid endpointValue9361_valid endpointPass9360_10
theorem atomReplay9360 : Numerics.SpanFeatureBounds (atomOwner ⟨9360,by decide⟩) (atomSpan ⟨9360,by decide⟩) (atomLeft ⟨9360,by decide⟩) (atomRight ⟨9360,by decide⟩) := by
  have hs : atomSpan ⟨9360,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9360,by decide⟩ = (⟨443853,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9360,by decide⟩ = (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9360_0_0j0
  · exact n9360_0_0j1
  · exact n9360_0_0j2
  · exact n9360_0_0j3
  · exact n9360_0_0j4
  · exact n9360_0_0j5
  · exact n9360_0_0j6
  · exact n9360_0_0j7
  · exact n9360_0_0j8
  · exact n9360_0_0j9
  · exact n9360_0_0j10
private theorem n9361_0_0j0 : SpanFeatureComponent (atomOwner ⟨9361,by decide⟩) 135 (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9361_0_0v (by simp) n9361_0_0t0
private theorem n9361_0_0j1 : SpanFeatureComponent (atomOwner ⟨9361,by decide⟩) 135 (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9361_0_0v (by simp) n9361_0_0t1
private theorem n9361_0_0j2 : SpanFeatureComponent (atomOwner ⟨9361,by decide⟩) 135 (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9361_0_0v (by simp) n9361_0_0t2
private theorem n9361_0_0j3 : SpanFeatureComponent (atomOwner ⟨9361,by decide⟩) 135 (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9361_0_0v (by simp) n9361_0_0t3
private theorem n9361_0_0j5 : SpanFeatureComponent (atomOwner ⟨9361,by decide⟩) 135 (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9361_0_0v (by simp) n9361_0_0t5
private theorem n9361_0_0j6 : SpanFeatureComponent (atomOwner ⟨9361,by decide⟩) 135 (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9361_0_0v (fun _ => activeSpan135) n9361_0_0t6
private theorem n9361_0_0j7 : SpanFeatureComponent (atomOwner ⟨9361,by decide⟩) 135 (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9361_0_0v (by simp) n9361_0_0t7
private theorem n9361_0_0j8 : SpanFeatureComponent (atomOwner ⟨9361,by decide⟩) 135 (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9361_0_0v (by simp) n9361_0_0t8
private theorem n9361_0_0j9 : SpanFeatureComponent (atomOwner ⟨9361,by decide⟩) 135 (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9361_0_0v (by simp) n9361_0_0t9
private theorem n9361_0_0j4 : SpanFeatureComponent (atomOwner ⟨9361,by decide⟩) 135 (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9361_valid endpointValue9362_valid endpointPass9361_4
private theorem n9361_0_0j10 : SpanFeatureComponent (atomOwner ⟨9361,by decide⟩) 135 (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9361_valid endpointValue9362_valid endpointPass9361_10
theorem atomReplay9361 : Numerics.SpanFeatureBounds (atomOwner ⟨9361,by decide⟩) (atomSpan ⟨9361,by decide⟩) (atomLeft ⟨9361,by decide⟩) (atomRight ⟨9361,by decide⟩) := by
  have hs : atomSpan ⟨9361,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9361,by decide⟩ = (⟨30679560071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9361,by decide⟩ = (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9361_0_0j0
  · exact n9361_0_0j1
  · exact n9361_0_0j2
  · exact n9361_0_0j3
  · exact n9361_0_0j4
  · exact n9361_0_0j5
  · exact n9361_0_0j6
  · exact n9361_0_0j7
  · exact n9361_0_0j8
  · exact n9361_0_0j9
  · exact n9361_0_0j10
private theorem n9362_0_0j0 : SpanFeatureComponent (atomOwner ⟨9362,by decide⟩) 135 (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9362_0_0v (by simp) n9362_0_0t0
private theorem n9362_0_0j1 : SpanFeatureComponent (atomOwner ⟨9362,by decide⟩) 135 (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9362_0_0v (by simp) n9362_0_0t1
private theorem n9362_0_0j2 : SpanFeatureComponent (atomOwner ⟨9362,by decide⟩) 135 (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9362_0_0v (by simp) n9362_0_0t2
private theorem n9362_0_0j3 : SpanFeatureComponent (atomOwner ⟨9362,by decide⟩) 135 (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9362_0_0v (by simp) n9362_0_0t3
private theorem n9362_0_0j5 : SpanFeatureComponent (atomOwner ⟨9362,by decide⟩) 135 (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9362_0_0v (by simp) n9362_0_0t5
private theorem n9362_0_0j6 : SpanFeatureComponent (atomOwner ⟨9362,by decide⟩) 135 (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9362_0_0v (fun _ => activeSpan135) n9362_0_0t6
private theorem n9362_0_0j7 : SpanFeatureComponent (atomOwner ⟨9362,by decide⟩) 135 (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9362_0_0v (by simp) n9362_0_0t7
private theorem n9362_0_0j8 : SpanFeatureComponent (atomOwner ⟨9362,by decide⟩) 135 (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9362_0_0v (by simp) n9362_0_0t8
private theorem n9362_0_0j9 : SpanFeatureComponent (atomOwner ⟨9362,by decide⟩) 135 (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9362_0_0v (by simp) n9362_0_0t9
private theorem n9362_0_0j4 : SpanFeatureComponent (atomOwner ⟨9362,by decide⟩) 135 (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9362_valid endpointValue9363_valid endpointPass9362_4
private theorem n9362_0_0j10 : SpanFeatureComponent (atomOwner ⟨9362,by decide⟩) 135 (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9362_valid endpointValue9363_valid endpointPass9362_10
theorem atomReplay9362 : Numerics.SpanFeatureBounds (atomOwner ⟨9362,by decide⟩) (atomSpan ⟨9362,by decide⟩) (atomLeft ⟨9362,by decide⟩) (atomRight ⟨9362,by decide⟩) := by
  have hs : atomSpan ⟨9362,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9362,by decide⟩ = (⟨767000023,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9362,by decide⟩ = (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9362_0_0j0
  · exact n9362_0_0j1
  · exact n9362_0_0j2
  · exact n9362_0_0j3
  · exact n9362_0_0j4
  · exact n9362_0_0j5
  · exact n9362_0_0j6
  · exact n9362_0_0j7
  · exact n9362_0_0j8
  · exact n9362_0_0j9
  · exact n9362_0_0j10
private theorem n9363_0_0j0 : SpanFeatureComponent (atomOwner ⟨9363,by decide⟩) 135 (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) (⟨479388797,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9363_0_0v (by simp) n9363_0_0t0
private theorem n9363_0_0j1 : SpanFeatureComponent (atomOwner ⟨9363,by decide⟩) 135 (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) (⟨479388797,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9363_0_0v (by simp) n9363_0_0t1
private theorem n9363_0_0j2 : SpanFeatureComponent (atomOwner ⟨9363,by decide⟩) 135 (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) (⟨479388797,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9363_0_0v (by simp) n9363_0_0t2
private theorem n9363_0_0j3 : SpanFeatureComponent (atomOwner ⟨9363,by decide⟩) 135 (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) (⟨479388797,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9363_0_0v (by simp) n9363_0_0t3
private theorem n9363_0_0j5 : SpanFeatureComponent (atomOwner ⟨9363,by decide⟩) 135 (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) (⟨479388797,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9363_0_0v (by simp) n9363_0_0t5
private theorem n9363_0_0j6 : SpanFeatureComponent (atomOwner ⟨9363,by decide⟩) 135 (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) (⟨479388797,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9363_0_0v (fun _ => activeSpan135) n9363_0_0t6
private theorem n9363_0_0j7 : SpanFeatureComponent (atomOwner ⟨9363,by decide⟩) 135 (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) (⟨479388797,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9363_0_0v (by simp) n9363_0_0t7
private theorem n9363_0_0j8 : SpanFeatureComponent (atomOwner ⟨9363,by decide⟩) 135 (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) (⟨479388797,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9363_0_0v (by simp) n9363_0_0t8
private theorem n9363_0_0j9 : SpanFeatureComponent (atomOwner ⟨9363,by decide⟩) 135 (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) (⟨479388797,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9363_0_0v (by simp) n9363_0_0t9
private theorem n9363_0_0j4 : SpanFeatureComponent (atomOwner ⟨9363,by decide⟩) 135 (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) (⟨479388797,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9363_valid endpointValue9364_valid endpointPass9363_4
private theorem n9363_0_0j10 : SpanFeatureComponent (atomOwner ⟨9363,by decide⟩) 135 (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) (⟨479388797,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9363_valid endpointValue9364_valid endpointPass9363_10
theorem atomReplay9363 : Numerics.SpanFeatureBounds (atomOwner ⟨9363,by decide⟩) (atomSpan ⟨9363,by decide⟩) (atomLeft ⟨9363,by decide⟩) (atomRight ⟨9363,by decide⟩) := by
  have hs : atomSpan ⟨9363,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9363,by decide⟩ = (⟨1136312663,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9363,by decide⟩ = (⟨479388797,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9363_0_0j0
  · exact n9363_0_0j1
  · exact n9363_0_0j2
  · exact n9363_0_0j3
  · exact n9363_0_0j4
  · exact n9363_0_0j5
  · exact n9363_0_0j6
  · exact n9363_0_0j7
  · exact n9363_0_0j8
  · exact n9363_0_0j9
  · exact n9363_0_0j10
private theorem n9364_0_0j0 : SpanFeatureComponent (atomOwner ⟨9364,by decide⟩) 135 (⟨479388797,707788800,by decide,by decide⟩ : ℚ) (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9364_0_0v (by simp) n9364_0_0t0
private theorem n9364_0_0j1 : SpanFeatureComponent (atomOwner ⟨9364,by decide⟩) 135 (⟨479388797,707788800,by decide,by decide⟩ : ℚ) (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9364_0_0v (by simp) n9364_0_0t1
private theorem n9364_0_0j2 : SpanFeatureComponent (atomOwner ⟨9364,by decide⟩) 135 (⟨479388797,707788800,by decide,by decide⟩ : ℚ) (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9364_0_0v (by simp) n9364_0_0t2
private theorem n9364_0_0j3 : SpanFeatureComponent (atomOwner ⟨9364,by decide⟩) 135 (⟨479388797,707788800,by decide,by decide⟩ : ℚ) (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9364_0_0v (by simp) n9364_0_0t3
private theorem n9364_0_0j5 : SpanFeatureComponent (atomOwner ⟨9364,by decide⟩) 135 (⟨479388797,707788800,by decide,by decide⟩ : ℚ) (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9364_0_0v (by simp) n9364_0_0t5
private theorem n9364_0_0j6 : SpanFeatureComponent (atomOwner ⟨9364,by decide⟩) 135 (⟨479388797,707788800,by decide,by decide⟩ : ℚ) (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9364_0_0v (fun _ => activeSpan135) n9364_0_0t6
private theorem n9364_0_0j7 : SpanFeatureComponent (atomOwner ⟨9364,by decide⟩) 135 (⟨479388797,707788800,by decide,by decide⟩ : ℚ) (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9364_0_0v (by simp) n9364_0_0t7
private theorem n9364_0_0j8 : SpanFeatureComponent (atomOwner ⟨9364,by decide⟩) 135 (⟨479388797,707788800,by decide,by decide⟩ : ℚ) (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9364_0_0v (by simp) n9364_0_0t8
private theorem n9364_0_0j9 : SpanFeatureComponent (atomOwner ⟨9364,by decide⟩) 135 (⟨479388797,707788800,by decide,by decide⟩ : ℚ) (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9364_0_0v (by simp) n9364_0_0t9
private theorem n9364_0_0j4 : SpanFeatureComponent (atomOwner ⟨9364,by decide⟩) 135 (⟨479388797,707788800,by decide,by decide⟩ : ℚ) (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9364_valid endpointValue9365_valid endpointPass9364_4
private theorem n9364_0_0j10 : SpanFeatureComponent (atomOwner ⟨9364,by decide⟩) 135 (⟨479388797,707788800,by decide,by decide⟩ : ℚ) (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9364_valid endpointValue9365_valid endpointPass9364_10
theorem atomReplay9364 : Numerics.SpanFeatureBounds (atomOwner ⟨9364,by decide⟩) (atomSpan ⟨9364,by decide⟩) (atomLeft ⟨9364,by decide⟩) (atomRight ⟨9364,by decide⟩) := by
  have hs : atomSpan ⟨9364,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9364,by decide⟩ = (⟨479388797,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9364,by decide⟩ = (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9364_0_0j0
  · exact n9364_0_0j1
  · exact n9364_0_0j2
  · exact n9364_0_0j3
  · exact n9364_0_0j4
  · exact n9364_0_0j5
  · exact n9364_0_0j6
  · exact n9364_0_0j7
  · exact n9364_0_0j8
  · exact n9364_0_0j9
  · exact n9364_0_0j10
private theorem n9365_0_0j0 : SpanFeatureComponent (atomOwner ⟨9365,by decide⟩) 135 (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) (⟨142045211,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9365_0_0v (by simp) n9365_0_0t0
private theorem n9365_0_0j1 : SpanFeatureComponent (atomOwner ⟨9365,by decide⟩) 135 (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) (⟨142045211,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9365_0_0v (by simp) n9365_0_0t1
private theorem n9365_0_0j2 : SpanFeatureComponent (atomOwner ⟨9365,by decide⟩) 135 (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) (⟨142045211,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9365_0_0v (by simp) n9365_0_0t2
private theorem n9365_0_0j3 : SpanFeatureComponent (atomOwner ⟨9365,by decide⟩) 135 (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) (⟨142045211,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9365_0_0v (by simp) n9365_0_0t3
private theorem n9365_0_0j5 : SpanFeatureComponent (atomOwner ⟨9365,by decide⟩) 135 (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) (⟨142045211,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9365_0_0v (by simp) n9365_0_0t5
private theorem n9365_0_0j6 : SpanFeatureComponent (atomOwner ⟨9365,by decide⟩) 135 (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) (⟨142045211,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9365_0_0v (fun _ => activeSpan135) n9365_0_0t6
private theorem n9365_0_0j7 : SpanFeatureComponent (atomOwner ⟨9365,by decide⟩) 135 (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) (⟨142045211,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9365_0_0v (by simp) n9365_0_0t7
private theorem n9365_0_0j8 : SpanFeatureComponent (atomOwner ⟨9365,by decide⟩) 135 (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) (⟨142045211,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9365_0_0v (by simp) n9365_0_0t8
private theorem n9365_0_0j9 : SpanFeatureComponent (atomOwner ⟨9365,by decide⟩) 135 (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) (⟨142045211,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9365_0_0v (by simp) n9365_0_0t9
private theorem n9365_0_0j4 : SpanFeatureComponent (atomOwner ⟨9365,by decide⟩) 135 (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) (⟨142045211,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9365_valid endpointValue9366_valid endpointPass9365_4
private theorem n9365_0_0j10 : SpanFeatureComponent (atomOwner ⟨9365,by decide⟩) 135 (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) (⟨142045211,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9365_valid endpointValue9366_valid endpointPass9365_10
theorem atomReplay9365 : Numerics.SpanFeatureBounds (atomOwner ⟨9365,by decide⟩) (atomSpan ⟨9365,by decide⟩) (atomLeft ⟨9365,by decide⟩) (atomRight ⟨9365,by decide⟩) := by
  have hs : atomSpan ⟨9365,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9365,by decide⟩ = (⟨6136264847,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9365,by decide⟩ = (⟨142045211,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9365_0_0j0
  · exact n9365_0_0j1
  · exact n9365_0_0j2
  · exact n9365_0_0j3
  · exact n9365_0_0j4
  · exact n9365_0_0j5
  · exact n9365_0_0j6
  · exact n9365_0_0j7
  · exact n9365_0_0j8
  · exact n9365_0_0j9
  · exact n9365_0_0j10
private theorem n9366_0_0j0 : SpanFeatureComponent (atomOwner ⟨9366,by decide⟩) 135 (⟨142045211,209715200,by decide,by decide⟩ : ℚ) (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9366_0_0v (by simp) n9366_0_0t0
private theorem n9366_0_0j1 : SpanFeatureComponent (atomOwner ⟨9366,by decide⟩) 135 (⟨142045211,209715200,by decide,by decide⟩ : ℚ) (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9366_0_0v (by simp) n9366_0_0t1
private theorem n9366_0_0j2 : SpanFeatureComponent (atomOwner ⟨9366,by decide⟩) 135 (⟨142045211,209715200,by decide,by decide⟩ : ℚ) (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9366_0_0v (by simp) n9366_0_0t2
private theorem n9366_0_0j3 : SpanFeatureComponent (atomOwner ⟨9366,by decide⟩) 135 (⟨142045211,209715200,by decide,by decide⟩ : ℚ) (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9366_0_0v (by simp) n9366_0_0t3
private theorem n9366_0_0j5 : SpanFeatureComponent (atomOwner ⟨9366,by decide⟩) 135 (⟨142045211,209715200,by decide,by decide⟩ : ℚ) (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9366_0_0v (by simp) n9366_0_0t5
private theorem n9366_0_0j6 : SpanFeatureComponent (atomOwner ⟨9366,by decide⟩) 135 (⟨142045211,209715200,by decide,by decide⟩ : ℚ) (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9366_0_0v (fun _ => activeSpan135) n9366_0_0t6
private theorem n9366_0_0j7 : SpanFeatureComponent (atomOwner ⟨9366,by decide⟩) 135 (⟨142045211,209715200,by decide,by decide⟩ : ℚ) (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9366_0_0v (by simp) n9366_0_0t7
private theorem n9366_0_0j8 : SpanFeatureComponent (atomOwner ⟨9366,by decide⟩) 135 (⟨142045211,209715200,by decide,by decide⟩ : ℚ) (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9366_0_0v (by simp) n9366_0_0t8
private theorem n9366_0_0j9 : SpanFeatureComponent (atomOwner ⟨9366,by decide⟩) 135 (⟨142045211,209715200,by decide,by decide⟩ : ℚ) (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9366_0_0v (by simp) n9366_0_0t9
private theorem n9366_0_0j4 : SpanFeatureComponent (atomOwner ⟨9366,by decide⟩) 135 (⟨142045211,209715200,by decide,by decide⟩ : ℚ) (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9366_valid endpointValue9367_valid endpointPass9366_4
private theorem n9366_0_0j10 : SpanFeatureComponent (atomOwner ⟨9366,by decide⟩) 135 (⟨142045211,209715200,by decide,by decide⟩ : ℚ) (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9366_valid endpointValue9367_valid endpointPass9366_10
theorem atomReplay9366 : Numerics.SpanFeatureBounds (atomOwner ⟨9366,by decide⟩) (atomSpan ⟨9366,by decide⟩) (atomLeft ⟨9366,by decide⟩) (atomRight ⟨9366,by decide⟩) := by
  have hs : atomSpan ⟨9366,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9366,by decide⟩ = (⟨142045211,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9366,by decide⟩ = (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9366_0_0j0
  · exact n9366_0_0j1
  · exact n9366_0_0j2
  · exact n9366_0_0j3
  · exact n9366_0_0j4
  · exact n9366_0_0j5
  · exact n9366_0_0j6
  · exact n9366_0_0j7
  · exact n9366_0_0j8
  · exact n9366_0_0j9
  · exact n9366_0_0j10
private theorem n9367_0_0j0 : SpanFeatureComponent (atomOwner ⟨9367,by decide⟩) 135 (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) (⟨7490881,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9367_0_0v (by simp) n9367_0_0t0
private theorem n9367_0_0j1 : SpanFeatureComponent (atomOwner ⟨9367,by decide⟩) 135 (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) (⟨7490881,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9367_0_0v (by simp) n9367_0_0t1
private theorem n9367_0_0j2 : SpanFeatureComponent (atomOwner ⟨9367,by decide⟩) 135 (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) (⟨7490881,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9367_0_0v (by simp) n9367_0_0t2
private theorem n9367_0_0j3 : SpanFeatureComponent (atomOwner ⟨9367,by decide⟩) 135 (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) (⟨7490881,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9367_0_0v (by simp) n9367_0_0t3
private theorem n9367_0_0j5 : SpanFeatureComponent (atomOwner ⟨9367,by decide⟩) 135 (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) (⟨7490881,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9367_0_0v (by simp) n9367_0_0t5
private theorem n9367_0_0j6 : SpanFeatureComponent (atomOwner ⟨9367,by decide⟩) 135 (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) (⟨7490881,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9367_0_0v (fun _ => activeSpan135) n9367_0_0t6
private theorem n9367_0_0j7 : SpanFeatureComponent (atomOwner ⟨9367,by decide⟩) 135 (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) (⟨7490881,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9367_0_0v (by simp) n9367_0_0t7
private theorem n9367_0_0j8 : SpanFeatureComponent (atomOwner ⟨9367,by decide⟩) 135 (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) (⟨7490881,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9367_0_0v (by simp) n9367_0_0t8
private theorem n9367_0_0j9 : SpanFeatureComponent (atomOwner ⟨9367,by decide⟩) 135 (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) (⟨7490881,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9367_0_0v (by simp) n9367_0_0t9
private theorem n9367_0_0j4 : SpanFeatureComponent (atomOwner ⟨9367,by decide⟩) 135 (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) (⟨7490881,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9367_valid endpointValue9368_valid endpointPass9367_4
private theorem n9367_0_0j10 : SpanFeatureComponent (atomOwner ⟨9367,by decide⟩) 135 (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) (⟨7490881,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9367_valid endpointValue9368_valid endpointPass9367_10
theorem atomReplay9367 : Numerics.SpanFeatureBounds (atomOwner ⟨9367,by decide⟩) (atomSpan ⟨9367,by decide⟩) (atomLeft ⟨9367,by decide⟩) (atomRight ⟨9367,by decide⟩) := by
  have hs : atomSpan ⟨9367,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9367,by decide⟩ = (⟨1227288281,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9367,by decide⟩ = (⟨7490881,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9367_0_0j0
  · exact n9367_0_0j1
  · exact n9367_0_0j2
  · exact n9367_0_0j3
  · exact n9367_0_0j4
  · exact n9367_0_0j5
  · exact n9367_0_0j6
  · exact n9367_0_0j7
  · exact n9367_0_0j8
  · exact n9367_0_0j9
  · exact n9367_0_0j10
private theorem n9368_0_0j0 : SpanFeatureComponent (atomOwner ⟨9368,by decide⟩) 135 (⟨7490881,11059200,by decide,by decide⟩ : ℚ) (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9368_0_0v (by simp) n9368_0_0t0
private theorem n9368_0_0j1 : SpanFeatureComponent (atomOwner ⟨9368,by decide⟩) 135 (⟨7490881,11059200,by decide,by decide⟩ : ℚ) (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9368_0_0v (by simp) n9368_0_0t1
private theorem n9368_0_0j2 : SpanFeatureComponent (atomOwner ⟨9368,by decide⟩) 135 (⟨7490881,11059200,by decide,by decide⟩ : ℚ) (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9368_0_0v (by simp) n9368_0_0t2
private theorem n9368_0_0j3 : SpanFeatureComponent (atomOwner ⟨9368,by decide⟩) 135 (⟨7490881,11059200,by decide,by decide⟩ : ℚ) (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9368_0_0v (by simp) n9368_0_0t3
private theorem n9368_0_0j5 : SpanFeatureComponent (atomOwner ⟨9368,by decide⟩) 135 (⟨7490881,11059200,by decide,by decide⟩ : ℚ) (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9368_0_0v (by simp) n9368_0_0t5
private theorem n9368_0_0j6 : SpanFeatureComponent (atomOwner ⟨9368,by decide⟩) 135 (⟨7490881,11059200,by decide,by decide⟩ : ℚ) (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9368_0_0v (fun _ => activeSpan135) n9368_0_0t6
private theorem n9368_0_0j7 : SpanFeatureComponent (atomOwner ⟨9368,by decide⟩) 135 (⟨7490881,11059200,by decide,by decide⟩ : ℚ) (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9368_0_0v (by simp) n9368_0_0t7
private theorem n9368_0_0j8 : SpanFeatureComponent (atomOwner ⟨9368,by decide⟩) 135 (⟨7490881,11059200,by decide,by decide⟩ : ℚ) (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9368_0_0v (by simp) n9368_0_0t8
private theorem n9368_0_0j9 : SpanFeatureComponent (atomOwner ⟨9368,by decide⟩) 135 (⟨7490881,11059200,by decide,by decide⟩ : ℚ) (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9368_0_0v (by simp) n9368_0_0t9
private theorem n9368_0_0j4 : SpanFeatureComponent (atomOwner ⟨9368,by decide⟩) 135 (⟨7490881,11059200,by decide,by decide⟩ : ℚ) (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9368_valid endpointValue9369_valid endpointPass9368_4
private theorem n9368_0_0j10 : SpanFeatureComponent (atomOwner ⟨9368,by decide⟩) 135 (⟨7490881,11059200,by decide,by decide⟩ : ℚ) (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9368_valid endpointValue9369_valid endpointPass9368_10
theorem atomReplay9368 : Numerics.SpanFeatureBounds (atomOwner ⟨9368,by decide⟩) (atomSpan ⟨9368,by decide⟩) (atomLeft ⟨9368,by decide⟩) (atomRight ⟨9368,by decide⟩) := by
  have hs : atomSpan ⟨9368,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9368,by decide⟩ = (⟨7490881,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9368,by decide⟩ = (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9368_0_0j0
  · exact n9368_0_0j1
  · exact n9368_0_0j2
  · exact n9368_0_0j3
  · exact n9368_0_0j4
  · exact n9368_0_0j5
  · exact n9368_0_0j6
  · exact n9368_0_0j7
  · exact n9368_0_0j8
  · exact n9368_0_0j9
  · exact n9368_0_0j10
private theorem n9369_0_0j0 : SpanFeatureComponent (atomOwner ⟨9369,by decide⟩) 135 (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9369_0_0v (by simp) n9369_0_0t0
private theorem n9369_0_0j1 : SpanFeatureComponent (atomOwner ⟨9369,by decide⟩) 135 (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9369_0_0v (by simp) n9369_0_0t1
private theorem n9369_0_0j2 : SpanFeatureComponent (atomOwner ⟨9369,by decide⟩) 135 (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9369_0_0v (by simp) n9369_0_0t2
private theorem n9369_0_0j3 : SpanFeatureComponent (atomOwner ⟨9369,by decide⟩) 135 (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9369_0_0v (by simp) n9369_0_0t3
private theorem n9369_0_0j5 : SpanFeatureComponent (atomOwner ⟨9369,by decide⟩) 135 (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9369_0_0v (by simp) n9369_0_0t5
private theorem n9369_0_0j6 : SpanFeatureComponent (atomOwner ⟨9369,by decide⟩) 135 (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9369_0_0v (fun _ => activeSpan135) n9369_0_0t6
private theorem n9369_0_0j7 : SpanFeatureComponent (atomOwner ⟨9369,by decide⟩) 135 (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9369_0_0v (by simp) n9369_0_0t7
private theorem n9369_0_0j8 : SpanFeatureComponent (atomOwner ⟨9369,by decide⟩) 135 (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9369_0_0v (by simp) n9369_0_0t8
private theorem n9369_0_0j9 : SpanFeatureComponent (atomOwner ⟨9369,by decide⟩) 135 (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9369_0_0v (by simp) n9369_0_0t9
private theorem n9369_0_0j4 : SpanFeatureComponent (atomOwner ⟨9369,by decide⟩) 135 (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9369_valid endpointValue9370_valid endpointPass9369_4
private theorem n9369_0_0j10 : SpanFeatureComponent (atomOwner ⟨9369,by decide⟩) 135 (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9369_valid endpointValue9370_valid endpointPass9369_10
theorem atomReplay9369 : Numerics.SpanFeatureBounds (atomOwner ⟨9369,by decide⟩) (atomSpan ⟨9369,by decide⟩) (atomLeft ⟨9369,by decide⟩) (atomRight ⟨9369,by decide⟩) := by
  have hs : atomSpan ⟨9369,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9369,by decide⟩ = (⟨1136410749,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9369,by decide⟩ = (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9369_0_0j0
  · exact n9369_0_0j1
  · exact n9369_0_0j2
  · exact n9369_0_0j3
  · exact n9369_0_0j4
  · exact n9369_0_0j5
  · exact n9369_0_0j6
  · exact n9369_0_0j7
  · exact n9369_0_0j8
  · exact n9369_0_0j9
  · exact n9369_0_0j10
private theorem n9370_0_0j0 : SpanFeatureComponent (atomOwner ⟨9370,by decide⟩) 135 (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9370_0_0v (by simp) n9370_0_0t0
private theorem n9370_0_0j1 : SpanFeatureComponent (atomOwner ⟨9370,by decide⟩) 135 (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9370_0_0v (by simp) n9370_0_0t1
private theorem n9370_0_0j2 : SpanFeatureComponent (atomOwner ⟨9370,by decide⟩) 135 (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9370_0_0v (by simp) n9370_0_0t2
private theorem n9370_0_0j3 : SpanFeatureComponent (atomOwner ⟨9370,by decide⟩) 135 (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9370_0_0v (by simp) n9370_0_0t3
private theorem n9370_0_0j5 : SpanFeatureComponent (atomOwner ⟨9370,by decide⟩) 135 (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9370_0_0v (by simp) n9370_0_0t5
private theorem n9370_0_0j6 : SpanFeatureComponent (atomOwner ⟨9370,by decide⟩) 135 (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9370_0_0v (fun _ => activeSpan135) n9370_0_0t6
private theorem n9370_0_0j7 : SpanFeatureComponent (atomOwner ⟨9370,by decide⟩) 135 (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9370_0_0v (by simp) n9370_0_0t7
private theorem n9370_0_0j8 : SpanFeatureComponent (atomOwner ⟨9370,by decide⟩) 135 (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9370_0_0v (by simp) n9370_0_0t8
private theorem n9370_0_0j9 : SpanFeatureComponent (atomOwner ⟨9370,by decide⟩) 135 (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9370_0_0v (by simp) n9370_0_0t9
private theorem n9370_0_0j4 : SpanFeatureComponent (atomOwner ⟨9370,by decide⟩) 135 (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9370_valid endpointValue9371_valid endpointPass9370_4
private theorem n9370_0_0j10 : SpanFeatureComponent (atomOwner ⟨9370,by decide⟩) 135 (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9370_valid endpointValue9371_valid endpointPass9370_10
theorem atomReplay9370 : Numerics.SpanFeatureBounds (atomOwner ⟨9370,by decide⟩) (atomSpan ⟨9370,by decide⟩) (atomLeft ⟨9370,by decide⟩) (atomRight ⟨9370,by decide⟩) := by
  have hs : atomSpan ⟨9370,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9370,by decide⟩ = (⟨767088299,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9370,by decide⟩ = (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9370_0_0j0
  · exact n9370_0_0j1
  · exact n9370_0_0j2
  · exact n9370_0_0j3
  · exact n9370_0_0j4
  · exact n9370_0_0j5
  · exact n9370_0_0j6
  · exact n9370_0_0j7
  · exact n9370_0_0j8
  · exact n9370_0_0j9
  · exact n9370_0_0j10
private theorem n9371_0_0j0 : SpanFeatureComponent (atomOwner ⟨9371,by decide⟩) 135 (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) (⟨3551437,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9371_0_0v (by simp) n9371_0_0t0
private theorem n9371_0_0j1 : SpanFeatureComponent (atomOwner ⟨9371,by decide⟩) 135 (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) (⟨3551437,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9371_0_0v (by simp) n9371_0_0t1
private theorem n9371_0_0j2 : SpanFeatureComponent (atomOwner ⟨9371,by decide⟩) 135 (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) (⟨3551437,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9371_0_0v (by simp) n9371_0_0t2
private theorem n9371_0_0j3 : SpanFeatureComponent (atomOwner ⟨9371,by decide⟩) 135 (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) (⟨3551437,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9371_0_0v (by simp) n9371_0_0t3
private theorem n9371_0_0j5 : SpanFeatureComponent (atomOwner ⟨9371,by decide⟩) 135 (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) (⟨3551437,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9371_0_0v (by simp) n9371_0_0t5
private theorem n9371_0_0j6 : SpanFeatureComponent (atomOwner ⟨9371,by decide⟩) 135 (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) (⟨3551437,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9371_0_0v (fun _ => activeSpan135) n9371_0_0t6
private theorem n9371_0_0j7 : SpanFeatureComponent (atomOwner ⟨9371,by decide⟩) 135 (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) (⟨3551437,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9371_0_0v (by simp) n9371_0_0t7
private theorem n9371_0_0j8 : SpanFeatureComponent (atomOwner ⟨9371,by decide⟩) 135 (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) (⟨3551437,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9371_0_0v (by simp) n9371_0_0t8
private theorem n9371_0_0j9 : SpanFeatureComponent (atomOwner ⟨9371,by decide⟩) 135 (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) (⟨3551437,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9371_0_0v (by simp) n9371_0_0t9
private theorem n9371_0_0j4 : SpanFeatureComponent (atomOwner ⟨9371,by decide⟩) 135 (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) (⟨3551437,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9371_valid endpointValue9372_valid endpointPass9371_4
private theorem n9371_0_0j10 : SpanFeatureComponent (atomOwner ⟨9371,by decide⟩) 135 (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) (⟨3551437,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9371_valid endpointValue9372_valid endpointPass9371_10
theorem atomReplay9371 : Numerics.SpanFeatureBounds (atomOwner ⟨9371,by decide⟩) (atomSpan ⟨9371,by decide⟩) (atomLeft ⟨9371,by decide⟩) (atomRight ⟨9371,by decide⟩) := by
  have hs : atomSpan ⟨9371,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9371,by decide⟩ = (⟨30683973781,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9371,by decide⟩ = (⟨3551437,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9371_0_0j0
  · exact n9371_0_0j1
  · exact n9371_0_0j2
  · exact n9371_0_0j3
  · exact n9371_0_0j4
  · exact n9371_0_0j5
  · exact n9371_0_0j6
  · exact n9371_0_0j7
  · exact n9371_0_0j8
  · exact n9371_0_0j9
  · exact n9371_0_0j10
private theorem n9372_0_0j0 : SpanFeatureComponent (atomOwner ⟨9372,by decide⟩) 135 (⟨3551437,5242880,by decide,by decide⟩ : ℚ) (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9372_0_0v (by simp) n9372_0_0t0
private theorem n9372_0_0j1 : SpanFeatureComponent (atomOwner ⟨9372,by decide⟩) 135 (⟨3551437,5242880,by decide,by decide⟩ : ℚ) (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9372_0_0v (by simp) n9372_0_0t1
private theorem n9372_0_0j2 : SpanFeatureComponent (atomOwner ⟨9372,by decide⟩) 135 (⟨3551437,5242880,by decide,by decide⟩ : ℚ) (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9372_0_0v (by simp) n9372_0_0t2
private theorem n9372_0_0j3 : SpanFeatureComponent (atomOwner ⟨9372,by decide⟩) 135 (⟨3551437,5242880,by decide,by decide⟩ : ℚ) (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9372_0_0v (by simp) n9372_0_0t3
private theorem n9372_0_0j5 : SpanFeatureComponent (atomOwner ⟨9372,by decide⟩) 135 (⟨3551437,5242880,by decide,by decide⟩ : ℚ) (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9372_0_0v (by simp) n9372_0_0t5
private theorem n9372_0_0j6 : SpanFeatureComponent (atomOwner ⟨9372,by decide⟩) 135 (⟨3551437,5242880,by decide,by decide⟩ : ℚ) (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9372_0_0v (fun _ => activeSpan135) n9372_0_0t6
private theorem n9372_0_0j7 : SpanFeatureComponent (atomOwner ⟨9372,by decide⟩) 135 (⟨3551437,5242880,by decide,by decide⟩ : ℚ) (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9372_0_0v (by simp) n9372_0_0t7
private theorem n9372_0_0j8 : SpanFeatureComponent (atomOwner ⟨9372,by decide⟩) 135 (⟨3551437,5242880,by decide,by decide⟩ : ℚ) (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9372_0_0v (by simp) n9372_0_0t8
private theorem n9372_0_0j9 : SpanFeatureComponent (atomOwner ⟨9372,by decide⟩) 135 (⟨3551437,5242880,by decide,by decide⟩ : ℚ) (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9372_0_0v (by simp) n9372_0_0t9
private theorem n9372_0_0j4 : SpanFeatureComponent (atomOwner ⟨9372,by decide⟩) 135 (⟨3551437,5242880,by decide,by decide⟩ : ℚ) (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9372_valid endpointValue9373_valid endpointPass9372_4
private theorem n9372_0_0j10 : SpanFeatureComponent (atomOwner ⟨9372,by decide⟩) 135 (⟨3551437,5242880,by decide,by decide⟩ : ℚ) (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9372_valid endpointValue9373_valid endpointPass9372_10
theorem atomReplay9372 : Numerics.SpanFeatureBounds (atomOwner ⟨9372,by decide⟩) (atomSpan ⟨9372,by decide⟩) (atomLeft ⟨9372,by decide⟩) (atomRight ⟨9372,by decide⟩) := by
  have hs : atomSpan ⟨9372,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9372,by decide⟩ = (⟨3551437,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9372,by decide⟩ = (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9372_0_0j0
  · exact n9372_0_0j1
  · exact n9372_0_0j2
  · exact n9372_0_0j3
  · exact n9372_0_0j4
  · exact n9372_0_0j5
  · exact n9372_0_0j6
  · exact n9372_0_0j7
  · exact n9372_0_0j8
  · exact n9372_0_0j9
  · exact n9372_0_0j10
private theorem n9373_0_0j0 : SpanFeatureComponent (atomOwner ⟨9373,by decide⟩) 135 (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9373_0_0v (by simp) n9373_0_0t0
private theorem n9373_0_0j1 : SpanFeatureComponent (atomOwner ⟨9373,by decide⟩) 135 (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9373_0_0v (by simp) n9373_0_0t1
private theorem n9373_0_0j2 : SpanFeatureComponent (atomOwner ⟨9373,by decide⟩) 135 (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9373_0_0v (by simp) n9373_0_0t2
private theorem n9373_0_0j3 : SpanFeatureComponent (atomOwner ⟨9373,by decide⟩) 135 (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9373_0_0v (by simp) n9373_0_0t3
private theorem n9373_0_0j5 : SpanFeatureComponent (atomOwner ⟨9373,by decide⟩) 135 (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9373_0_0v (by simp) n9373_0_0t5
private theorem n9373_0_0j6 : SpanFeatureComponent (atomOwner ⟨9373,by decide⟩) 135 (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9373_0_0v (fun _ => activeSpan135) n9373_0_0t6
private theorem n9373_0_0j7 : SpanFeatureComponent (atomOwner ⟨9373,by decide⟩) 135 (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9373_0_0v (by simp) n9373_0_0t7
private theorem n9373_0_0j8 : SpanFeatureComponent (atomOwner ⟨9373,by decide⟩) 135 (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9373_0_0v (by simp) n9373_0_0t8
private theorem n9373_0_0j9 : SpanFeatureComponent (atomOwner ⟨9373,by decide⟩) 135 (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9373_0_0v (by simp) n9373_0_0t9
private theorem n9373_0_0j4 : SpanFeatureComponent (atomOwner ⟨9373,by decide⟩) 135 (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9373_valid endpointValue9374_valid endpointPass9373_4
private theorem n9373_0_0j10 : SpanFeatureComponent (atomOwner ⟨9373,by decide⟩) 135 (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9373_valid endpointValue9374_valid endpointPass9373_10
theorem atomReplay9373 : Numerics.SpanFeatureBounds (atomOwner ⟨9373,by decide⟩) (atomSpan ⟨9373,by decide⟩) (atomLeft ⟨9373,by decide⟩) (atomRight ⟨9373,by decide⟩) := by
  have hs : atomSpan ⟨9373,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9373,by decide⟩ = (⟨30684857651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9373,by decide⟩ = (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9373_0_0j0
  · exact n9373_0_0j1
  · exact n9373_0_0j2
  · exact n9373_0_0j3
  · exact n9373_0_0j4
  · exact n9373_0_0j5
  · exact n9373_0_0j6
  · exact n9373_0_0j7
  · exact n9373_0_0j8
  · exact n9373_0_0j9
  · exact n9373_0_0j10
private theorem n9374_0_0j0 : SpanFeatureComponent (atomOwner ⟨9374,by decide⟩) 135 (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) (⟨227301791,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9374_0_0v (by simp) n9374_0_0t0
private theorem n9374_0_0j1 : SpanFeatureComponent (atomOwner ⟨9374,by decide⟩) 135 (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) (⟨227301791,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9374_0_0v (by simp) n9374_0_0t1
private theorem n9374_0_0j2 : SpanFeatureComponent (atomOwner ⟨9374,by decide⟩) 135 (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) (⟨227301791,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9374_0_0v (by simp) n9374_0_0t2
private theorem n9374_0_0j3 : SpanFeatureComponent (atomOwner ⟨9374,by decide⟩) 135 (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) (⟨227301791,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9374_0_0v (by simp) n9374_0_0t3
private theorem n9374_0_0j5 : SpanFeatureComponent (atomOwner ⟨9374,by decide⟩) 135 (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) (⟨227301791,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9374_0_0v (by simp) n9374_0_0t5
private theorem n9374_0_0j6 : SpanFeatureComponent (atomOwner ⟨9374,by decide⟩) 135 (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) (⟨227301791,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9374_0_0v (fun _ => activeSpan135) n9374_0_0t6
private theorem n9374_0_0j7 : SpanFeatureComponent (atomOwner ⟨9374,by decide⟩) 135 (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) (⟨227301791,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9374_0_0v (by simp) n9374_0_0t7
private theorem n9374_0_0j8 : SpanFeatureComponent (atomOwner ⟨9374,by decide⟩) 135 (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) (⟨227301791,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9374_0_0v (by simp) n9374_0_0t8
private theorem n9374_0_0j9 : SpanFeatureComponent (atomOwner ⟨9374,by decide⟩) 135 (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) (⟨227301791,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9374_0_0v (by simp) n9374_0_0t9
private theorem n9374_0_0j4 : SpanFeatureComponent (atomOwner ⟨9374,by decide⟩) 135 (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) (⟨227301791,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9374_valid endpointValue9375_valid endpointPass9374_4
private theorem n9374_0_0j10 : SpanFeatureComponent (atomOwner ⟨9374,by decide⟩) 135 (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) (⟨227301791,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9374_valid endpointValue9375_valid endpointPass9374_10
theorem atomReplay9374 : Numerics.SpanFeatureBounds (atomOwner ⟨9374,by decide⟩) (atomSpan ⟨9374,by decide⟩) (atomLeft ⟨9374,by decide⟩) (atomRight ⟨9374,by decide⟩) := by
  have hs : atomSpan ⟨9374,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9374,by decide⟩ = (⟨3835662461,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9374,by decide⟩ = (⟨227301791,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9374_0_0j0
  · exact n9374_0_0j1
  · exact n9374_0_0j2
  · exact n9374_0_0j3
  · exact n9374_0_0j4
  · exact n9374_0_0j5
  · exact n9374_0_0j6
  · exact n9374_0_0j7
  · exact n9374_0_0j8
  · exact n9374_0_0j9
  · exact n9374_0_0j10
private theorem n9375_0_0j0 : SpanFeatureComponent (atomOwner ⟨9375,by decide⟩) 135 (⟨227301791,335544320,by decide,by decide⟩ : ℚ) (⟨59933953,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9375_0_0v (by simp) n9375_0_0t0
private theorem n9375_0_0j1 : SpanFeatureComponent (atomOwner ⟨9375,by decide⟩) 135 (⟨227301791,335544320,by decide,by decide⟩ : ℚ) (⟨59933953,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9375_0_0v (by simp) n9375_0_0t1
private theorem n9375_0_0j2 : SpanFeatureComponent (atomOwner ⟨9375,by decide⟩) 135 (⟨227301791,335544320,by decide,by decide⟩ : ℚ) (⟨59933953,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9375_0_0v (by simp) n9375_0_0t2
private theorem n9375_0_0j3 : SpanFeatureComponent (atomOwner ⟨9375,by decide⟩) 135 (⟨227301791,335544320,by decide,by decide⟩ : ℚ) (⟨59933953,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9375_0_0v (by simp) n9375_0_0t3
private theorem n9375_0_0j5 : SpanFeatureComponent (atomOwner ⟨9375,by decide⟩) 135 (⟨227301791,335544320,by decide,by decide⟩ : ℚ) (⟨59933953,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9375_0_0v (by simp) n9375_0_0t5
private theorem n9375_0_0j6 : SpanFeatureComponent (atomOwner ⟨9375,by decide⟩) 135 (⟨227301791,335544320,by decide,by decide⟩ : ℚ) (⟨59933953,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9375_0_0v (fun _ => activeSpan135) n9375_0_0t6
private theorem n9375_0_0j7 : SpanFeatureComponent (atomOwner ⟨9375,by decide⟩) 135 (⟨227301791,335544320,by decide,by decide⟩ : ℚ) (⟨59933953,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9375_0_0v (by simp) n9375_0_0t7
private theorem n9375_0_0j8 : SpanFeatureComponent (atomOwner ⟨9375,by decide⟩) 135 (⟨227301791,335544320,by decide,by decide⟩ : ℚ) (⟨59933953,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9375_0_0v (by simp) n9375_0_0t8
private theorem n9375_0_0j9 : SpanFeatureComponent (atomOwner ⟨9375,by decide⟩) 135 (⟨227301791,335544320,by decide,by decide⟩ : ℚ) (⟨59933953,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9375_0_0v (by simp) n9375_0_0t9
private theorem n9375_0_0j4 : SpanFeatureComponent (atomOwner ⟨9375,by decide⟩) 135 (⟨227301791,335544320,by decide,by decide⟩ : ℚ) (⟨59933953,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9375_valid endpointValue9376_valid endpointPass9375_4
private theorem n9375_0_0j10 : SpanFeatureComponent (atomOwner ⟨9375,by decide⟩) 135 (⟨227301791,335544320,by decide,by decide⟩ : ℚ) (⟨59933953,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9375_valid endpointValue9376_valid endpointPass9375_10
theorem atomReplay9375 : Numerics.SpanFeatureBounds (atomOwner ⟨9375,by decide⟩) (atomSpan ⟨9375,by decide⟩) (atomLeft ⟨9375,by decide⟩) (atomRight ⟨9375,by decide⟩) := by
  have hs : atomSpan ⟨9375,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9375,by decide⟩ = (⟨227301791,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9375,by decide⟩ = (⟨59933953,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9375_0_0j0
  · exact n9375_0_0j1
  · exact n9375_0_0j2
  · exact n9375_0_0j3
  · exact n9375_0_0j4
  · exact n9375_0_0j5
  · exact n9375_0_0j6
  · exact n9375_0_0j7
  · exact n9375_0_0j8
  · exact n9375_0_0j9
  · exact n9375_0_0j10

theorem replayPart292 : CoversIndices AtomReplayed 9344 9376 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9344 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9344
  · intro h
    exact atomReplay9345
  · intro h
    exact atomReplay9346
  · intro h
    exact atomReplay9347
  · intro h
    exact atomReplay9348
  · intro h
    exact atomReplay9349
  · intro h
    exact atomReplay9350
  · intro h
    exact atomReplay9351
  · intro h
    exact atomReplay9352
  · intro h
    exact atomReplay9353
  · intro h
    exact atomReplay9354
  · intro h
    exact atomReplay9355
  · intro h
    exact atomReplay9356
  · intro h
    exact atomReplay9357
  · intro h
    exact atomReplay9358
  · intro h
    exact atomReplay9359
  · intro h
    exact atomReplay9360
  · intro h
    exact atomReplay9361
  · intro h
    exact atomReplay9362
  · intro h
    exact atomReplay9363
  · intro h
    exact atomReplay9364
  · intro h
    exact atomReplay9365
  · intro h
    exact atomReplay9366
  · intro h
    exact atomReplay9367
  · intro h
    exact atomReplay9368
  · intro h
    exact atomReplay9369
  · intro h
    exact atomReplay9370
  · intro h
    exact atomReplay9371
  · intro h
    exact atomReplay9372
  · intro h
    exact atomReplay9373
  · intro h
    exact atomReplay9374
  · intro h
    exact atomReplay9375
end Frankl.CertificateFeature
