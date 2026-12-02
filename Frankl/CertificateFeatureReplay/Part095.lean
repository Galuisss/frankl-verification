import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part095
import Frankl.CertificateFeatureReplay.Part093
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3040_0_0j0 : SpanFeatureComponent (atomOwner ⟨3040,by decide⟩) 125 (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3040_0_0v (by simp) n3040_0_0t0
private theorem n3040_0_0j1 : SpanFeatureComponent (atomOwner ⟨3040,by decide⟩) 125 (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3040_0_0v (by simp) n3040_0_0t1
private theorem n3040_0_0j2 : SpanFeatureComponent (atomOwner ⟨3040,by decide⟩) 125 (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3040_0_0v (by simp) n3040_0_0t2
private theorem n3040_0_0j3 : SpanFeatureComponent (atomOwner ⟨3040,by decide⟩) 125 (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3040_0_0v (by simp) n3040_0_0t3
private theorem n3040_0_0j5 : SpanFeatureComponent (atomOwner ⟨3040,by decide⟩) 125 (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3040_0_0v (by simp) n3040_0_0t5
private theorem n3040_0_0j6 : SpanFeatureComponent (atomOwner ⟨3040,by decide⟩) 125 (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3040_0_0v (fun _ => activeSpan125) n3040_0_0t6
private theorem n3040_0_0j7 : SpanFeatureComponent (atomOwner ⟨3040,by decide⟩) 125 (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3040_0_0v (by simp) n3040_0_0t7
private theorem n3040_0_0j8 : SpanFeatureComponent (atomOwner ⟨3040,by decide⟩) 125 (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3040_0_0v (by simp) n3040_0_0t8
private theorem n3040_0_0j9 : SpanFeatureComponent (atomOwner ⟨3040,by decide⟩) 125 (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3040_0_0v (by simp) n3040_0_0t9
private theorem n3040_0_0j4 : SpanFeatureComponent (atomOwner ⟨3040,by decide⟩) 125 (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3040_valid endpointValue3041_valid endpointPass3040_4
private theorem n3040_0_0j10 : SpanFeatureComponent (atomOwner ⟨3040,by decide⟩) 125 (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3040_valid endpointValue3041_valid endpointPass3040_10
theorem atomReplay3040 : Numerics.SpanFeatureBounds (atomOwner ⟨3040,by decide⟩) (atomSpan ⟨3040,by decide⟩) (atomLeft ⟨3040,by decide⟩) (atomRight ⟨3040,by decide⟩) := by
  have hs : atomSpan ⟨3040,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3040,by decide⟩ = (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3040,by decide⟩ = (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3040_0_0j0
  · exact n3040_0_0j1
  · exact n3040_0_0j2
  · exact n3040_0_0j3
  · exact n3040_0_0j4
  · exact n3040_0_0j5
  · exact n3040_0_0j6
  · exact n3040_0_0j7
  · exact n3040_0_0j8
  · exact n3040_0_0j9
  · exact n3040_0_0j10
private theorem n3041_0_0j0 : SpanFeatureComponent (atomOwner ⟨3041,by decide⟩) 125 (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3041_0_0v (by simp) n3041_0_0t0
private theorem n3041_0_0j1 : SpanFeatureComponent (atomOwner ⟨3041,by decide⟩) 125 (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3041_0_0v (by simp) n3041_0_0t1
private theorem n3041_0_0j2 : SpanFeatureComponent (atomOwner ⟨3041,by decide⟩) 125 (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3041_0_0v (by simp) n3041_0_0t2
private theorem n3041_0_0j3 : SpanFeatureComponent (atomOwner ⟨3041,by decide⟩) 125 (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3041_0_0v (by simp) n3041_0_0t3
private theorem n3041_0_0j5 : SpanFeatureComponent (atomOwner ⟨3041,by decide⟩) 125 (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3041_0_0v (by simp) n3041_0_0t5
private theorem n3041_0_0j6 : SpanFeatureComponent (atomOwner ⟨3041,by decide⟩) 125 (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3041_0_0v (fun _ => activeSpan125) n3041_0_0t6
private theorem n3041_0_0j7 : SpanFeatureComponent (atomOwner ⟨3041,by decide⟩) 125 (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3041_0_0v (by simp) n3041_0_0t7
private theorem n3041_0_0j8 : SpanFeatureComponent (atomOwner ⟨3041,by decide⟩) 125 (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3041_0_0v (by simp) n3041_0_0t8
private theorem n3041_0_0j9 : SpanFeatureComponent (atomOwner ⟨3041,by decide⟩) 125 (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3041_0_0v (by simp) n3041_0_0t9
private theorem n3041_0_0j4 : SpanFeatureComponent (atomOwner ⟨3041,by decide⟩) 125 (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3041_valid endpointValue3042_valid endpointPass3041_4
private theorem n3041_0_0j10 : SpanFeatureComponent (atomOwner ⟨3041,by decide⟩) 125 (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3041_valid endpointValue3042_valid endpointPass3041_10
theorem atomReplay3041 : Numerics.SpanFeatureBounds (atomOwner ⟨3041,by decide⟩) (atomSpan ⟨3041,by decide⟩) (atomLeft ⟨3041,by decide⟩) (atomRight ⟨3041,by decide⟩) := by
  have hs : atomSpan ⟨3041,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3041,by decide⟩ = (⟨3540112561,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3041,by decide⟩ = (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3041_0_0j0
  · exact n3041_0_0j1
  · exact n3041_0_0j2
  · exact n3041_0_0j3
  · exact n3041_0_0j4
  · exact n3041_0_0j5
  · exact n3041_0_0j6
  · exact n3041_0_0j7
  · exact n3041_0_0j8
  · exact n3041_0_0j9
  · exact n3041_0_0j10
private theorem n3042_0_0j0 : SpanFeatureComponent (atomOwner ⟨3042,by decide⟩) 125 (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) (⟨32011,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3042_0_0v (by simp) n3042_0_0t0
private theorem n3042_0_0j1 : SpanFeatureComponent (atomOwner ⟨3042,by decide⟩) 125 (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) (⟨32011,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3042_0_0v (by simp) n3042_0_0t1
private theorem n3042_0_0j2 : SpanFeatureComponent (atomOwner ⟨3042,by decide⟩) 125 (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) (⟨32011,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3042_0_0v (by simp) n3042_0_0t2
private theorem n3042_0_0j3 : SpanFeatureComponent (atomOwner ⟨3042,by decide⟩) 125 (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) (⟨32011,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3042_0_0v (by simp) n3042_0_0t3
private theorem n3042_0_0j5 : SpanFeatureComponent (atomOwner ⟨3042,by decide⟩) 125 (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) (⟨32011,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3042_0_0v (by simp) n3042_0_0t5
private theorem n3042_0_0j6 : SpanFeatureComponent (atomOwner ⟨3042,by decide⟩) 125 (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) (⟨32011,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3042_0_0v (fun _ => activeSpan125) n3042_0_0t6
private theorem n3042_0_0j7 : SpanFeatureComponent (atomOwner ⟨3042,by decide⟩) 125 (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) (⟨32011,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3042_0_0v (by simp) n3042_0_0t7
private theorem n3042_0_0j8 : SpanFeatureComponent (atomOwner ⟨3042,by decide⟩) 125 (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) (⟨32011,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3042_0_0v (by simp) n3042_0_0t8
private theorem n3042_0_0j9 : SpanFeatureComponent (atomOwner ⟨3042,by decide⟩) 125 (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) (⟨32011,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3042_0_0v (by simp) n3042_0_0t9
private theorem n3042_0_0j4 : SpanFeatureComponent (atomOwner ⟨3042,by decide⟩) 125 (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) (⟨32011,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3042_valid endpointValue3043_valid endpointPass3042_4
private theorem n3042_0_0j10 : SpanFeatureComponent (atomOwner ⟨3042,by decide⟩) 125 (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) (⟨32011,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3042_valid endpointValue3043_valid endpointPass3042_10
theorem atomReplay3042 : Numerics.SpanFeatureBounds (atomOwner ⟨3042,by decide⟩) (atomSpan ⟨3042,by decide⟩) (atomLeft ⟨3042,by decide⟩) (atomRight ⟨3042,by decide⟩) := by
  have hs : atomSpan ⟨3042,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3042,by decide⟩ = (⟨1132843657,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3042,by decide⟩ = (⟨32011,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3042_0_0j0
  · exact n3042_0_0j1
  · exact n3042_0_0j2
  · exact n3042_0_0j3
  · exact n3042_0_0j4
  · exact n3042_0_0j5
  · exact n3042_0_0j6
  · exact n3042_0_0j7
  · exact n3042_0_0j8
  · exact n3042_0_0j9
  · exact n3042_0_0j10
private theorem n3043_0_0j0 : SpanFeatureComponent (atomOwner ⟨3043,by decide⟩) 125 (⟨32011,51200,by decide,by decide⟩ : ℚ) (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3043_0_0v (by simp) n3043_0_0t0
private theorem n3043_0_0j1 : SpanFeatureComponent (atomOwner ⟨3043,by decide⟩) 125 (⟨32011,51200,by decide,by decide⟩ : ℚ) (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3043_0_0v (by simp) n3043_0_0t1
private theorem n3043_0_0j2 : SpanFeatureComponent (atomOwner ⟨3043,by decide⟩) 125 (⟨32011,51200,by decide,by decide⟩ : ℚ) (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3043_0_0v (by simp) n3043_0_0t2
private theorem n3043_0_0j3 : SpanFeatureComponent (atomOwner ⟨3043,by decide⟩) 125 (⟨32011,51200,by decide,by decide⟩ : ℚ) (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3043_0_0v (by simp) n3043_0_0t3
private theorem n3043_0_0j5 : SpanFeatureComponent (atomOwner ⟨3043,by decide⟩) 125 (⟨32011,51200,by decide,by decide⟩ : ℚ) (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3043_0_0v (by simp) n3043_0_0t5
private theorem n3043_0_0j6 : SpanFeatureComponent (atomOwner ⟨3043,by decide⟩) 125 (⟨32011,51200,by decide,by decide⟩ : ℚ) (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3043_0_0v (fun _ => activeSpan125) n3043_0_0t6
private theorem n3043_0_0j7 : SpanFeatureComponent (atomOwner ⟨3043,by decide⟩) 125 (⟨32011,51200,by decide,by decide⟩ : ℚ) (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3043_0_0v (by simp) n3043_0_0t7
private theorem n3043_0_0j8 : SpanFeatureComponent (atomOwner ⟨3043,by decide⟩) 125 (⟨32011,51200,by decide,by decide⟩ : ℚ) (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3043_0_0v (by simp) n3043_0_0t8
private theorem n3043_0_0j9 : SpanFeatureComponent (atomOwner ⟨3043,by decide⟩) 125 (⟨32011,51200,by decide,by decide⟩ : ℚ) (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3043_0_0v (by simp) n3043_0_0t9
private theorem n3043_0_0j4 : SpanFeatureComponent (atomOwner ⟨3043,by decide⟩) 125 (⟨32011,51200,by decide,by decide⟩ : ℚ) (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3043_valid endpointValue3044_valid endpointPass3043_4
private theorem n3043_0_0j10 : SpanFeatureComponent (atomOwner ⟨3043,by decide⟩) 125 (⟨32011,51200,by decide,by decide⟩ : ℚ) (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3043_valid endpointValue3044_valid endpointPass3043_10
theorem atomReplay3043 : Numerics.SpanFeatureBounds (atomOwner ⟨3043,by decide⟩) (atomSpan ⟨3043,by decide⟩) (atomLeft ⟨3043,by decide⟩) (atomRight ⟨3043,by decide⟩) := by
  have hs : atomSpan ⟨3043,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3043,by decide⟩ = (⟨32011,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3043,by decide⟩ = (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3043_0_0j0
  · exact n3043_0_0j1
  · exact n3043_0_0j2
  · exact n3043_0_0j3
  · exact n3043_0_0j4
  · exact n3043_0_0j5
  · exact n3043_0_0j6
  · exact n3043_0_0j7
  · exact n3043_0_0j8
  · exact n3043_0_0j9
  · exact n3043_0_0j10
private theorem n3044_0_0j0 : SpanFeatureComponent (atomOwner ⟨3044,by decide⟩) 125 (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3044_0_0v (by simp) n3044_0_0t0
private theorem n3044_0_0j1 : SpanFeatureComponent (atomOwner ⟨3044,by decide⟩) 125 (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3044_0_0v (by simp) n3044_0_0t1
private theorem n3044_0_0j2 : SpanFeatureComponent (atomOwner ⟨3044,by decide⟩) 125 (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3044_0_0v (by simp) n3044_0_0t2
private theorem n3044_0_0j3 : SpanFeatureComponent (atomOwner ⟨3044,by decide⟩) 125 (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3044_0_0v (by simp) n3044_0_0t3
private theorem n3044_0_0j5 : SpanFeatureComponent (atomOwner ⟨3044,by decide⟩) 125 (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3044_0_0v (by simp) n3044_0_0t5
private theorem n3044_0_0j6 : SpanFeatureComponent (atomOwner ⟨3044,by decide⟩) 125 (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3044_0_0v (fun _ => activeSpan125) n3044_0_0t6
private theorem n3044_0_0j7 : SpanFeatureComponent (atomOwner ⟨3044,by decide⟩) 125 (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3044_0_0v (by simp) n3044_0_0t7
private theorem n3044_0_0j8 : SpanFeatureComponent (atomOwner ⟨3044,by decide⟩) 125 (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3044_0_0v (by simp) n3044_0_0t8
private theorem n3044_0_0j9 : SpanFeatureComponent (atomOwner ⟨3044,by decide⟩) 125 (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3044_0_0v (by simp) n3044_0_0t9
private theorem n3044_0_0j4 : SpanFeatureComponent (atomOwner ⟨3044,by decide⟩) 125 (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3044_valid endpointValue3045_valid endpointPass3044_4
private theorem n3044_0_0j10 : SpanFeatureComponent (atomOwner ⟨3044,by decide⟩) 125 (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3044_valid endpointValue3045_valid endpointPass3044_10
theorem atomReplay3044 : Numerics.SpanFeatureBounds (atomOwner ⟨3044,by decide⟩) (atomSpan ⟨3044,by decide⟩) (atomLeft ⟨3044,by decide⟩) (atomRight ⟨3044,by decide⟩) := by
  have hs : atomSpan ⟨3044,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3044,by decide⟩ = (⟨5664295699,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3044,by decide⟩ = (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3044_0_0j0
  · exact n3044_0_0j1
  · exact n3044_0_0j2
  · exact n3044_0_0j3
  · exact n3044_0_0j4
  · exact n3044_0_0j5
  · exact n3044_0_0j6
  · exact n3044_0_0j7
  · exact n3044_0_0j8
  · exact n3044_0_0j9
  · exact n3044_0_0j10
private theorem n3045_0_0j0 : SpanFeatureComponent (atomOwner ⟨3045,by decide⟩) 125 (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3045_0_0v (by simp) n3045_0_0t0
private theorem n3045_0_0j1 : SpanFeatureComponent (atomOwner ⟨3045,by decide⟩) 125 (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3045_0_0v (by simp) n3045_0_0t1
private theorem n3045_0_0j2 : SpanFeatureComponent (atomOwner ⟨3045,by decide⟩) 125 (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3045_0_0v (by simp) n3045_0_0t2
private theorem n3045_0_0j3 : SpanFeatureComponent (atomOwner ⟨3045,by decide⟩) 125 (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3045_0_0v (by simp) n3045_0_0t3
private theorem n3045_0_0j5 : SpanFeatureComponent (atomOwner ⟨3045,by decide⟩) 125 (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3045_0_0v (by simp) n3045_0_0t5
private theorem n3045_0_0j6 : SpanFeatureComponent (atomOwner ⟨3045,by decide⟩) 125 (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3045_0_0v (fun _ => activeSpan125) n3045_0_0t6
private theorem n3045_0_0j7 : SpanFeatureComponent (atomOwner ⟨3045,by decide⟩) 125 (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3045_0_0v (by simp) n3045_0_0t7
private theorem n3045_0_0j8 : SpanFeatureComponent (atomOwner ⟨3045,by decide⟩) 125 (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3045_0_0v (by simp) n3045_0_0t8
private theorem n3045_0_0j9 : SpanFeatureComponent (atomOwner ⟨3045,by decide⟩) 125 (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3045_0_0v (by simp) n3045_0_0t9
private theorem n3045_0_0j4 : SpanFeatureComponent (atomOwner ⟨3045,by decide⟩) 125 (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3045_valid endpointValue3046_valid endpointPass3045_4
private theorem n3045_0_0j10 : SpanFeatureComponent (atomOwner ⟨3045,by decide⟩) 125 (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3045_valid endpointValue3046_valid endpointPass3045_10
theorem atomReplay3045 : Numerics.SpanFeatureBounds (atomOwner ⟨3045,by decide⟩) (atomSpan ⟨3045,by decide⟩) (atomLeft ⟨3045,by decide⟩) (atomRight ⟨3045,by decide⟩) := by
  have hs : atomSpan ⟨3045,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3045,by decide⟩ = (⟨3540209327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3045,by decide⟩ = (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3045_0_0j0
  · exact n3045_0_0j1
  · exact n3045_0_0j2
  · exact n3045_0_0j3
  · exact n3045_0_0j4
  · exact n3045_0_0j5
  · exact n3045_0_0j6
  · exact n3045_0_0j7
  · exact n3045_0_0j8
  · exact n3045_0_0j9
  · exact n3045_0_0j10
private theorem n3046_0_0j0 : SpanFeatureComponent (atomOwner ⟨3046,by decide⟩) 125 (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) (⟨17701295,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3046_0_0v (by simp) n3046_0_0t0
private theorem n3046_0_0j1 : SpanFeatureComponent (atomOwner ⟨3046,by decide⟩) 125 (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) (⟨17701295,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3046_0_0v (by simp) n3046_0_0t1
private theorem n3046_0_0j2 : SpanFeatureComponent (atomOwner ⟨3046,by decide⟩) 125 (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) (⟨17701295,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3046_0_0v (by simp) n3046_0_0t2
private theorem n3046_0_0j3 : SpanFeatureComponent (atomOwner ⟨3046,by decide⟩) 125 (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) (⟨17701295,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3046_0_0v (by simp) n3046_0_0t3
private theorem n3046_0_0j5 : SpanFeatureComponent (atomOwner ⟨3046,by decide⟩) 125 (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) (⟨17701295,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3046_0_0v (by simp) n3046_0_0t5
private theorem n3046_0_0j6 : SpanFeatureComponent (atomOwner ⟨3046,by decide⟩) 125 (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) (⟨17701295,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3046_0_0v (fun _ => activeSpan125) n3046_0_0t6
private theorem n3046_0_0j7 : SpanFeatureComponent (atomOwner ⟨3046,by decide⟩) 125 (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) (⟨17701295,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3046_0_0v (by simp) n3046_0_0t7
private theorem n3046_0_0j8 : SpanFeatureComponent (atomOwner ⟨3046,by decide⟩) 125 (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) (⟨17701295,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3046_0_0v (by simp) n3046_0_0t8
private theorem n3046_0_0j9 : SpanFeatureComponent (atomOwner ⟨3046,by decide⟩) 125 (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) (⟨17701295,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3046_0_0v (by simp) n3046_0_0t9
private theorem n3046_0_0j4 : SpanFeatureComponent (atomOwner ⟨3046,by decide⟩) 125 (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) (⟨17701295,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3046_valid endpointValue3047_valid endpointPass3046_4
private theorem n3046_0_0j10 : SpanFeatureComponent (atomOwner ⟨3046,by decide⟩) 125 (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) (⟨17701295,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3046_valid endpointValue3047_valid endpointPass3046_10
theorem atomReplay3046 : Numerics.SpanFeatureBounds (atomOwner ⟨3046,by decide⟩) (atomSpan ⟨3046,by decide⟩) (atomLeft ⟨3046,by decide⟩) (atomRight ⟨3046,by decide⟩) := by
  have hs : atomSpan ⟨3046,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3046,by decide⟩ = (⟨1048958239,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3046,by decide⟩ = (⟨17701295,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3046_0_0j0
  · exact n3046_0_0j1
  · exact n3046_0_0j2
  · exact n3046_0_0j3
  · exact n3046_0_0j4
  · exact n3046_0_0j5
  · exact n3046_0_0j6
  · exact n3046_0_0j7
  · exact n3046_0_0j8
  · exact n3046_0_0j9
  · exact n3046_0_0j10
private theorem n3047_0_0j0 : SpanFeatureComponent (atomOwner ⟨3047,by decide⟩) 125 (⟨17701295,28311552,by decide,by decide⟩ : ℚ) (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3047_0_0v (by simp) n3047_0_0t0
private theorem n3047_0_0j1 : SpanFeatureComponent (atomOwner ⟨3047,by decide⟩) 125 (⟨17701295,28311552,by decide,by decide⟩ : ℚ) (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3047_0_0v (by simp) n3047_0_0t1
private theorem n3047_0_0j2 : SpanFeatureComponent (atomOwner ⟨3047,by decide⟩) 125 (⟨17701295,28311552,by decide,by decide⟩ : ℚ) (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3047_0_0v (by simp) n3047_0_0t2
private theorem n3047_0_0j3 : SpanFeatureComponent (atomOwner ⟨3047,by decide⟩) 125 (⟨17701295,28311552,by decide,by decide⟩ : ℚ) (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3047_0_0v (by simp) n3047_0_0t3
private theorem n3047_0_0j5 : SpanFeatureComponent (atomOwner ⟨3047,by decide⟩) 125 (⟨17701295,28311552,by decide,by decide⟩ : ℚ) (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3047_0_0v (by simp) n3047_0_0t5
private theorem n3047_0_0j6 : SpanFeatureComponent (atomOwner ⟨3047,by decide⟩) 125 (⟨17701295,28311552,by decide,by decide⟩ : ℚ) (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3047_0_0v (fun _ => activeSpan125) n3047_0_0t6
private theorem n3047_0_0j7 : SpanFeatureComponent (atomOwner ⟨3047,by decide⟩) 125 (⟨17701295,28311552,by decide,by decide⟩ : ℚ) (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3047_0_0v (by simp) n3047_0_0t7
private theorem n3047_0_0j8 : SpanFeatureComponent (atomOwner ⟨3047,by decide⟩) 125 (⟨17701295,28311552,by decide,by decide⟩ : ℚ) (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3047_0_0v (by simp) n3047_0_0t8
private theorem n3047_0_0j9 : SpanFeatureComponent (atomOwner ⟨3047,by decide⟩) 125 (⟨17701295,28311552,by decide,by decide⟩ : ℚ) (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3047_0_0v (by simp) n3047_0_0t9
private theorem n3047_0_0j4 : SpanFeatureComponent (atomOwner ⟨3047,by decide⟩) 125 (⟨17701295,28311552,by decide,by decide⟩ : ℚ) (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3047_valid endpointValue3048_valid endpointPass3047_4
private theorem n3047_0_0j10 : SpanFeatureComponent (atomOwner ⟨3047,by decide⟩) 125 (⟨17701295,28311552,by decide,by decide⟩ : ℚ) (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3047_valid endpointValue3048_valid endpointPass3047_10
theorem atomReplay3047 : Numerics.SpanFeatureBounds (atomOwner ⟨3047,by decide⟩) (atomSpan ⟨3047,by decide⟩) (atomLeft ⟨3047,by decide⟩) (atomRight ⟨3047,by decide⟩) := by
  have hs : atomSpan ⟨3047,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3047,by decide⟩ = (⟨17701295,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3047,by decide⟩ = (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3047_0_0j0
  · exact n3047_0_0j1
  · exact n3047_0_0j2
  · exact n3047_0_0j3
  · exact n3047_0_0j4
  · exact n3047_0_0j5
  · exact n3047_0_0j6
  · exact n3047_0_0j7
  · exact n3047_0_0j8
  · exact n3047_0_0j9
  · exact n3047_0_0j10
private theorem n3048_0_0j0 : SpanFeatureComponent (atomOwner ⟨3048,by decide⟩) 125 (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) (⟨5244903,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3048_0_0v (by simp) n3048_0_0t0
private theorem n3048_0_0j1 : SpanFeatureComponent (atomOwner ⟨3048,by decide⟩) 125 (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) (⟨5244903,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3048_0_0v (by simp) n3048_0_0t1
private theorem n3048_0_0j2 : SpanFeatureComponent (atomOwner ⟨3048,by decide⟩) 125 (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) (⟨5244903,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3048_0_0v (by simp) n3048_0_0t2
private theorem n3048_0_0j3 : SpanFeatureComponent (atomOwner ⟨3048,by decide⟩) 125 (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) (⟨5244903,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3048_0_0v (by simp) n3048_0_0t3
private theorem n3048_0_0j5 : SpanFeatureComponent (atomOwner ⟨3048,by decide⟩) 125 (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) (⟨5244903,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3048_0_0v (by simp) n3048_0_0t5
private theorem n3048_0_0j6 : SpanFeatureComponent (atomOwner ⟨3048,by decide⟩) 125 (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) (⟨5244903,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3048_0_0v (fun _ => activeSpan125) n3048_0_0t6
private theorem n3048_0_0j7 : SpanFeatureComponent (atomOwner ⟨3048,by decide⟩) 125 (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) (⟨5244903,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3048_0_0v (by simp) n3048_0_0t7
private theorem n3048_0_0j8 : SpanFeatureComponent (atomOwner ⟨3048,by decide⟩) 125 (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) (⟨5244903,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3048_0_0v (by simp) n3048_0_0t8
private theorem n3048_0_0j9 : SpanFeatureComponent (atomOwner ⟨3048,by decide⟩) 125 (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) (⟨5244903,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3048_0_0v (by simp) n3048_0_0t9
private theorem n3048_0_0j4 : SpanFeatureComponent (atomOwner ⟨3048,by decide⟩) 125 (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) (⟨5244903,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3048_valid endpointValue3049_valid endpointPass3048_4
private theorem n3048_0_0j10 : SpanFeatureComponent (atomOwner ⟨3048,by decide⟩) 125 (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) (⟨5244903,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3048_valid endpointValue3049_valid endpointPass3048_10
theorem atomReplay3048 : Numerics.SpanFeatureBounds (atomOwner ⟨3048,by decide⟩) (atomSpan ⟨3048,by decide⟩) (atomLeft ⟨3048,by decide⟩) (atomRight ⟨3048,by decide⟩) := by
  have hs : atomSpan ⟨3048,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3048,by decide⟩ = (⟨28322273251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3048,by decide⟩ = (⟨5244903,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3048_0_0j0
  · exact n3048_0_0j1
  · exact n3048_0_0j2
  · exact n3048_0_0j3
  · exact n3048_0_0j4
  · exact n3048_0_0j5
  · exact n3048_0_0j6
  · exact n3048_0_0j7
  · exact n3048_0_0j8
  · exact n3048_0_0j9
  · exact n3048_0_0j10
private theorem n3049_0_0j0 : SpanFeatureComponent (atomOwner ⟨3049,by decide⟩) 125 (⟨5244903,8388608,by decide,by decide⟩ : ℚ) (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3049_0_0v (by simp) n3049_0_0t0
private theorem n3049_0_0j1 : SpanFeatureComponent (atomOwner ⟨3049,by decide⟩) 125 (⟨5244903,8388608,by decide,by decide⟩ : ℚ) (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3049_0_0v (by simp) n3049_0_0t1
private theorem n3049_0_0j2 : SpanFeatureComponent (atomOwner ⟨3049,by decide⟩) 125 (⟨5244903,8388608,by decide,by decide⟩ : ℚ) (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3049_0_0v (by simp) n3049_0_0t2
private theorem n3049_0_0j3 : SpanFeatureComponent (atomOwner ⟨3049,by decide⟩) 125 (⟨5244903,8388608,by decide,by decide⟩ : ℚ) (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3049_0_0v (by simp) n3049_0_0t3
private theorem n3049_0_0j5 : SpanFeatureComponent (atomOwner ⟨3049,by decide⟩) 125 (⟨5244903,8388608,by decide,by decide⟩ : ℚ) (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3049_0_0v (by simp) n3049_0_0t5
private theorem n3049_0_0j6 : SpanFeatureComponent (atomOwner ⟨3049,by decide⟩) 125 (⟨5244903,8388608,by decide,by decide⟩ : ℚ) (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3049_0_0v (fun _ => activeSpan125) n3049_0_0t6
private theorem n3049_0_0j7 : SpanFeatureComponent (atomOwner ⟨3049,by decide⟩) 125 (⟨5244903,8388608,by decide,by decide⟩ : ℚ) (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3049_0_0v (by simp) n3049_0_0t7
private theorem n3049_0_0j8 : SpanFeatureComponent (atomOwner ⟨3049,by decide⟩) 125 (⟨5244903,8388608,by decide,by decide⟩ : ℚ) (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3049_0_0v (by simp) n3049_0_0t8
private theorem n3049_0_0j9 : SpanFeatureComponent (atomOwner ⟨3049,by decide⟩) 125 (⟨5244903,8388608,by decide,by decide⟩ : ℚ) (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3049_0_0v (by simp) n3049_0_0t9
private theorem n3049_0_0j4 : SpanFeatureComponent (atomOwner ⟨3049,by decide⟩) 125 (⟨5244903,8388608,by decide,by decide⟩ : ℚ) (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3049_valid endpointValue3050_valid endpointPass3049_4
private theorem n3049_0_0j10 : SpanFeatureComponent (atomOwner ⟨3049,by decide⟩) 125 (⟨5244903,8388608,by decide,by decide⟩ : ℚ) (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3049_valid endpointValue3050_valid endpointPass3049_10
theorem atomReplay3049 : Numerics.SpanFeatureBounds (atomOwner ⟨3049,by decide⟩) (atomSpan ⟨3049,by decide⟩) (atomLeft ⟨3049,by decide⟩) (atomRight ⟨3049,by decide⟩) := by
  have hs : atomSpan ⟨3049,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3049,by decide⟩ = (⟨5244903,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3049,by decide⟩ = (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3049_0_0j0
  · exact n3049_0_0j1
  · exact n3049_0_0j2
  · exact n3049_0_0j3
  · exact n3049_0_0j4
  · exact n3049_0_0j5
  · exact n3049_0_0j6
  · exact n3049_0_0j7
  · exact n3049_0_0j8
  · exact n3049_0_0j9
  · exact n3049_0_0j10
private theorem n3050_0_0j0 : SpanFeatureComponent (atomOwner ⟨3050,by decide⟩) 125 (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) (⟨55318139,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3050_0_0v (by simp) n3050_0_0t0
private theorem n3050_0_0j1 : SpanFeatureComponent (atomOwner ⟨3050,by decide⟩) 125 (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) (⟨55318139,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3050_0_0v (by simp) n3050_0_0t1
private theorem n3050_0_0j2 : SpanFeatureComponent (atomOwner ⟨3050,by decide⟩) 125 (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) (⟨55318139,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3050_0_0v (by simp) n3050_0_0t2
private theorem n3050_0_0j3 : SpanFeatureComponent (atomOwner ⟨3050,by decide⟩) 125 (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) (⟨55318139,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3050_0_0v (by simp) n3050_0_0t3
private theorem n3050_0_0j5 : SpanFeatureComponent (atomOwner ⟨3050,by decide⟩) 125 (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) (⟨55318139,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3050_0_0v (by simp) n3050_0_0t5
private theorem n3050_0_0j6 : SpanFeatureComponent (atomOwner ⟨3050,by decide⟩) 125 (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) (⟨55318139,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3050_0_0v (fun _ => activeSpan125) n3050_0_0t6
private theorem n3050_0_0j7 : SpanFeatureComponent (atomOwner ⟨3050,by decide⟩) 125 (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) (⟨55318139,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3050_0_0v (by simp) n3050_0_0t7
private theorem n3050_0_0j8 : SpanFeatureComponent (atomOwner ⟨3050,by decide⟩) 125 (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) (⟨55318139,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3050_0_0v (by simp) n3050_0_0t8
private theorem n3050_0_0j9 : SpanFeatureComponent (atomOwner ⟨3050,by decide⟩) 125 (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) (⟨55318139,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3050_0_0v (by simp) n3050_0_0t9
private theorem n3050_0_0j4 : SpanFeatureComponent (atomOwner ⟨3050,by decide⟩) 125 (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) (⟨55318139,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3050_valid endpointValue3051_valid endpointPass3050_4
private theorem n3050_0_0j10 : SpanFeatureComponent (atomOwner ⟨3050,by decide⟩) 125 (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) (⟨55318139,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3050_valid endpointValue3051_valid endpointPass3050_10
theorem atomReplay3050 : Numerics.SpanFeatureBounds (atomOwner ⟨3050,by decide⟩) (atomSpan ⟨3050,by decide⟩) (atomLeft ⟨3050,by decide⟩) (atomRight ⟨3050,by decide⟩) := by
  have hs : atomSpan ⟨3050,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3050,by decide⟩ = (⟨28322680841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3050,by decide⟩ = (⟨55318139,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3050_0_0j0
  · exact n3050_0_0j1
  · exact n3050_0_0j2
  · exact n3050_0_0j3
  · exact n3050_0_0j4
  · exact n3050_0_0j5
  · exact n3050_0_0j6
  · exact n3050_0_0j7
  · exact n3050_0_0j8
  · exact n3050_0_0j9
  · exact n3050_0_0j10
private theorem n3051_0_0j0 : SpanFeatureComponent (atomOwner ⟨3051,by decide⟩) 125 (⟨55318139,88473600,by decide,by decide⟩ : ℚ) (⟨41960141,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3051_0_0v (by simp) n3051_0_0t0
private theorem n3051_0_0j1 : SpanFeatureComponent (atomOwner ⟨3051,by decide⟩) 125 (⟨55318139,88473600,by decide,by decide⟩ : ℚ) (⟨41960141,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3051_0_0v (by simp) n3051_0_0t1
private theorem n3051_0_0j2 : SpanFeatureComponent (atomOwner ⟨3051,by decide⟩) 125 (⟨55318139,88473600,by decide,by decide⟩ : ℚ) (⟨41960141,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3051_0_0v (by simp) n3051_0_0t2
private theorem n3051_0_0j3 : SpanFeatureComponent (atomOwner ⟨3051,by decide⟩) 125 (⟨55318139,88473600,by decide,by decide⟩ : ℚ) (⟨41960141,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3051_0_0v (by simp) n3051_0_0t3
private theorem n3051_0_0j5 : SpanFeatureComponent (atomOwner ⟨3051,by decide⟩) 125 (⟨55318139,88473600,by decide,by decide⟩ : ℚ) (⟨41960141,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3051_0_0v (by simp) n3051_0_0t5
private theorem n3051_0_0j6 : SpanFeatureComponent (atomOwner ⟨3051,by decide⟩) 125 (⟨55318139,88473600,by decide,by decide⟩ : ℚ) (⟨41960141,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3051_0_0v (fun _ => activeSpan125) n3051_0_0t6
private theorem n3051_0_0j7 : SpanFeatureComponent (atomOwner ⟨3051,by decide⟩) 125 (⟨55318139,88473600,by decide,by decide⟩ : ℚ) (⟨41960141,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3051_0_0v (by simp) n3051_0_0t7
private theorem n3051_0_0j8 : SpanFeatureComponent (atomOwner ⟨3051,by decide⟩) 125 (⟨55318139,88473600,by decide,by decide⟩ : ℚ) (⟨41960141,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3051_0_0v (by simp) n3051_0_0t8
private theorem n3051_0_0j9 : SpanFeatureComponent (atomOwner ⟨3051,by decide⟩) 125 (⟨55318139,88473600,by decide,by decide⟩ : ℚ) (⟨41960141,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3051_0_0v (by simp) n3051_0_0t9
private theorem n3051_0_0j4 : SpanFeatureComponent (atomOwner ⟨3051,by decide⟩) 125 (⟨55318139,88473600,by decide,by decide⟩ : ℚ) (⟨41960141,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3051_valid endpointValue3052_valid endpointPass3051_4
private theorem n3051_0_0j10 : SpanFeatureComponent (atomOwner ⟨3051,by decide⟩) 125 (⟨55318139,88473600,by decide,by decide⟩ : ℚ) (⟨41960141,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3051_valid endpointValue3052_valid endpointPass3051_10
theorem atomReplay3051 : Numerics.SpanFeatureBounds (atomOwner ⟨3051,by decide⟩) (atomSpan ⟨3051,by decide⟩) (atomLeft ⟨3051,by decide⟩) (atomRight ⟨3051,by decide⟩) := by
  have hs : atomSpan ⟨3051,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3051,by decide⟩ = (⟨55318139,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3051,by decide⟩ = (⟨41960141,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3051_0_0j0
  · exact n3051_0_0j1
  · exact n3051_0_0j2
  · exact n3051_0_0j3
  · exact n3051_0_0j4
  · exact n3051_0_0j5
  · exact n3051_0_0j6
  · exact n3051_0_0j7
  · exact n3051_0_0j8
  · exact n3051_0_0j9
  · exact n3051_0_0j10
private theorem n3052_0_0j0 : SpanFeatureComponent (atomOwner ⟨3052,by decide⟩) 125 (⟨41960141,67108864,by decide,by decide⟩ : ℚ) (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3052_0_0v (by simp) n3052_0_0t0
private theorem n3052_0_0j1 : SpanFeatureComponent (atomOwner ⟨3052,by decide⟩) 125 (⟨41960141,67108864,by decide,by decide⟩ : ℚ) (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3052_0_0v (by simp) n3052_0_0t1
private theorem n3052_0_0j2 : SpanFeatureComponent (atomOwner ⟨3052,by decide⟩) 125 (⟨41960141,67108864,by decide,by decide⟩ : ℚ) (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3052_0_0v (by simp) n3052_0_0t2
private theorem n3052_0_0j3 : SpanFeatureComponent (atomOwner ⟨3052,by decide⟩) 125 (⟨41960141,67108864,by decide,by decide⟩ : ℚ) (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3052_0_0v (by simp) n3052_0_0t3
private theorem n3052_0_0j5 : SpanFeatureComponent (atomOwner ⟨3052,by decide⟩) 125 (⟨41960141,67108864,by decide,by decide⟩ : ℚ) (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3052_0_0v (by simp) n3052_0_0t5
private theorem n3052_0_0j6 : SpanFeatureComponent (atomOwner ⟨3052,by decide⟩) 125 (⟨41960141,67108864,by decide,by decide⟩ : ℚ) (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3052_0_0v (fun _ => activeSpan125) n3052_0_0t6
private theorem n3052_0_0j7 : SpanFeatureComponent (atomOwner ⟨3052,by decide⟩) 125 (⟨41960141,67108864,by decide,by decide⟩ : ℚ) (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3052_0_0v (by simp) n3052_0_0t7
private theorem n3052_0_0j8 : SpanFeatureComponent (atomOwner ⟨3052,by decide⟩) 125 (⟨41960141,67108864,by decide,by decide⟩ : ℚ) (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3052_0_0v (by simp) n3052_0_0t8
private theorem n3052_0_0j9 : SpanFeatureComponent (atomOwner ⟨3052,by decide⟩) 125 (⟨41960141,67108864,by decide,by decide⟩ : ℚ) (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3052_0_0v (by simp) n3052_0_0t9
private theorem n3052_0_0j4 : SpanFeatureComponent (atomOwner ⟨3052,by decide⟩) 125 (⟨41960141,67108864,by decide,by decide⟩ : ℚ) (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3052_valid endpointValue3053_valid endpointPass3052_4
private theorem n3052_0_0j10 : SpanFeatureComponent (atomOwner ⟨3052,by decide⟩) 125 (⟨41960141,67108864,by decide,by decide⟩ : ℚ) (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3052_valid endpointValue3053_valid endpointPass3052_10
theorem atomReplay3052 : Numerics.SpanFeatureBounds (atomOwner ⟨3052,by decide⟩) (atomSpan ⟨3052,by decide⟩) (atomLeft ⟨3052,by decide⟩) (atomRight ⟨3052,by decide⟩) := by
  have hs : atomSpan ⟨3052,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3052,by decide⟩ = (⟨41960141,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3052,by decide⟩ = (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3052_0_0j0
  · exact n3052_0_0j1
  · exact n3052_0_0j2
  · exact n3052_0_0j3
  · exact n3052_0_0j4
  · exact n3052_0_0j5
  · exact n3052_0_0j6
  · exact n3052_0_0j7
  · exact n3052_0_0j8
  · exact n3052_0_0j9
  · exact n3052_0_0j10
private theorem n3053_0_0j0 : SpanFeatureComponent (atomOwner ⟨3053,by decide⟩) 125 (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3053_0_0v (by simp) n3053_0_0t0
private theorem n3053_0_0j1 : SpanFeatureComponent (atomOwner ⟨3053,by decide⟩) 125 (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3053_0_0v (by simp) n3053_0_0t1
private theorem n3053_0_0j2 : SpanFeatureComponent (atomOwner ⟨3053,by decide⟩) 125 (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3053_0_0v (by simp) n3053_0_0t2
private theorem n3053_0_0j3 : SpanFeatureComponent (atomOwner ⟨3053,by decide⟩) 125 (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3053_0_0v (by simp) n3053_0_0t3
private theorem n3053_0_0j5 : SpanFeatureComponent (atomOwner ⟨3053,by decide⟩) 125 (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3053_0_0v (by simp) n3053_0_0t5
private theorem n3053_0_0j6 : SpanFeatureComponent (atomOwner ⟨3053,by decide⟩) 125 (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3053_0_0v (fun _ => activeSpan125) n3053_0_0t6
private theorem n3053_0_0j7 : SpanFeatureComponent (atomOwner ⟨3053,by decide⟩) 125 (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3053_0_0v (by simp) n3053_0_0t7
private theorem n3053_0_0j8 : SpanFeatureComponent (atomOwner ⟨3053,by decide⟩) 125 (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3053_0_0v (by simp) n3053_0_0t8
private theorem n3053_0_0j9 : SpanFeatureComponent (atomOwner ⟨3053,by decide⟩) 125 (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3053_0_0v (by simp) n3053_0_0t9
private theorem n3053_0_0j4 : SpanFeatureComponent (atomOwner ⟨3053,by decide⟩) 125 (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3053_valid endpointValue3054_valid endpointPass3053_4
private theorem n3053_0_0j10 : SpanFeatureComponent (atomOwner ⟨3053,by decide⟩) 125 (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3053_valid endpointValue3054_valid endpointPass3053_10
theorem atomReplay3053 : Numerics.SpanFeatureBounds (atomOwner ⟨3053,by decide⟩) (atomSpan ⟨3053,by decide⟩) (atomLeft ⟨3053,by decide⟩) (atomRight ⟨3053,by decide⟩) := by
  have hs : atomSpan ⟨3053,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3053,by decide⟩ = (⟨3540413107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3053,by decide⟩ = (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3053_0_0j0
  · exact n3053_0_0j1
  · exact n3053_0_0j2
  · exact n3053_0_0j3
  · exact n3053_0_0j4
  · exact n3053_0_0j5
  · exact n3053_0_0j6
  · exact n3053_0_0j7
  · exact n3053_0_0j8
  · exact n3053_0_0j9
  · exact n3053_0_0j10
private theorem n3054_0_0j0 : SpanFeatureComponent (atomOwner ⟨3054,by decide⟩) 125 (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) (⟨16391047,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3054_0_0v (by simp) n3054_0_0t0
private theorem n3054_0_0j1 : SpanFeatureComponent (atomOwner ⟨3054,by decide⟩) 125 (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) (⟨16391047,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3054_0_0v (by simp) n3054_0_0t1
private theorem n3054_0_0j2 : SpanFeatureComponent (atomOwner ⟨3054,by decide⟩) 125 (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) (⟨16391047,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3054_0_0v (by simp) n3054_0_0t2
private theorem n3054_0_0j3 : SpanFeatureComponent (atomOwner ⟨3054,by decide⟩) 125 (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) (⟨16391047,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3054_0_0v (by simp) n3054_0_0t3
private theorem n3054_0_0j5 : SpanFeatureComponent (atomOwner ⟨3054,by decide⟩) 125 (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) (⟨16391047,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3054_0_0v (by simp) n3054_0_0t5
private theorem n3054_0_0j6 : SpanFeatureComponent (atomOwner ⟨3054,by decide⟩) 125 (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) (⟨16391047,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3054_0_0v (fun _ => activeSpan125) n3054_0_0t6
private theorem n3054_0_0j7 : SpanFeatureComponent (atomOwner ⟨3054,by decide⟩) 125 (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) (⟨16391047,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3054_0_0v (by simp) n3054_0_0t7
private theorem n3054_0_0j8 : SpanFeatureComponent (atomOwner ⟨3054,by decide⟩) 125 (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) (⟨16391047,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3054_0_0v (by simp) n3054_0_0t8
private theorem n3054_0_0j9 : SpanFeatureComponent (atomOwner ⟨3054,by decide⟩) 125 (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) (⟨16391047,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3054_0_0v (by simp) n3054_0_0t9
private theorem n3054_0_0j4 : SpanFeatureComponent (atomOwner ⟨3054,by decide⟩) 125 (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) (⟨16391047,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3054_valid endpointValue3055_valid endpointPass3054_4
private theorem n3054_0_0j10 : SpanFeatureComponent (atomOwner ⟨3054,by decide⟩) 125 (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) (⟨16391047,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3054_valid endpointValue3055_valid endpointPass3054_10
theorem atomReplay3054 : Numerics.SpanFeatureBounds (atomOwner ⟨3054,by decide⟩) (atomSpan ⟨3054,by decide⟩) (atomLeft ⟨3054,by decide⟩) (atomRight ⟨3054,by decide⟩) := by
  have hs : atomSpan ⟨3054,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3054,by decide⟩ = (⟨5664703241,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3054,by decide⟩ = (⟨16391047,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3054_0_0j0
  · exact n3054_0_0j1
  · exact n3054_0_0j2
  · exact n3054_0_0j3
  · exact n3054_0_0j4
  · exact n3054_0_0j5
  · exact n3054_0_0j6
  · exact n3054_0_0j7
  · exact n3054_0_0j8
  · exact n3054_0_0j9
  · exact n3054_0_0j10
private theorem n3055_0_0j0 : SpanFeatureComponent (atomOwner ⟨3055,by decide⟩) 125 (⟨16391047,26214400,by decide,by decide⟩ : ℚ) (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3055_0_0v (by simp) n3055_0_0t0
private theorem n3055_0_0j1 : SpanFeatureComponent (atomOwner ⟨3055,by decide⟩) 125 (⟨16391047,26214400,by decide,by decide⟩ : ℚ) (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3055_0_0v (by simp) n3055_0_0t1
private theorem n3055_0_0j2 : SpanFeatureComponent (atomOwner ⟨3055,by decide⟩) 125 (⟨16391047,26214400,by decide,by decide⟩ : ℚ) (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3055_0_0v (by simp) n3055_0_0t2
private theorem n3055_0_0j3 : SpanFeatureComponent (atomOwner ⟨3055,by decide⟩) 125 (⟨16391047,26214400,by decide,by decide⟩ : ℚ) (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3055_0_0v (by simp) n3055_0_0t3
private theorem n3055_0_0j5 : SpanFeatureComponent (atomOwner ⟨3055,by decide⟩) 125 (⟨16391047,26214400,by decide,by decide⟩ : ℚ) (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3055_0_0v (by simp) n3055_0_0t5
private theorem n3055_0_0j6 : SpanFeatureComponent (atomOwner ⟨3055,by decide⟩) 125 (⟨16391047,26214400,by decide,by decide⟩ : ℚ) (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3055_0_0v (fun _ => activeSpan125) n3055_0_0t6
private theorem n3055_0_0j7 : SpanFeatureComponent (atomOwner ⟨3055,by decide⟩) 125 (⟨16391047,26214400,by decide,by decide⟩ : ℚ) (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3055_0_0v (by simp) n3055_0_0t7
private theorem n3055_0_0j8 : SpanFeatureComponent (atomOwner ⟨3055,by decide⟩) 125 (⟨16391047,26214400,by decide,by decide⟩ : ℚ) (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3055_0_0v (by simp) n3055_0_0t8
private theorem n3055_0_0j9 : SpanFeatureComponent (atomOwner ⟨3055,by decide⟩) 125 (⟨16391047,26214400,by decide,by decide⟩ : ℚ) (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3055_0_0v (by simp) n3055_0_0t9
private theorem n3055_0_0j4 : SpanFeatureComponent (atomOwner ⟨3055,by decide⟩) 125 (⟨16391047,26214400,by decide,by decide⟩ : ℚ) (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3055_valid endpointValue3056_valid endpointPass3055_4
private theorem n3055_0_0j10 : SpanFeatureComponent (atomOwner ⟨3055,by decide⟩) 125 (⟨16391047,26214400,by decide,by decide⟩ : ℚ) (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3055_valid endpointValue3056_valid endpointPass3055_10
theorem atomReplay3055 : Numerics.SpanFeatureBounds (atomOwner ⟨3055,by decide⟩) (atomSpan ⟨3055,by decide⟩) (atomLeft ⟨3055,by decide⟩) (atomRight ⟨3055,by decide⟩) := by
  have hs : atomSpan ⟨3055,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3055,by decide⟩ = (⟨16391047,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3055,by decide⟩ = (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3055_0_0j0
  · exact n3055_0_0j1
  · exact n3055_0_0j2
  · exact n3055_0_0j3
  · exact n3055_0_0j4
  · exact n3055_0_0j5
  · exact n3055_0_0j6
  · exact n3055_0_0j7
  · exact n3055_0_0j8
  · exact n3055_0_0j9
  · exact n3055_0_0j10
private theorem n3056_0_0j0 : SpanFeatureComponent (atomOwner ⟨3056,by decide⟩) 125 (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) (⟨141620801,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3056_0_0v (by simp) n3056_0_0t0
private theorem n3056_0_0j1 : SpanFeatureComponent (atomOwner ⟨3056,by decide⟩) 125 (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) (⟨141620801,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3056_0_0v (by simp) n3056_0_0t1
private theorem n3056_0_0j2 : SpanFeatureComponent (atomOwner ⟨3056,by decide⟩) 125 (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) (⟨141620801,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3056_0_0v (by simp) n3056_0_0t2
private theorem n3056_0_0j3 : SpanFeatureComponent (atomOwner ⟨3056,by decide⟩) 125 (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) (⟨141620801,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3056_0_0v (by simp) n3056_0_0t3
private theorem n3056_0_0j5 : SpanFeatureComponent (atomOwner ⟨3056,by decide⟩) 125 (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) (⟨141620801,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3056_0_0v (by simp) n3056_0_0t5
private theorem n3056_0_0j6 : SpanFeatureComponent (atomOwner ⟨3056,by decide⟩) 125 (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) (⟨141620801,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3056_0_0v (fun _ => activeSpan125) n3056_0_0t6
private theorem n3056_0_0j7 : SpanFeatureComponent (atomOwner ⟨3056,by decide⟩) 125 (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) (⟨141620801,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3056_0_0v (by simp) n3056_0_0t7
private theorem n3056_0_0j8 : SpanFeatureComponent (atomOwner ⟨3056,by decide⟩) 125 (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) (⟨141620801,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3056_0_0v (by simp) n3056_0_0t8
private theorem n3056_0_0j9 : SpanFeatureComponent (atomOwner ⟨3056,by decide⟩) 125 (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) (⟨141620801,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3056_0_0v (by simp) n3056_0_0t9
private theorem n3056_0_0j4 : SpanFeatureComponent (atomOwner ⟨3056,by decide⟩) 125 (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) (⟨141620801,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3056_valid endpointValue3057_valid endpointPass3056_4
private theorem n3056_0_0j10 : SpanFeatureComponent (atomOwner ⟨3056,by decide⟩) 125 (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) (⟨141620801,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3056_valid endpointValue3057_valid endpointPass3056_10
theorem atomReplay3056 : Numerics.SpanFeatureBounds (atomOwner ⟨3056,by decide⟩) (atomSpan ⟨3056,by decide⟩) (atomLeft ⟨3056,by decide⟩) (atomRight ⟨3056,by decide⟩) := by
  have hs : atomSpan ⟨3056,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3056,by decide⟩ = (⟨28323943883,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3056,by decide⟩ = (⟨141620801,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3056_0_0j0
  · exact n3056_0_0j1
  · exact n3056_0_0j2
  · exact n3056_0_0j3
  · exact n3056_0_0j4
  · exact n3056_0_0j5
  · exact n3056_0_0j6
  · exact n3056_0_0j7
  · exact n3056_0_0j8
  · exact n3056_0_0j9
  · exact n3056_0_0j10
private theorem n3057_0_0j0 : SpanFeatureComponent (atomOwner ⟨3057,by decide⟩) 125 (⟨141620801,226492416,by decide,by decide⟩ : ℚ) (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3057_0_0v (by simp) n3057_0_0t0
private theorem n3057_0_0j1 : SpanFeatureComponent (atomOwner ⟨3057,by decide⟩) 125 (⟨141620801,226492416,by decide,by decide⟩ : ℚ) (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3057_0_0v (by simp) n3057_0_0t1
private theorem n3057_0_0j2 : SpanFeatureComponent (atomOwner ⟨3057,by decide⟩) 125 (⟨141620801,226492416,by decide,by decide⟩ : ℚ) (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3057_0_0v (by simp) n3057_0_0t2
private theorem n3057_0_0j3 : SpanFeatureComponent (atomOwner ⟨3057,by decide⟩) 125 (⟨141620801,226492416,by decide,by decide⟩ : ℚ) (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3057_0_0v (by simp) n3057_0_0t3
private theorem n3057_0_0j5 : SpanFeatureComponent (atomOwner ⟨3057,by decide⟩) 125 (⟨141620801,226492416,by decide,by decide⟩ : ℚ) (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3057_0_0v (by simp) n3057_0_0t5
private theorem n3057_0_0j6 : SpanFeatureComponent (atomOwner ⟨3057,by decide⟩) 125 (⟨141620801,226492416,by decide,by decide⟩ : ℚ) (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3057_0_0v (fun _ => activeSpan125) n3057_0_0t6
private theorem n3057_0_0j7 : SpanFeatureComponent (atomOwner ⟨3057,by decide⟩) 125 (⟨141620801,226492416,by decide,by decide⟩ : ℚ) (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3057_0_0v (by simp) n3057_0_0t7
private theorem n3057_0_0j8 : SpanFeatureComponent (atomOwner ⟨3057,by decide⟩) 125 (⟨141620801,226492416,by decide,by decide⟩ : ℚ) (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3057_0_0v (by simp) n3057_0_0t8
private theorem n3057_0_0j9 : SpanFeatureComponent (atomOwner ⟨3057,by decide⟩) 125 (⟨141620801,226492416,by decide,by decide⟩ : ℚ) (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3057_0_0v (by simp) n3057_0_0t9
private theorem n3057_0_0j4 : SpanFeatureComponent (atomOwner ⟨3057,by decide⟩) 125 (⟨141620801,226492416,by decide,by decide⟩ : ℚ) (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3057_valid endpointValue3058_valid endpointPass3057_4
private theorem n3057_0_0j10 : SpanFeatureComponent (atomOwner ⟨3057,by decide⟩) 125 (⟨141620801,226492416,by decide,by decide⟩ : ℚ) (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3057_valid endpointValue3058_valid endpointPass3057_10
theorem atomReplay3057 : Numerics.SpanFeatureBounds (atomOwner ⟨3057,by decide⟩) (atomSpan ⟨3057,by decide⟩) (atomLeft ⟨3057,by decide⟩) (atomRight ⟨3057,by decide⟩) := by
  have hs : atomSpan ⟨3057,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3057,by decide⟩ = (⟨141620801,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3057,by decide⟩ = (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3057_0_0j0
  · exact n3057_0_0j1
  · exact n3057_0_0j2
  · exact n3057_0_0j3
  · exact n3057_0_0j4
  · exact n3057_0_0j5
  · exact n3057_0_0j6
  · exact n3057_0_0j7
  · exact n3057_0_0j8
  · exact n3057_0_0j9
  · exact n3057_0_0j10
private theorem n3058_0_0j0 : SpanFeatureComponent (atomOwner ⟨3058,by decide⟩) 125 (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) (⟨1383037,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3058_0_0v (by simp) n3058_0_0t0
private theorem n3058_0_0j1 : SpanFeatureComponent (atomOwner ⟨3058,by decide⟩) 125 (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) (⟨1383037,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3058_0_0v (by simp) n3058_0_0t1
private theorem n3058_0_0j2 : SpanFeatureComponent (atomOwner ⟨3058,by decide⟩) 125 (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) (⟨1383037,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3058_0_0v (by simp) n3058_0_0t2
private theorem n3058_0_0j3 : SpanFeatureComponent (atomOwner ⟨3058,by decide⟩) 125 (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) (⟨1383037,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3058_0_0v (by simp) n3058_0_0t3
private theorem n3058_0_0j5 : SpanFeatureComponent (atomOwner ⟨3058,by decide⟩) 125 (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) (⟨1383037,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3058_0_0v (by simp) n3058_0_0t5
private theorem n3058_0_0j6 : SpanFeatureComponent (atomOwner ⟨3058,by decide⟩) 125 (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) (⟨1383037,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3058_0_0v (fun _ => activeSpan125) n3058_0_0t6
private theorem n3058_0_0j7 : SpanFeatureComponent (atomOwner ⟨3058,by decide⟩) 125 (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) (⟨1383037,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3058_0_0v (by simp) n3058_0_0t7
private theorem n3058_0_0j8 : SpanFeatureComponent (atomOwner ⟨3058,by decide⟩) 125 (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) (⟨1383037,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3058_0_0v (by simp) n3058_0_0t8
private theorem n3058_0_0j9 : SpanFeatureComponent (atomOwner ⟨3058,by decide⟩) 125 (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) (⟨1383037,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3058_0_0v (by simp) n3058_0_0t9
private theorem n3058_0_0j4 : SpanFeatureComponent (atomOwner ⟨3058,by decide⟩) 125 (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) (⟨1383037,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3058_valid endpointValue3059_valid endpointPass3058_4
private theorem n3058_0_0j10 : SpanFeatureComponent (atomOwner ⟨3058,by decide⟩) 125 (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) (⟨1383037,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3058_valid endpointValue3059_valid endpointPass3058_10
theorem atomReplay3058 : Numerics.SpanFeatureBounds (atomOwner ⟨3058,by decide⟩) (atomSpan ⟨3058,by decide⟩) (atomLeft ⟨3058,by decide⟩) (atomRight ⟨3058,by decide⟩) := by
  have hs : atomSpan ⟨3058,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3058,by decide⟩ = (⟨1049051043,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3058,by decide⟩ = (⟨1383037,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3058_0_0j0
  · exact n3058_0_0j1
  · exact n3058_0_0j2
  · exact n3058_0_0j3
  · exact n3058_0_0j4
  · exact n3058_0_0j5
  · exact n3058_0_0j6
  · exact n3058_0_0j7
  · exact n3058_0_0j8
  · exact n3058_0_0j9
  · exact n3058_0_0j10
private theorem n3059_0_0j0 : SpanFeatureComponent (atomOwner ⟨3059,by decide⟩) 125 (⟨1383037,2211840,by decide,by decide⟩ : ℚ) (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3059_0_0v (by simp) n3059_0_0t0
private theorem n3059_0_0j1 : SpanFeatureComponent (atomOwner ⟨3059,by decide⟩) 125 (⟨1383037,2211840,by decide,by decide⟩ : ℚ) (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3059_0_0v (by simp) n3059_0_0t1
private theorem n3059_0_0j2 : SpanFeatureComponent (atomOwner ⟨3059,by decide⟩) 125 (⟨1383037,2211840,by decide,by decide⟩ : ℚ) (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3059_0_0v (by simp) n3059_0_0t2
private theorem n3059_0_0j3 : SpanFeatureComponent (atomOwner ⟨3059,by decide⟩) 125 (⟨1383037,2211840,by decide,by decide⟩ : ℚ) (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3059_0_0v (by simp) n3059_0_0t3
private theorem n3059_0_0j5 : SpanFeatureComponent (atomOwner ⟨3059,by decide⟩) 125 (⟨1383037,2211840,by decide,by decide⟩ : ℚ) (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3059_0_0v (by simp) n3059_0_0t5
private theorem n3059_0_0j6 : SpanFeatureComponent (atomOwner ⟨3059,by decide⟩) 125 (⟨1383037,2211840,by decide,by decide⟩ : ℚ) (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3059_0_0v (fun _ => activeSpan125) n3059_0_0t6
private theorem n3059_0_0j7 : SpanFeatureComponent (atomOwner ⟨3059,by decide⟩) 125 (⟨1383037,2211840,by decide,by decide⟩ : ℚ) (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3059_0_0v (by simp) n3059_0_0t7
private theorem n3059_0_0j8 : SpanFeatureComponent (atomOwner ⟨3059,by decide⟩) 125 (⟨1383037,2211840,by decide,by decide⟩ : ℚ) (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3059_0_0v (by simp) n3059_0_0t8
private theorem n3059_0_0j9 : SpanFeatureComponent (atomOwner ⟨3059,by decide⟩) 125 (⟨1383037,2211840,by decide,by decide⟩ : ℚ) (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3059_0_0v (by simp) n3059_0_0t9
private theorem n3059_0_0j4 : SpanFeatureComponent (atomOwner ⟨3059,by decide⟩) 125 (⟨1383037,2211840,by decide,by decide⟩ : ℚ) (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3059_valid endpointValue3060_valid endpointPass3059_4
private theorem n3059_0_0j10 : SpanFeatureComponent (atomOwner ⟨3059,by decide⟩) 125 (⟨1383037,2211840,by decide,by decide⟩ : ℚ) (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3059_valid endpointValue3060_valid endpointPass3059_10
theorem atomReplay3059 : Numerics.SpanFeatureBounds (atomOwner ⟨3059,by decide⟩) (atomSpan ⟨3059,by decide⟩) (atomLeft ⟨3059,by decide⟩) (atomRight ⟨3059,by decide⟩) := by
  have hs : atomSpan ⟨3059,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3059,by decide⟩ = (⟨1383037,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3059,by decide⟩ = (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3059_0_0j0
  · exact n3059_0_0j1
  · exact n3059_0_0j2
  · exact n3059_0_0j3
  · exact n3059_0_0j4
  · exact n3059_0_0j5
  · exact n3059_0_0j6
  · exact n3059_0_0j7
  · exact n3059_0_0j8
  · exact n3059_0_0j9
  · exact n3059_0_0j10
private theorem n3060_0_0j0 : SpanFeatureComponent (atomOwner ⟨3060,by decide⟩) 125 (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) (⟨131134453,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3060_0_0v (by simp) n3060_0_0t0
private theorem n3060_0_0j1 : SpanFeatureComponent (atomOwner ⟨3060,by decide⟩) 125 (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) (⟨131134453,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3060_0_0v (by simp) n3060_0_0t1
private theorem n3060_0_0j2 : SpanFeatureComponent (atomOwner ⟨3060,by decide⟩) 125 (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) (⟨131134453,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3060_0_0v (by simp) n3060_0_0t2
private theorem n3060_0_0j3 : SpanFeatureComponent (atomOwner ⟨3060,by decide⟩) 125 (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) (⟨131134453,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3060_0_0v (by simp) n3060_0_0t3
private theorem n3060_0_0j5 : SpanFeatureComponent (atomOwner ⟨3060,by decide⟩) 125 (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) (⟨131134453,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3060_0_0v (by simp) n3060_0_0t5
private theorem n3060_0_0j6 : SpanFeatureComponent (atomOwner ⟨3060,by decide⟩) 125 (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) (⟨131134453,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3060_0_0v (fun _ => activeSpan125) n3060_0_0t6
private theorem n3060_0_0j7 : SpanFeatureComponent (atomOwner ⟨3060,by decide⟩) 125 (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) (⟨131134453,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3060_0_0v (by simp) n3060_0_0t7
private theorem n3060_0_0j8 : SpanFeatureComponent (atomOwner ⟨3060,by decide⟩) 125 (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) (⟨131134453,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3060_0_0v (by simp) n3060_0_0t8
private theorem n3060_0_0j9 : SpanFeatureComponent (atomOwner ⟨3060,by decide⟩) 125 (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) (⟨131134453,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3060_0_0v (by simp) n3060_0_0t9
private theorem n3060_0_0j4 : SpanFeatureComponent (atomOwner ⟨3060,by decide⟩) 125 (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) (⟨131134453,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3060_valid endpointValue3061_valid endpointPass3060_4
private theorem n3060_0_0j10 : SpanFeatureComponent (atomOwner ⟨3060,by decide⟩) 125 (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) (⟨131134453,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3060_valid endpointValue3061_valid endpointPass3060_10
theorem atomReplay3060 : Numerics.SpanFeatureBounds (atomOwner ⟨3060,by decide⟩) (atomSpan ⟨3060,by decide⟩) (atomLeft ⟨3060,by decide⟩) (atomRight ⟨3060,by decide⟩) := by
  have hs : atomSpan ⟨3060,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3060,by decide⟩ = (⟨28324818991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3060,by decide⟩ = (⟨131134453,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3060_0_0j0
  · exact n3060_0_0j1
  · exact n3060_0_0j2
  · exact n3060_0_0j3
  · exact n3060_0_0j4
  · exact n3060_0_0j5
  · exact n3060_0_0j6
  · exact n3060_0_0j7
  · exact n3060_0_0j8
  · exact n3060_0_0j9
  · exact n3060_0_0j10
private theorem n3061_0_0j0 : SpanFeatureComponent (atomOwner ⟨3061,by decide⟩) 125 (⟨131134453,209715200,by decide,by decide⟩ : ℚ) (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3061_0_0v (by simp) n3061_0_0t0
private theorem n3061_0_0j1 : SpanFeatureComponent (atomOwner ⟨3061,by decide⟩) 125 (⟨131134453,209715200,by decide,by decide⟩ : ℚ) (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3061_0_0v (by simp) n3061_0_0t1
private theorem n3061_0_0j2 : SpanFeatureComponent (atomOwner ⟨3061,by decide⟩) 125 (⟨131134453,209715200,by decide,by decide⟩ : ℚ) (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3061_0_0v (by simp) n3061_0_0t2
private theorem n3061_0_0j3 : SpanFeatureComponent (atomOwner ⟨3061,by decide⟩) 125 (⟨131134453,209715200,by decide,by decide⟩ : ℚ) (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3061_0_0v (by simp) n3061_0_0t3
private theorem n3061_0_0j5 : SpanFeatureComponent (atomOwner ⟨3061,by decide⟩) 125 (⟨131134453,209715200,by decide,by decide⟩ : ℚ) (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3061_0_0v (by simp) n3061_0_0t5
private theorem n3061_0_0j6 : SpanFeatureComponent (atomOwner ⟨3061,by decide⟩) 125 (⟨131134453,209715200,by decide,by decide⟩ : ℚ) (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3061_0_0v (fun _ => activeSpan125) n3061_0_0t6
private theorem n3061_0_0j7 : SpanFeatureComponent (atomOwner ⟨3061,by decide⟩) 125 (⟨131134453,209715200,by decide,by decide⟩ : ℚ) (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3061_0_0v (by simp) n3061_0_0t7
private theorem n3061_0_0j8 : SpanFeatureComponent (atomOwner ⟨3061,by decide⟩) 125 (⟨131134453,209715200,by decide,by decide⟩ : ℚ) (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3061_0_0v (by simp) n3061_0_0t8
private theorem n3061_0_0j9 : SpanFeatureComponent (atomOwner ⟨3061,by decide⟩) 125 (⟨131134453,209715200,by decide,by decide⟩ : ℚ) (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3061_0_0v (by simp) n3061_0_0t9
private theorem n3061_0_0j4 : SpanFeatureComponent (atomOwner ⟨3061,by decide⟩) 125 (⟨131134453,209715200,by decide,by decide⟩ : ℚ) (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3061_valid endpointValue3062_valid endpointPass3061_4
private theorem n3061_0_0j10 : SpanFeatureComponent (atomOwner ⟨3061,by decide⟩) 125 (⟨131134453,209715200,by decide,by decide⟩ : ℚ) (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3061_valid endpointValue3062_valid endpointPass3061_10
theorem atomReplay3061 : Numerics.SpanFeatureBounds (atomOwner ⟨3061,by decide⟩) (atomSpan ⟨3061,by decide⟩) (atomLeft ⟨3061,by decide⟩) (atomRight ⟨3061,by decide⟩) := by
  have hs : atomSpan ⟨3061,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3061,by decide⟩ = (⟨131134453,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3061,by decide⟩ = (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3061_0_0j0
  · exact n3061_0_0j1
  · exact n3061_0_0j2
  · exact n3061_0_0j3
  · exact n3061_0_0j4
  · exact n3061_0_0j5
  · exact n3061_0_0j6
  · exact n3061_0_0j7
  · exact n3061_0_0j8
  · exact n3061_0_0j9
  · exact n3061_0_0j10
private theorem n3062_0_0j0 : SpanFeatureComponent (atomOwner ⟨3062,by decide⟩) 125 (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) (⟨442585819,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3062_0_0v (by simp) n3062_0_0t0
private theorem n3062_0_0j1 : SpanFeatureComponent (atomOwner ⟨3062,by decide⟩) 125 (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) (⟨442585819,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3062_0_0v (by simp) n3062_0_0t1
private theorem n3062_0_0j2 : SpanFeatureComponent (atomOwner ⟨3062,by decide⟩) 125 (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) (⟨442585819,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3062_0_0v (by simp) n3062_0_0t2
private theorem n3062_0_0j3 : SpanFeatureComponent (atomOwner ⟨3062,by decide⟩) 125 (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) (⟨442585819,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3062_0_0v (by simp) n3062_0_0t3
private theorem n3062_0_0j5 : SpanFeatureComponent (atomOwner ⟨3062,by decide⟩) 125 (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) (⟨442585819,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3062_0_0v (by simp) n3062_0_0t5
private theorem n3062_0_0j6 : SpanFeatureComponent (atomOwner ⟨3062,by decide⟩) 125 (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) (⟨442585819,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3062_0_0v (fun _ => activeSpan125) n3062_0_0t6
private theorem n3062_0_0j7 : SpanFeatureComponent (atomOwner ⟨3062,by decide⟩) 125 (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) (⟨442585819,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3062_0_0v (by simp) n3062_0_0t7
private theorem n3062_0_0j8 : SpanFeatureComponent (atomOwner ⟨3062,by decide⟩) 125 (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) (⟨442585819,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3062_0_0v (by simp) n3062_0_0t8
private theorem n3062_0_0j9 : SpanFeatureComponent (atomOwner ⟨3062,by decide⟩) 125 (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) (⟨442585819,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3062_0_0v (by simp) n3062_0_0t9
private theorem n3062_0_0j4 : SpanFeatureComponent (atomOwner ⟨3062,by decide⟩) 125 (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) (⟨442585819,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3062_valid endpointValue3063_valid endpointPass3062_4
private theorem n3062_0_0j10 : SpanFeatureComponent (atomOwner ⟨3062,by decide⟩) 125 (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) (⟨442585819,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3062_valid endpointValue3063_valid endpointPass3062_10
theorem atomReplay3062 : Numerics.SpanFeatureBounds (atomOwner ⟨3062,by decide⟩) (atomSpan ⟨3062,by decide⟩) (atomLeft ⟨3062,by decide⟩) (atomRight ⟨3062,by decide⟩) := by
  have hs : atomSpan ⟨3062,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3062,by decide⟩ = (⟨1133010653,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3062,by decide⟩ = (⟨442585819,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3062_0_0j0
  · exact n3062_0_0j1
  · exact n3062_0_0j2
  · exact n3062_0_0j3
  · exact n3062_0_0j4
  · exact n3062_0_0j5
  · exact n3062_0_0j6
  · exact n3062_0_0j7
  · exact n3062_0_0j8
  · exact n3062_0_0j9
  · exact n3062_0_0j10
private theorem n3063_0_0j0 : SpanFeatureComponent (atomOwner ⟨3063,by decide⟩) 125 (⟨442585819,707788800,by decide,by decide⟩ : ℚ) (⟨209820149,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3063_0_0v (by simp) n3063_0_0t0
private theorem n3063_0_0j1 : SpanFeatureComponent (atomOwner ⟨3063,by decide⟩) 125 (⟨442585819,707788800,by decide,by decide⟩ : ℚ) (⟨209820149,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3063_0_0v (by simp) n3063_0_0t1
private theorem n3063_0_0j2 : SpanFeatureComponent (atomOwner ⟨3063,by decide⟩) 125 (⟨442585819,707788800,by decide,by decide⟩ : ℚ) (⟨209820149,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3063_0_0v (by simp) n3063_0_0t2
private theorem n3063_0_0j3 : SpanFeatureComponent (atomOwner ⟨3063,by decide⟩) 125 (⟨442585819,707788800,by decide,by decide⟩ : ℚ) (⟨209820149,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3063_0_0v (by simp) n3063_0_0t3
private theorem n3063_0_0j5 : SpanFeatureComponent (atomOwner ⟨3063,by decide⟩) 125 (⟨442585819,707788800,by decide,by decide⟩ : ℚ) (⟨209820149,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3063_0_0v (by simp) n3063_0_0t5
private theorem n3063_0_0j6 : SpanFeatureComponent (atomOwner ⟨3063,by decide⟩) 125 (⟨442585819,707788800,by decide,by decide⟩ : ℚ) (⟨209820149,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3063_0_0v (fun _ => activeSpan125) n3063_0_0t6
private theorem n3063_0_0j7 : SpanFeatureComponent (atomOwner ⟨3063,by decide⟩) 125 (⟨442585819,707788800,by decide,by decide⟩ : ℚ) (⟨209820149,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3063_0_0v (by simp) n3063_0_0t7
private theorem n3063_0_0j8 : SpanFeatureComponent (atomOwner ⟨3063,by decide⟩) 125 (⟨442585819,707788800,by decide,by decide⟩ : ℚ) (⟨209820149,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3063_0_0v (by simp) n3063_0_0t8
private theorem n3063_0_0j9 : SpanFeatureComponent (atomOwner ⟨3063,by decide⟩) 125 (⟨442585819,707788800,by decide,by decide⟩ : ℚ) (⟨209820149,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3063_0_0v (by simp) n3063_0_0t9
private theorem n3063_0_0j4 : SpanFeatureComponent (atomOwner ⟨3063,by decide⟩) 125 (⟨442585819,707788800,by decide,by decide⟩ : ℚ) (⟨209820149,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3063_valid endpointValue3064_valid endpointPass3063_4
private theorem n3063_0_0j10 : SpanFeatureComponent (atomOwner ⟨3063,by decide⟩) 125 (⟨442585819,707788800,by decide,by decide⟩ : ℚ) (⟨209820149,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3063_valid endpointValue3064_valid endpointPass3063_10
theorem atomReplay3063 : Numerics.SpanFeatureBounds (atomOwner ⟨3063,by decide⟩) (atomSpan ⟨3063,by decide⟩) (atomLeft ⟨3063,by decide⟩) (atomRight ⟨3063,by decide⟩) := by
  have hs : atomSpan ⟨3063,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3063,by decide⟩ = (⟨442585819,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3063,by decide⟩ = (⟨209820149,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3063_0_0j0
  · exact n3063_0_0j1
  · exact n3063_0_0j2
  · exact n3063_0_0j3
  · exact n3063_0_0j4
  · exact n3063_0_0j5
  · exact n3063_0_0j6
  · exact n3063_0_0j7
  · exact n3063_0_0j8
  · exact n3063_0_0j9
  · exact n3063_0_0j10
private theorem n3064_0_0j0 : SpanFeatureComponent (atomOwner ⟨3064,by decide⟩) 125 (⟨209820149,335544320,by decide,by decide⟩ : ℚ) (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3064_0_0v (by simp) n3064_0_0t0
private theorem n3064_0_0j1 : SpanFeatureComponent (atomOwner ⟨3064,by decide⟩) 125 (⟨209820149,335544320,by decide,by decide⟩ : ℚ) (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3064_0_0v (by simp) n3064_0_0t1
private theorem n3064_0_0j2 : SpanFeatureComponent (atomOwner ⟨3064,by decide⟩) 125 (⟨209820149,335544320,by decide,by decide⟩ : ℚ) (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3064_0_0v (by simp) n3064_0_0t2
private theorem n3064_0_0j3 : SpanFeatureComponent (atomOwner ⟨3064,by decide⟩) 125 (⟨209820149,335544320,by decide,by decide⟩ : ℚ) (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3064_0_0v (by simp) n3064_0_0t3
private theorem n3064_0_0j5 : SpanFeatureComponent (atomOwner ⟨3064,by decide⟩) 125 (⟨209820149,335544320,by decide,by decide⟩ : ℚ) (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3064_0_0v (by simp) n3064_0_0t5
private theorem n3064_0_0j6 : SpanFeatureComponent (atomOwner ⟨3064,by decide⟩) 125 (⟨209820149,335544320,by decide,by decide⟩ : ℚ) (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3064_0_0v (fun _ => activeSpan125) n3064_0_0t6
private theorem n3064_0_0j7 : SpanFeatureComponent (atomOwner ⟨3064,by decide⟩) 125 (⟨209820149,335544320,by decide,by decide⟩ : ℚ) (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3064_0_0v (by simp) n3064_0_0t7
private theorem n3064_0_0j8 : SpanFeatureComponent (atomOwner ⟨3064,by decide⟩) 125 (⟨209820149,335544320,by decide,by decide⟩ : ℚ) (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3064_0_0v (by simp) n3064_0_0t8
private theorem n3064_0_0j9 : SpanFeatureComponent (atomOwner ⟨3064,by decide⟩) 125 (⟨209820149,335544320,by decide,by decide⟩ : ℚ) (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3064_0_0v (by simp) n3064_0_0t9
private theorem n3064_0_0j4 : SpanFeatureComponent (atomOwner ⟨3064,by decide⟩) 125 (⟨209820149,335544320,by decide,by decide⟩ : ℚ) (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3064_valid endpointValue3065_valid endpointPass3064_4
private theorem n3064_0_0j10 : SpanFeatureComponent (atomOwner ⟨3064,by decide⟩) 125 (⟨209820149,335544320,by decide,by decide⟩ : ℚ) (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3064_valid endpointValue3065_valid endpointPass3064_10
theorem atomReplay3064 : Numerics.SpanFeatureBounds (atomOwner ⟨3064,by decide⟩) (atomSpan ⟨3064,by decide⟩) (atomLeft ⟨3064,by decide⟩) (atomRight ⟨3064,by decide⟩) := by
  have hs : atomSpan ⟨3064,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3064,by decide⟩ = (⟨209820149,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3064,by decide⟩ = (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3064_0_0j0
  · exact n3064_0_0j1
  · exact n3064_0_0j2
  · exact n3064_0_0j3
  · exact n3064_0_0j4
  · exact n3064_0_0j5
  · exact n3064_0_0j6
  · exact n3064_0_0j7
  · exact n3064_0_0j8
  · exact n3064_0_0j9
  · exact n3064_0_0j10
private theorem n3065_0_0j0 : SpanFeatureComponent (atomOwner ⟨3065,by decide⟩) 125 (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3065_0_0v (by simp) n3065_0_0t0
private theorem n3065_0_0j1 : SpanFeatureComponent (atomOwner ⟨3065,by decide⟩) 125 (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3065_0_0v (by simp) n3065_0_0t1
private theorem n3065_0_0j2 : SpanFeatureComponent (atomOwner ⟨3065,by decide⟩) 125 (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3065_0_0v (by simp) n3065_0_0t2
private theorem n3065_0_0j3 : SpanFeatureComponent (atomOwner ⟨3065,by decide⟩) 125 (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3065_0_0v (by simp) n3065_0_0t3
private theorem n3065_0_0j5 : SpanFeatureComponent (atomOwner ⟨3065,by decide⟩) 125 (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3065_0_0v (by simp) n3065_0_0t5
private theorem n3065_0_0j6 : SpanFeatureComponent (atomOwner ⟨3065,by decide⟩) 125 (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3065_0_0v (fun _ => activeSpan125) n3065_0_0t6
private theorem n3065_0_0j7 : SpanFeatureComponent (atomOwner ⟨3065,by decide⟩) 125 (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3065_0_0v (by simp) n3065_0_0t7
private theorem n3065_0_0j8 : SpanFeatureComponent (atomOwner ⟨3065,by decide⟩) 125 (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3065_0_0v (by simp) n3065_0_0t8
private theorem n3065_0_0j9 : SpanFeatureComponent (atomOwner ⟨3065,by decide⟩) 125 (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3065_0_0v (by simp) n3065_0_0t9
private theorem n3065_0_0j4 : SpanFeatureComponent (atomOwner ⟨3065,by decide⟩) 125 (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3065_valid endpointValue3066_valid endpointPass3065_4
private theorem n3065_0_0j10 : SpanFeatureComponent (atomOwner ⟨3065,by decide⟩) 125 (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3065_valid endpointValue3066_valid endpointPass3065_10
theorem atomReplay3065 : Numerics.SpanFeatureBounds (atomOwner ⟨3065,by decide⟩) (atomSpan ⟨3065,by decide⟩) (atomLeft ⟨3065,by decide⟩) (atomRight ⟨3065,by decide⟩) := by
  have hs : atomSpan ⟨3065,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3065,by decide⟩ = (⟨3540743677,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3065,by decide⟩ = (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3065_0_0j0
  · exact n3065_0_0j1
  · exact n3065_0_0j2
  · exact n3065_0_0j3
  · exact n3065_0_0j4
  · exact n3065_0_0j5
  · exact n3065_0_0j6
  · exact n3065_0_0j7
  · exact n3065_0_0j8
  · exact n3065_0_0j9
  · exact n3065_0_0j10
private theorem n3066_0_0j0 : SpanFeatureComponent (atomOwner ⟨3066,by decide⟩) 125 (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) (⟨81963,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3066_0_0v (by simp) n3066_0_0t0
private theorem n3066_0_0j1 : SpanFeatureComponent (atomOwner ⟨3066,by decide⟩) 125 (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) (⟨81963,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3066_0_0v (by simp) n3066_0_0t1
private theorem n3066_0_0j2 : SpanFeatureComponent (atomOwner ⟨3066,by decide⟩) 125 (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) (⟨81963,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3066_0_0v (by simp) n3066_0_0t2
private theorem n3066_0_0j3 : SpanFeatureComponent (atomOwner ⟨3066,by decide⟩) 125 (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) (⟨81963,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3066_0_0v (by simp) n3066_0_0t3
private theorem n3066_0_0j5 : SpanFeatureComponent (atomOwner ⟨3066,by decide⟩) 125 (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) (⟨81963,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3066_0_0v (by simp) n3066_0_0t5
private theorem n3066_0_0j6 : SpanFeatureComponent (atomOwner ⟨3066,by decide⟩) 125 (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) (⟨81963,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3066_0_0v (fun _ => activeSpan125) n3066_0_0t6
private theorem n3066_0_0j7 : SpanFeatureComponent (atomOwner ⟨3066,by decide⟩) 125 (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) (⟨81963,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3066_0_0v (by simp) n3066_0_0t7
private theorem n3066_0_0j8 : SpanFeatureComponent (atomOwner ⟨3066,by decide⟩) 125 (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) (⟨81963,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3066_0_0v (by simp) n3066_0_0t8
private theorem n3066_0_0j9 : SpanFeatureComponent (atomOwner ⟨3066,by decide⟩) 125 (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) (⟨81963,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3066_0_0v (by simp) n3066_0_0t9
private theorem n3066_0_0j4 : SpanFeatureComponent (atomOwner ⟨3066,by decide⟩) 125 (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) (⟨81963,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3066_valid endpointValue3067_valid endpointPass3066_4
private theorem n3066_0_0j10 : SpanFeatureComponent (atomOwner ⟨3066,by decide⟩) 125 (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) (⟨81963,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3066_valid endpointValue3067_valid endpointPass3066_10
theorem atomReplay3066 : Numerics.SpanFeatureBounds (atomOwner ⟨3066,by decide⟩) (atomSpan ⟨3066,by decide⟩) (atomLeft ⟨3066,by decide⟩) (atomRight ⟨3066,by decide⟩) := by
  have hs : atomSpan ⟨3066,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3066,by decide⟩ = (⟨28326180313,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3066,by decide⟩ = (⟨81963,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3066_0_0j0
  · exact n3066_0_0j1
  · exact n3066_0_0j2
  · exact n3066_0_0j3
  · exact n3066_0_0j4
  · exact n3066_0_0j5
  · exact n3066_0_0j6
  · exact n3066_0_0j7
  · exact n3066_0_0j8
  · exact n3066_0_0j9
  · exact n3066_0_0j10
private theorem n3067_0_0j0 : SpanFeatureComponent (atomOwner ⟨3067,by decide⟩) 125 (⟨81963,131072,by decide,by decide⟩ : ℚ) (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3067_0_0v (by simp) n3067_0_0t0
private theorem n3067_0_0j1 : SpanFeatureComponent (atomOwner ⟨3067,by decide⟩) 125 (⟨81963,131072,by decide,by decide⟩ : ℚ) (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3067_0_0v (by simp) n3067_0_0t1
private theorem n3067_0_0j2 : SpanFeatureComponent (atomOwner ⟨3067,by decide⟩) 125 (⟨81963,131072,by decide,by decide⟩ : ℚ) (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3067_0_0v (by simp) n3067_0_0t2
private theorem n3067_0_0j3 : SpanFeatureComponent (atomOwner ⟨3067,by decide⟩) 125 (⟨81963,131072,by decide,by decide⟩ : ℚ) (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3067_0_0v (by simp) n3067_0_0t3
private theorem n3067_0_0j5 : SpanFeatureComponent (atomOwner ⟨3067,by decide⟩) 125 (⟨81963,131072,by decide,by decide⟩ : ℚ) (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3067_0_0v (by simp) n3067_0_0t5
private theorem n3067_0_0j6 : SpanFeatureComponent (atomOwner ⟨3067,by decide⟩) 125 (⟨81963,131072,by decide,by decide⟩ : ℚ) (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3067_0_0v (fun _ => activeSpan125) n3067_0_0t6
private theorem n3067_0_0j7 : SpanFeatureComponent (atomOwner ⟨3067,by decide⟩) 125 (⟨81963,131072,by decide,by decide⟩ : ℚ) (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3067_0_0v (by simp) n3067_0_0t7
private theorem n3067_0_0j8 : SpanFeatureComponent (atomOwner ⟨3067,by decide⟩) 125 (⟨81963,131072,by decide,by decide⟩ : ℚ) (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3067_0_0v (by simp) n3067_0_0t8
private theorem n3067_0_0j9 : SpanFeatureComponent (atomOwner ⟨3067,by decide⟩) 125 (⟨81963,131072,by decide,by decide⟩ : ℚ) (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3067_0_0v (by simp) n3067_0_0t9
private theorem n3067_0_0j4 : SpanFeatureComponent (atomOwner ⟨3067,by decide⟩) 125 (⟨81963,131072,by decide,by decide⟩ : ℚ) (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3067_valid endpointValue3068_valid endpointPass3067_4
private theorem n3067_0_0j10 : SpanFeatureComponent (atomOwner ⟨3067,by decide⟩) 125 (⟨81963,131072,by decide,by decide⟩ : ℚ) (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3067_valid endpointValue3068_valid endpointPass3067_10
theorem atomReplay3067 : Numerics.SpanFeatureBounds (atomOwner ⟨3067,by decide⟩) (atomSpan ⟨3067,by decide⟩) (atomLeft ⟨3067,by decide⟩) (atomRight ⟨3067,by decide⟩) := by
  have hs : atomSpan ⟨3067,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3067,by decide⟩ = (⟨81963,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3067,by decide⟩ = (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3067_0_0j0
  · exact n3067_0_0j1
  · exact n3067_0_0j2
  · exact n3067_0_0j3
  · exact n3067_0_0j4
  · exact n3067_0_0j5
  · exact n3067_0_0j6
  · exact n3067_0_0j7
  · exact n3067_0_0j8
  · exact n3067_0_0j9
  · exact n3067_0_0j10
private theorem n3068_0_0j0 : SpanFeatureComponent (atomOwner ⟨3068,by decide⟩) 125 (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3068_0_0v (by simp) n3068_0_0t0
private theorem n3068_0_0j1 : SpanFeatureComponent (atomOwner ⟨3068,by decide⟩) 125 (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3068_0_0v (by simp) n3068_0_0t1
private theorem n3068_0_0j2 : SpanFeatureComponent (atomOwner ⟨3068,by decide⟩) 125 (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3068_0_0v (by simp) n3068_0_0t2
private theorem n3068_0_0j3 : SpanFeatureComponent (atomOwner ⟨3068,by decide⟩) 125 (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3068_0_0v (by simp) n3068_0_0t3
private theorem n3068_0_0j5 : SpanFeatureComponent (atomOwner ⟨3068,by decide⟩) 125 (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3068_0_0v (by simp) n3068_0_0t5
private theorem n3068_0_0j6 : SpanFeatureComponent (atomOwner ⟨3068,by decide⟩) 125 (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3068_0_0v (fun _ => activeSpan125) n3068_0_0t6
private theorem n3068_0_0j7 : SpanFeatureComponent (atomOwner ⟨3068,by decide⟩) 125 (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3068_0_0v (by simp) n3068_0_0t7
private theorem n3068_0_0j8 : SpanFeatureComponent (atomOwner ⟨3068,by decide⟩) 125 (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3068_0_0v (by simp) n3068_0_0t8
private theorem n3068_0_0j9 : SpanFeatureComponent (atomOwner ⟨3068,by decide⟩) 125 (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3068_0_0v (by simp) n3068_0_0t9
private theorem n3068_0_0j4 : SpanFeatureComponent (atomOwner ⟨3068,by decide⟩) 125 (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3068_valid endpointValue3069_valid endpointPass3068_4
private theorem n3068_0_0j10 : SpanFeatureComponent (atomOwner ⟨3068,by decide⟩) 125 (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3068_valid endpointValue3069_valid endpointPass3068_10
theorem atomReplay3068 : Numerics.SpanFeatureBounds (atomOwner ⟨3068,by decide⟩) (atomSpan ⟨3068,by decide⟩) (atomLeft ⟨3068,by decide⟩) (atomRight ⟨3068,by decide⟩) := by
  have hs : atomSpan ⟨3068,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3068,by decide⟩ = (⟨28326646871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3068,by decide⟩ = (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3068_0_0j0
  · exact n3068_0_0j1
  · exact n3068_0_0j2
  · exact n3068_0_0j3
  · exact n3068_0_0j4
  · exact n3068_0_0j5
  · exact n3068_0_0j6
  · exact n3068_0_0j7
  · exact n3068_0_0j8
  · exact n3068_0_0j9
  · exact n3068_0_0j10
private theorem n3069_0_0j0 : SpanFeatureComponent (atomOwner ⟨3069,by decide⟩) 125 (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3069_0_0v (by simp) n3069_0_0t0
private theorem n3069_0_0j1 : SpanFeatureComponent (atomOwner ⟨3069,by decide⟩) 125 (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3069_0_0v (by simp) n3069_0_0t1
private theorem n3069_0_0j2 : SpanFeatureComponent (atomOwner ⟨3069,by decide⟩) 125 (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3069_0_0v (by simp) n3069_0_0t2
private theorem n3069_0_0j3 : SpanFeatureComponent (atomOwner ⟨3069,by decide⟩) 125 (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3069_0_0v (by simp) n3069_0_0t3
private theorem n3069_0_0j5 : SpanFeatureComponent (atomOwner ⟨3069,by decide⟩) 125 (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3069_0_0v (by simp) n3069_0_0t5
private theorem n3069_0_0j6 : SpanFeatureComponent (atomOwner ⟨3069,by decide⟩) 125 (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3069_0_0v (fun _ => activeSpan125) n3069_0_0t6
private theorem n3069_0_0j7 : SpanFeatureComponent (atomOwner ⟨3069,by decide⟩) 125 (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3069_0_0v (by simp) n3069_0_0t7
private theorem n3069_0_0j8 : SpanFeatureComponent (atomOwner ⟨3069,by decide⟩) 125 (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3069_0_0v (by simp) n3069_0_0t8
private theorem n3069_0_0j9 : SpanFeatureComponent (atomOwner ⟨3069,by decide⟩) 125 (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3069_0_0v (by simp) n3069_0_0t9
private theorem n3069_0_0j4 : SpanFeatureComponent (atomOwner ⟨3069,by decide⟩) 125 (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3069_valid endpointValue3070_valid endpointPass3069_4
private theorem n3069_0_0j10 : SpanFeatureComponent (atomOwner ⟨3069,by decide⟩) 125 (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3069_valid endpointValue3070_valid endpointPass3069_10
theorem atomReplay3069 : Numerics.SpanFeatureBounds (atomOwner ⟨3069,by decide⟩) (atomSpan ⟨3069,by decide⟩) (atomLeft ⟨3069,by decide⟩) (atomRight ⟨3069,by decide⟩) := by
  have hs : atomSpan ⟨3069,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3069,by decide⟩ = (⟨708172063,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3069,by decide⟩ = (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3069_0_0j0
  · exact n3069_0_0j1
  · exact n3069_0_0j2
  · exact n3069_0_0j3
  · exact n3069_0_0j4
  · exact n3069_0_0j5
  · exact n3069_0_0j6
  · exact n3069_0_0j7
  · exact n3069_0_0j8
  · exact n3069_0_0j9
  · exact n3069_0_0j10
private theorem n3070_0_0j0 : SpanFeatureComponent (atomOwner ⟨3070,by decide⟩) 125 (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) (⟨442614977,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3070_0_0v (by simp) n3070_0_0t0
private theorem n3070_0_0j1 : SpanFeatureComponent (atomOwner ⟨3070,by decide⟩) 125 (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) (⟨442614977,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3070_0_0v (by simp) n3070_0_0t1
private theorem n3070_0_0j2 : SpanFeatureComponent (atomOwner ⟨3070,by decide⟩) 125 (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) (⟨442614977,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3070_0_0v (by simp) n3070_0_0t2
private theorem n3070_0_0j3 : SpanFeatureComponent (atomOwner ⟨3070,by decide⟩) 125 (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) (⟨442614977,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3070_0_0v (by simp) n3070_0_0t3
private theorem n3070_0_0j5 : SpanFeatureComponent (atomOwner ⟨3070,by decide⟩) 125 (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) (⟨442614977,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3070_0_0v (by simp) n3070_0_0t5
private theorem n3070_0_0j6 : SpanFeatureComponent (atomOwner ⟨3070,by decide⟩) 125 (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) (⟨442614977,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3070_0_0v (fun _ => activeSpan125) n3070_0_0t6
private theorem n3070_0_0j7 : SpanFeatureComponent (atomOwner ⟨3070,by decide⟩) 125 (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) (⟨442614977,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3070_0_0v (by simp) n3070_0_0t7
private theorem n3070_0_0j8 : SpanFeatureComponent (atomOwner ⟨3070,by decide⟩) 125 (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) (⟨442614977,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3070_0_0v (by simp) n3070_0_0t8
private theorem n3070_0_0j9 : SpanFeatureComponent (atomOwner ⟨3070,by decide⟩) 125 (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) (⟨442614977,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3070_0_0v (by simp) n3070_0_0t9
private theorem n3070_0_0j4 : SpanFeatureComponent (atomOwner ⟨3070,by decide⟩) 125 (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) (⟨442614977,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3070_valid endpointValue3071_valid endpointPass3070_4
private theorem n3070_0_0j10 : SpanFeatureComponent (atomOwner ⟨3070,by decide⟩) 125 (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) (⟨442614977,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3070_valid endpointValue3071_valid endpointPass3070_10
theorem atomReplay3070 : Numerics.SpanFeatureBounds (atomOwner ⟨3070,by decide⟩) (atomSpan ⟨3070,by decide⟩) (atomLeft ⟨3070,by decide⟩) (atomRight ⟨3070,by decide⟩) := by
  have hs : atomSpan ⟨3070,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3070,by decide⟩ = (⟨1049152583,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3070,by decide⟩ = (⟨442614977,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3070_0_0j0
  · exact n3070_0_0j1
  · exact n3070_0_0j2
  · exact n3070_0_0j3
  · exact n3070_0_0j4
  · exact n3070_0_0j5
  · exact n3070_0_0j6
  · exact n3070_0_0j7
  · exact n3070_0_0j8
  · exact n3070_0_0j9
  · exact n3070_0_0j10
private theorem n3071_0_0j0 : SpanFeatureComponent (atomOwner ⟨3071,by decide⟩) 125 (⟨442614977,707788800,by decide,by decide⟩ : ℚ) (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3071_0_0v (by simp) n3071_0_0t0
private theorem n3071_0_0j1 : SpanFeatureComponent (atomOwner ⟨3071,by decide⟩) 125 (⟨442614977,707788800,by decide,by decide⟩ : ℚ) (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3071_0_0v (by simp) n3071_0_0t1
private theorem n3071_0_0j2 : SpanFeatureComponent (atomOwner ⟨3071,by decide⟩) 125 (⟨442614977,707788800,by decide,by decide⟩ : ℚ) (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3071_0_0v (by simp) n3071_0_0t2
private theorem n3071_0_0j3 : SpanFeatureComponent (atomOwner ⟨3071,by decide⟩) 125 (⟨442614977,707788800,by decide,by decide⟩ : ℚ) (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3071_0_0v (by simp) n3071_0_0t3
private theorem n3071_0_0j5 : SpanFeatureComponent (atomOwner ⟨3071,by decide⟩) 125 (⟨442614977,707788800,by decide,by decide⟩ : ℚ) (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3071_0_0v (by simp) n3071_0_0t5
private theorem n3071_0_0j6 : SpanFeatureComponent (atomOwner ⟨3071,by decide⟩) 125 (⟨442614977,707788800,by decide,by decide⟩ : ℚ) (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3071_0_0v (fun _ => activeSpan125) n3071_0_0t6
private theorem n3071_0_0j7 : SpanFeatureComponent (atomOwner ⟨3071,by decide⟩) 125 (⟨442614977,707788800,by decide,by decide⟩ : ℚ) (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3071_0_0v (by simp) n3071_0_0t7
private theorem n3071_0_0j8 : SpanFeatureComponent (atomOwner ⟨3071,by decide⟩) 125 (⟨442614977,707788800,by decide,by decide⟩ : ℚ) (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3071_0_0v (by simp) n3071_0_0t8
private theorem n3071_0_0j9 : SpanFeatureComponent (atomOwner ⟨3071,by decide⟩) 125 (⟨442614977,707788800,by decide,by decide⟩ : ℚ) (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3071_0_0v (by simp) n3071_0_0t9
private theorem n3071_0_0j4 : SpanFeatureComponent (atomOwner ⟨3071,by decide⟩) 125 (⟨442614977,707788800,by decide,by decide⟩ : ℚ) (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3071_valid endpointValue3072_valid endpointPass3071_4
private theorem n3071_0_0j10 : SpanFeatureComponent (atomOwner ⟨3071,by decide⟩) 125 (⟨442614977,707788800,by decide,by decide⟩ : ℚ) (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3071_valid endpointValue3072_valid endpointPass3071_10
theorem atomReplay3071 : Numerics.SpanFeatureBounds (atomOwner ⟨3071,by decide⟩) (atomSpan ⟨3071,by decide⟩) (atomLeft ⟨3071,by decide⟩) (atomRight ⟨3071,by decide⟩) := by
  have hs : atomSpan ⟨3071,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3071,by decide⟩ = (⟨442614977,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3071,by decide⟩ = (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3071_0_0j0
  · exact n3071_0_0j1
  · exact n3071_0_0j2
  · exact n3071_0_0j3
  · exact n3071_0_0j4
  · exact n3071_0_0j5
  · exact n3071_0_0j6
  · exact n3071_0_0j7
  · exact n3071_0_0j8
  · exact n3071_0_0j9
  · exact n3071_0_0j10

theorem replayPart95 : CoversIndices AtomReplayed 3040 3072 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3040 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3040
  · intro h
    exact atomReplay3041
  · intro h
    exact atomReplay3042
  · intro h
    exact atomReplay3043
  · intro h
    exact atomReplay3044
  · intro h
    exact atomReplay3045
  · intro h
    exact atomReplay3046
  · intro h
    exact atomReplay3047
  · intro h
    exact atomReplay3048
  · intro h
    exact atomReplay3049
  · intro h
    exact atomReplay3050
  · intro h
    exact atomReplay3051
  · intro h
    exact atomReplay3052
  · intro h
    exact atomReplay3053
  · intro h
    exact atomReplay3054
  · intro h
    exact atomReplay3055
  · intro h
    exact atomReplay3056
  · intro h
    exact atomReplay3057
  · intro h
    exact atomReplay3058
  · intro h
    exact atomReplay3059
  · intro h
    exact atomReplay3060
  · intro h
    exact atomReplay3061
  · intro h
    exact atomReplay3062
  · intro h
    exact atomReplay3063
  · intro h
    exact atomReplay3064
  · intro h
    exact atomReplay3065
  · intro h
    exact atomReplay3066
  · intro h
    exact atomReplay3067
  · intro h
    exact atomReplay3068
  · intro h
    exact atomReplay3069
  · intro h
    exact atomReplay3070
  · intro h
    exact atomReplay3071
end Frankl.CertificateFeature
