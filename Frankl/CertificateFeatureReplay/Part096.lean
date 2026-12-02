import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part096
import Frankl.CertificateFeatureReplay.Part094
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3072_0_0j0 : SpanFeatureComponent (atomOwner ⟨3072,by decide⟩) 125 (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) (⟨131147411,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3072_0_0v (by simp) n3072_0_0t0
private theorem n3072_0_0j1 : SpanFeatureComponent (atomOwner ⟨3072,by decide⟩) 125 (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) (⟨131147411,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3072_0_0v (by simp) n3072_0_0t1
private theorem n3072_0_0j2 : SpanFeatureComponent (atomOwner ⟨3072,by decide⟩) 125 (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) (⟨131147411,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3072_0_0v (by simp) n3072_0_0t2
private theorem n3072_0_0j3 : SpanFeatureComponent (atomOwner ⟨3072,by decide⟩) 125 (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) (⟨131147411,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3072_0_0v (by simp) n3072_0_0t3
private theorem n3072_0_0j5 : SpanFeatureComponent (atomOwner ⟨3072,by decide⟩) 125 (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) (⟨131147411,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3072_0_0v (by simp) n3072_0_0t5
private theorem n3072_0_0j6 : SpanFeatureComponent (atomOwner ⟨3072,by decide⟩) 125 (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) (⟨131147411,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3072_0_0v (fun _ => activeSpan125) n3072_0_0t6
private theorem n3072_0_0j7 : SpanFeatureComponent (atomOwner ⟨3072,by decide⟩) 125 (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) (⟨131147411,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3072_0_0v (by simp) n3072_0_0t7
private theorem n3072_0_0j8 : SpanFeatureComponent (atomOwner ⟨3072,by decide⟩) 125 (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) (⟨131147411,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3072_0_0v (by simp) n3072_0_0t8
private theorem n3072_0_0j9 : SpanFeatureComponent (atomOwner ⟨3072,by decide⟩) 125 (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) (⟨131147411,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3072_0_0v (by simp) n3072_0_0t9
private theorem n3072_0_0j4 : SpanFeatureComponent (atomOwner ⟨3072,by decide⟩) 125 (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) (⟨131147411,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3072_valid endpointValue3073_valid endpointPass3072_4
private theorem n3072_0_0j10 : SpanFeatureComponent (atomOwner ⟨3072,by decide⟩) 125 (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) (⟨131147411,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3072_valid endpointValue3073_valid endpointPass3072_10
theorem atomReplay3072 : Numerics.SpanFeatureBounds (atomOwner ⟨3072,by decide⟩) (atomSpan ⟨3072,by decide⟩) (atomLeft ⟨3072,by decide⟩) (atomRight ⟨3072,by decide⟩) := by
  have hs : atomSpan ⟨3072,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3072,by decide⟩ = (⟨1133103955,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3072,by decide⟩ = (⟨131147411,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3072_0_0j0
  · exact n3072_0_0j1
  · exact n3072_0_0j2
  · exact n3072_0_0j3
  · exact n3072_0_0j4
  · exact n3072_0_0j5
  · exact n3072_0_0j6
  · exact n3072_0_0j7
  · exact n3072_0_0j8
  · exact n3072_0_0j9
  · exact n3072_0_0j10
private theorem n3073_0_0j0 : SpanFeatureComponent (atomOwner ⟨3073,by decide⟩) 125 (⟨131147411,209715200,by decide,by decide⟩ : ℚ) (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3073_0_0v (by simp) n3073_0_0t0
private theorem n3073_0_0j1 : SpanFeatureComponent (atomOwner ⟨3073,by decide⟩) 125 (⟨131147411,209715200,by decide,by decide⟩ : ℚ) (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3073_0_0v (by simp) n3073_0_0t1
private theorem n3073_0_0j2 : SpanFeatureComponent (atomOwner ⟨3073,by decide⟩) 125 (⟨131147411,209715200,by decide,by decide⟩ : ℚ) (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3073_0_0v (by simp) n3073_0_0t2
private theorem n3073_0_0j3 : SpanFeatureComponent (atomOwner ⟨3073,by decide⟩) 125 (⟨131147411,209715200,by decide,by decide⟩ : ℚ) (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3073_0_0v (by simp) n3073_0_0t3
private theorem n3073_0_0j5 : SpanFeatureComponent (atomOwner ⟨3073,by decide⟩) 125 (⟨131147411,209715200,by decide,by decide⟩ : ℚ) (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3073_0_0v (by simp) n3073_0_0t5
private theorem n3073_0_0j6 : SpanFeatureComponent (atomOwner ⟨3073,by decide⟩) 125 (⟨131147411,209715200,by decide,by decide⟩ : ℚ) (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3073_0_0v (fun _ => activeSpan125) n3073_0_0t6
private theorem n3073_0_0j7 : SpanFeatureComponent (atomOwner ⟨3073,by decide⟩) 125 (⟨131147411,209715200,by decide,by decide⟩ : ℚ) (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3073_0_0v (by simp) n3073_0_0t7
private theorem n3073_0_0j8 : SpanFeatureComponent (atomOwner ⟨3073,by decide⟩) 125 (⟨131147411,209715200,by decide,by decide⟩ : ℚ) (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3073_0_0v (by simp) n3073_0_0t8
private theorem n3073_0_0j9 : SpanFeatureComponent (atomOwner ⟨3073,by decide⟩) 125 (⟨131147411,209715200,by decide,by decide⟩ : ℚ) (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3073_0_0v (by simp) n3073_0_0t9
private theorem n3073_0_0j4 : SpanFeatureComponent (atomOwner ⟨3073,by decide⟩) 125 (⟨131147411,209715200,by decide,by decide⟩ : ℚ) (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3073_valid endpointValue3074_valid endpointPass3073_4
private theorem n3073_0_0j10 : SpanFeatureComponent (atomOwner ⟨3073,by decide⟩) 125 (⟨131147411,209715200,by decide,by decide⟩ : ℚ) (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3073_valid endpointValue3074_valid endpointPass3073_10
theorem atomReplay3073 : Numerics.SpanFeatureBounds (atomOwner ⟨3073,by decide⟩) (atomSpan ⟨3073,by decide⟩) (atomLeft ⟨3073,by decide⟩) (atomRight ⟨3073,by decide⟩) := by
  have hs : atomSpan ⟨3073,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3073,by decide⟩ = (⟨131147411,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3073,by decide⟩ = (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3073_0_0j0
  · exact n3073_0_0j1
  · exact n3073_0_0j2
  · exact n3073_0_0j3
  · exact n3073_0_0j4
  · exact n3073_0_0j5
  · exact n3073_0_0j6
  · exact n3073_0_0j7
  · exact n3073_0_0j8
  · exact n3073_0_0j9
  · exact n3073_0_0j10
private theorem n3074_0_0j0 : SpanFeatureComponent (atomOwner ⟨3074,by decide⟩) 125 (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) (⟨3377,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3074_0_0v (by simp) n3074_0_0t0
private theorem n3074_0_0j1 : SpanFeatureComponent (atomOwner ⟨3074,by decide⟩) 125 (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) (⟨3377,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3074_0_0v (by simp) n3074_0_0t1
private theorem n3074_0_0j2 : SpanFeatureComponent (atomOwner ⟨3074,by decide⟩) 125 (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) (⟨3377,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3074_0_0v (by simp) n3074_0_0t2
private theorem n3074_0_0j3 : SpanFeatureComponent (atomOwner ⟨3074,by decide⟩) 125 (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) (⟨3377,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3074_0_0v (by simp) n3074_0_0t3
private theorem n3074_0_0j5 : SpanFeatureComponent (atomOwner ⟨3074,by decide⟩) 125 (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) (⟨3377,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3074_0_0v (by simp) n3074_0_0t5
private theorem n3074_0_0j6 : SpanFeatureComponent (atomOwner ⟨3074,by decide⟩) 125 (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) (⟨3377,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3074_0_0v (fun _ => activeSpan125) n3074_0_0t6
private theorem n3074_0_0j7 : SpanFeatureComponent (atomOwner ⟨3074,by decide⟩) 125 (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) (⟨3377,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3074_0_0v (by simp) n3074_0_0t7
private theorem n3074_0_0j8 : SpanFeatureComponent (atomOwner ⟨3074,by decide⟩) 125 (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) (⟨3377,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3074_0_0v (by simp) n3074_0_0t8
private theorem n3074_0_0j9 : SpanFeatureComponent (atomOwner ⟨3074,by decide⟩) 125 (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) (⟨3377,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3074_0_0v (by simp) n3074_0_0t9
private theorem n3074_0_0j4 : SpanFeatureComponent (atomOwner ⟨3074,by decide⟩) 125 (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) (⟨3377,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3074_valid endpointValue3075_valid endpointPass3074_4
private theorem n3074_0_0j10 : SpanFeatureComponent (atomOwner ⟨3074,by decide⟩) 125 (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) (⟨3377,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3074_valid endpointValue3075_valid endpointPass3074_10
theorem atomReplay3074 : Numerics.SpanFeatureBounds (atomOwner ⟨3074,by decide⟩) (atomSpan ⟨3074,by decide⟩) (atomLeft ⟨3074,by decide⟩) (atomRight ⟨3074,by decide⟩) := by
  have hs : atomSpan ⟨3074,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3074,by decide⟩ = (⟨1133123369,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3074,by decide⟩ = (⟨3377,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3074_0_0j0
  · exact n3074_0_0j1
  · exact n3074_0_0j2
  · exact n3074_0_0j3
  · exact n3074_0_0j4
  · exact n3074_0_0j5
  · exact n3074_0_0j6
  · exact n3074_0_0j7
  · exact n3074_0_0j8
  · exact n3074_0_0j9
  · exact n3074_0_0j10
private theorem n3075_0_0j0 : SpanFeatureComponent (atomOwner ⟨3075,by decide⟩) 125 (⟨3377,5400,by decide,by decide⟩ : ℚ) (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3075_0_0v (by simp) n3075_0_0t0
private theorem n3075_0_0j1 : SpanFeatureComponent (atomOwner ⟨3075,by decide⟩) 125 (⟨3377,5400,by decide,by decide⟩ : ℚ) (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3075_0_0v (by simp) n3075_0_0t1
private theorem n3075_0_0j2 : SpanFeatureComponent (atomOwner ⟨3075,by decide⟩) 125 (⟨3377,5400,by decide,by decide⟩ : ℚ) (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3075_0_0v (by simp) n3075_0_0t2
private theorem n3075_0_0j3 : SpanFeatureComponent (atomOwner ⟨3075,by decide⟩) 125 (⟨3377,5400,by decide,by decide⟩ : ℚ) (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3075_0_0v (by simp) n3075_0_0t3
private theorem n3075_0_0j5 : SpanFeatureComponent (atomOwner ⟨3075,by decide⟩) 125 (⟨3377,5400,by decide,by decide⟩ : ℚ) (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3075_0_0v (by simp) n3075_0_0t5
private theorem n3075_0_0j6 : SpanFeatureComponent (atomOwner ⟨3075,by decide⟩) 125 (⟨3377,5400,by decide,by decide⟩ : ℚ) (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3075_0_0v (fun _ => activeSpan125) n3075_0_0t6
private theorem n3075_0_0j7 : SpanFeatureComponent (atomOwner ⟨3075,by decide⟩) 125 (⟨3377,5400,by decide,by decide⟩ : ℚ) (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3075_0_0v (by simp) n3075_0_0t7
private theorem n3075_0_0j8 : SpanFeatureComponent (atomOwner ⟨3075,by decide⟩) 125 (⟨3377,5400,by decide,by decide⟩ : ℚ) (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3075_0_0v (by simp) n3075_0_0t8
private theorem n3075_0_0j9 : SpanFeatureComponent (atomOwner ⟨3075,by decide⟩) 125 (⟨3377,5400,by decide,by decide⟩ : ℚ) (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3075_0_0v (by simp) n3075_0_0t9
private theorem n3075_0_0j4 : SpanFeatureComponent (atomOwner ⟨3075,by decide⟩) 125 (⟨3377,5400,by decide,by decide⟩ : ℚ) (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3075_valid endpointValue3076_valid endpointPass3075_4
private theorem n3075_0_0j10 : SpanFeatureComponent (atomOwner ⟨3075,by decide⟩) 125 (⟨3377,5400,by decide,by decide⟩ : ℚ) (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3075_valid endpointValue3076_valid endpointPass3075_10
theorem atomReplay3075 : Numerics.SpanFeatureBounds (atomOwner ⟨3075,by decide⟩) (atomSpan ⟨3075,by decide⟩) (atomLeft ⟨3075,by decide⟩) (atomRight ⟨3075,by decide⟩) := by
  have hs : atomSpan ⟨3075,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3075,by decide⟩ = (⟨3377,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3075,by decide⟩ = (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3075_0_0j0
  · exact n3075_0_0j1
  · exact n3075_0_0j2
  · exact n3075_0_0j3
  · exact n3075_0_0j4
  · exact n3075_0_0j5
  · exact n3075_0_0j6
  · exact n3075_0_0j7
  · exact n3075_0_0j8
  · exact n3075_0_0j9
  · exact n3075_0_0j10
private theorem n3076_0_0j0 : SpanFeatureComponent (atomOwner ⟨3076,by decide⟩) 125 (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) (⟨141644119,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3076_0_0v (by simp) n3076_0_0t0
private theorem n3076_0_0j1 : SpanFeatureComponent (atomOwner ⟨3076,by decide⟩) 125 (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) (⟨141644119,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3076_0_0v (by simp) n3076_0_0t1
private theorem n3076_0_0j2 : SpanFeatureComponent (atomOwner ⟨3076,by decide⟩) 125 (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) (⟨141644119,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3076_0_0v (by simp) n3076_0_0t2
private theorem n3076_0_0j3 : SpanFeatureComponent (atomOwner ⟨3076,by decide⟩) 125 (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) (⟨141644119,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3076_0_0v (by simp) n3076_0_0t3
private theorem n3076_0_0j5 : SpanFeatureComponent (atomOwner ⟨3076,by decide⟩) 125 (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) (⟨141644119,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3076_0_0v (by simp) n3076_0_0t5
private theorem n3076_0_0j6 : SpanFeatureComponent (atomOwner ⟨3076,by decide⟩) 125 (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) (⟨141644119,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3076_0_0v (fun _ => activeSpan125) n3076_0_0t6
private theorem n3076_0_0j7 : SpanFeatureComponent (atomOwner ⟨3076,by decide⟩) 125 (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) (⟨141644119,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3076_0_0v (by simp) n3076_0_0t7
private theorem n3076_0_0j8 : SpanFeatureComponent (atomOwner ⟨3076,by decide⟩) 125 (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) (⟨141644119,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3076_0_0v (by simp) n3076_0_0t8
private theorem n3076_0_0j9 : SpanFeatureComponent (atomOwner ⟨3076,by decide⟩) 125 (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) (⟨141644119,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3076_0_0v (by simp) n3076_0_0t9
private theorem n3076_0_0j4 : SpanFeatureComponent (atomOwner ⟨3076,by decide⟩) 125 (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) (⟨141644119,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3076_valid endpointValue3077_valid endpointPass3076_4
private theorem n3076_0_0j10 : SpanFeatureComponent (atomOwner ⟨3076,by decide⟩) 125 (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) (⟨141644119,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3076_valid endpointValue3077_valid endpointPass3076_10
theorem atomReplay3076 : Numerics.SpanFeatureBounds (atomOwner ⟨3076,by decide⟩) (atomSpan ⟨3076,by decide⟩) (atomLeft ⟨3076,by decide⟩) (atomRight ⟨3076,by decide⟩) := by
  have hs : atomSpan ⟨3076,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3076,by decide⟩ = (⟨1049206509,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3076,by decide⟩ = (⟨141644119,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3076_0_0j0
  · exact n3076_0_0j1
  · exact n3076_0_0j2
  · exact n3076_0_0j3
  · exact n3076_0_0j4
  · exact n3076_0_0j5
  · exact n3076_0_0j6
  · exact n3076_0_0j7
  · exact n3076_0_0j8
  · exact n3076_0_0j9
  · exact n3076_0_0j10
private theorem n3077_0_0j0 : SpanFeatureComponent (atomOwner ⟨3077,by decide⟩) 125 (⟨141644119,226492416,by decide,by decide⟩ : ℚ) (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3077_0_0v (by simp) n3077_0_0t0
private theorem n3077_0_0j1 : SpanFeatureComponent (atomOwner ⟨3077,by decide⟩) 125 (⟨141644119,226492416,by decide,by decide⟩ : ℚ) (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3077_0_0v (by simp) n3077_0_0t1
private theorem n3077_0_0j2 : SpanFeatureComponent (atomOwner ⟨3077,by decide⟩) 125 (⟨141644119,226492416,by decide,by decide⟩ : ℚ) (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3077_0_0v (by simp) n3077_0_0t2
private theorem n3077_0_0j3 : SpanFeatureComponent (atomOwner ⟨3077,by decide⟩) 125 (⟨141644119,226492416,by decide,by decide⟩ : ℚ) (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3077_0_0v (by simp) n3077_0_0t3
private theorem n3077_0_0j5 : SpanFeatureComponent (atomOwner ⟨3077,by decide⟩) 125 (⟨141644119,226492416,by decide,by decide⟩ : ℚ) (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3077_0_0v (by simp) n3077_0_0t5
private theorem n3077_0_0j6 : SpanFeatureComponent (atomOwner ⟨3077,by decide⟩) 125 (⟨141644119,226492416,by decide,by decide⟩ : ℚ) (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3077_0_0v (fun _ => activeSpan125) n3077_0_0t6
private theorem n3077_0_0j7 : SpanFeatureComponent (atomOwner ⟨3077,by decide⟩) 125 (⟨141644119,226492416,by decide,by decide⟩ : ℚ) (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3077_0_0v (by simp) n3077_0_0t7
private theorem n3077_0_0j8 : SpanFeatureComponent (atomOwner ⟨3077,by decide⟩) 125 (⟨141644119,226492416,by decide,by decide⟩ : ℚ) (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3077_0_0v (by simp) n3077_0_0t8
private theorem n3077_0_0j9 : SpanFeatureComponent (atomOwner ⟨3077,by decide⟩) 125 (⟨141644119,226492416,by decide,by decide⟩ : ℚ) (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3077_0_0v (by simp) n3077_0_0t9
private theorem n3077_0_0j4 : SpanFeatureComponent (atomOwner ⟨3077,by decide⟩) 125 (⟨141644119,226492416,by decide,by decide⟩ : ℚ) (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3077_valid endpointValue3078_valid endpointPass3077_4
private theorem n3077_0_0j10 : SpanFeatureComponent (atomOwner ⟨3077,by decide⟩) 125 (⟨141644119,226492416,by decide,by decide⟩ : ℚ) (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3077_valid endpointValue3078_valid endpointPass3077_10
theorem atomReplay3077 : Numerics.SpanFeatureBounds (atomOwner ⟨3077,by decide⟩) (atomSpan ⟨3077,by decide⟩) (atomLeft ⟨3077,by decide⟩) (atomRight ⟨3077,by decide⟩) := by
  have hs : atomSpan ⟨3077,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3077,by decide⟩ = (⟨141644119,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3077,by decide⟩ = (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3077_0_0j0
  · exact n3077_0_0j1
  · exact n3077_0_0j2
  · exact n3077_0_0j3
  · exact n3077_0_0j4
  · exact n3077_0_0j5
  · exact n3077_0_0j6
  · exact n3077_0_0j7
  · exact n3077_0_0j8
  · exact n3077_0_0j9
  · exact n3077_0_0j10
private theorem n3078_0_0j0 : SpanFeatureComponent (atomOwner ⟨3078,by decide⟩) 125 (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) (⟨3278857,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3078_0_0v (by simp) n3078_0_0t0
private theorem n3078_0_0j1 : SpanFeatureComponent (atomOwner ⟨3078,by decide⟩) 125 (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) (⟨3278857,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3078_0_0v (by simp) n3078_0_0t1
private theorem n3078_0_0j2 : SpanFeatureComponent (atomOwner ⟨3078,by decide⟩) 125 (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) (⟨3278857,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3078_0_0v (by simp) n3078_0_0t2
private theorem n3078_0_0j3 : SpanFeatureComponent (atomOwner ⟨3078,by decide⟩) 125 (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) (⟨3278857,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3078_0_0v (by simp) n3078_0_0t3
private theorem n3078_0_0j5 : SpanFeatureComponent (atomOwner ⟨3078,by decide⟩) 125 (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) (⟨3278857,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3078_0_0v (by simp) n3078_0_0t5
private theorem n3078_0_0j6 : SpanFeatureComponent (atomOwner ⟨3078,by decide⟩) 125 (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) (⟨3278857,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3078_0_0v (fun _ => activeSpan125) n3078_0_0t6
private theorem n3078_0_0j7 : SpanFeatureComponent (atomOwner ⟨3078,by decide⟩) 125 (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) (⟨3278857,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3078_0_0v (by simp) n3078_0_0t7
private theorem n3078_0_0j8 : SpanFeatureComponent (atomOwner ⟨3078,by decide⟩) 125 (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) (⟨3278857,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3078_0_0v (by simp) n3078_0_0t8
private theorem n3078_0_0j9 : SpanFeatureComponent (atomOwner ⟨3078,by decide⟩) 125 (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) (⟨3278857,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3078_0_0v (by simp) n3078_0_0t9
private theorem n3078_0_0j4 : SpanFeatureComponent (atomOwner ⟨3078,by decide⟩) 125 (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) (⟨3278857,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3078_valid endpointValue3079_valid endpointPass3078_4
private theorem n3078_0_0j10 : SpanFeatureComponent (atomOwner ⟨3078,by decide⟩) 125 (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) (⟨3278857,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3078_valid endpointValue3079_valid endpointPass3078_10
theorem atomReplay3078 : Numerics.SpanFeatureBounds (atomOwner ⟨3078,by decide⟩) (atomSpan ⟨3078,by decide⟩) (atomLeft ⟨3078,by decide⟩) (atomRight ⟨3078,by decide⟩) := by
  have hs : atomSpan ⟨3078,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3078,by decide⟩ = (⟨28329073381,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3078,by decide⟩ = (⟨3278857,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3078_0_0j0
  · exact n3078_0_0j1
  · exact n3078_0_0j2
  · exact n3078_0_0j3
  · exact n3078_0_0j4
  · exact n3078_0_0j5
  · exact n3078_0_0j6
  · exact n3078_0_0j7
  · exact n3078_0_0j8
  · exact n3078_0_0j9
  · exact n3078_0_0j10
private theorem n3079_0_0j0 : SpanFeatureComponent (atomOwner ⟨3079,by decide⟩) 125 (⟨3278857,5242880,by decide,by decide⟩ : ℚ) (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3079_0_0v (by simp) n3079_0_0t0
private theorem n3079_0_0j1 : SpanFeatureComponent (atomOwner ⟨3079,by decide⟩) 125 (⟨3278857,5242880,by decide,by decide⟩ : ℚ) (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3079_0_0v (by simp) n3079_0_0t1
private theorem n3079_0_0j2 : SpanFeatureComponent (atomOwner ⟨3079,by decide⟩) 125 (⟨3278857,5242880,by decide,by decide⟩ : ℚ) (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3079_0_0v (by simp) n3079_0_0t2
private theorem n3079_0_0j3 : SpanFeatureComponent (atomOwner ⟨3079,by decide⟩) 125 (⟨3278857,5242880,by decide,by decide⟩ : ℚ) (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3079_0_0v (by simp) n3079_0_0t3
private theorem n3079_0_0j5 : SpanFeatureComponent (atomOwner ⟨3079,by decide⟩) 125 (⟨3278857,5242880,by decide,by decide⟩ : ℚ) (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3079_0_0v (by simp) n3079_0_0t5
private theorem n3079_0_0j6 : SpanFeatureComponent (atomOwner ⟨3079,by decide⟩) 125 (⟨3278857,5242880,by decide,by decide⟩ : ℚ) (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3079_0_0v (fun _ => activeSpan125) n3079_0_0t6
private theorem n3079_0_0j7 : SpanFeatureComponent (atomOwner ⟨3079,by decide⟩) 125 (⟨3278857,5242880,by decide,by decide⟩ : ℚ) (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3079_0_0v (by simp) n3079_0_0t7
private theorem n3079_0_0j8 : SpanFeatureComponent (atomOwner ⟨3079,by decide⟩) 125 (⟨3278857,5242880,by decide,by decide⟩ : ℚ) (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3079_0_0v (by simp) n3079_0_0t8
private theorem n3079_0_0j9 : SpanFeatureComponent (atomOwner ⟨3079,by decide⟩) 125 (⟨3278857,5242880,by decide,by decide⟩ : ℚ) (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3079_0_0v (by simp) n3079_0_0t9
private theorem n3079_0_0j4 : SpanFeatureComponent (atomOwner ⟨3079,by decide⟩) 125 (⟨3278857,5242880,by decide,by decide⟩ : ℚ) (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3079_valid endpointValue3080_valid endpointPass3079_4
private theorem n3079_0_0j10 : SpanFeatureComponent (atomOwner ⟨3079,by decide⟩) 125 (⟨3278857,5242880,by decide,by decide⟩ : ℚ) (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3079_valid endpointValue3080_valid endpointPass3079_10
theorem atomReplay3079 : Numerics.SpanFeatureBounds (atomOwner ⟨3079,by decide⟩) (atomSpan ⟨3079,by decide⟩) (atomLeft ⟨3079,by decide⟩) (atomRight ⟨3079,by decide⟩) := by
  have hs : atomSpan ⟨3079,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3079,by decide⟩ = (⟨3278857,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3079,by decide⟩ = (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3079_0_0j0
  · exact n3079_0_0j1
  · exact n3079_0_0j2
  · exact n3079_0_0j3
  · exact n3079_0_0j4
  · exact n3079_0_0j5
  · exact n3079_0_0j6
  · exact n3079_0_0j7
  · exact n3079_0_0j8
  · exact n3079_0_0j9
  · exact n3079_0_0j10
private theorem n3080_0_0j0 : SpanFeatureComponent (atomOwner ⟨3080,by decide⟩) 125 (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3080_0_0v (by simp) n3080_0_0t0
private theorem n3080_0_0j1 : SpanFeatureComponent (atomOwner ⟨3080,by decide⟩) 125 (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3080_0_0v (by simp) n3080_0_0t1
private theorem n3080_0_0j2 : SpanFeatureComponent (atomOwner ⟨3080,by decide⟩) 125 (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3080_0_0v (by simp) n3080_0_0t2
private theorem n3080_0_0j3 : SpanFeatureComponent (atomOwner ⟨3080,by decide⟩) 125 (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3080_0_0v (by simp) n3080_0_0t3
private theorem n3080_0_0j5 : SpanFeatureComponent (atomOwner ⟨3080,by decide⟩) 125 (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3080_0_0v (by simp) n3080_0_0t5
private theorem n3080_0_0j6 : SpanFeatureComponent (atomOwner ⟨3080,by decide⟩) 125 (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3080_0_0v (fun _ => activeSpan125) n3080_0_0t6
private theorem n3080_0_0j7 : SpanFeatureComponent (atomOwner ⟨3080,by decide⟩) 125 (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3080_0_0v (by simp) n3080_0_0t7
private theorem n3080_0_0j8 : SpanFeatureComponent (atomOwner ⟨3080,by decide⟩) 125 (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3080_0_0v (by simp) n3080_0_0t8
private theorem n3080_0_0j9 : SpanFeatureComponent (atomOwner ⟨3080,by decide⟩) 125 (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3080_0_0v (by simp) n3080_0_0t9
private theorem n3080_0_0j4 : SpanFeatureComponent (atomOwner ⟨3080,by decide⟩) 125 (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3080_valid endpointValue3081_valid endpointPass3080_4
private theorem n3080_0_0j10 : SpanFeatureComponent (atomOwner ⟨3080,by decide⟩) 125 (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3080_valid endpointValue3081_valid endpointPass3080_10
theorem atomReplay3080 : Numerics.SpanFeatureBounds (atomOwner ⟨3080,by decide⟩) (atomSpan ⟨3080,by decide⟩) (atomLeft ⟨3080,by decide⟩) (atomRight ⟨3080,by decide⟩) := by
  have hs : atomSpan ⟨3080,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3080,by decide⟩ = (⟨28329577091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3080,by decide⟩ = (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3080_0_0j0
  · exact n3080_0_0j1
  · exact n3080_0_0j2
  · exact n3080_0_0j3
  · exact n3080_0_0j4
  · exact n3080_0_0j5
  · exact n3080_0_0j6
  · exact n3080_0_0j7
  · exact n3080_0_0j8
  · exact n3080_0_0j9
  · exact n3080_0_0j10
private theorem n3081_0_0j0 : SpanFeatureComponent (atomOwner ⟨3081,by decide⟩) 125 (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) (⟨41970499,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3081_0_0v (by simp) n3081_0_0t0
private theorem n3081_0_0j1 : SpanFeatureComponent (atomOwner ⟨3081,by decide⟩) 125 (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) (⟨41970499,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3081_0_0v (by simp) n3081_0_0t1
private theorem n3081_0_0j2 : SpanFeatureComponent (atomOwner ⟨3081,by decide⟩) 125 (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) (⟨41970499,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3081_0_0v (by simp) n3081_0_0t2
private theorem n3081_0_0j3 : SpanFeatureComponent (atomOwner ⟨3081,by decide⟩) 125 (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) (⟨41970499,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3081_0_0v (by simp) n3081_0_0t3
private theorem n3081_0_0j5 : SpanFeatureComponent (atomOwner ⟨3081,by decide⟩) 125 (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) (⟨41970499,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3081_0_0v (by simp) n3081_0_0t5
private theorem n3081_0_0j6 : SpanFeatureComponent (atomOwner ⟨3081,by decide⟩) 125 (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) (⟨41970499,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3081_0_0v (fun _ => activeSpan125) n3081_0_0t6
private theorem n3081_0_0j7 : SpanFeatureComponent (atomOwner ⟨3081,by decide⟩) 125 (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) (⟨41970499,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3081_0_0v (by simp) n3081_0_0t7
private theorem n3081_0_0j8 : SpanFeatureComponent (atomOwner ⟨3081,by decide⟩) 125 (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) (⟨41970499,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3081_0_0v (by simp) n3081_0_0t8
private theorem n3081_0_0j9 : SpanFeatureComponent (atomOwner ⟨3081,by decide⟩) 125 (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) (⟨41970499,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3081_0_0v (by simp) n3081_0_0t9
private theorem n3081_0_0j4 : SpanFeatureComponent (atomOwner ⟨3081,by decide⟩) 125 (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) (⟨41970499,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3081_valid endpointValue3082_valid endpointPass3081_4
private theorem n3081_0_0j10 : SpanFeatureComponent (atomOwner ⟨3081,by decide⟩) 125 (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) (⟨41970499,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3081_valid endpointValue3082_valid endpointPass3081_10
theorem atomReplay3081 : Numerics.SpanFeatureBounds (atomOwner ⟨3081,by decide⟩) (atomSpan ⟨3081,by decide⟩) (atomLeft ⟨3081,by decide⟩) (atomRight ⟨3081,by decide⟩) := by
  have hs : atomSpan ⟨3081,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3081,by decide⟩ = (⟨3541228901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3081,by decide⟩ = (⟨41970499,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3081_0_0j0
  · exact n3081_0_0j1
  · exact n3081_0_0j2
  · exact n3081_0_0j3
  · exact n3081_0_0j4
  · exact n3081_0_0j5
  · exact n3081_0_0j6
  · exact n3081_0_0j7
  · exact n3081_0_0j8
  · exact n3081_0_0j9
  · exact n3081_0_0j10
private theorem n3082_0_0j0 : SpanFeatureComponent (atomOwner ⟨3082,by decide⟩) 125 (⟨41970499,67108864,by decide,by decide⟩ : ℚ) (⟨55332703,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3082_0_0v (by simp) n3082_0_0t0
private theorem n3082_0_0j1 : SpanFeatureComponent (atomOwner ⟨3082,by decide⟩) 125 (⟨41970499,67108864,by decide,by decide⟩ : ℚ) (⟨55332703,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3082_0_0v (by simp) n3082_0_0t1
private theorem n3082_0_0j2 : SpanFeatureComponent (atomOwner ⟨3082,by decide⟩) 125 (⟨41970499,67108864,by decide,by decide⟩ : ℚ) (⟨55332703,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3082_0_0v (by simp) n3082_0_0t2
private theorem n3082_0_0j3 : SpanFeatureComponent (atomOwner ⟨3082,by decide⟩) 125 (⟨41970499,67108864,by decide,by decide⟩ : ℚ) (⟨55332703,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3082_0_0v (by simp) n3082_0_0t3
private theorem n3082_0_0j5 : SpanFeatureComponent (atomOwner ⟨3082,by decide⟩) 125 (⟨41970499,67108864,by decide,by decide⟩ : ℚ) (⟨55332703,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3082_0_0v (by simp) n3082_0_0t5
private theorem n3082_0_0j6 : SpanFeatureComponent (atomOwner ⟨3082,by decide⟩) 125 (⟨41970499,67108864,by decide,by decide⟩ : ℚ) (⟨55332703,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3082_0_0v (fun _ => activeSpan125) n3082_0_0t6
private theorem n3082_0_0j7 : SpanFeatureComponent (atomOwner ⟨3082,by decide⟩) 125 (⟨41970499,67108864,by decide,by decide⟩ : ℚ) (⟨55332703,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3082_0_0v (by simp) n3082_0_0t7
private theorem n3082_0_0j8 : SpanFeatureComponent (atomOwner ⟨3082,by decide⟩) 125 (⟨41970499,67108864,by decide,by decide⟩ : ℚ) (⟨55332703,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3082_0_0v (by simp) n3082_0_0t8
private theorem n3082_0_0j9 : SpanFeatureComponent (atomOwner ⟨3082,by decide⟩) 125 (⟨41970499,67108864,by decide,by decide⟩ : ℚ) (⟨55332703,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3082_0_0v (by simp) n3082_0_0t9
private theorem n3082_0_0j4 : SpanFeatureComponent (atomOwner ⟨3082,by decide⟩) 125 (⟨41970499,67108864,by decide,by decide⟩ : ℚ) (⟨55332703,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3082_valid endpointValue3083_valid endpointPass3082_4
private theorem n3082_0_0j10 : SpanFeatureComponent (atomOwner ⟨3082,by decide⟩) 125 (⟨41970499,67108864,by decide,by decide⟩ : ℚ) (⟨55332703,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3082_valid endpointValue3083_valid endpointPass3082_10
theorem atomReplay3082 : Numerics.SpanFeatureBounds (atomOwner ⟨3082,by decide⟩) (atomSpan ⟨3082,by decide⟩) (atomLeft ⟨3082,by decide⟩) (atomRight ⟨3082,by decide⟩) := by
  have hs : atomSpan ⟨3082,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3082,by decide⟩ = (⟨41970499,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3082,by decide⟩ = (⟨55332703,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3082_0_0j0
  · exact n3082_0_0j1
  · exact n3082_0_0j2
  · exact n3082_0_0j3
  · exact n3082_0_0j4
  · exact n3082_0_0j5
  · exact n3082_0_0j6
  · exact n3082_0_0j7
  · exact n3082_0_0j8
  · exact n3082_0_0j9
  · exact n3082_0_0j10
private theorem n3083_0_0j0 : SpanFeatureComponent (atomOwner ⟨3083,by decide⟩) 125 (⟨55332703,88473600,by decide,by decide⟩ : ℚ) (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3083_0_0v (by simp) n3083_0_0t0
private theorem n3083_0_0j1 : SpanFeatureComponent (atomOwner ⟨3083,by decide⟩) 125 (⟨55332703,88473600,by decide,by decide⟩ : ℚ) (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3083_0_0v (by simp) n3083_0_0t1
private theorem n3083_0_0j2 : SpanFeatureComponent (atomOwner ⟨3083,by decide⟩) 125 (⟨55332703,88473600,by decide,by decide⟩ : ℚ) (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3083_0_0v (by simp) n3083_0_0t2
private theorem n3083_0_0j3 : SpanFeatureComponent (atomOwner ⟨3083,by decide⟩) 125 (⟨55332703,88473600,by decide,by decide⟩ : ℚ) (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3083_0_0v (by simp) n3083_0_0t3
private theorem n3083_0_0j5 : SpanFeatureComponent (atomOwner ⟨3083,by decide⟩) 125 (⟨55332703,88473600,by decide,by decide⟩ : ℚ) (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3083_0_0v (by simp) n3083_0_0t5
private theorem n3083_0_0j6 : SpanFeatureComponent (atomOwner ⟨3083,by decide⟩) 125 (⟨55332703,88473600,by decide,by decide⟩ : ℚ) (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3083_0_0v (fun _ => activeSpan125) n3083_0_0t6
private theorem n3083_0_0j7 : SpanFeatureComponent (atomOwner ⟨3083,by decide⟩) 125 (⟨55332703,88473600,by decide,by decide⟩ : ℚ) (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3083_0_0v (by simp) n3083_0_0t7
private theorem n3083_0_0j8 : SpanFeatureComponent (atomOwner ⟨3083,by decide⟩) 125 (⟨55332703,88473600,by decide,by decide⟩ : ℚ) (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3083_0_0v (by simp) n3083_0_0t8
private theorem n3083_0_0j9 : SpanFeatureComponent (atomOwner ⟨3083,by decide⟩) 125 (⟨55332703,88473600,by decide,by decide⟩ : ℚ) (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3083_0_0v (by simp) n3083_0_0t9
private theorem n3083_0_0j4 : SpanFeatureComponent (atomOwner ⟨3083,by decide⟩) 125 (⟨55332703,88473600,by decide,by decide⟩ : ℚ) (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3083_valid endpointValue3084_valid endpointPass3083_4
private theorem n3083_0_0j10 : SpanFeatureComponent (atomOwner ⟨3083,by decide⟩) 125 (⟨55332703,88473600,by decide,by decide⟩ : ℚ) (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3083_valid endpointValue3084_valid endpointPass3083_10
theorem atomReplay3083 : Numerics.SpanFeatureBounds (atomOwner ⟨3083,by decide⟩) (atomSpan ⟨3083,by decide⟩) (atomLeft ⟨3083,by decide⟩) (atomRight ⟨3083,by decide⟩) := by
  have hs : atomSpan ⟨3083,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3083,by decide⟩ = (⟨55332703,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3083,by decide⟩ = (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3083_0_0j0
  · exact n3083_0_0j1
  · exact n3083_0_0j2
  · exact n3083_0_0j3
  · exact n3083_0_0j4
  · exact n3083_0_0j5
  · exact n3083_0_0j6
  · exact n3083_0_0j7
  · exact n3083_0_0j8
  · exact n3083_0_0j9
  · exact n3083_0_0j10
private theorem n3084_0_0j0 : SpanFeatureComponent (atomOwner ⟨3084,by decide⟩) 125 (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) (⟨131161401,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3084_0_0v (by simp) n3084_0_0t0
private theorem n3084_0_0j1 : SpanFeatureComponent (atomOwner ⟨3084,by decide⟩) 125 (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) (⟨131161401,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3084_0_0v (by simp) n3084_0_0t1
private theorem n3084_0_0j2 : SpanFeatureComponent (atomOwner ⟨3084,by decide⟩) 125 (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) (⟨131161401,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3084_0_0v (by simp) n3084_0_0t2
private theorem n3084_0_0j3 : SpanFeatureComponent (atomOwner ⟨3084,by decide⟩) 125 (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) (⟨131161401,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3084_0_0v (by simp) n3084_0_0t3
private theorem n3084_0_0j5 : SpanFeatureComponent (atomOwner ⟨3084,by decide⟩) 125 (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) (⟨131161401,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3084_0_0v (by simp) n3084_0_0t5
private theorem n3084_0_0j6 : SpanFeatureComponent (atomOwner ⟨3084,by decide⟩) 125 (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) (⟨131161401,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3084_0_0v (fun _ => activeSpan125) n3084_0_0t6
private theorem n3084_0_0j7 : SpanFeatureComponent (atomOwner ⟨3084,by decide⟩) 125 (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) (⟨131161401,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3084_0_0v (by simp) n3084_0_0t7
private theorem n3084_0_0j8 : SpanFeatureComponent (atomOwner ⟨3084,by decide⟩) 125 (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) (⟨131161401,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3084_0_0v (by simp) n3084_0_0t8
private theorem n3084_0_0j9 : SpanFeatureComponent (atomOwner ⟨3084,by decide⟩) 125 (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) (⟨131161401,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3084_0_0v (by simp) n3084_0_0t9
private theorem n3084_0_0j4 : SpanFeatureComponent (atomOwner ⟨3084,by decide⟩) 125 (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) (⟨131161401,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3084_valid endpointValue3085_valid endpointPass3084_4
private theorem n3084_0_0j10 : SpanFeatureComponent (atomOwner ⟨3084,by decide⟩) 125 (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) (⟨131161401,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3084_valid endpointValue3085_valid endpointPass3084_10
theorem atomReplay3084 : Numerics.SpanFeatureBounds (atomOwner ⟨3084,by decide⟩) (atomSpan ⟨3084,by decide⟩) (atomLeft ⟨3084,by decide⟩) (atomRight ⟨3084,by decide⟩) := by
  have hs : atomSpan ⟨3084,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3084,by decide⟩ = (⟨5666120507,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3084,by decide⟩ = (⟨131161401,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3084_0_0j0
  · exact n3084_0_0j1
  · exact n3084_0_0j2
  · exact n3084_0_0j3
  · exact n3084_0_0j4
  · exact n3084_0_0j5
  · exact n3084_0_0j6
  · exact n3084_0_0j7
  · exact n3084_0_0j8
  · exact n3084_0_0j9
  · exact n3084_0_0j10
private theorem n3085_0_0j0 : SpanFeatureComponent (atomOwner ⟨3085,by decide⟩) 125 (⟨131161401,209715200,by decide,by decide⟩ : ℚ) (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3085_0_0v (by simp) n3085_0_0t0
private theorem n3085_0_0j1 : SpanFeatureComponent (atomOwner ⟨3085,by decide⟩) 125 (⟨131161401,209715200,by decide,by decide⟩ : ℚ) (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3085_0_0v (by simp) n3085_0_0t1
private theorem n3085_0_0j2 : SpanFeatureComponent (atomOwner ⟨3085,by decide⟩) 125 (⟨131161401,209715200,by decide,by decide⟩ : ℚ) (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3085_0_0v (by simp) n3085_0_0t2
private theorem n3085_0_0j3 : SpanFeatureComponent (atomOwner ⟨3085,by decide⟩) 125 (⟨131161401,209715200,by decide,by decide⟩ : ℚ) (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3085_0_0v (by simp) n3085_0_0t3
private theorem n3085_0_0j5 : SpanFeatureComponent (atomOwner ⟨3085,by decide⟩) 125 (⟨131161401,209715200,by decide,by decide⟩ : ℚ) (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3085_0_0v (by simp) n3085_0_0t5
private theorem n3085_0_0j6 : SpanFeatureComponent (atomOwner ⟨3085,by decide⟩) 125 (⟨131161401,209715200,by decide,by decide⟩ : ℚ) (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3085_0_0v (fun _ => activeSpan125) n3085_0_0t6
private theorem n3085_0_0j7 : SpanFeatureComponent (atomOwner ⟨3085,by decide⟩) 125 (⟨131161401,209715200,by decide,by decide⟩ : ℚ) (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3085_0_0v (by simp) n3085_0_0t7
private theorem n3085_0_0j8 : SpanFeatureComponent (atomOwner ⟨3085,by decide⟩) 125 (⟨131161401,209715200,by decide,by decide⟩ : ℚ) (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3085_0_0v (by simp) n3085_0_0t8
private theorem n3085_0_0j9 : SpanFeatureComponent (atomOwner ⟨3085,by decide⟩) 125 (⟨131161401,209715200,by decide,by decide⟩ : ℚ) (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3085_0_0v (by simp) n3085_0_0t9
private theorem n3085_0_0j4 : SpanFeatureComponent (atomOwner ⟨3085,by decide⟩) 125 (⟨131161401,209715200,by decide,by decide⟩ : ℚ) (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3085_valid endpointValue3086_valid endpointPass3085_4
private theorem n3085_0_0j10 : SpanFeatureComponent (atomOwner ⟨3085,by decide⟩) 125 (⟨131161401,209715200,by decide,by decide⟩ : ℚ) (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3085_valid endpointValue3086_valid endpointPass3085_10
theorem atomReplay3085 : Numerics.SpanFeatureBounds (atomOwner ⟨3085,by decide⟩) (atomSpan ⟨3085,by decide⟩) (atomLeft ⟨3085,by decide⟩) (atomRight ⟨3085,by decide⟩) := by
  have hs : atomSpan ⟨3085,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3085,by decide⟩ = (⟨131161401,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3085,by decide⟩ = (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3085_0_0j0
  · exact n3085_0_0j1
  · exact n3085_0_0j2
  · exact n3085_0_0j3
  · exact n3085_0_0j4
  · exact n3085_0_0j5
  · exact n3085_0_0j6
  · exact n3085_0_0j7
  · exact n3085_0_0j8
  · exact n3085_0_0j9
  · exact n3085_0_0j10
private theorem n3086_0_0j0 : SpanFeatureComponent (atomOwner ⟨3086,by decide⟩) 125 (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) (⟨17707117,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3086_0_0v (by simp) n3086_0_0t0
private theorem n3086_0_0j1 : SpanFeatureComponent (atomOwner ⟨3086,by decide⟩) 125 (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) (⟨17707117,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3086_0_0v (by simp) n3086_0_0t1
private theorem n3086_0_0j2 : SpanFeatureComponent (atomOwner ⟨3086,by decide⟩) 125 (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) (⟨17707117,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3086_0_0v (by simp) n3086_0_0t2
private theorem n3086_0_0j3 : SpanFeatureComponent (atomOwner ⟨3086,by decide⟩) 125 (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) (⟨17707117,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3086_0_0v (by simp) n3086_0_0t3
private theorem n3086_0_0j5 : SpanFeatureComponent (atomOwner ⟨3086,by decide⟩) 125 (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) (⟨17707117,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3086_0_0v (by simp) n3086_0_0t5
private theorem n3086_0_0j6 : SpanFeatureComponent (atomOwner ⟨3086,by decide⟩) 125 (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) (⟨17707117,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3086_0_0v (fun _ => activeSpan125) n3086_0_0t6
private theorem n3086_0_0j7 : SpanFeatureComponent (atomOwner ⟨3086,by decide⟩) 125 (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) (⟨17707117,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3086_0_0v (by simp) n3086_0_0t7
private theorem n3086_0_0j8 : SpanFeatureComponent (atomOwner ⟨3086,by decide⟩) 125 (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) (⟨17707117,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3086_0_0v (by simp) n3086_0_0t8
private theorem n3086_0_0j9 : SpanFeatureComponent (atomOwner ⟨3086,by decide⟩) 125 (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) (⟨17707117,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3086_0_0v (by simp) n3086_0_0t9
private theorem n3086_0_0j4 : SpanFeatureComponent (atomOwner ⟨3086,by decide⟩) 125 (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) (⟨17707117,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3086_valid endpointValue3087_valid endpointPass3086_4
private theorem n3086_0_0j10 : SpanFeatureComponent (atomOwner ⟨3086,by decide⟩) 125 (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) (⟨17707117,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3086_valid endpointValue3087_valid endpointPass3086_10
theorem atomReplay3086 : Numerics.SpanFeatureBounds (atomOwner ⟨3086,by decide⟩) (atomSpan ⟨3086,by decide⟩) (atomLeft ⟨3086,by decide⟩) (atomRight ⟨3086,by decide⟩) := by
  have hs : atomSpan ⟨3086,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3086,by decide⟩ = (⟨28331124173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3086,by decide⟩ = (⟨17707117,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3086_0_0j0
  · exact n3086_0_0j1
  · exact n3086_0_0j2
  · exact n3086_0_0j3
  · exact n3086_0_0j4
  · exact n3086_0_0j5
  · exact n3086_0_0j6
  · exact n3086_0_0j7
  · exact n3086_0_0j8
  · exact n3086_0_0j9
  · exact n3086_0_0j10
private theorem n3087_0_0j0 : SpanFeatureComponent (atomOwner ⟨3087,by decide⟩) 125 (⟨17707117,28311552,by decide,by decide⟩ : ℚ) (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3087_0_0v (by simp) n3087_0_0t0
private theorem n3087_0_0j1 : SpanFeatureComponent (atomOwner ⟨3087,by decide⟩) 125 (⟨17707117,28311552,by decide,by decide⟩ : ℚ) (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3087_0_0v (by simp) n3087_0_0t1
private theorem n3087_0_0j2 : SpanFeatureComponent (atomOwner ⟨3087,by decide⟩) 125 (⟨17707117,28311552,by decide,by decide⟩ : ℚ) (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3087_0_0v (by simp) n3087_0_0t2
private theorem n3087_0_0j3 : SpanFeatureComponent (atomOwner ⟨3087,by decide⟩) 125 (⟨17707117,28311552,by decide,by decide⟩ : ℚ) (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3087_0_0v (by simp) n3087_0_0t3
private theorem n3087_0_0j5 : SpanFeatureComponent (atomOwner ⟨3087,by decide⟩) 125 (⟨17707117,28311552,by decide,by decide⟩ : ℚ) (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3087_0_0v (by simp) n3087_0_0t5
private theorem n3087_0_0j6 : SpanFeatureComponent (atomOwner ⟨3087,by decide⟩) 125 (⟨17707117,28311552,by decide,by decide⟩ : ℚ) (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3087_0_0v (fun _ => activeSpan125) n3087_0_0t6
private theorem n3087_0_0j7 : SpanFeatureComponent (atomOwner ⟨3087,by decide⟩) 125 (⟨17707117,28311552,by decide,by decide⟩ : ℚ) (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3087_0_0v (by simp) n3087_0_0t7
private theorem n3087_0_0j8 : SpanFeatureComponent (atomOwner ⟨3087,by decide⟩) 125 (⟨17707117,28311552,by decide,by decide⟩ : ℚ) (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3087_0_0v (by simp) n3087_0_0t8
private theorem n3087_0_0j9 : SpanFeatureComponent (atomOwner ⟨3087,by decide⟩) 125 (⟨17707117,28311552,by decide,by decide⟩ : ℚ) (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3087_0_0v (by simp) n3087_0_0t9
private theorem n3087_0_0j4 : SpanFeatureComponent (atomOwner ⟨3087,by decide⟩) 125 (⟨17707117,28311552,by decide,by decide⟩ : ℚ) (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3087_valid endpointValue3088_valid endpointPass3087_4
private theorem n3087_0_0j10 : SpanFeatureComponent (atomOwner ⟨3087,by decide⟩) 125 (⟨17707117,28311552,by decide,by decide⟩ : ℚ) (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3087_valid endpointValue3088_valid endpointPass3087_10
theorem atomReplay3087 : Numerics.SpanFeatureBounds (atomOwner ⟨3087,by decide⟩) (atomSpan ⟨3087,by decide⟩) (atomLeft ⟨3087,by decide⟩) (atomRight ⟨3087,by decide⟩) := by
  have hs : atomSpan ⟨3087,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3087,by decide⟩ = (⟨17707117,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3087,by decide⟩ = (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3087_0_0j0
  · exact n3087_0_0j1
  · exact n3087_0_0j2
  · exact n3087_0_0j3
  · exact n3087_0_0j4
  · exact n3087_0_0j5
  · exact n3087_0_0j6
  · exact n3087_0_0j7
  · exact n3087_0_0j8
  · exact n3087_0_0j9
  · exact n3087_0_0j10
private theorem n3088_0_0j0 : SpanFeatureComponent (atomOwner ⟨3088,by decide⟩) 125 (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3088_0_0v (by simp) n3088_0_0t0
private theorem n3088_0_0j1 : SpanFeatureComponent (atomOwner ⟨3088,by decide⟩) 125 (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3088_0_0v (by simp) n3088_0_0t1
private theorem n3088_0_0j2 : SpanFeatureComponent (atomOwner ⟨3088,by decide⟩) 125 (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3088_0_0v (by simp) n3088_0_0t2
private theorem n3088_0_0j3 : SpanFeatureComponent (atomOwner ⟨3088,by decide⟩) 125 (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3088_0_0v (by simp) n3088_0_0t3
private theorem n3088_0_0j5 : SpanFeatureComponent (atomOwner ⟨3088,by decide⟩) 125 (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3088_0_0v (by simp) n3088_0_0t5
private theorem n3088_0_0j6 : SpanFeatureComponent (atomOwner ⟨3088,by decide⟩) 125 (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3088_0_0v (fun _ => activeSpan125) n3088_0_0t6
private theorem n3088_0_0j7 : SpanFeatureComponent (atomOwner ⟨3088,by decide⟩) 125 (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3088_0_0v (by simp) n3088_0_0t7
private theorem n3088_0_0j8 : SpanFeatureComponent (atomOwner ⟨3088,by decide⟩) 125 (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3088_0_0v (by simp) n3088_0_0t8
private theorem n3088_0_0j9 : SpanFeatureComponent (atomOwner ⟨3088,by decide⟩) 125 (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3088_0_0v (by simp) n3088_0_0t9
private theorem n3088_0_0j4 : SpanFeatureComponent (atomOwner ⟨3088,by decide⟩) 125 (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3088_valid endpointValue3089_valid endpointPass3088_4
private theorem n3088_0_0j10 : SpanFeatureComponent (atomOwner ⟨3088,by decide⟩) 125 (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3088_valid endpointValue3089_valid endpointPass3088_10
theorem atomReplay3088 : Numerics.SpanFeatureBounds (atomOwner ⟨3088,by decide⟩) (atomSpan ⟨3088,by decide⟩) (atomLeft ⟨3088,by decide⟩) (atomRight ⟨3088,by decide⟩) := by
  have hs : atomSpan ⟨3088,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3088,by decide⟩ = (⟨1049320433,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3088,by decide⟩ = (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3088_0_0j0
  · exact n3088_0_0j1
  · exact n3088_0_0j2
  · exact n3088_0_0j3
  · exact n3088_0_0j4
  · exact n3088_0_0j5
  · exact n3088_0_0j6
  · exact n3088_0_0j7
  · exact n3088_0_0j8
  · exact n3088_0_0j9
  · exact n3088_0_0j10
private theorem n3089_0_0j0 : SpanFeatureComponent (atomOwner ⟨3089,by decide⟩) 125 (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3089_0_0v (by simp) n3089_0_0t0
private theorem n3089_0_0j1 : SpanFeatureComponent (atomOwner ⟨3089,by decide⟩) 125 (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3089_0_0v (by simp) n3089_0_0t1
private theorem n3089_0_0j2 : SpanFeatureComponent (atomOwner ⟨3089,by decide⟩) 125 (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3089_0_0v (by simp) n3089_0_0t2
private theorem n3089_0_0j3 : SpanFeatureComponent (atomOwner ⟨3089,by decide⟩) 125 (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3089_0_0v (by simp) n3089_0_0t3
private theorem n3089_0_0j5 : SpanFeatureComponent (atomOwner ⟨3089,by decide⟩) 125 (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3089_0_0v (by simp) n3089_0_0t5
private theorem n3089_0_0j6 : SpanFeatureComponent (atomOwner ⟨3089,by decide⟩) 125 (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3089_0_0v (fun _ => activeSpan125) n3089_0_0t6
private theorem n3089_0_0j7 : SpanFeatureComponent (atomOwner ⟨3089,by decide⟩) 125 (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3089_0_0v (by simp) n3089_0_0t7
private theorem n3089_0_0j8 : SpanFeatureComponent (atomOwner ⟨3089,by decide⟩) 125 (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3089_0_0v (by simp) n3089_0_0t8
private theorem n3089_0_0j9 : SpanFeatureComponent (atomOwner ⟨3089,by decide⟩) 125 (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3089_0_0v (by simp) n3089_0_0t9
private theorem n3089_0_0j4 : SpanFeatureComponent (atomOwner ⟨3089,by decide⟩) 125 (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3089_valid endpointValue3090_valid endpointPass3089_4
private theorem n3089_0_0j10 : SpanFeatureComponent (atomOwner ⟨3089,by decide⟩) 125 (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3089_valid endpointValue3090_valid endpointPass3089_10
theorem atomReplay3089 : Numerics.SpanFeatureBounds (atomOwner ⟨3089,by decide⟩) (atomSpan ⟨3089,by decide⟩) (atomLeft ⟨3089,by decide⟩) (atomRight ⟨3089,by decide⟩) := by
  have hs : atomSpan ⟨3089,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3089,by decide⟩ = (⟨708297941,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3089,by decide⟩ = (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3089_0_0j0
  · exact n3089_0_0j1
  · exact n3089_0_0j2
  · exact n3089_0_0j3
  · exact n3089_0_0j4
  · exact n3089_0_0j5
  · exact n3089_0_0j6
  · exact n3089_0_0j7
  · exact n3089_0_0j8
  · exact n3089_0_0j9
  · exact n3089_0_0j10
private theorem n3090_0_0j0 : SpanFeatureComponent (atomOwner ⟨3090,by decide⟩) 125 (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) (⟨256189,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3090_0_0v (by simp) n3090_0_0t0
private theorem n3090_0_0j1 : SpanFeatureComponent (atomOwner ⟨3090,by decide⟩) 125 (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) (⟨256189,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3090_0_0v (by simp) n3090_0_0t1
private theorem n3090_0_0j2 : SpanFeatureComponent (atomOwner ⟨3090,by decide⟩) 125 (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) (⟨256189,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3090_0_0v (by simp) n3090_0_0t2
private theorem n3090_0_0j3 : SpanFeatureComponent (atomOwner ⟨3090,by decide⟩) 125 (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) (⟨256189,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3090_0_0v (by simp) n3090_0_0t3
private theorem n3090_0_0j5 : SpanFeatureComponent (atomOwner ⟨3090,by decide⟩) 125 (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) (⟨256189,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3090_0_0v (by simp) n3090_0_0t5
private theorem n3090_0_0j6 : SpanFeatureComponent (atomOwner ⟨3090,by decide⟩) 125 (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) (⟨256189,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3090_0_0v (fun _ => activeSpan125) n3090_0_0t6
private theorem n3090_0_0j7 : SpanFeatureComponent (atomOwner ⟨3090,by decide⟩) 125 (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) (⟨256189,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3090_0_0v (by simp) n3090_0_0t7
private theorem n3090_0_0j8 : SpanFeatureComponent (atomOwner ⟨3090,by decide⟩) 125 (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) (⟨256189,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3090_0_0v (by simp) n3090_0_0t8
private theorem n3090_0_0j9 : SpanFeatureComponent (atomOwner ⟨3090,by decide⟩) 125 (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) (⟨256189,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3090_0_0v (by simp) n3090_0_0t9
private theorem n3090_0_0j4 : SpanFeatureComponent (atomOwner ⟨3090,by decide⟩) 125 (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) (⟨256189,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3090_valid endpointValue3091_valid endpointPass3090_4
private theorem n3090_0_0j10 : SpanFeatureComponent (atomOwner ⟨3090,by decide⟩) 125 (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) (⟨256189,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3090_valid endpointValue3091_valid endpointPass3090_10
theorem atomReplay3090 : Numerics.SpanFeatureBounds (atomOwner ⟨3090,by decide⟩) (atomSpan ⟨3090,by decide⟩) (atomLeft ⟨3090,by decide⟩) (atomRight ⟨3090,by decide⟩) := by
  have hs : atomSpan ⟨3090,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3090,by decide⟩ = (⟨28332185041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3090,by decide⟩ = (⟨256189,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3090_0_0j0
  · exact n3090_0_0j1
  · exact n3090_0_0j2
  · exact n3090_0_0j3
  · exact n3090_0_0j4
  · exact n3090_0_0j5
  · exact n3090_0_0j6
  · exact n3090_0_0j7
  · exact n3090_0_0j8
  · exact n3090_0_0j9
  · exact n3090_0_0j10
private theorem n3091_0_0j0 : SpanFeatureComponent (atomOwner ⟨3091,by decide⟩) 125 (⟨256189,409600,by decide,by decide⟩ : ℚ) (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3091_0_0v (by simp) n3091_0_0t0
private theorem n3091_0_0j1 : SpanFeatureComponent (atomOwner ⟨3091,by decide⟩) 125 (⟨256189,409600,by decide,by decide⟩ : ℚ) (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3091_0_0v (by simp) n3091_0_0t1
private theorem n3091_0_0j2 : SpanFeatureComponent (atomOwner ⟨3091,by decide⟩) 125 (⟨256189,409600,by decide,by decide⟩ : ℚ) (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3091_0_0v (by simp) n3091_0_0t2
private theorem n3091_0_0j3 : SpanFeatureComponent (atomOwner ⟨3091,by decide⟩) 125 (⟨256189,409600,by decide,by decide⟩ : ℚ) (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3091_0_0v (by simp) n3091_0_0t3
private theorem n3091_0_0j5 : SpanFeatureComponent (atomOwner ⟨3091,by decide⟩) 125 (⟨256189,409600,by decide,by decide⟩ : ℚ) (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3091_0_0v (by simp) n3091_0_0t5
private theorem n3091_0_0j6 : SpanFeatureComponent (atomOwner ⟨3091,by decide⟩) 125 (⟨256189,409600,by decide,by decide⟩ : ℚ) (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3091_0_0v (fun _ => activeSpan125) n3091_0_0t6
private theorem n3091_0_0j7 : SpanFeatureComponent (atomOwner ⟨3091,by decide⟩) 125 (⟨256189,409600,by decide,by decide⟩ : ℚ) (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3091_0_0v (by simp) n3091_0_0t7
private theorem n3091_0_0j8 : SpanFeatureComponent (atomOwner ⟨3091,by decide⟩) 125 (⟨256189,409600,by decide,by decide⟩ : ℚ) (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3091_0_0v (by simp) n3091_0_0t8
private theorem n3091_0_0j9 : SpanFeatureComponent (atomOwner ⟨3091,by decide⟩) 125 (⟨256189,409600,by decide,by decide⟩ : ℚ) (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3091_0_0v (by simp) n3091_0_0t9
private theorem n3091_0_0j4 : SpanFeatureComponent (atomOwner ⟨3091,by decide⟩) 125 (⟨256189,409600,by decide,by decide⟩ : ℚ) (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3091_valid endpointValue3092_valid endpointPass3091_4
private theorem n3091_0_0j10 : SpanFeatureComponent (atomOwner ⟨3091,by decide⟩) 125 (⟨256189,409600,by decide,by decide⟩ : ℚ) (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3091_valid endpointValue3092_valid endpointPass3091_10
theorem atomReplay3091 : Numerics.SpanFeatureBounds (atomOwner ⟨3091,by decide⟩) (atomSpan ⟨3091,by decide⟩) (atomLeft ⟨3091,by decide⟩) (atomRight ⟨3091,by decide⟩) := by
  have hs : atomSpan ⟨3091,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3091,by decide⟩ = (⟨256189,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3091,by decide⟩ = (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3091_0_0j0
  · exact n3091_0_0j1
  · exact n3091_0_0j2
  · exact n3091_0_0j3
  · exact n3091_0_0j4
  · exact n3091_0_0j5
  · exact n3091_0_0j6
  · exact n3091_0_0j7
  · exact n3091_0_0j8
  · exact n3091_0_0j9
  · exact n3091_0_0j10
private theorem n3092_0_0j0 : SpanFeatureComponent (atomOwner ⟨3092,by decide⟩) 125 (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3092_0_0v (by simp) n3092_0_0t0
private theorem n3092_0_0j1 : SpanFeatureComponent (atomOwner ⟨3092,by decide⟩) 125 (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3092_0_0v (by simp) n3092_0_0t1
private theorem n3092_0_0j2 : SpanFeatureComponent (atomOwner ⟨3092,by decide⟩) 125 (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3092_0_0v (by simp) n3092_0_0t2
private theorem n3092_0_0j3 : SpanFeatureComponent (atomOwner ⟨3092,by decide⟩) 125 (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3092_0_0v (by simp) n3092_0_0t3
private theorem n3092_0_0j5 : SpanFeatureComponent (atomOwner ⟨3092,by decide⟩) 125 (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3092_0_0v (by simp) n3092_0_0t5
private theorem n3092_0_0j6 : SpanFeatureComponent (atomOwner ⟨3092,by decide⟩) 125 (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3092_0_0v (fun _ => activeSpan125) n3092_0_0t6
private theorem n3092_0_0j7 : SpanFeatureComponent (atomOwner ⟨3092,by decide⟩) 125 (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3092_0_0v (by simp) n3092_0_0t7
private theorem n3092_0_0j8 : SpanFeatureComponent (atomOwner ⟨3092,by decide⟩) 125 (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3092_0_0v (by simp) n3092_0_0t8
private theorem n3092_0_0j9 : SpanFeatureComponent (atomOwner ⟨3092,by decide⟩) 125 (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3092_0_0v (by simp) n3092_0_0t9
private theorem n3092_0_0j4 : SpanFeatureComponent (atomOwner ⟨3092,by decide⟩) 125 (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3092_valid endpointValue3093_valid endpointPass3092_4
private theorem n3092_0_0j10 : SpanFeatureComponent (atomOwner ⟨3092,by decide⟩) 125 (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3092_valid endpointValue3093_valid endpointPass3092_10
theorem atomReplay3092 : Numerics.SpanFeatureBounds (atomOwner ⟨3092,by decide⟩) (atomSpan ⟨3092,by decide⟩) (atomLeft ⟨3092,by decide⟩) (atomRight ⟨3092,by decide⟩) := by
  have hs : atomSpan ⟨3092,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3092,by decide⟩ = (⟨1133308967,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3092,by decide⟩ = (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3092_0_0j0
  · exact n3092_0_0j1
  · exact n3092_0_0j2
  · exact n3092_0_0j3
  · exact n3092_0_0j4
  · exact n3092_0_0j5
  · exact n3092_0_0j6
  · exact n3092_0_0j7
  · exact n3092_0_0j8
  · exact n3092_0_0j9
  · exact n3092_0_0j10
private theorem n3093_0_0j0 : SpanFeatureComponent (atomOwner ⟨3093,by decide⟩) 125 (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) (⟨209876067,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3093_0_0v (by simp) n3093_0_0t0
private theorem n3093_0_0j1 : SpanFeatureComponent (atomOwner ⟨3093,by decide⟩) 125 (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) (⟨209876067,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3093_0_0v (by simp) n3093_0_0t1
private theorem n3093_0_0j2 : SpanFeatureComponent (atomOwner ⟨3093,by decide⟩) 125 (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) (⟨209876067,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3093_0_0v (by simp) n3093_0_0t2
private theorem n3093_0_0j3 : SpanFeatureComponent (atomOwner ⟨3093,by decide⟩) 125 (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) (⟨209876067,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3093_0_0v (by simp) n3093_0_0t3
private theorem n3093_0_0j5 : SpanFeatureComponent (atomOwner ⟨3093,by decide⟩) 125 (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) (⟨209876067,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3093_0_0v (by simp) n3093_0_0t5
private theorem n3093_0_0j6 : SpanFeatureComponent (atomOwner ⟨3093,by decide⟩) 125 (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) (⟨209876067,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3093_0_0v (fun _ => activeSpan125) n3093_0_0t6
private theorem n3093_0_0j7 : SpanFeatureComponent (atomOwner ⟨3093,by decide⟩) 125 (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) (⟨209876067,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3093_0_0v (by simp) n3093_0_0t7
private theorem n3093_0_0j8 : SpanFeatureComponent (atomOwner ⟨3093,by decide⟩) 125 (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) (⟨209876067,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3093_0_0v (by simp) n3093_0_0t8
private theorem n3093_0_0j9 : SpanFeatureComponent (atomOwner ⟨3093,by decide⟩) 125 (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) (⟨209876067,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3093_0_0v (by simp) n3093_0_0t9
private theorem n3093_0_0j4 : SpanFeatureComponent (atomOwner ⟨3093,by decide⟩) 125 (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) (⟨209876067,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3093_valid endpointValue3094_valid endpointPass3093_4
private theorem n3093_0_0j10 : SpanFeatureComponent (atomOwner ⟨3093,by decide⟩) 125 (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) (⟨209876067,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3093_valid endpointValue3094_valid endpointPass3093_10
theorem atomReplay3093 : Numerics.SpanFeatureBounds (atomOwner ⟨3093,by decide⟩) (atomSpan ⟨3093,by decide⟩) (atomLeft ⟨3093,by decide⟩) (atomRight ⟨3093,by decide⟩) := by
  have hs : atomSpan ⟨3093,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3093,by decide⟩ = (⟨3541624487,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3093,by decide⟩ = (⟨209876067,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3093_0_0j0
  · exact n3093_0_0j1
  · exact n3093_0_0j2
  · exact n3093_0_0j3
  · exact n3093_0_0j4
  · exact n3093_0_0j5
  · exact n3093_0_0j6
  · exact n3093_0_0j7
  · exact n3093_0_0j8
  · exact n3093_0_0j9
  · exact n3093_0_0j10
private theorem n3094_0_0j0 : SpanFeatureComponent (atomOwner ⟨3094,by decide⟩) 125 (⟨209876067,335544320,by decide,by decide⟩ : ℚ) (⟨442711619,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3094_0_0v (by simp) n3094_0_0t0
private theorem n3094_0_0j1 : SpanFeatureComponent (atomOwner ⟨3094,by decide⟩) 125 (⟨209876067,335544320,by decide,by decide⟩ : ℚ) (⟨442711619,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3094_0_0v (by simp) n3094_0_0t1
private theorem n3094_0_0j2 : SpanFeatureComponent (atomOwner ⟨3094,by decide⟩) 125 (⟨209876067,335544320,by decide,by decide⟩ : ℚ) (⟨442711619,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3094_0_0v (by simp) n3094_0_0t2
private theorem n3094_0_0j3 : SpanFeatureComponent (atomOwner ⟨3094,by decide⟩) 125 (⟨209876067,335544320,by decide,by decide⟩ : ℚ) (⟨442711619,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3094_0_0v (by simp) n3094_0_0t3
private theorem n3094_0_0j5 : SpanFeatureComponent (atomOwner ⟨3094,by decide⟩) 125 (⟨209876067,335544320,by decide,by decide⟩ : ℚ) (⟨442711619,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3094_0_0v (by simp) n3094_0_0t5
private theorem n3094_0_0j6 : SpanFeatureComponent (atomOwner ⟨3094,by decide⟩) 125 (⟨209876067,335544320,by decide,by decide⟩ : ℚ) (⟨442711619,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3094_0_0v (fun _ => activeSpan125) n3094_0_0t6
private theorem n3094_0_0j7 : SpanFeatureComponent (atomOwner ⟨3094,by decide⟩) 125 (⟨209876067,335544320,by decide,by decide⟩ : ℚ) (⟨442711619,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3094_0_0v (by simp) n3094_0_0t7
private theorem n3094_0_0j8 : SpanFeatureComponent (atomOwner ⟨3094,by decide⟩) 125 (⟨209876067,335544320,by decide,by decide⟩ : ℚ) (⟨442711619,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3094_0_0v (by simp) n3094_0_0t8
private theorem n3094_0_0j9 : SpanFeatureComponent (atomOwner ⟨3094,by decide⟩) 125 (⟨209876067,335544320,by decide,by decide⟩ : ℚ) (⟨442711619,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3094_0_0v (by simp) n3094_0_0t9
private theorem n3094_0_0j4 : SpanFeatureComponent (atomOwner ⟨3094,by decide⟩) 125 (⟨209876067,335544320,by decide,by decide⟩ : ℚ) (⟨442711619,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3094_valid endpointValue3095_valid endpointPass3094_4
private theorem n3094_0_0j10 : SpanFeatureComponent (atomOwner ⟨3094,by decide⟩) 125 (⟨209876067,335544320,by decide,by decide⟩ : ℚ) (⟨442711619,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3094_valid endpointValue3095_valid endpointPass3094_10
theorem atomReplay3094 : Numerics.SpanFeatureBounds (atomOwner ⟨3094,by decide⟩) (atomSpan ⟨3094,by decide⟩) (atomLeft ⟨3094,by decide⟩) (atomRight ⟨3094,by decide⟩) := by
  have hs : atomSpan ⟨3094,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3094,by decide⟩ = (⟨209876067,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3094,by decide⟩ = (⟨442711619,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3094_0_0j0
  · exact n3094_0_0j1
  · exact n3094_0_0j2
  · exact n3094_0_0j3
  · exact n3094_0_0j4
  · exact n3094_0_0j5
  · exact n3094_0_0j6
  · exact n3094_0_0j7
  · exact n3094_0_0j8
  · exact n3094_0_0j9
  · exact n3094_0_0j10
private theorem n3095_0_0j0 : SpanFeatureComponent (atomOwner ⟨3095,by decide⟩) 125 (⟨442711619,707788800,by decide,by decide⟩ : ℚ) (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3095_0_0v (by simp) n3095_0_0t0
private theorem n3095_0_0j1 : SpanFeatureComponent (atomOwner ⟨3095,by decide⟩) 125 (⟨442711619,707788800,by decide,by decide⟩ : ℚ) (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3095_0_0v (by simp) n3095_0_0t1
private theorem n3095_0_0j2 : SpanFeatureComponent (atomOwner ⟨3095,by decide⟩) 125 (⟨442711619,707788800,by decide,by decide⟩ : ℚ) (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3095_0_0v (by simp) n3095_0_0t2
private theorem n3095_0_0j3 : SpanFeatureComponent (atomOwner ⟨3095,by decide⟩) 125 (⟨442711619,707788800,by decide,by decide⟩ : ℚ) (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3095_0_0v (by simp) n3095_0_0t3
private theorem n3095_0_0j5 : SpanFeatureComponent (atomOwner ⟨3095,by decide⟩) 125 (⟨442711619,707788800,by decide,by decide⟩ : ℚ) (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3095_0_0v (by simp) n3095_0_0t5
private theorem n3095_0_0j6 : SpanFeatureComponent (atomOwner ⟨3095,by decide⟩) 125 (⟨442711619,707788800,by decide,by decide⟩ : ℚ) (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3095_0_0v (fun _ => activeSpan125) n3095_0_0t6
private theorem n3095_0_0j7 : SpanFeatureComponent (atomOwner ⟨3095,by decide⟩) 125 (⟨442711619,707788800,by decide,by decide⟩ : ℚ) (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3095_0_0v (by simp) n3095_0_0t7
private theorem n3095_0_0j8 : SpanFeatureComponent (atomOwner ⟨3095,by decide⟩) 125 (⟨442711619,707788800,by decide,by decide⟩ : ℚ) (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3095_0_0v (by simp) n3095_0_0t8
private theorem n3095_0_0j9 : SpanFeatureComponent (atomOwner ⟨3095,by decide⟩) 125 (⟨442711619,707788800,by decide,by decide⟩ : ℚ) (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3095_0_0v (by simp) n3095_0_0t9
private theorem n3095_0_0j4 : SpanFeatureComponent (atomOwner ⟨3095,by decide⟩) 125 (⟨442711619,707788800,by decide,by decide⟩ : ℚ) (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3095_valid endpointValue3096_valid endpointPass3095_4
private theorem n3095_0_0j10 : SpanFeatureComponent (atomOwner ⟨3095,by decide⟩) 125 (⟨442711619,707788800,by decide,by decide⟩ : ℚ) (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3095_valid endpointValue3096_valid endpointPass3095_10
theorem atomReplay3095 : Numerics.SpanFeatureBounds (atomOwner ⟨3095,by decide⟩) (atomSpan ⟨3095,by decide⟩) (atomLeft ⟨3095,by decide⟩) (atomRight ⟨3095,by decide⟩) := by
  have hs : atomSpan ⟨3095,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3095,by decide⟩ = (⟨442711619,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3095,by decide⟩ = (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3095_0_0j0
  · exact n3095_0_0j1
  · exact n3095_0_0j2
  · exact n3095_0_0j3
  · exact n3095_0_0j4
  · exact n3095_0_0j5
  · exact n3095_0_0j6
  · exact n3095_0_0j7
  · exact n3095_0_0j8
  · exact n3095_0_0j9
  · exact n3095_0_0j10
private theorem n3096_0_0j0 : SpanFeatureComponent (atomOwner ⟨3096,by decide⟩) 125 (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) (⟨5247055,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3096_0_0v (by simp) n3096_0_0t0
private theorem n3096_0_0j1 : SpanFeatureComponent (atomOwner ⟨3096,by decide⟩) 125 (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) (⟨5247055,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3096_0_0v (by simp) n3096_0_0t1
private theorem n3096_0_0j2 : SpanFeatureComponent (atomOwner ⟨3096,by decide⟩) 125 (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) (⟨5247055,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3096_0_0v (by simp) n3096_0_0t2
private theorem n3096_0_0j3 : SpanFeatureComponent (atomOwner ⟨3096,by decide⟩) 125 (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) (⟨5247055,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3096_0_0v (by simp) n3096_0_0t3
private theorem n3096_0_0j5 : SpanFeatureComponent (atomOwner ⟨3096,by decide⟩) 125 (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) (⟨5247055,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3096_0_0v (by simp) n3096_0_0t5
private theorem n3096_0_0j6 : SpanFeatureComponent (atomOwner ⟨3096,by decide⟩) 125 (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) (⟨5247055,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3096_0_0v (fun _ => activeSpan125) n3096_0_0t6
private theorem n3096_0_0j7 : SpanFeatureComponent (atomOwner ⟨3096,by decide⟩) 125 (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) (⟨5247055,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3096_0_0v (by simp) n3096_0_0t7
private theorem n3096_0_0j8 : SpanFeatureComponent (atomOwner ⟨3096,by decide⟩) 125 (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) (⟨5247055,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3096_0_0v (by simp) n3096_0_0t8
private theorem n3096_0_0j9 : SpanFeatureComponent (atomOwner ⟨3096,by decide⟩) 125 (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) (⟨5247055,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3096_0_0v (by simp) n3096_0_0t9
private theorem n3096_0_0j4 : SpanFeatureComponent (atomOwner ⟨3096,by decide⟩) 125 (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) (⟨5247055,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3096_valid endpointValue3097_valid endpointPass3096_4
private theorem n3096_0_0j10 : SpanFeatureComponent (atomOwner ⟨3096,by decide⟩) 125 (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) (⟨5247055,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3096_valid endpointValue3097_valid endpointPass3096_10
theorem atomReplay3096 : Numerics.SpanFeatureBounds (atomOwner ⟨3096,by decide⟩) (atomSpan ⟨3096,by decide⟩) (atomLeft ⟨3096,by decide⟩) (atomRight ⟨3096,by decide⟩) := by
  have hs : atomSpan ⟨3096,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3096,by decide⟩ = (⟨28333819603,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3096,by decide⟩ = (⟨5247055,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3096_0_0j0
  · exact n3096_0_0j1
  · exact n3096_0_0j2
  · exact n3096_0_0j3
  · exact n3096_0_0j4
  · exact n3096_0_0j5
  · exact n3096_0_0j6
  · exact n3096_0_0j7
  · exact n3096_0_0j8
  · exact n3096_0_0j9
  · exact n3096_0_0j10
private theorem n3097_0_0j0 : SpanFeatureComponent (atomOwner ⟨3097,by decide⟩) 125 (⟨5247055,8388608,by decide,by decide⟩ : ℚ) (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3097_0_0v (by simp) n3097_0_0t0
private theorem n3097_0_0j1 : SpanFeatureComponent (atomOwner ⟨3097,by decide⟩) 125 (⟨5247055,8388608,by decide,by decide⟩ : ℚ) (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3097_0_0v (by simp) n3097_0_0t1
private theorem n3097_0_0j2 : SpanFeatureComponent (atomOwner ⟨3097,by decide⟩) 125 (⟨5247055,8388608,by decide,by decide⟩ : ℚ) (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3097_0_0v (by simp) n3097_0_0t2
private theorem n3097_0_0j3 : SpanFeatureComponent (atomOwner ⟨3097,by decide⟩) 125 (⟨5247055,8388608,by decide,by decide⟩ : ℚ) (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3097_0_0v (by simp) n3097_0_0t3
private theorem n3097_0_0j5 : SpanFeatureComponent (atomOwner ⟨3097,by decide⟩) 125 (⟨5247055,8388608,by decide,by decide⟩ : ℚ) (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3097_0_0v (by simp) n3097_0_0t5
private theorem n3097_0_0j6 : SpanFeatureComponent (atomOwner ⟨3097,by decide⟩) 125 (⟨5247055,8388608,by decide,by decide⟩ : ℚ) (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3097_0_0v (fun _ => activeSpan125) n3097_0_0t6
private theorem n3097_0_0j7 : SpanFeatureComponent (atomOwner ⟨3097,by decide⟩) 125 (⟨5247055,8388608,by decide,by decide⟩ : ℚ) (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3097_0_0v (by simp) n3097_0_0t7
private theorem n3097_0_0j8 : SpanFeatureComponent (atomOwner ⟨3097,by decide⟩) 125 (⟨5247055,8388608,by decide,by decide⟩ : ℚ) (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3097_0_0v (by simp) n3097_0_0t8
private theorem n3097_0_0j9 : SpanFeatureComponent (atomOwner ⟨3097,by decide⟩) 125 (⟨5247055,8388608,by decide,by decide⟩ : ℚ) (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3097_0_0v (by simp) n3097_0_0t9
private theorem n3097_0_0j4 : SpanFeatureComponent (atomOwner ⟨3097,by decide⟩) 125 (⟨5247055,8388608,by decide,by decide⟩ : ℚ) (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3097_valid endpointValue3098_valid endpointPass3097_4
private theorem n3097_0_0j10 : SpanFeatureComponent (atomOwner ⟨3097,by decide⟩) 125 (⟨5247055,8388608,by decide,by decide⟩ : ℚ) (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3097_valid endpointValue3098_valid endpointPass3097_10
theorem atomReplay3097 : Numerics.SpanFeatureBounds (atomOwner ⟨3097,by decide⟩) (atomSpan ⟨3097,by decide⟩) (atomLeft ⟨3097,by decide⟩) (atomRight ⟨3097,by decide⟩) := by
  have hs : atomSpan ⟨3097,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3097,by decide⟩ = (⟨5247055,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3097,by decide⟩ = (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3097_0_0j0
  · exact n3097_0_0j1
  · exact n3097_0_0j2
  · exact n3097_0_0j3
  · exact n3097_0_0j4
  · exact n3097_0_0j5
  · exact n3097_0_0j6
  · exact n3097_0_0j7
  · exact n3097_0_0j8
  · exact n3097_0_0j9
  · exact n3097_0_0j10
private theorem n3098_0_0j0 : SpanFeatureComponent (atomOwner ⟨3098,by decide⟩) 125 (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) (⟨2213645,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3098_0_0v (by simp) n3098_0_0t0
private theorem n3098_0_0j1 : SpanFeatureComponent (atomOwner ⟨3098,by decide⟩) 125 (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) (⟨2213645,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3098_0_0v (by simp) n3098_0_0t1
private theorem n3098_0_0j2 : SpanFeatureComponent (atomOwner ⟨3098,by decide⟩) 125 (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) (⟨2213645,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3098_0_0v (by simp) n3098_0_0t2
private theorem n3098_0_0j3 : SpanFeatureComponent (atomOwner ⟨3098,by decide⟩) 125 (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) (⟨2213645,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3098_0_0v (by simp) n3098_0_0t3
private theorem n3098_0_0j5 : SpanFeatureComponent (atomOwner ⟨3098,by decide⟩) 125 (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) (⟨2213645,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3098_0_0v (by simp) n3098_0_0t5
private theorem n3098_0_0j6 : SpanFeatureComponent (atomOwner ⟨3098,by decide⟩) 125 (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) (⟨2213645,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3098_0_0v (fun _ => activeSpan125) n3098_0_0t6
private theorem n3098_0_0j7 : SpanFeatureComponent (atomOwner ⟨3098,by decide⟩) 125 (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) (⟨2213645,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3098_0_0v (by simp) n3098_0_0t7
private theorem n3098_0_0j8 : SpanFeatureComponent (atomOwner ⟨3098,by decide⟩) 125 (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) (⟨2213645,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3098_0_0v (by simp) n3098_0_0t8
private theorem n3098_0_0j9 : SpanFeatureComponent (atomOwner ⟨3098,by decide⟩) 125 (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) (⟨2213645,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3098_0_0v (by simp) n3098_0_0t9
private theorem n3098_0_0j4 : SpanFeatureComponent (atomOwner ⟨3098,by decide⟩) 125 (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) (⟨2213645,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3098_valid endpointValue3099_valid endpointPass3098_4
private theorem n3098_0_0j10 : SpanFeatureComponent (atomOwner ⟨3098,by decide⟩) 125 (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) (⟨2213645,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3098_valid endpointValue3099_valid endpointPass3098_10
theorem atomReplay3098 : Numerics.SpanFeatureBounds (atomOwner ⟨3098,by decide⟩) (atomSpan ⟨3098,by decide⟩) (atomLeft ⟨3098,by decide⟩) (atomRight ⟨3098,by decide⟩) := by
  have hs : atomSpan ⟨3098,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3098,by decide⟩ = (⟨28334375801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3098,by decide⟩ = (⟨2213645,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3098_0_0j0
  · exact n3098_0_0j1
  · exact n3098_0_0j2
  · exact n3098_0_0j3
  · exact n3098_0_0j4
  · exact n3098_0_0j5
  · exact n3098_0_0j6
  · exact n3098_0_0j7
  · exact n3098_0_0j8
  · exact n3098_0_0j9
  · exact n3098_0_0j10
private theorem n3099_0_0j0 : SpanFeatureComponent (atomOwner ⟨3099,by decide⟩) 125 (⟨2213645,3538944,by decide,by decide⟩ : ℚ) (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3099_0_0v (by simp) n3099_0_0t0
private theorem n3099_0_0j1 : SpanFeatureComponent (atomOwner ⟨3099,by decide⟩) 125 (⟨2213645,3538944,by decide,by decide⟩ : ℚ) (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3099_0_0v (by simp) n3099_0_0t1
private theorem n3099_0_0j2 : SpanFeatureComponent (atomOwner ⟨3099,by decide⟩) 125 (⟨2213645,3538944,by decide,by decide⟩ : ℚ) (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3099_0_0v (by simp) n3099_0_0t2
private theorem n3099_0_0j3 : SpanFeatureComponent (atomOwner ⟨3099,by decide⟩) 125 (⟨2213645,3538944,by decide,by decide⟩ : ℚ) (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3099_0_0v (by simp) n3099_0_0t3
private theorem n3099_0_0j5 : SpanFeatureComponent (atomOwner ⟨3099,by decide⟩) 125 (⟨2213645,3538944,by decide,by decide⟩ : ℚ) (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3099_0_0v (by simp) n3099_0_0t5
private theorem n3099_0_0j6 : SpanFeatureComponent (atomOwner ⟨3099,by decide⟩) 125 (⟨2213645,3538944,by decide,by decide⟩ : ℚ) (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3099_0_0v (fun _ => activeSpan125) n3099_0_0t6
private theorem n3099_0_0j7 : SpanFeatureComponent (atomOwner ⟨3099,by decide⟩) 125 (⟨2213645,3538944,by decide,by decide⟩ : ℚ) (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3099_0_0v (by simp) n3099_0_0t7
private theorem n3099_0_0j8 : SpanFeatureComponent (atomOwner ⟨3099,by decide⟩) 125 (⟨2213645,3538944,by decide,by decide⟩ : ℚ) (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3099_0_0v (by simp) n3099_0_0t8
private theorem n3099_0_0j9 : SpanFeatureComponent (atomOwner ⟨3099,by decide⟩) 125 (⟨2213645,3538944,by decide,by decide⟩ : ℚ) (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3099_0_0v (by simp) n3099_0_0t9
private theorem n3099_0_0j4 : SpanFeatureComponent (atomOwner ⟨3099,by decide⟩) 125 (⟨2213645,3538944,by decide,by decide⟩ : ℚ) (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3099_valid endpointValue3100_valid endpointPass3099_4
private theorem n3099_0_0j10 : SpanFeatureComponent (atomOwner ⟨3099,by decide⟩) 125 (⟨2213645,3538944,by decide,by decide⟩ : ℚ) (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3099_valid endpointValue3100_valid endpointPass3099_10
theorem atomReplay3099 : Numerics.SpanFeatureBounds (atomOwner ⟨3099,by decide⟩) (atomSpan ⟨3099,by decide⟩) (atomLeft ⟨3099,by decide⟩) (atomRight ⟨3099,by decide⟩) := by
  have hs : atomSpan ⟨3099,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3099,by decide⟩ = (⟨2213645,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3099,by decide⟩ = (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3099_0_0j0
  · exact n3099_0_0j1
  · exact n3099_0_0j2
  · exact n3099_0_0j3
  · exact n3099_0_0j4
  · exact n3099_0_0j5
  · exact n3099_0_0j6
  · exact n3099_0_0j7
  · exact n3099_0_0j8
  · exact n3099_0_0j9
  · exact n3099_0_0j10
private theorem n3100_0_0j0 : SpanFeatureComponent (atomOwner ⟨3100,by decide⟩) 125 (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3100_0_0v (by simp) n3100_0_0t0
private theorem n3100_0_0j1 : SpanFeatureComponent (atomOwner ⟨3100,by decide⟩) 125 (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3100_0_0v (by simp) n3100_0_0t1
private theorem n3100_0_0j2 : SpanFeatureComponent (atomOwner ⟨3100,by decide⟩) 125 (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3100_0_0v (by simp) n3100_0_0t2
private theorem n3100_0_0j3 : SpanFeatureComponent (atomOwner ⟨3100,by decide⟩) 125 (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3100_0_0v (by simp) n3100_0_0t3
private theorem n3100_0_0j5 : SpanFeatureComponent (atomOwner ⟨3100,by decide⟩) 125 (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3100_0_0v (by simp) n3100_0_0t5
private theorem n3100_0_0j6 : SpanFeatureComponent (atomOwner ⟨3100,by decide⟩) 125 (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3100_0_0v (fun _ => activeSpan125) n3100_0_0t6
private theorem n3100_0_0j7 : SpanFeatureComponent (atomOwner ⟨3100,by decide⟩) 125 (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3100_0_0v (by simp) n3100_0_0t7
private theorem n3100_0_0j8 : SpanFeatureComponent (atomOwner ⟨3100,by decide⟩) 125 (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3100_0_0v (by simp) n3100_0_0t8
private theorem n3100_0_0j9 : SpanFeatureComponent (atomOwner ⟨3100,by decide⟩) 125 (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3100_0_0v (by simp) n3100_0_0t9
private theorem n3100_0_0j4 : SpanFeatureComponent (atomOwner ⟨3100,by decide⟩) 125 (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3100_valid endpointValue3101_valid endpointPass3100_4
private theorem n3100_0_0j10 : SpanFeatureComponent (atomOwner ⟨3100,by decide⟩) 125 (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3100_valid endpointValue3101_valid endpointPass3100_10
theorem atomReplay3100 : Numerics.SpanFeatureBounds (atomOwner ⟨3100,by decide⟩) (atomSpan ⟨3100,by decide⟩) (atomLeft ⟨3100,by decide⟩) (atomRight ⟨3100,by decide⟩) := by
  have hs : atomSpan ⟨3100,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3100,by decide⟩ = (⟨1049442133,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3100,by decide⟩ = (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3100_0_0j0
  · exact n3100_0_0j1
  · exact n3100_0_0j2
  · exact n3100_0_0j3
  · exact n3100_0_0j4
  · exact n3100_0_0j5
  · exact n3100_0_0j6
  · exact n3100_0_0j7
  · exact n3100_0_0j8
  · exact n3100_0_0j9
  · exact n3100_0_0j10
private theorem n3101_0_0j0 : SpanFeatureComponent (atomOwner ⟨3101,by decide⟩) 125 (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3101_0_0v (by simp) n3101_0_0t0
private theorem n3101_0_0j1 : SpanFeatureComponent (atomOwner ⟨3101,by decide⟩) 125 (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3101_0_0v (by simp) n3101_0_0t1
private theorem n3101_0_0j2 : SpanFeatureComponent (atomOwner ⟨3101,by decide⟩) 125 (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3101_0_0v (by simp) n3101_0_0t2
private theorem n3101_0_0j3 : SpanFeatureComponent (atomOwner ⟨3101,by decide⟩) 125 (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3101_0_0v (by simp) n3101_0_0t3
private theorem n3101_0_0j5 : SpanFeatureComponent (atomOwner ⟨3101,by decide⟩) 125 (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3101_0_0v (by simp) n3101_0_0t5
private theorem n3101_0_0j6 : SpanFeatureComponent (atomOwner ⟨3101,by decide⟩) 125 (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3101_0_0v (fun _ => activeSpan125) n3101_0_0t6
private theorem n3101_0_0j7 : SpanFeatureComponent (atomOwner ⟨3101,by decide⟩) 125 (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3101_0_0v (by simp) n3101_0_0t7
private theorem n3101_0_0j8 : SpanFeatureComponent (atomOwner ⟨3101,by decide⟩) 125 (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3101_0_0v (by simp) n3101_0_0t8
private theorem n3101_0_0j9 : SpanFeatureComponent (atomOwner ⟨3101,by decide⟩) 125 (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3101_0_0v (by simp) n3101_0_0t9
private theorem n3101_0_0j4 : SpanFeatureComponent (atomOwner ⟨3101,by decide⟩) 125 (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3101_valid endpointValue3102_valid endpointPass3101_4
private theorem n3101_0_0j10 : SpanFeatureComponent (atomOwner ⟨3101,by decide⟩) 125 (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3101_valid endpointValue3102_valid endpointPass3101_10
theorem atomReplay3101 : Numerics.SpanFeatureBounds (atomOwner ⟨3101,by decide⟩) (atomSpan ⟨3101,by decide⟩) (atomLeft ⟨3101,by decide⟩) (atomRight ⟨3101,by decide⟩) := by
  have hs : atomSpan ⟨3101,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3101,by decide⟩ = (⟨3541902571,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3101,by decide⟩ = (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3101_0_0j0
  · exact n3101_0_0j1
  · exact n3101_0_0j2
  · exact n3101_0_0j3
  · exact n3101_0_0j4
  · exact n3101_0_0j5
  · exact n3101_0_0j6
  · exact n3101_0_0j7
  · exact n3101_0_0j8
  · exact n3101_0_0j9
  · exact n3101_0_0j10
private theorem n3102_0_0j0 : SpanFeatureComponent (atomOwner ⟨3102,by decide⟩) 125 (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) (⟨16398027,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3102_0_0v (by simp) n3102_0_0t0
private theorem n3102_0_0j1 : SpanFeatureComponent (atomOwner ⟨3102,by decide⟩) 125 (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) (⟨16398027,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3102_0_0v (by simp) n3102_0_0t1
private theorem n3102_0_0j2 : SpanFeatureComponent (atomOwner ⟨3102,by decide⟩) 125 (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) (⟨16398027,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3102_0_0v (by simp) n3102_0_0t2
private theorem n3102_0_0j3 : SpanFeatureComponent (atomOwner ⟨3102,by decide⟩) 125 (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) (⟨16398027,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3102_0_0v (by simp) n3102_0_0t3
private theorem n3102_0_0j5 : SpanFeatureComponent (atomOwner ⟨3102,by decide⟩) 125 (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) (⟨16398027,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3102_0_0v (by simp) n3102_0_0t5
private theorem n3102_0_0j6 : SpanFeatureComponent (atomOwner ⟨3102,by decide⟩) 125 (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) (⟨16398027,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3102_0_0v (fun _ => activeSpan125) n3102_0_0t6
private theorem n3102_0_0j7 : SpanFeatureComponent (atomOwner ⟨3102,by decide⟩) 125 (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) (⟨16398027,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3102_0_0v (by simp) n3102_0_0t7
private theorem n3102_0_0j8 : SpanFeatureComponent (atomOwner ⟨3102,by decide⟩) 125 (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) (⟨16398027,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3102_0_0v (by simp) n3102_0_0t8
private theorem n3102_0_0j9 : SpanFeatureComponent (atomOwner ⟨3102,by decide⟩) 125 (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) (⟨16398027,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3102_0_0v (by simp) n3102_0_0t9
private theorem n3102_0_0j4 : SpanFeatureComponent (atomOwner ⟨3102,by decide⟩) 125 (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) (⟨16398027,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3102_valid endpointValue3103_valid endpointPass3102_4
private theorem n3102_0_0j10 : SpanFeatureComponent (atomOwner ⟨3102,by decide⟩) 125 (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) (⟨16398027,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3102_valid endpointValue3103_valid endpointPass3102_10
theorem atomReplay3102 : Numerics.SpanFeatureBounds (atomOwner ⟨3102,by decide⟩) (atomSpan ⟨3102,by decide⟩) (atomLeft ⟨3102,by decide⟩) (atomRight ⟨3102,by decide⟩) := by
  have hs : atomSpan ⟨3102,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3102,by decide⟩ = (⟨1133420197,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3102,by decide⟩ = (⟨16398027,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3102_0_0j0
  · exact n3102_0_0j1
  · exact n3102_0_0j2
  · exact n3102_0_0j3
  · exact n3102_0_0j4
  · exact n3102_0_0j5
  · exact n3102_0_0j6
  · exact n3102_0_0j7
  · exact n3102_0_0j8
  · exact n3102_0_0j9
  · exact n3102_0_0j10
private theorem n3103_0_0j0 : SpanFeatureComponent (atomOwner ⟨3103,by decide⟩) 125 (⟨16398027,26214400,by decide,by decide⟩ : ℚ) (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3103_0_0v (by simp) n3103_0_0t0
private theorem n3103_0_0j1 : SpanFeatureComponent (atomOwner ⟨3103,by decide⟩) 125 (⟨16398027,26214400,by decide,by decide⟩ : ℚ) (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3103_0_0v (by simp) n3103_0_0t1
private theorem n3103_0_0j2 : SpanFeatureComponent (atomOwner ⟨3103,by decide⟩) 125 (⟨16398027,26214400,by decide,by decide⟩ : ℚ) (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3103_0_0v (by simp) n3103_0_0t2
private theorem n3103_0_0j3 : SpanFeatureComponent (atomOwner ⟨3103,by decide⟩) 125 (⟨16398027,26214400,by decide,by decide⟩ : ℚ) (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3103_0_0v (by simp) n3103_0_0t3
private theorem n3103_0_0j5 : SpanFeatureComponent (atomOwner ⟨3103,by decide⟩) 125 (⟨16398027,26214400,by decide,by decide⟩ : ℚ) (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3103_0_0v (by simp) n3103_0_0t5
private theorem n3103_0_0j6 : SpanFeatureComponent (atomOwner ⟨3103,by decide⟩) 125 (⟨16398027,26214400,by decide,by decide⟩ : ℚ) (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3103_0_0v (fun _ => activeSpan125) n3103_0_0t6
private theorem n3103_0_0j7 : SpanFeatureComponent (atomOwner ⟨3103,by decide⟩) 125 (⟨16398027,26214400,by decide,by decide⟩ : ℚ) (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3103_0_0v (by simp) n3103_0_0t7
private theorem n3103_0_0j8 : SpanFeatureComponent (atomOwner ⟨3103,by decide⟩) 125 (⟨16398027,26214400,by decide,by decide⟩ : ℚ) (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3103_0_0v (by simp) n3103_0_0t8
private theorem n3103_0_0j9 : SpanFeatureComponent (atomOwner ⟨3103,by decide⟩) 125 (⟨16398027,26214400,by decide,by decide⟩ : ℚ) (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3103_0_0v (by simp) n3103_0_0t9
private theorem n3103_0_0j4 : SpanFeatureComponent (atomOwner ⟨3103,by decide⟩) 125 (⟨16398027,26214400,by decide,by decide⟩ : ℚ) (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3103_valid endpointValue3104_valid endpointPass3103_4
private theorem n3103_0_0j10 : SpanFeatureComponent (atomOwner ⟨3103,by decide⟩) 125 (⟨16398027,26214400,by decide,by decide⟩ : ℚ) (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3103_valid endpointValue3104_valid endpointPass3103_10
theorem atomReplay3103 : Numerics.SpanFeatureBounds (atomOwner ⟨3103,by decide⟩) (atomSpan ⟨3103,by decide⟩) (atomLeft ⟨3103,by decide⟩) (atomRight ⟨3103,by decide⟩) := by
  have hs : atomSpan ⟨3103,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3103,by decide⟩ = (⟨16398027,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3103,by decide⟩ = (⟨5667215551,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3103_0_0j0
  · exact n3103_0_0j1
  · exact n3103_0_0j2
  · exact n3103_0_0j3
  · exact n3103_0_0j4
  · exact n3103_0_0j5
  · exact n3103_0_0j6
  · exact n3103_0_0j7
  · exact n3103_0_0j8
  · exact n3103_0_0j9
  · exact n3103_0_0j10

theorem replayPart96 : CoversIndices AtomReplayed 3072 3104 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3072 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3072
  · intro h
    exact atomReplay3073
  · intro h
    exact atomReplay3074
  · intro h
    exact atomReplay3075
  · intro h
    exact atomReplay3076
  · intro h
    exact atomReplay3077
  · intro h
    exact atomReplay3078
  · intro h
    exact atomReplay3079
  · intro h
    exact atomReplay3080
  · intro h
    exact atomReplay3081
  · intro h
    exact atomReplay3082
  · intro h
    exact atomReplay3083
  · intro h
    exact atomReplay3084
  · intro h
    exact atomReplay3085
  · intro h
    exact atomReplay3086
  · intro h
    exact atomReplay3087
  · intro h
    exact atomReplay3088
  · intro h
    exact atomReplay3089
  · intro h
    exact atomReplay3090
  · intro h
    exact atomReplay3091
  · intro h
    exact atomReplay3092
  · intro h
    exact atomReplay3093
  · intro h
    exact atomReplay3094
  · intro h
    exact atomReplay3095
  · intro h
    exact atomReplay3096
  · intro h
    exact atomReplay3097
  · intro h
    exact atomReplay3098
  · intro h
    exact atomReplay3099
  · intro h
    exact atomReplay3100
  · intro h
    exact atomReplay3101
  · intro h
    exact atomReplay3102
  · intro h
    exact atomReplay3103
end Frankl.CertificateFeature
