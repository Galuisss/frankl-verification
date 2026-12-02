import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part110
import Frankl.CertificateFeatureReplay.Part108
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3520_0_0j0 : SpanFeatureComponent (atomOwner ⟨3520,by decide⟩) 125 (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3520_0_0v (by simp) n3520_0_0t0
private theorem n3520_0_0j1 : SpanFeatureComponent (atomOwner ⟨3520,by decide⟩) 125 (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3520_0_0v (by simp) n3520_0_0t1
private theorem n3520_0_0j2 : SpanFeatureComponent (atomOwner ⟨3520,by decide⟩) 125 (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3520_0_0v (by simp) n3520_0_0t2
private theorem n3520_0_0j3 : SpanFeatureComponent (atomOwner ⟨3520,by decide⟩) 125 (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3520_0_0v (by simp) n3520_0_0t3
private theorem n3520_0_0j5 : SpanFeatureComponent (atomOwner ⟨3520,by decide⟩) 125 (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3520_0_0v (by simp) n3520_0_0t5
private theorem n3520_0_0j6 : SpanFeatureComponent (atomOwner ⟨3520,by decide⟩) 125 (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3520_0_0v (fun _ => activeSpan125) n3520_0_0t6
private theorem n3520_0_0j7 : SpanFeatureComponent (atomOwner ⟨3520,by decide⟩) 125 (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3520_0_0v (by simp) n3520_0_0t7
private theorem n3520_0_0j8 : SpanFeatureComponent (atomOwner ⟨3520,by decide⟩) 125 (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3520_0_0v (by simp) n3520_0_0t8
private theorem n3520_0_0j9 : SpanFeatureComponent (atomOwner ⟨3520,by decide⟩) 125 (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3520_0_0v (by simp) n3520_0_0t9
private theorem n3520_0_0j4 : SpanFeatureComponent (atomOwner ⟨3520,by decide⟩) 125 (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3520_valid endpointValue3521_valid endpointPass3520_4
private theorem n3520_0_0j10 : SpanFeatureComponent (atomOwner ⟨3520,by decide⟩) 125 (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3520_valid endpointValue3521_valid endpointPass3520_10
theorem atomReplay3520 : Numerics.SpanFeatureBounds (atomOwner ⟨3520,by decide⟩) (atomSpan ⟨3520,by decide⟩) (atomLeft ⟨3520,by decide⟩) (atomRight ⟨3520,by decide⟩) := by
  have hs : atomSpan ⟨3520,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3520,by decide⟩ = (⟨1055616833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3520,by decide⟩ = (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3520_0_0j0
  · exact n3520_0_0j1
  · exact n3520_0_0j2
  · exact n3520_0_0j3
  · exact n3520_0_0j4
  · exact n3520_0_0j5
  · exact n3520_0_0j6
  · exact n3520_0_0j7
  · exact n3520_0_0j8
  · exact n3520_0_0j9
  · exact n3520_0_0j10
private theorem n3521_0_0j0 : SpanFeatureComponent (atomOwner ⟨3521,by decide⟩) 125 (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3521_0_0v (by simp) n3521_0_0t0
private theorem n3521_0_0j1 : SpanFeatureComponent (atomOwner ⟨3521,by decide⟩) 125 (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3521_0_0v (by simp) n3521_0_0t1
private theorem n3521_0_0j2 : SpanFeatureComponent (atomOwner ⟨3521,by decide⟩) 125 (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3521_0_0v (by simp) n3521_0_0t2
private theorem n3521_0_0j3 : SpanFeatureComponent (atomOwner ⟨3521,by decide⟩) 125 (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3521_0_0v (by simp) n3521_0_0t3
private theorem n3521_0_0j5 : SpanFeatureComponent (atomOwner ⟨3521,by decide⟩) 125 (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3521_0_0v (by simp) n3521_0_0t5
private theorem n3521_0_0j6 : SpanFeatureComponent (atomOwner ⟨3521,by decide⟩) 125 (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3521_0_0v (fun _ => activeSpan125) n3521_0_0t6
private theorem n3521_0_0j7 : SpanFeatureComponent (atomOwner ⟨3521,by decide⟩) 125 (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3521_0_0v (by simp) n3521_0_0t7
private theorem n3521_0_0j8 : SpanFeatureComponent (atomOwner ⟨3521,by decide⟩) 125 (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3521_0_0v (by simp) n3521_0_0t8
private theorem n3521_0_0j9 : SpanFeatureComponent (atomOwner ⟨3521,by decide⟩) 125 (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3521_0_0v (by simp) n3521_0_0t9
private theorem n3521_0_0j4 : SpanFeatureComponent (atomOwner ⟨3521,by decide⟩) 125 (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3521_valid endpointValue3522_valid endpointPass3521_4
private theorem n3521_0_0j10 : SpanFeatureComponent (atomOwner ⟨3521,by decide⟩) 125 (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3521_valid endpointValue3522_valid endpointPass3521_10
theorem atomReplay3521 : Numerics.SpanFeatureBounds (atomOwner ⟨3521,by decide⟩) (atomSpan ⟨3521,by decide⟩) (atomLeft ⟨3521,by decide⟩) (atomRight ⟨3521,by decide⟩) := by
  have hs : atomSpan ⟨3521,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3521,by decide⟩ = (⟨3562748641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3521,by decide⟩ = (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3521_0_0j0
  · exact n3521_0_0j1
  · exact n3521_0_0j2
  · exact n3521_0_0j3
  · exact n3521_0_0j4
  · exact n3521_0_0j5
  · exact n3521_0_0j6
  · exact n3521_0_0j7
  · exact n3521_0_0j8
  · exact n3521_0_0j9
  · exact n3521_0_0j10
private theorem n3522_0_0j0 : SpanFeatureComponent (atomOwner ⟨3522,by decide⟩) 125 (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) (⟨4027,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3522_0_0v (by simp) n3522_0_0t0
private theorem n3522_0_0j1 : SpanFeatureComponent (atomOwner ⟨3522,by decide⟩) 125 (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) (⟨4027,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3522_0_0v (by simp) n3522_0_0t1
private theorem n3522_0_0j2 : SpanFeatureComponent (atomOwner ⟨3522,by decide⟩) 125 (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) (⟨4027,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3522_0_0v (by simp) n3522_0_0t2
private theorem n3522_0_0j3 : SpanFeatureComponent (atomOwner ⟨3522,by decide⟩) 125 (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) (⟨4027,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3522_0_0v (by simp) n3522_0_0t3
private theorem n3522_0_0j5 : SpanFeatureComponent (atomOwner ⟨3522,by decide⟩) 125 (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) (⟨4027,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3522_0_0v (by simp) n3522_0_0t5
private theorem n3522_0_0j6 : SpanFeatureComponent (atomOwner ⟨3522,by decide⟩) 125 (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) (⟨4027,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3522_0_0v (fun _ => activeSpan125) n3522_0_0t6
private theorem n3522_0_0j7 : SpanFeatureComponent (atomOwner ⟨3522,by decide⟩) 125 (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) (⟨4027,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3522_0_0v (by simp) n3522_0_0t7
private theorem n3522_0_0j8 : SpanFeatureComponent (atomOwner ⟨3522,by decide⟩) 125 (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) (⟨4027,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3522_0_0v (by simp) n3522_0_0t8
private theorem n3522_0_0j9 : SpanFeatureComponent (atomOwner ⟨3522,by decide⟩) 125 (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) (⟨4027,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3522_0_0v (by simp) n3522_0_0t9
private theorem n3522_0_0j4 : SpanFeatureComponent (atomOwner ⟨3522,by decide⟩) 125 (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) (⟨4027,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3522_valid endpointValue3523_valid endpointPass3522_4
private theorem n3522_0_0j10 : SpanFeatureComponent (atomOwner ⟨3522,by decide⟩) 125 (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) (⟨4027,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3522_valid endpointValue3523_valid endpointPass3522_10
theorem atomReplay3522 : Numerics.SpanFeatureBounds (atomOwner ⟨3522,by decide⟩) (atomSpan ⟨3522,by decide⟩) (atomLeft ⟨3522,by decide⟩) (atomRight ⟨3522,by decide⟩) := by
  have hs : atomSpan ⟨3522,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3522,by decide⟩ = (⟨1140092905,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3522,by decide⟩ = (⟨4027,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3522_0_0j0
  · exact n3522_0_0j1
  · exact n3522_0_0j2
  · exact n3522_0_0j3
  · exact n3522_0_0j4
  · exact n3522_0_0j5
  · exact n3522_0_0j6
  · exact n3522_0_0j7
  · exact n3522_0_0j8
  · exact n3522_0_0j9
  · exact n3522_0_0j10
private theorem n3523_0_0j0 : SpanFeatureComponent (atomOwner ⟨3523,by decide⟩) 125 (⟨4027,6400,by decide,by decide⟩ : ℚ) (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3523_0_0v (by simp) n3523_0_0t0
private theorem n3523_0_0j1 : SpanFeatureComponent (atomOwner ⟨3523,by decide⟩) 125 (⟨4027,6400,by decide,by decide⟩ : ℚ) (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3523_0_0v (by simp) n3523_0_0t1
private theorem n3523_0_0j2 : SpanFeatureComponent (atomOwner ⟨3523,by decide⟩) 125 (⟨4027,6400,by decide,by decide⟩ : ℚ) (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3523_0_0v (by simp) n3523_0_0t2
private theorem n3523_0_0j3 : SpanFeatureComponent (atomOwner ⟨3523,by decide⟩) 125 (⟨4027,6400,by decide,by decide⟩ : ℚ) (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3523_0_0v (by simp) n3523_0_0t3
private theorem n3523_0_0j5 : SpanFeatureComponent (atomOwner ⟨3523,by decide⟩) 125 (⟨4027,6400,by decide,by decide⟩ : ℚ) (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3523_0_0v (by simp) n3523_0_0t5
private theorem n3523_0_0j6 : SpanFeatureComponent (atomOwner ⟨3523,by decide⟩) 125 (⟨4027,6400,by decide,by decide⟩ : ℚ) (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3523_0_0v (fun _ => activeSpan125) n3523_0_0t6
private theorem n3523_0_0j7 : SpanFeatureComponent (atomOwner ⟨3523,by decide⟩) 125 (⟨4027,6400,by decide,by decide⟩ : ℚ) (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3523_0_0v (by simp) n3523_0_0t7
private theorem n3523_0_0j8 : SpanFeatureComponent (atomOwner ⟨3523,by decide⟩) 125 (⟨4027,6400,by decide,by decide⟩ : ℚ) (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3523_0_0v (by simp) n3523_0_0t8
private theorem n3523_0_0j9 : SpanFeatureComponent (atomOwner ⟨3523,by decide⟩) 125 (⟨4027,6400,by decide,by decide⟩ : ℚ) (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3523_0_0v (by simp) n3523_0_0t9
private theorem n3523_0_0j4 : SpanFeatureComponent (atomOwner ⟨3523,by decide⟩) 125 (⟨4027,6400,by decide,by decide⟩ : ℚ) (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3523_valid endpointValue3524_valid endpointPass3523_4
private theorem n3523_0_0j10 : SpanFeatureComponent (atomOwner ⟨3523,by decide⟩) 125 (⟨4027,6400,by decide,by decide⟩ : ℚ) (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3523_valid endpointValue3524_valid endpointPass3523_10
theorem atomReplay3523 : Numerics.SpanFeatureBounds (atomOwner ⟨3523,by decide⟩) (atomSpan ⟨3523,by decide⟩) (atomLeft ⟨3523,by decide⟩) (atomRight ⟨3523,by decide⟩) := by
  have hs : atomSpan ⟨3523,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3523,by decide⟩ = (⟨4027,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3523,by decide⟩ = (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3523_0_0j0
  · exact n3523_0_0j1
  · exact n3523_0_0j2
  · exact n3523_0_0j3
  · exact n3523_0_0j4
  · exact n3523_0_0j5
  · exact n3523_0_0j6
  · exact n3523_0_0j7
  · exact n3523_0_0j8
  · exact n3523_0_0j9
  · exact n3523_0_0j10
private theorem n3524_0_0j0 : SpanFeatureComponent (atomOwner ⟨3524,by decide⟩) 125 (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3524_0_0v (by simp) n3524_0_0t0
private theorem n3524_0_0j1 : SpanFeatureComponent (atomOwner ⟨3524,by decide⟩) 125 (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3524_0_0v (by simp) n3524_0_0t1
private theorem n3524_0_0j2 : SpanFeatureComponent (atomOwner ⟨3524,by decide⟩) 125 (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3524_0_0v (by simp) n3524_0_0t2
private theorem n3524_0_0j3 : SpanFeatureComponent (atomOwner ⟨3524,by decide⟩) 125 (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3524_0_0v (by simp) n3524_0_0t3
private theorem n3524_0_0j5 : SpanFeatureComponent (atomOwner ⟨3524,by decide⟩) 125 (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3524_0_0v (by simp) n3524_0_0t5
private theorem n3524_0_0j6 : SpanFeatureComponent (atomOwner ⟨3524,by decide⟩) 125 (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3524_0_0v (fun _ => activeSpan125) n3524_0_0t6
private theorem n3524_0_0j7 : SpanFeatureComponent (atomOwner ⟨3524,by decide⟩) 125 (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3524_0_0v (by simp) n3524_0_0t7
private theorem n3524_0_0j8 : SpanFeatureComponent (atomOwner ⟨3524,by decide⟩) 125 (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3524_0_0v (by simp) n3524_0_0t8
private theorem n3524_0_0j9 : SpanFeatureComponent (atomOwner ⟨3524,by decide⟩) 125 (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3524_0_0v (by simp) n3524_0_0t9
private theorem n3524_0_0j4 : SpanFeatureComponent (atomOwner ⟨3524,by decide⟩) 125 (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3524_valid endpointValue3525_valid endpointPass3524_4
private theorem n3524_0_0j10 : SpanFeatureComponent (atomOwner ⟨3524,by decide⟩) 125 (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3524_valid endpointValue3525_valid endpointPass3524_10
theorem atomReplay3524 : Numerics.SpanFeatureBounds (atomOwner ⟨3524,by decide⟩) (atomSpan ⟨3524,by decide⟩) (atomLeft ⟨3524,by decide⟩) (atomRight ⟨3524,by decide⟩) := by
  have hs : atomSpan ⟨3524,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3524,by decide⟩ = (⟨1140119447,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3524,by decide⟩ = (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3524_0_0j0
  · exact n3524_0_0j1
  · exact n3524_0_0j2
  · exact n3524_0_0j3
  · exact n3524_0_0j4
  · exact n3524_0_0j5
  · exact n3524_0_0j6
  · exact n3524_0_0j7
  · exact n3524_0_0j8
  · exact n3524_0_0j9
  · exact n3524_0_0j10
private theorem n3525_0_0j0 : SpanFeatureComponent (atomOwner ⟨3525,by decide⟩) 125 (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3525_0_0v (by simp) n3525_0_0t0
private theorem n3525_0_0j1 : SpanFeatureComponent (atomOwner ⟨3525,by decide⟩) 125 (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3525_0_0v (by simp) n3525_0_0t1
private theorem n3525_0_0j2 : SpanFeatureComponent (atomOwner ⟨3525,by decide⟩) 125 (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3525_0_0v (by simp) n3525_0_0t2
private theorem n3525_0_0j3 : SpanFeatureComponent (atomOwner ⟨3525,by decide⟩) 125 (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3525_0_0v (by simp) n3525_0_0t3
private theorem n3525_0_0j5 : SpanFeatureComponent (atomOwner ⟨3525,by decide⟩) 125 (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3525_0_0v (by simp) n3525_0_0t5
private theorem n3525_0_0j6 : SpanFeatureComponent (atomOwner ⟨3525,by decide⟩) 125 (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3525_0_0v (fun _ => activeSpan125) n3525_0_0t6
private theorem n3525_0_0j7 : SpanFeatureComponent (atomOwner ⟨3525,by decide⟩) 125 (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3525_0_0v (by simp) n3525_0_0t7
private theorem n3525_0_0j8 : SpanFeatureComponent (atomOwner ⟨3525,by decide⟩) 125 (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3525_0_0v (by simp) n3525_0_0t8
private theorem n3525_0_0j9 : SpanFeatureComponent (atomOwner ⟨3525,by decide⟩) 125 (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3525_0_0v (by simp) n3525_0_0t9
private theorem n3525_0_0j4 : SpanFeatureComponent (atomOwner ⟨3525,by decide⟩) 125 (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3525_valid endpointValue3526_valid endpointPass3525_4
private theorem n3525_0_0j10 : SpanFeatureComponent (atomOwner ⟨3525,by decide⟩) 125 (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3525_valid endpointValue3526_valid endpointPass3525_10
theorem atomReplay3525 : Numerics.SpanFeatureBounds (atomOwner ⟨3525,by decide⟩) (atomSpan ⟨3525,by decide⟩) (atomLeft ⟨3525,by decide⟩) (atomRight ⟨3525,by decide⟩) := by
  have hs : atomSpan ⟨3525,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3525,by decide⟩ = (⟨3562914527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3525,by decide⟩ = (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3525_0_0j0
  · exact n3525_0_0j1
  · exact n3525_0_0j2
  · exact n3525_0_0j3
  · exact n3525_0_0j4
  · exact n3525_0_0j5
  · exact n3525_0_0j6
  · exact n3525_0_0j7
  · exact n3525_0_0j8
  · exact n3525_0_0j9
  · exact n3525_0_0j10
private theorem n3526_0_0j0 : SpanFeatureComponent (atomOwner ⟨3526,by decide⟩) 125 (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) (⟨17814983,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3526_0_0v (by simp) n3526_0_0t0
private theorem n3526_0_0j1 : SpanFeatureComponent (atomOwner ⟨3526,by decide⟩) 125 (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) (⟨17814983,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3526_0_0v (by simp) n3526_0_0t1
private theorem n3526_0_0j2 : SpanFeatureComponent (atomOwner ⟨3526,by decide⟩) 125 (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) (⟨17814983,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3526_0_0v (by simp) n3526_0_0t2
private theorem n3526_0_0j3 : SpanFeatureComponent (atomOwner ⟨3526,by decide⟩) 125 (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) (⟨17814983,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3526_0_0v (by simp) n3526_0_0t3
private theorem n3526_0_0j5 : SpanFeatureComponent (atomOwner ⟨3526,by decide⟩) 125 (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) (⟨17814983,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3526_0_0v (by simp) n3526_0_0t5
private theorem n3526_0_0j6 : SpanFeatureComponent (atomOwner ⟨3526,by decide⟩) 125 (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) (⟨17814983,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3526_0_0v (fun _ => activeSpan125) n3526_0_0t6
private theorem n3526_0_0j7 : SpanFeatureComponent (atomOwner ⟨3526,by decide⟩) 125 (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) (⟨17814983,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3526_0_0v (by simp) n3526_0_0t7
private theorem n3526_0_0j8 : SpanFeatureComponent (atomOwner ⟨3526,by decide⟩) 125 (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) (⟨17814983,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3526_0_0v (by simp) n3526_0_0t8
private theorem n3526_0_0j9 : SpanFeatureComponent (atomOwner ⟨3526,by decide⟩) 125 (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) (⟨17814983,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3526_0_0v (by simp) n3526_0_0t9
private theorem n3526_0_0j4 : SpanFeatureComponent (atomOwner ⟨3526,by decide⟩) 125 (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) (⟨17814983,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3526_valid endpointValue3527_valid endpointPass3526_4
private theorem n3526_0_0j10 : SpanFeatureComponent (atomOwner ⟨3526,by decide⟩) 125 (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) (⟨17814983,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3526_valid endpointValue3527_valid endpointPass3526_10
theorem atomReplay3526 : Numerics.SpanFeatureBounds (atomOwner ⟨3526,by decide⟩) (atomSpan ⟨3526,by decide⟩) (atomLeft ⟨3526,by decide⟩) (atomRight ⟨3526,by decide⟩) := by
  have hs : atomSpan ⟨3526,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3526,by decide⟩ = (⟨1055690559,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3526,by decide⟩ = (⟨17814983,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3526_0_0j0
  · exact n3526_0_0j1
  · exact n3526_0_0j2
  · exact n3526_0_0j3
  · exact n3526_0_0j4
  · exact n3526_0_0j5
  · exact n3526_0_0j6
  · exact n3526_0_0j7
  · exact n3526_0_0j8
  · exact n3526_0_0j9
  · exact n3526_0_0j10
private theorem n3527_0_0j0 : SpanFeatureComponent (atomOwner ⟨3527,by decide⟩) 125 (⟨17814983,28311552,by decide,by decide⟩ : ℚ) (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3527_0_0v (by simp) n3527_0_0t0
private theorem n3527_0_0j1 : SpanFeatureComponent (atomOwner ⟨3527,by decide⟩) 125 (⟨17814983,28311552,by decide,by decide⟩ : ℚ) (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3527_0_0v (by simp) n3527_0_0t1
private theorem n3527_0_0j2 : SpanFeatureComponent (atomOwner ⟨3527,by decide⟩) 125 (⟨17814983,28311552,by decide,by decide⟩ : ℚ) (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3527_0_0v (by simp) n3527_0_0t2
private theorem n3527_0_0j3 : SpanFeatureComponent (atomOwner ⟨3527,by decide⟩) 125 (⟨17814983,28311552,by decide,by decide⟩ : ℚ) (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3527_0_0v (by simp) n3527_0_0t3
private theorem n3527_0_0j5 : SpanFeatureComponent (atomOwner ⟨3527,by decide⟩) 125 (⟨17814983,28311552,by decide,by decide⟩ : ℚ) (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3527_0_0v (by simp) n3527_0_0t5
private theorem n3527_0_0j6 : SpanFeatureComponent (atomOwner ⟨3527,by decide⟩) 125 (⟨17814983,28311552,by decide,by decide⟩ : ℚ) (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3527_0_0v (fun _ => activeSpan125) n3527_0_0t6
private theorem n3527_0_0j7 : SpanFeatureComponent (atomOwner ⟨3527,by decide⟩) 125 (⟨17814983,28311552,by decide,by decide⟩ : ℚ) (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3527_0_0v (by simp) n3527_0_0t7
private theorem n3527_0_0j8 : SpanFeatureComponent (atomOwner ⟨3527,by decide⟩) 125 (⟨17814983,28311552,by decide,by decide⟩ : ℚ) (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3527_0_0v (by simp) n3527_0_0t8
private theorem n3527_0_0j9 : SpanFeatureComponent (atomOwner ⟨3527,by decide⟩) 125 (⟨17814983,28311552,by decide,by decide⟩ : ℚ) (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3527_0_0v (by simp) n3527_0_0t9
private theorem n3527_0_0j4 : SpanFeatureComponent (atomOwner ⟨3527,by decide⟩) 125 (⟨17814983,28311552,by decide,by decide⟩ : ℚ) (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3527_valid endpointValue3528_valid endpointPass3527_4
private theorem n3527_0_0j10 : SpanFeatureComponent (atomOwner ⟨3527,by decide⟩) 125 (⟨17814983,28311552,by decide,by decide⟩ : ℚ) (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3527_valid endpointValue3528_valid endpointPass3527_10
theorem atomReplay3527 : Numerics.SpanFeatureBounds (atomOwner ⟨3527,by decide⟩) (atomSpan ⟨3527,by decide⟩) (atomLeft ⟨3527,by decide⟩) (atomRight ⟨3527,by decide⟩) := by
  have hs : atomSpan ⟨3527,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3527,by decide⟩ = (⟨17814983,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3527,by decide⟩ = (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3527_0_0j0
  · exact n3527_0_0j1
  · exact n3527_0_0j2
  · exact n3527_0_0j3
  · exact n3527_0_0j4
  · exact n3527_0_0j5
  · exact n3527_0_0j6
  · exact n3527_0_0j7
  · exact n3527_0_0j8
  · exact n3527_0_0j9
  · exact n3527_0_0j10
private theorem n3528_0_0j0 : SpanFeatureComponent (atomOwner ⟨3528,by decide⟩) 125 (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) (⟨26393171,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3528_0_0v (by simp) n3528_0_0t0
private theorem n3528_0_0j1 : SpanFeatureComponent (atomOwner ⟨3528,by decide⟩) 125 (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) (⟨26393171,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3528_0_0v (by simp) n3528_0_0t1
private theorem n3528_0_0j2 : SpanFeatureComponent (atomOwner ⟨3528,by decide⟩) 125 (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) (⟨26393171,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3528_0_0v (by simp) n3528_0_0t2
private theorem n3528_0_0j3 : SpanFeatureComponent (atomOwner ⟨3528,by decide⟩) 125 (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) (⟨26393171,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3528_0_0v (by simp) n3528_0_0t3
private theorem n3528_0_0j5 : SpanFeatureComponent (atomOwner ⟨3528,by decide⟩) 125 (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) (⟨26393171,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3528_0_0v (by simp) n3528_0_0t5
private theorem n3528_0_0j6 : SpanFeatureComponent (atomOwner ⟨3528,by decide⟩) 125 (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) (⟨26393171,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3528_0_0v (fun _ => activeSpan125) n3528_0_0t6
private theorem n3528_0_0j7 : SpanFeatureComponent (atomOwner ⟨3528,by decide⟩) 125 (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) (⟨26393171,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3528_0_0v (by simp) n3528_0_0t7
private theorem n3528_0_0j8 : SpanFeatureComponent (atomOwner ⟨3528,by decide⟩) 125 (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) (⟨26393171,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3528_0_0v (by simp) n3528_0_0t8
private theorem n3528_0_0j9 : SpanFeatureComponent (atomOwner ⟨3528,by decide⟩) 125 (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) (⟨26393171,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3528_0_0v (by simp) n3528_0_0t9
private theorem n3528_0_0j4 : SpanFeatureComponent (atomOwner ⟨3528,by decide⟩) 125 (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) (⟨26393171,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3528_valid endpointValue3529_valid endpointPass3528_4
private theorem n3528_0_0j10 : SpanFeatureComponent (atomOwner ⟨3528,by decide⟩) 125 (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) (⟨26393171,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3528_valid endpointValue3529_valid endpointPass3528_10
theorem atomReplay3528 : Numerics.SpanFeatureBounds (atomOwner ⟨3528,by decide⟩) (atomSpan ⟨3528,by decide⟩) (atomLeft ⟨3528,by decide⟩) (atomRight ⟨3528,by decide⟩) := by
  have hs : atomSpan ⟨3528,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3528,by decide⟩ = (⟨28504299331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3528,by decide⟩ = (⟨26393171,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3528_0_0j0
  · exact n3528_0_0j1
  · exact n3528_0_0j2
  · exact n3528_0_0j3
  · exact n3528_0_0j4
  · exact n3528_0_0j5
  · exact n3528_0_0j6
  · exact n3528_0_0j7
  · exact n3528_0_0j8
  · exact n3528_0_0j9
  · exact n3528_0_0j10
private theorem n3529_0_0j0 : SpanFeatureComponent (atomOwner ⟨3529,by decide⟩) 125 (⟨26393171,41943040,by decide,by decide⟩ : ℚ) (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3529_0_0v (by simp) n3529_0_0t0
private theorem n3529_0_0j1 : SpanFeatureComponent (atomOwner ⟨3529,by decide⟩) 125 (⟨26393171,41943040,by decide,by decide⟩ : ℚ) (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3529_0_0v (by simp) n3529_0_0t1
private theorem n3529_0_0j2 : SpanFeatureComponent (atomOwner ⟨3529,by decide⟩) 125 (⟨26393171,41943040,by decide,by decide⟩ : ℚ) (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3529_0_0v (by simp) n3529_0_0t2
private theorem n3529_0_0j3 : SpanFeatureComponent (atomOwner ⟨3529,by decide⟩) 125 (⟨26393171,41943040,by decide,by decide⟩ : ℚ) (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3529_0_0v (by simp) n3529_0_0t3
private theorem n3529_0_0j5 : SpanFeatureComponent (atomOwner ⟨3529,by decide⟩) 125 (⟨26393171,41943040,by decide,by decide⟩ : ℚ) (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3529_0_0v (by simp) n3529_0_0t5
private theorem n3529_0_0j6 : SpanFeatureComponent (atomOwner ⟨3529,by decide⟩) 125 (⟨26393171,41943040,by decide,by decide⟩ : ℚ) (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3529_0_0v (fun _ => activeSpan125) n3529_0_0t6
private theorem n3529_0_0j7 : SpanFeatureComponent (atomOwner ⟨3529,by decide⟩) 125 (⟨26393171,41943040,by decide,by decide⟩ : ℚ) (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3529_0_0v (by simp) n3529_0_0t7
private theorem n3529_0_0j8 : SpanFeatureComponent (atomOwner ⟨3529,by decide⟩) 125 (⟨26393171,41943040,by decide,by decide⟩ : ℚ) (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3529_0_0v (by simp) n3529_0_0t8
private theorem n3529_0_0j9 : SpanFeatureComponent (atomOwner ⟨3529,by decide⟩) 125 (⟨26393171,41943040,by decide,by decide⟩ : ℚ) (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3529_0_0v (by simp) n3529_0_0t9
private theorem n3529_0_0j4 : SpanFeatureComponent (atomOwner ⟨3529,by decide⟩) 125 (⟨26393171,41943040,by decide,by decide⟩ : ℚ) (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3529_valid endpointValue3530_valid endpointPass3529_4
private theorem n3529_0_0j10 : SpanFeatureComponent (atomOwner ⟨3529,by decide⟩) 125 (⟨26393171,41943040,by decide,by decide⟩ : ℚ) (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3529_valid endpointValue3530_valid endpointPass3529_10
theorem atomReplay3529 : Numerics.SpanFeatureBounds (atomOwner ⟨3529,by decide⟩) (atomSpan ⟨3529,by decide⟩) (atomLeft ⟨3529,by decide⟩) (atomRight ⟨3529,by decide⟩) := by
  have hs : atomSpan ⟨3529,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3529,by decide⟩ = (⟨26393171,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3529,by decide⟩ = (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3529_0_0j0
  · exact n3529_0_0j1
  · exact n3529_0_0j2
  · exact n3529_0_0j3
  · exact n3529_0_0j4
  · exact n3529_0_0j5
  · exact n3529_0_0j6
  · exact n3529_0_0j7
  · exact n3529_0_0j8
  · exact n3529_0_0j9
  · exact n3529_0_0j10
private theorem n3530_0_0j0 : SpanFeatureComponent (atomOwner ⟨3530,by decide⟩) 125 (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) (⟨55674359,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3530_0_0v (by simp) n3530_0_0t0
private theorem n3530_0_0j1 : SpanFeatureComponent (atomOwner ⟨3530,by decide⟩) 125 (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) (⟨55674359,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3530_0_0v (by simp) n3530_0_0t1
private theorem n3530_0_0j2 : SpanFeatureComponent (atomOwner ⟨3530,by decide⟩) 125 (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) (⟨55674359,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3530_0_0v (by simp) n3530_0_0t2
private theorem n3530_0_0j3 : SpanFeatureComponent (atomOwner ⟨3530,by decide⟩) 125 (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) (⟨55674359,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3530_0_0v (by simp) n3530_0_0t3
private theorem n3530_0_0j5 : SpanFeatureComponent (atomOwner ⟨3530,by decide⟩) 125 (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) (⟨55674359,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3530_0_0v (by simp) n3530_0_0t5
private theorem n3530_0_0j6 : SpanFeatureComponent (atomOwner ⟨3530,by decide⟩) 125 (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) (⟨55674359,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3530_0_0v (fun _ => activeSpan125) n3530_0_0t6
private theorem n3530_0_0j7 : SpanFeatureComponent (atomOwner ⟨3530,by decide⟩) 125 (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) (⟨55674359,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3530_0_0v (by simp) n3530_0_0t7
private theorem n3530_0_0j8 : SpanFeatureComponent (atomOwner ⟨3530,by decide⟩) 125 (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) (⟨55674359,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3530_0_0v (by simp) n3530_0_0t8
private theorem n3530_0_0j9 : SpanFeatureComponent (atomOwner ⟨3530,by decide⟩) 125 (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) (⟨55674359,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3530_0_0v (by simp) n3530_0_0t9
private theorem n3530_0_0j4 : SpanFeatureComponent (atomOwner ⟨3530,by decide⟩) 125 (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) (⟨55674359,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3530_valid endpointValue3531_valid endpointPass3530_4
private theorem n3530_0_0j10 : SpanFeatureComponent (atomOwner ⟨3530,by decide⟩) 125 (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) (⟨55674359,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3530_valid endpointValue3531_valid endpointPass3530_10
theorem atomReplay3530 : Numerics.SpanFeatureBounds (atomOwner ⟨3530,by decide⟩) (atomSpan ⟨3530,by decide⟩) (atomLeft ⟨3530,by decide⟩) (atomRight ⟨3530,by decide⟩) := by
  have hs : atomSpan ⟨3530,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3530,by decide⟩ = (⟨28504948841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3530,by decide⟩ = (⟨55674359,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3530_0_0j0
  · exact n3530_0_0j1
  · exact n3530_0_0j2
  · exact n3530_0_0j3
  · exact n3530_0_0j4
  · exact n3530_0_0j5
  · exact n3530_0_0j6
  · exact n3530_0_0j7
  · exact n3530_0_0j8
  · exact n3530_0_0j9
  · exact n3530_0_0j10
private theorem n3531_0_0j0 : SpanFeatureComponent (atomOwner ⟨3531,by decide⟩) 125 (⟨55674359,88473600,by decide,by decide⟩ : ℚ) (⟨42230509,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3531_0_0v (by simp) n3531_0_0t0
private theorem n3531_0_0j1 : SpanFeatureComponent (atomOwner ⟨3531,by decide⟩) 125 (⟨55674359,88473600,by decide,by decide⟩ : ℚ) (⟨42230509,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3531_0_0v (by simp) n3531_0_0t1
private theorem n3531_0_0j2 : SpanFeatureComponent (atomOwner ⟨3531,by decide⟩) 125 (⟨55674359,88473600,by decide,by decide⟩ : ℚ) (⟨42230509,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3531_0_0v (by simp) n3531_0_0t2
private theorem n3531_0_0j3 : SpanFeatureComponent (atomOwner ⟨3531,by decide⟩) 125 (⟨55674359,88473600,by decide,by decide⟩ : ℚ) (⟨42230509,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3531_0_0v (by simp) n3531_0_0t3
private theorem n3531_0_0j5 : SpanFeatureComponent (atomOwner ⟨3531,by decide⟩) 125 (⟨55674359,88473600,by decide,by decide⟩ : ℚ) (⟨42230509,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3531_0_0v (by simp) n3531_0_0t5
private theorem n3531_0_0j6 : SpanFeatureComponent (atomOwner ⟨3531,by decide⟩) 125 (⟨55674359,88473600,by decide,by decide⟩ : ℚ) (⟨42230509,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3531_0_0v (fun _ => activeSpan125) n3531_0_0t6
private theorem n3531_0_0j7 : SpanFeatureComponent (atomOwner ⟨3531,by decide⟩) 125 (⟨55674359,88473600,by decide,by decide⟩ : ℚ) (⟨42230509,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3531_0_0v (by simp) n3531_0_0t7
private theorem n3531_0_0j8 : SpanFeatureComponent (atomOwner ⟨3531,by decide⟩) 125 (⟨55674359,88473600,by decide,by decide⟩ : ℚ) (⟨42230509,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3531_0_0v (by simp) n3531_0_0t8
private theorem n3531_0_0j9 : SpanFeatureComponent (atomOwner ⟨3531,by decide⟩) 125 (⟨55674359,88473600,by decide,by decide⟩ : ℚ) (⟨42230509,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3531_0_0v (by simp) n3531_0_0t9
private theorem n3531_0_0j4 : SpanFeatureComponent (atomOwner ⟨3531,by decide⟩) 125 (⟨55674359,88473600,by decide,by decide⟩ : ℚ) (⟨42230509,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3531_valid endpointValue3532_valid endpointPass3531_4
private theorem n3531_0_0j10 : SpanFeatureComponent (atomOwner ⟨3531,by decide⟩) 125 (⟨55674359,88473600,by decide,by decide⟩ : ℚ) (⟨42230509,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3531_valid endpointValue3532_valid endpointPass3531_10
theorem atomReplay3531 : Numerics.SpanFeatureBounds (atomOwner ⟨3531,by decide⟩) (atomSpan ⟨3531,by decide⟩) (atomLeft ⟨3531,by decide⟩) (atomRight ⟨3531,by decide⟩) := by
  have hs : atomSpan ⟨3531,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3531,by decide⟩ = (⟨55674359,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3531,by decide⟩ = (⟨42230509,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3531_0_0j0
  · exact n3531_0_0j1
  · exact n3531_0_0j2
  · exact n3531_0_0j3
  · exact n3531_0_0j4
  · exact n3531_0_0j5
  · exact n3531_0_0j6
  · exact n3531_0_0j7
  · exact n3531_0_0j8
  · exact n3531_0_0j9
  · exact n3531_0_0j10
private theorem n3532_0_0j0 : SpanFeatureComponent (atomOwner ⟨3532,by decide⟩) 125 (⟨42230509,67108864,by decide,by decide⟩ : ℚ) (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3532_0_0v (by simp) n3532_0_0t0
private theorem n3532_0_0j1 : SpanFeatureComponent (atomOwner ⟨3532,by decide⟩) 125 (⟨42230509,67108864,by decide,by decide⟩ : ℚ) (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3532_0_0v (by simp) n3532_0_0t1
private theorem n3532_0_0j2 : SpanFeatureComponent (atomOwner ⟨3532,by decide⟩) 125 (⟨42230509,67108864,by decide,by decide⟩ : ℚ) (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3532_0_0v (by simp) n3532_0_0t2
private theorem n3532_0_0j3 : SpanFeatureComponent (atomOwner ⟨3532,by decide⟩) 125 (⟨42230509,67108864,by decide,by decide⟩ : ℚ) (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3532_0_0v (by simp) n3532_0_0t3
private theorem n3532_0_0j5 : SpanFeatureComponent (atomOwner ⟨3532,by decide⟩) 125 (⟨42230509,67108864,by decide,by decide⟩ : ℚ) (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3532_0_0v (by simp) n3532_0_0t5
private theorem n3532_0_0j6 : SpanFeatureComponent (atomOwner ⟨3532,by decide⟩) 125 (⟨42230509,67108864,by decide,by decide⟩ : ℚ) (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3532_0_0v (fun _ => activeSpan125) n3532_0_0t6
private theorem n3532_0_0j7 : SpanFeatureComponent (atomOwner ⟨3532,by decide⟩) 125 (⟨42230509,67108864,by decide,by decide⟩ : ℚ) (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3532_0_0v (by simp) n3532_0_0t7
private theorem n3532_0_0j8 : SpanFeatureComponent (atomOwner ⟨3532,by decide⟩) 125 (⟨42230509,67108864,by decide,by decide⟩ : ℚ) (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3532_0_0v (by simp) n3532_0_0t8
private theorem n3532_0_0j9 : SpanFeatureComponent (atomOwner ⟨3532,by decide⟩) 125 (⟨42230509,67108864,by decide,by decide⟩ : ℚ) (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3532_0_0v (by simp) n3532_0_0t9
private theorem n3532_0_0j4 : SpanFeatureComponent (atomOwner ⟨3532,by decide⟩) 125 (⟨42230509,67108864,by decide,by decide⟩ : ℚ) (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3532_valid endpointValue3533_valid endpointPass3532_4
private theorem n3532_0_0j10 : SpanFeatureComponent (atomOwner ⟨3532,by decide⟩) 125 (⟨42230509,67108864,by decide,by decide⟩ : ℚ) (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3532_valid endpointValue3533_valid endpointPass3532_10
theorem atomReplay3532 : Numerics.SpanFeatureBounds (atomOwner ⟨3532,by decide⟩) (atomSpan ⟨3532,by decide⟩) (atomLeft ⟨3532,by decide⟩) (atomRight ⟨3532,by decide⟩) := by
  have hs : atomSpan ⟨3532,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3532,by decide⟩ = (⟨42230509,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3532,by decide⟩ = (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3532_0_0j0
  · exact n3532_0_0j1
  · exact n3532_0_0j2
  · exact n3532_0_0j3
  · exact n3532_0_0j4
  · exact n3532_0_0j5
  · exact n3532_0_0j6
  · exact n3532_0_0j7
  · exact n3532_0_0j8
  · exact n3532_0_0j9
  · exact n3532_0_0j10
private theorem n3533_0_0j0 : SpanFeatureComponent (atomOwner ⟨3533,by decide⟩) 125 (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3533_0_0v (by simp) n3533_0_0t0
private theorem n3533_0_0j1 : SpanFeatureComponent (atomOwner ⟨3533,by decide⟩) 125 (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3533_0_0v (by simp) n3533_0_0t1
private theorem n3533_0_0j2 : SpanFeatureComponent (atomOwner ⟨3533,by decide⟩) 125 (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3533_0_0v (by simp) n3533_0_0t2
private theorem n3533_0_0j3 : SpanFeatureComponent (atomOwner ⟨3533,by decide⟩) 125 (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3533_0_0v (by simp) n3533_0_0t3
private theorem n3533_0_0j5 : SpanFeatureComponent (atomOwner ⟨3533,by decide⟩) 125 (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3533_0_0v (by simp) n3533_0_0t5
private theorem n3533_0_0j6 : SpanFeatureComponent (atomOwner ⟨3533,by decide⟩) 125 (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3533_0_0v (fun _ => activeSpan125) n3533_0_0t6
private theorem n3533_0_0j7 : SpanFeatureComponent (atomOwner ⟨3533,by decide⟩) 125 (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3533_0_0v (by simp) n3533_0_0t7
private theorem n3533_0_0j8 : SpanFeatureComponent (atomOwner ⟨3533,by decide⟩) 125 (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3533_0_0v (by simp) n3533_0_0t8
private theorem n3533_0_0j9 : SpanFeatureComponent (atomOwner ⟨3533,by decide⟩) 125 (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3533_0_0v (by simp) n3533_0_0t9
private theorem n3533_0_0j4 : SpanFeatureComponent (atomOwner ⟨3533,by decide⟩) 125 (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3533_valid endpointValue3534_valid endpointPass3533_4
private theorem n3533_0_0j10 : SpanFeatureComponent (atomOwner ⟨3533,by decide⟩) 125 (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3533_valid endpointValue3534_valid endpointPass3533_10
theorem atomReplay3533 : Numerics.SpanFeatureBounds (atomOwner ⟨3533,by decide⟩) (atomSpan ⟨3533,by decide⟩) (atomLeft ⟨3533,by decide⟩) (atomRight ⟨3533,by decide⟩) := by
  have hs : atomSpan ⟨3533,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3533,by decide⟩ = (⟨3563239267,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3533,by decide⟩ = (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3533_0_0j0
  · exact n3533_0_0j1
  · exact n3533_0_0j2
  · exact n3533_0_0j3
  · exact n3533_0_0j4
  · exact n3533_0_0j5
  · exact n3533_0_0j6
  · exact n3533_0_0j7
  · exact n3533_0_0j8
  · exact n3533_0_0j9
  · exact n3533_0_0j10
private theorem n3534_0_0j0 : SpanFeatureComponent (atomOwner ⟨3534,by decide⟩) 125 (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) (⟨16496847,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3534_0_0v (by simp) n3534_0_0t0
private theorem n3534_0_0j1 : SpanFeatureComponent (atomOwner ⟨3534,by decide⟩) 125 (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) (⟨16496847,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3534_0_0v (by simp) n3534_0_0t1
private theorem n3534_0_0j2 : SpanFeatureComponent (atomOwner ⟨3534,by decide⟩) 125 (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) (⟨16496847,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3534_0_0v (by simp) n3534_0_0t2
private theorem n3534_0_0j3 : SpanFeatureComponent (atomOwner ⟨3534,by decide⟩) 125 (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) (⟨16496847,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3534_0_0v (by simp) n3534_0_0t3
private theorem n3534_0_0j5 : SpanFeatureComponent (atomOwner ⟨3534,by decide⟩) 125 (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) (⟨16496847,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3534_0_0v (by simp) n3534_0_0t5
private theorem n3534_0_0j6 : SpanFeatureComponent (atomOwner ⟨3534,by decide⟩) 125 (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) (⟨16496847,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3534_0_0v (fun _ => activeSpan125) n3534_0_0t6
private theorem n3534_0_0j7 : SpanFeatureComponent (atomOwner ⟨3534,by decide⟩) 125 (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) (⟨16496847,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3534_0_0v (by simp) n3534_0_0t7
private theorem n3534_0_0j8 : SpanFeatureComponent (atomOwner ⟨3534,by decide⟩) 125 (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) (⟨16496847,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3534_0_0v (by simp) n3534_0_0t8
private theorem n3534_0_0j9 : SpanFeatureComponent (atomOwner ⟨3534,by decide⟩) 125 (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) (⟨16496847,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3534_0_0v (by simp) n3534_0_0t9
private theorem n3534_0_0j4 : SpanFeatureComponent (atomOwner ⟨3534,by decide⟩) 125 (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) (⟨16496847,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3534_valid endpointValue3535_valid endpointPass3534_4
private theorem n3534_0_0j10 : SpanFeatureComponent (atomOwner ⟨3534,by decide⟩) 125 (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) (⟨16496847,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3534_valid endpointValue3535_valid endpointPass3534_10
theorem atomReplay3534 : Numerics.SpanFeatureBounds (atomOwner ⟨3534,by decide⟩) (atomSpan ⟨3534,by decide⟩) (atomLeft ⟨3534,by decide⟩) (atomRight ⟨3534,by decide⟩) := by
  have hs : atomSpan ⟨3534,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3534,by decide⟩ = (⟨5701246697,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3534,by decide⟩ = (⟨16496847,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3534_0_0j0
  · exact n3534_0_0j1
  · exact n3534_0_0j2
  · exact n3534_0_0j3
  · exact n3534_0_0j4
  · exact n3534_0_0j5
  · exact n3534_0_0j6
  · exact n3534_0_0j7
  · exact n3534_0_0j8
  · exact n3534_0_0j9
  · exact n3534_0_0j10
private theorem n3535_0_0j0 : SpanFeatureComponent (atomOwner ⟨3535,by decide⟩) 125 (⟨16496847,26214400,by decide,by decide⟩ : ℚ) (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3535_0_0v (by simp) n3535_0_0t0
private theorem n3535_0_0j1 : SpanFeatureComponent (atomOwner ⟨3535,by decide⟩) 125 (⟨16496847,26214400,by decide,by decide⟩ : ℚ) (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3535_0_0v (by simp) n3535_0_0t1
private theorem n3535_0_0j2 : SpanFeatureComponent (atomOwner ⟨3535,by decide⟩) 125 (⟨16496847,26214400,by decide,by decide⟩ : ℚ) (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3535_0_0v (by simp) n3535_0_0t2
private theorem n3535_0_0j3 : SpanFeatureComponent (atomOwner ⟨3535,by decide⟩) 125 (⟨16496847,26214400,by decide,by decide⟩ : ℚ) (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3535_0_0v (by simp) n3535_0_0t3
private theorem n3535_0_0j5 : SpanFeatureComponent (atomOwner ⟨3535,by decide⟩) 125 (⟨16496847,26214400,by decide,by decide⟩ : ℚ) (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3535_0_0v (by simp) n3535_0_0t5
private theorem n3535_0_0j6 : SpanFeatureComponent (atomOwner ⟨3535,by decide⟩) 125 (⟨16496847,26214400,by decide,by decide⟩ : ℚ) (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3535_0_0v (fun _ => activeSpan125) n3535_0_0t6
private theorem n3535_0_0j7 : SpanFeatureComponent (atomOwner ⟨3535,by decide⟩) 125 (⟨16496847,26214400,by decide,by decide⟩ : ℚ) (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3535_0_0v (by simp) n3535_0_0t7
private theorem n3535_0_0j8 : SpanFeatureComponent (atomOwner ⟨3535,by decide⟩) 125 (⟨16496847,26214400,by decide,by decide⟩ : ℚ) (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3535_0_0v (by simp) n3535_0_0t8
private theorem n3535_0_0j9 : SpanFeatureComponent (atomOwner ⟨3535,by decide⟩) 125 (⟨16496847,26214400,by decide,by decide⟩ : ℚ) (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3535_0_0v (by simp) n3535_0_0t9
private theorem n3535_0_0j4 : SpanFeatureComponent (atomOwner ⟨3535,by decide⟩) 125 (⟨16496847,26214400,by decide,by decide⟩ : ℚ) (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3535_valid endpointValue3536_valid endpointPass3535_4
private theorem n3535_0_0j10 : SpanFeatureComponent (atomOwner ⟨3535,by decide⟩) 125 (⟨16496847,26214400,by decide,by decide⟩ : ℚ) (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3535_valid endpointValue3536_valid endpointPass3535_10
theorem atomReplay3535 : Numerics.SpanFeatureBounds (atomOwner ⟨3535,by decide⟩) (atomSpan ⟨3535,by decide⟩) (atomLeft ⟨3535,by decide⟩) (atomRight ⟨3535,by decide⟩) := by
  have hs : atomSpan ⟨3535,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3535,by decide⟩ = (⟨16496847,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3535,by decide⟩ = (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3535_0_0j0
  · exact n3535_0_0j1
  · exact n3535_0_0j2
  · exact n3535_0_0j3
  · exact n3535_0_0j4
  · exact n3535_0_0j5
  · exact n3535_0_0j6
  · exact n3535_0_0j7
  · exact n3535_0_0j8
  · exact n3535_0_0j9
  · exact n3535_0_0j10
private theorem n3536_0_0j0 : SpanFeatureComponent (atomOwner ⟨3536,by decide⟩) 125 (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) (⟨142535921,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3536_0_0v (by simp) n3536_0_0t0
private theorem n3536_0_0j1 : SpanFeatureComponent (atomOwner ⟨3536,by decide⟩) 125 (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) (⟨142535921,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3536_0_0v (by simp) n3536_0_0t1
private theorem n3536_0_0j2 : SpanFeatureComponent (atomOwner ⟨3536,by decide⟩) 125 (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) (⟨142535921,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3536_0_0v (by simp) n3536_0_0t2
private theorem n3536_0_0j3 : SpanFeatureComponent (atomOwner ⟨3536,by decide⟩) 125 (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) (⟨142535921,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3536_0_0v (by simp) n3536_0_0t3
private theorem n3536_0_0j5 : SpanFeatureComponent (atomOwner ⟨3536,by decide⟩) 125 (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) (⟨142535921,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3536_0_0v (by simp) n3536_0_0t5
private theorem n3536_0_0j6 : SpanFeatureComponent (atomOwner ⟨3536,by decide⟩) 125 (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) (⟨142535921,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3536_0_0v (fun _ => activeSpan125) n3536_0_0t6
private theorem n3536_0_0j7 : SpanFeatureComponent (atomOwner ⟨3536,by decide⟩) 125 (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) (⟨142535921,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3536_0_0v (by simp) n3536_0_0t7
private theorem n3536_0_0j8 : SpanFeatureComponent (atomOwner ⟨3536,by decide⟩) 125 (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) (⟨142535921,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3536_0_0v (by simp) n3536_0_0t8
private theorem n3536_0_0j9 : SpanFeatureComponent (atomOwner ⟨3536,by decide⟩) 125 (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) (⟨142535921,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3536_0_0v (by simp) n3536_0_0t9
private theorem n3536_0_0j4 : SpanFeatureComponent (atomOwner ⟨3536,by decide⟩) 125 (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) (⟨142535921,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3536_valid endpointValue3537_valid endpointPass3536_4
private theorem n3536_0_0j10 : SpanFeatureComponent (atomOwner ⟨3536,by decide⟩) 125 (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) (⟨142535921,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3536_valid endpointValue3537_valid endpointPass3536_10
theorem atomReplay3536 : Numerics.SpanFeatureBounds (atomOwner ⟨3536,by decide⟩) (atomSpan ⟨3536,by decide⟩) (atomLeft ⟨3536,by decide⟩) (atomRight ⟨3536,by decide⟩) := by
  have hs : atomSpan ⟨3536,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3536,by decide⟩ = (⟨28506868523,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3536,by decide⟩ = (⟨142535921,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3536_0_0j0
  · exact n3536_0_0j1
  · exact n3536_0_0j2
  · exact n3536_0_0j3
  · exact n3536_0_0j4
  · exact n3536_0_0j5
  · exact n3536_0_0j6
  · exact n3536_0_0j7
  · exact n3536_0_0j8
  · exact n3536_0_0j9
  · exact n3536_0_0j10
private theorem n3537_0_0j0 : SpanFeatureComponent (atomOwner ⟨3537,by decide⟩) 125 (⟨142535921,226492416,by decide,by decide⟩ : ℚ) (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3537_0_0v (by simp) n3537_0_0t0
private theorem n3537_0_0j1 : SpanFeatureComponent (atomOwner ⟨3537,by decide⟩) 125 (⟨142535921,226492416,by decide,by decide⟩ : ℚ) (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3537_0_0v (by simp) n3537_0_0t1
private theorem n3537_0_0j2 : SpanFeatureComponent (atomOwner ⟨3537,by decide⟩) 125 (⟨142535921,226492416,by decide,by decide⟩ : ℚ) (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3537_0_0v (by simp) n3537_0_0t2
private theorem n3537_0_0j3 : SpanFeatureComponent (atomOwner ⟨3537,by decide⟩) 125 (⟨142535921,226492416,by decide,by decide⟩ : ℚ) (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3537_0_0v (by simp) n3537_0_0t3
private theorem n3537_0_0j5 : SpanFeatureComponent (atomOwner ⟨3537,by decide⟩) 125 (⟨142535921,226492416,by decide,by decide⟩ : ℚ) (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3537_0_0v (by simp) n3537_0_0t5
private theorem n3537_0_0j6 : SpanFeatureComponent (atomOwner ⟨3537,by decide⟩) 125 (⟨142535921,226492416,by decide,by decide⟩ : ℚ) (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3537_0_0v (fun _ => activeSpan125) n3537_0_0t6
private theorem n3537_0_0j7 : SpanFeatureComponent (atomOwner ⟨3537,by decide⟩) 125 (⟨142535921,226492416,by decide,by decide⟩ : ℚ) (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3537_0_0v (by simp) n3537_0_0t7
private theorem n3537_0_0j8 : SpanFeatureComponent (atomOwner ⟨3537,by decide⟩) 125 (⟨142535921,226492416,by decide,by decide⟩ : ℚ) (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3537_0_0v (by simp) n3537_0_0t8
private theorem n3537_0_0j9 : SpanFeatureComponent (atomOwner ⟨3537,by decide⟩) 125 (⟨142535921,226492416,by decide,by decide⟩ : ℚ) (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3537_0_0v (by simp) n3537_0_0t9
private theorem n3537_0_0j4 : SpanFeatureComponent (atomOwner ⟨3537,by decide⟩) 125 (⟨142535921,226492416,by decide,by decide⟩ : ℚ) (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3537_valid endpointValue3538_valid endpointPass3537_4
private theorem n3537_0_0j10 : SpanFeatureComponent (atomOwner ⟨3537,by decide⟩) 125 (⟨142535921,226492416,by decide,by decide⟩ : ℚ) (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3537_valid endpointValue3538_valid endpointPass3537_10
theorem atomReplay3537 : Numerics.SpanFeatureBounds (atomOwner ⟨3537,by decide⟩) (atomSpan ⟨3537,by decide⟩) (atomLeft ⟨3537,by decide⟩) (atomRight ⟨3537,by decide⟩) := by
  have hs : atomSpan ⟨3537,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3537,by decide⟩ = (⟨142535921,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3537,by decide⟩ = (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3537_0_0j0
  · exact n3537_0_0j1
  · exact n3537_0_0j2
  · exact n3537_0_0j3
  · exact n3537_0_0j4
  · exact n3537_0_0j5
  · exact n3537_0_0j6
  · exact n3537_0_0j7
  · exact n3537_0_0j8
  · exact n3537_0_0j9
  · exact n3537_0_0j10
private theorem n3538_0_0j0 : SpanFeatureComponent (atomOwner ⟨3538,by decide⟩) 125 (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) (⟨1391983,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3538_0_0v (by simp) n3538_0_0t0
private theorem n3538_0_0j1 : SpanFeatureComponent (atomOwner ⟨3538,by decide⟩) 125 (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) (⟨1391983,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3538_0_0v (by simp) n3538_0_0t1
private theorem n3538_0_0j2 : SpanFeatureComponent (atomOwner ⟨3538,by decide⟩) 125 (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) (⟨1391983,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3538_0_0v (by simp) n3538_0_0t2
private theorem n3538_0_0j3 : SpanFeatureComponent (atomOwner ⟨3538,by decide⟩) 125 (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) (⟨1391983,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3538_0_0v (by simp) n3538_0_0t3
private theorem n3538_0_0j5 : SpanFeatureComponent (atomOwner ⟨3538,by decide⟩) 125 (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) (⟨1391983,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3538_0_0v (by simp) n3538_0_0t5
private theorem n3538_0_0j6 : SpanFeatureComponent (atomOwner ⟨3538,by decide⟩) 125 (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) (⟨1391983,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3538_0_0v (fun _ => activeSpan125) n3538_0_0t6
private theorem n3538_0_0j7 : SpanFeatureComponent (atomOwner ⟨3538,by decide⟩) 125 (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) (⟨1391983,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3538_0_0v (by simp) n3538_0_0t7
private theorem n3538_0_0j8 : SpanFeatureComponent (atomOwner ⟨3538,by decide⟩) 125 (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) (⟨1391983,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3538_0_0v (by simp) n3538_0_0t8
private theorem n3538_0_0j9 : SpanFeatureComponent (atomOwner ⟨3538,by decide⟩) 125 (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) (⟨1391983,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3538_0_0v (by simp) n3538_0_0t9
private theorem n3538_0_0j4 : SpanFeatureComponent (atomOwner ⟨3538,by decide⟩) 125 (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) (⟨1391983,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3538_valid endpointValue3539_valid endpointPass3538_4
private theorem n3538_0_0j10 : SpanFeatureComponent (atomOwner ⟨3538,by decide⟩) 125 (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) (⟨1391983,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3538_valid endpointValue3539_valid endpointPass3538_10
theorem atomReplay3538 : Numerics.SpanFeatureBounds (atomOwner ⟨3538,by decide⟩) (atomSpan ⟨3538,by decide⟩) (atomLeft ⟨3538,by decide⟩) (atomRight ⟨3538,by decide⟩) := by
  have hs : atomSpan ⟨3538,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3538,by decide⟩ = (⟨1055833283,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3538,by decide⟩ = (⟨1391983,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3538_0_0j0
  · exact n3538_0_0j1
  · exact n3538_0_0j2
  · exact n3538_0_0j3
  · exact n3538_0_0j4
  · exact n3538_0_0j5
  · exact n3538_0_0j6
  · exact n3538_0_0j7
  · exact n3538_0_0j8
  · exact n3538_0_0j9
  · exact n3538_0_0j10
private theorem n3539_0_0j0 : SpanFeatureComponent (atomOwner ⟨3539,by decide⟩) 125 (⟨1391983,2211840,by decide,by decide⟩ : ℚ) (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3539_0_0v (by simp) n3539_0_0t0
private theorem n3539_0_0j1 : SpanFeatureComponent (atomOwner ⟨3539,by decide⟩) 125 (⟨1391983,2211840,by decide,by decide⟩ : ℚ) (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3539_0_0v (by simp) n3539_0_0t1
private theorem n3539_0_0j2 : SpanFeatureComponent (atomOwner ⟨3539,by decide⟩) 125 (⟨1391983,2211840,by decide,by decide⟩ : ℚ) (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3539_0_0v (by simp) n3539_0_0t2
private theorem n3539_0_0j3 : SpanFeatureComponent (atomOwner ⟨3539,by decide⟩) 125 (⟨1391983,2211840,by decide,by decide⟩ : ℚ) (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3539_0_0v (by simp) n3539_0_0t3
private theorem n3539_0_0j5 : SpanFeatureComponent (atomOwner ⟨3539,by decide⟩) 125 (⟨1391983,2211840,by decide,by decide⟩ : ℚ) (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3539_0_0v (by simp) n3539_0_0t5
private theorem n3539_0_0j6 : SpanFeatureComponent (atomOwner ⟨3539,by decide⟩) 125 (⟨1391983,2211840,by decide,by decide⟩ : ℚ) (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3539_0_0v (fun _ => activeSpan125) n3539_0_0t6
private theorem n3539_0_0j7 : SpanFeatureComponent (atomOwner ⟨3539,by decide⟩) 125 (⟨1391983,2211840,by decide,by decide⟩ : ℚ) (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3539_0_0v (by simp) n3539_0_0t7
private theorem n3539_0_0j8 : SpanFeatureComponent (atomOwner ⟨3539,by decide⟩) 125 (⟨1391983,2211840,by decide,by decide⟩ : ℚ) (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3539_0_0v (by simp) n3539_0_0t8
private theorem n3539_0_0j9 : SpanFeatureComponent (atomOwner ⟨3539,by decide⟩) 125 (⟨1391983,2211840,by decide,by decide⟩ : ℚ) (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3539_0_0v (by simp) n3539_0_0t9
private theorem n3539_0_0j4 : SpanFeatureComponent (atomOwner ⟨3539,by decide⟩) 125 (⟨1391983,2211840,by decide,by decide⟩ : ℚ) (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3539_valid endpointValue3540_valid endpointPass3539_4
private theorem n3539_0_0j10 : SpanFeatureComponent (atomOwner ⟨3539,by decide⟩) 125 (⟨1391983,2211840,by decide,by decide⟩ : ℚ) (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3539_valid endpointValue3540_valid endpointPass3539_10
theorem atomReplay3539 : Numerics.SpanFeatureBounds (atomOwner ⟨3539,by decide⟩) (atomSpan ⟨3539,by decide⟩) (atomLeft ⟨3539,by decide⟩) (atomRight ⟨3539,by decide⟩) := by
  have hs : atomSpan ⟨3539,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3539,by decide⟩ = (⟨1391983,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3539,by decide⟩ = (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3539_0_0j0
  · exact n3539_0_0j1
  · exact n3539_0_0j2
  · exact n3539_0_0j3
  · exact n3539_0_0j4
  · exact n3539_0_0j5
  · exact n3539_0_0j6
  · exact n3539_0_0j7
  · exact n3539_0_0j8
  · exact n3539_0_0j9
  · exact n3539_0_0j10
private theorem n3540_0_0j0 : SpanFeatureComponent (atomOwner ⟨3540,by decide⟩) 125 (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) (⟨131983493,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3540_0_0v (by simp) n3540_0_0t0
private theorem n3540_0_0j1 : SpanFeatureComponent (atomOwner ⟨3540,by decide⟩) 125 (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) (⟨131983493,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3540_0_0v (by simp) n3540_0_0t1
private theorem n3540_0_0j2 : SpanFeatureComponent (atomOwner ⟨3540,by decide⟩) 125 (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) (⟨131983493,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3540_0_0v (by simp) n3540_0_0t2
private theorem n3540_0_0j3 : SpanFeatureComponent (atomOwner ⟨3540,by decide⟩) 125 (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) (⟨131983493,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3540_0_0v (by simp) n3540_0_0t3
private theorem n3540_0_0j5 : SpanFeatureComponent (atomOwner ⟨3540,by decide⟩) 125 (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) (⟨131983493,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3540_0_0v (by simp) n3540_0_0t5
private theorem n3540_0_0j6 : SpanFeatureComponent (atomOwner ⟨3540,by decide⟩) 125 (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) (⟨131983493,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3540_0_0v (fun _ => activeSpan125) n3540_0_0t6
private theorem n3540_0_0j7 : SpanFeatureComponent (atomOwner ⟨3540,by decide⟩) 125 (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) (⟨131983493,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3540_0_0v (by simp) n3540_0_0t7
private theorem n3540_0_0j8 : SpanFeatureComponent (atomOwner ⟨3540,by decide⟩) 125 (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) (⟨131983493,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3540_0_0v (by simp) n3540_0_0t8
private theorem n3540_0_0j9 : SpanFeatureComponent (atomOwner ⟨3540,by decide⟩) 125 (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) (⟨131983493,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3540_0_0v (by simp) n3540_0_0t9
private theorem n3540_0_0j4 : SpanFeatureComponent (atomOwner ⟨3540,by decide⟩) 125 (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) (⟨131983493,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3540_valid endpointValue3541_valid endpointPass3540_4
private theorem n3540_0_0j10 : SpanFeatureComponent (atomOwner ⟨3540,by decide⟩) 125 (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) (⟨131983493,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3540_valid endpointValue3541_valid endpointPass3540_10
theorem atomReplay3540 : Numerics.SpanFeatureBounds (atomOwner ⟨3540,by decide⟩) (atomSpan ⟨3540,by decide⟩) (atomLeft ⟨3540,by decide⟩) (atomRight ⟨3540,by decide⟩) := by
  have hs : atomSpan ⟨3540,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3540,by decide⟩ = (⟨28508123791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3540,by decide⟩ = (⟨131983493,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3540_0_0j0
  · exact n3540_0_0j1
  · exact n3540_0_0j2
  · exact n3540_0_0j3
  · exact n3540_0_0j4
  · exact n3540_0_0j5
  · exact n3540_0_0j6
  · exact n3540_0_0j7
  · exact n3540_0_0j8
  · exact n3540_0_0j9
  · exact n3540_0_0j10
private theorem n3541_0_0j0 : SpanFeatureComponent (atomOwner ⟨3541,by decide⟩) 125 (⟨131983493,209715200,by decide,by decide⟩ : ℚ) (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3541_0_0v (by simp) n3541_0_0t0
private theorem n3541_0_0j1 : SpanFeatureComponent (atomOwner ⟨3541,by decide⟩) 125 (⟨131983493,209715200,by decide,by decide⟩ : ℚ) (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3541_0_0v (by simp) n3541_0_0t1
private theorem n3541_0_0j2 : SpanFeatureComponent (atomOwner ⟨3541,by decide⟩) 125 (⟨131983493,209715200,by decide,by decide⟩ : ℚ) (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3541_0_0v (by simp) n3541_0_0t2
private theorem n3541_0_0j3 : SpanFeatureComponent (atomOwner ⟨3541,by decide⟩) 125 (⟨131983493,209715200,by decide,by decide⟩ : ℚ) (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3541_0_0v (by simp) n3541_0_0t3
private theorem n3541_0_0j5 : SpanFeatureComponent (atomOwner ⟨3541,by decide⟩) 125 (⟨131983493,209715200,by decide,by decide⟩ : ℚ) (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3541_0_0v (by simp) n3541_0_0t5
private theorem n3541_0_0j6 : SpanFeatureComponent (atomOwner ⟨3541,by decide⟩) 125 (⟨131983493,209715200,by decide,by decide⟩ : ℚ) (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3541_0_0v (fun _ => activeSpan125) n3541_0_0t6
private theorem n3541_0_0j7 : SpanFeatureComponent (atomOwner ⟨3541,by decide⟩) 125 (⟨131983493,209715200,by decide,by decide⟩ : ℚ) (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3541_0_0v (by simp) n3541_0_0t7
private theorem n3541_0_0j8 : SpanFeatureComponent (atomOwner ⟨3541,by decide⟩) 125 (⟨131983493,209715200,by decide,by decide⟩ : ℚ) (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3541_0_0v (by simp) n3541_0_0t8
private theorem n3541_0_0j9 : SpanFeatureComponent (atomOwner ⟨3541,by decide⟩) 125 (⟨131983493,209715200,by decide,by decide⟩ : ℚ) (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3541_0_0v (by simp) n3541_0_0t9
private theorem n3541_0_0j4 : SpanFeatureComponent (atomOwner ⟨3541,by decide⟩) 125 (⟨131983493,209715200,by decide,by decide⟩ : ℚ) (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3541_valid endpointValue3542_valid endpointPass3541_4
private theorem n3541_0_0j10 : SpanFeatureComponent (atomOwner ⟨3541,by decide⟩) 125 (⟨131983493,209715200,by decide,by decide⟩ : ℚ) (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3541_valid endpointValue3542_valid endpointPass3541_10
theorem atomReplay3541 : Numerics.SpanFeatureBounds (atomOwner ⟨3541,by decide⟩) (atomSpan ⟨3541,by decide⟩) (atomLeft ⟨3541,by decide⟩) (atomRight ⟨3541,by decide⟩) := by
  have hs : atomSpan ⟨3541,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3541,by decide⟩ = (⟨131983493,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3541,by decide⟩ = (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3541_0_0j0
  · exact n3541_0_0j1
  · exact n3541_0_0j2
  · exact n3541_0_0j3
  · exact n3541_0_0j4
  · exact n3541_0_0j5
  · exact n3541_0_0j6
  · exact n3541_0_0j7
  · exact n3541_0_0j8
  · exact n3541_0_0j9
  · exact n3541_0_0j10
private theorem n3542_0_0j0 : SpanFeatureComponent (atomOwner ⟨3542,by decide⟩) 125 (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) (⟨445453939,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3542_0_0v (by simp) n3542_0_0t0
private theorem n3542_0_0j1 : SpanFeatureComponent (atomOwner ⟨3542,by decide⟩) 125 (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) (⟨445453939,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3542_0_0v (by simp) n3542_0_0t1
private theorem n3542_0_0j2 : SpanFeatureComponent (atomOwner ⟨3542,by decide⟩) 125 (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) (⟨445453939,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3542_0_0v (by simp) n3542_0_0t2
private theorem n3542_0_0j3 : SpanFeatureComponent (atomOwner ⟨3542,by decide⟩) 125 (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) (⟨445453939,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3542_0_0v (by simp) n3542_0_0t3
private theorem n3542_0_0j5 : SpanFeatureComponent (atomOwner ⟨3542,by decide⟩) 125 (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) (⟨445453939,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3542_0_0v (by simp) n3542_0_0t5
private theorem n3542_0_0j6 : SpanFeatureComponent (atomOwner ⟨3542,by decide⟩) 125 (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) (⟨445453939,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3542_0_0v (fun _ => activeSpan125) n3542_0_0t6
private theorem n3542_0_0j7 : SpanFeatureComponent (atomOwner ⟨3542,by decide⟩) 125 (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) (⟨445453939,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3542_0_0v (by simp) n3542_0_0t7
private theorem n3542_0_0j8 : SpanFeatureComponent (atomOwner ⟨3542,by decide⟩) 125 (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) (⟨445453939,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3542_0_0v (by simp) n3542_0_0t8
private theorem n3542_0_0j9 : SpanFeatureComponent (atomOwner ⟨3542,by decide⟩) 125 (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) (⟨445453939,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3542_0_0v (by simp) n3542_0_0t9
private theorem n3542_0_0j4 : SpanFeatureComponent (atomOwner ⟨3542,by decide⟩) 125 (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) (⟨445453939,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3542_valid endpointValue3543_valid endpointPass3542_4
private theorem n3542_0_0j10 : SpanFeatureComponent (atomOwner ⟨3542,by decide⟩) 125 (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) (⟨445453939,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3542_valid endpointValue3543_valid endpointPass3542_10
theorem atomReplay3542 : Numerics.SpanFeatureBounds (atomOwner ⟨3542,by decide⟩) (atomSpan ⟨3542,by decide⟩) (atomLeft ⟨3542,by decide⟩) (atomRight ⟨3542,by decide⟩) := by
  have hs : atomSpan ⟨3542,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3542,by decide⟩ = (⟨1140349757,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3542,by decide⟩ = (⟨445453939,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3542_0_0j0
  · exact n3542_0_0j1
  · exact n3542_0_0j2
  · exact n3542_0_0j3
  · exact n3542_0_0j4
  · exact n3542_0_0j5
  · exact n3542_0_0j6
  · exact n3542_0_0j7
  · exact n3542_0_0j8
  · exact n3542_0_0j9
  · exact n3542_0_0j10
private theorem n3543_0_0j0 : SpanFeatureComponent (atomOwner ⟨3543,by decide⟩) 125 (⟨445453939,707788800,by decide,by decide⟩ : ℚ) (⟨211180437,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3543_0_0v (by simp) n3543_0_0t0
private theorem n3543_0_0j1 : SpanFeatureComponent (atomOwner ⟨3543,by decide⟩) 125 (⟨445453939,707788800,by decide,by decide⟩ : ℚ) (⟨211180437,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3543_0_0v (by simp) n3543_0_0t1
private theorem n3543_0_0j2 : SpanFeatureComponent (atomOwner ⟨3543,by decide⟩) 125 (⟨445453939,707788800,by decide,by decide⟩ : ℚ) (⟨211180437,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3543_0_0v (by simp) n3543_0_0t2
private theorem n3543_0_0j3 : SpanFeatureComponent (atomOwner ⟨3543,by decide⟩) 125 (⟨445453939,707788800,by decide,by decide⟩ : ℚ) (⟨211180437,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3543_0_0v (by simp) n3543_0_0t3
private theorem n3543_0_0j5 : SpanFeatureComponent (atomOwner ⟨3543,by decide⟩) 125 (⟨445453939,707788800,by decide,by decide⟩ : ℚ) (⟨211180437,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3543_0_0v (by simp) n3543_0_0t5
private theorem n3543_0_0j6 : SpanFeatureComponent (atomOwner ⟨3543,by decide⟩) 125 (⟨445453939,707788800,by decide,by decide⟩ : ℚ) (⟨211180437,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3543_0_0v (fun _ => activeSpan125) n3543_0_0t6
private theorem n3543_0_0j7 : SpanFeatureComponent (atomOwner ⟨3543,by decide⟩) 125 (⟨445453939,707788800,by decide,by decide⟩ : ℚ) (⟨211180437,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3543_0_0v (by simp) n3543_0_0t7
private theorem n3543_0_0j8 : SpanFeatureComponent (atomOwner ⟨3543,by decide⟩) 125 (⟨445453939,707788800,by decide,by decide⟩ : ℚ) (⟨211180437,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3543_0_0v (by simp) n3543_0_0t8
private theorem n3543_0_0j9 : SpanFeatureComponent (atomOwner ⟨3543,by decide⟩) 125 (⟨445453939,707788800,by decide,by decide⟩ : ℚ) (⟨211180437,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3543_0_0v (by simp) n3543_0_0t9
private theorem n3543_0_0j4 : SpanFeatureComponent (atomOwner ⟨3543,by decide⟩) 125 (⟨445453939,707788800,by decide,by decide⟩ : ℚ) (⟨211180437,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3543_valid endpointValue3544_valid endpointPass3543_4
private theorem n3543_0_0j10 : SpanFeatureComponent (atomOwner ⟨3543,by decide⟩) 125 (⟨445453939,707788800,by decide,by decide⟩ : ℚ) (⟨211180437,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3543_valid endpointValue3544_valid endpointPass3543_10
theorem atomReplay3543 : Numerics.SpanFeatureBounds (atomOwner ⟨3543,by decide⟩) (atomSpan ⟨3543,by decide⟩) (atomLeft ⟨3543,by decide⟩) (atomRight ⟨3543,by decide⟩) := by
  have hs : atomSpan ⟨3543,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3543,by decide⟩ = (⟨445453939,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3543,by decide⟩ = (⟨211180437,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3543_0_0j0
  · exact n3543_0_0j1
  · exact n3543_0_0j2
  · exact n3543_0_0j3
  · exact n3543_0_0j4
  · exact n3543_0_0j5
  · exact n3543_0_0j6
  · exact n3543_0_0j7
  · exact n3543_0_0j8
  · exact n3543_0_0j9
  · exact n3543_0_0j10
private theorem n3544_0_0j0 : SpanFeatureComponent (atomOwner ⟨3544,by decide⟩) 125 (⟨211180437,335544320,by decide,by decide⟩ : ℚ) (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3544_0_0v (by simp) n3544_0_0t0
private theorem n3544_0_0j1 : SpanFeatureComponent (atomOwner ⟨3544,by decide⟩) 125 (⟨211180437,335544320,by decide,by decide⟩ : ℚ) (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3544_0_0v (by simp) n3544_0_0t1
private theorem n3544_0_0j2 : SpanFeatureComponent (atomOwner ⟨3544,by decide⟩) 125 (⟨211180437,335544320,by decide,by decide⟩ : ℚ) (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3544_0_0v (by simp) n3544_0_0t2
private theorem n3544_0_0j3 : SpanFeatureComponent (atomOwner ⟨3544,by decide⟩) 125 (⟨211180437,335544320,by decide,by decide⟩ : ℚ) (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3544_0_0v (by simp) n3544_0_0t3
private theorem n3544_0_0j5 : SpanFeatureComponent (atomOwner ⟨3544,by decide⟩) 125 (⟨211180437,335544320,by decide,by decide⟩ : ℚ) (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3544_0_0v (by simp) n3544_0_0t5
private theorem n3544_0_0j6 : SpanFeatureComponent (atomOwner ⟨3544,by decide⟩) 125 (⟨211180437,335544320,by decide,by decide⟩ : ℚ) (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3544_0_0v (fun _ => activeSpan125) n3544_0_0t6
private theorem n3544_0_0j7 : SpanFeatureComponent (atomOwner ⟨3544,by decide⟩) 125 (⟨211180437,335544320,by decide,by decide⟩ : ℚ) (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3544_0_0v (by simp) n3544_0_0t7
private theorem n3544_0_0j8 : SpanFeatureComponent (atomOwner ⟨3544,by decide⟩) 125 (⟨211180437,335544320,by decide,by decide⟩ : ℚ) (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3544_0_0v (by simp) n3544_0_0t8
private theorem n3544_0_0j9 : SpanFeatureComponent (atomOwner ⟨3544,by decide⟩) 125 (⟨211180437,335544320,by decide,by decide⟩ : ℚ) (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3544_0_0v (by simp) n3544_0_0t9
private theorem n3544_0_0j4 : SpanFeatureComponent (atomOwner ⟨3544,by decide⟩) 125 (⟨211180437,335544320,by decide,by decide⟩ : ℚ) (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3544_valid endpointValue3545_valid endpointPass3544_4
private theorem n3544_0_0j10 : SpanFeatureComponent (atomOwner ⟨3544,by decide⟩) 125 (⟨211180437,335544320,by decide,by decide⟩ : ℚ) (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3544_valid endpointValue3545_valid endpointPass3544_10
theorem atomReplay3544 : Numerics.SpanFeatureBounds (atomOwner ⟨3544,by decide⟩) (atomSpan ⟨3544,by decide⟩) (atomLeft ⟨3544,by decide⟩) (atomRight ⟨3544,by decide⟩) := by
  have hs : atomSpan ⟨3544,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3544,by decide⟩ = (⟨211180437,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3544,by decide⟩ = (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3544_0_0j0
  · exact n3544_0_0j1
  · exact n3544_0_0j2
  · exact n3544_0_0j3
  · exact n3544_0_0j4
  · exact n3544_0_0j5
  · exact n3544_0_0j6
  · exact n3544_0_0j7
  · exact n3544_0_0j8
  · exact n3544_0_0j9
  · exact n3544_0_0j10
private theorem n3545_0_0j0 : SpanFeatureComponent (atomOwner ⟨3545,by decide⟩) 125 (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3545_0_0v (by simp) n3545_0_0t0
private theorem n3545_0_0j1 : SpanFeatureComponent (atomOwner ⟨3545,by decide⟩) 125 (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3545_0_0v (by simp) n3545_0_0t1
private theorem n3545_0_0j2 : SpanFeatureComponent (atomOwner ⟨3545,by decide⟩) 125 (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3545_0_0v (by simp) n3545_0_0t2
private theorem n3545_0_0j3 : SpanFeatureComponent (atomOwner ⟨3545,by decide⟩) 125 (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3545_0_0v (by simp) n3545_0_0t3
private theorem n3545_0_0j5 : SpanFeatureComponent (atomOwner ⟨3545,by decide⟩) 125 (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3545_0_0v (by simp) n3545_0_0t5
private theorem n3545_0_0j6 : SpanFeatureComponent (atomOwner ⟨3545,by decide⟩) 125 (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3545_0_0v (fun _ => activeSpan125) n3545_0_0t6
private theorem n3545_0_0j7 : SpanFeatureComponent (atomOwner ⟨3545,by decide⟩) 125 (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3545_0_0v (by simp) n3545_0_0t7
private theorem n3545_0_0j8 : SpanFeatureComponent (atomOwner ⟨3545,by decide⟩) 125 (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3545_0_0v (by simp) n3545_0_0t8
private theorem n3545_0_0j9 : SpanFeatureComponent (atomOwner ⟨3545,by decide⟩) 125 (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3545_0_0v (by simp) n3545_0_0t9
private theorem n3545_0_0j4 : SpanFeatureComponent (atomOwner ⟨3545,by decide⟩) 125 (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3545_valid endpointValue3546_valid endpointPass3545_4
private theorem n3545_0_0j10 : SpanFeatureComponent (atomOwner ⟨3545,by decide⟩) 125 (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3545_valid endpointValue3546_valid endpointPass3545_10
theorem atomReplay3545 : Numerics.SpanFeatureBounds (atomOwner ⟨3545,by decide⟩) (atomSpan ⟨3545,by decide⟩) (atomLeft ⟨3545,by decide⟩) (atomRight ⟨3545,by decide⟩) := by
  have hs : atomSpan ⟨3545,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3545,by decide⟩ = (⟨3563708077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3545,by decide⟩ = (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3545_0_0j0
  · exact n3545_0_0j1
  · exact n3545_0_0j2
  · exact n3545_0_0j3
  · exact n3545_0_0j4
  · exact n3545_0_0j5
  · exact n3545_0_0j6
  · exact n3545_0_0j7
  · exact n3545_0_0j8
  · exact n3545_0_0j9
  · exact n3545_0_0j10
private theorem n3546_0_0j0 : SpanFeatureComponent (atomOwner ⟨3546,by decide⟩) 125 (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) (⟨82495,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3546_0_0v (by simp) n3546_0_0t0
private theorem n3546_0_0j1 : SpanFeatureComponent (atomOwner ⟨3546,by decide⟩) 125 (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) (⟨82495,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3546_0_0v (by simp) n3546_0_0t1
private theorem n3546_0_0j2 : SpanFeatureComponent (atomOwner ⟨3546,by decide⟩) 125 (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) (⟨82495,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3546_0_0v (by simp) n3546_0_0t2
private theorem n3546_0_0j3 : SpanFeatureComponent (atomOwner ⟨3546,by decide⟩) 125 (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) (⟨82495,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3546_0_0v (by simp) n3546_0_0t3
private theorem n3546_0_0j5 : SpanFeatureComponent (atomOwner ⟨3546,by decide⟩) 125 (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) (⟨82495,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3546_0_0v (by simp) n3546_0_0t5
private theorem n3546_0_0j6 : SpanFeatureComponent (atomOwner ⟨3546,by decide⟩) 125 (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) (⟨82495,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3546_0_0v (fun _ => activeSpan125) n3546_0_0t6
private theorem n3546_0_0j7 : SpanFeatureComponent (atomOwner ⟨3546,by decide⟩) 125 (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) (⟨82495,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3546_0_0v (by simp) n3546_0_0t7
private theorem n3546_0_0j8 : SpanFeatureComponent (atomOwner ⟨3546,by decide⟩) 125 (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) (⟨82495,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3546_0_0v (by simp) n3546_0_0t8
private theorem n3546_0_0j9 : SpanFeatureComponent (atomOwner ⟨3546,by decide⟩) 125 (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) (⟨82495,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3546_0_0v (by simp) n3546_0_0t9
private theorem n3546_0_0j4 : SpanFeatureComponent (atomOwner ⟨3546,by decide⟩) 125 (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) (⟨82495,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3546_valid endpointValue3547_valid endpointPass3546_4
private theorem n3546_0_0j10 : SpanFeatureComponent (atomOwner ⟨3546,by decide⟩) 125 (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) (⟨82495,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3546_valid endpointValue3547_valid endpointPass3546_10
theorem atomReplay3546 : Numerics.SpanFeatureBounds (atomOwner ⟨3546,by decide⟩) (atomSpan ⟨3546,by decide⟩) (atomLeft ⟨3546,by decide⟩) (atomRight ⟨3546,by decide⟩) := by
  have hs : atomSpan ⟨3546,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3546,by decide⟩ = (⟨28509968953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3546,by decide⟩ = (⟨82495,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3546_0_0j0
  · exact n3546_0_0j1
  · exact n3546_0_0j2
  · exact n3546_0_0j3
  · exact n3546_0_0j4
  · exact n3546_0_0j5
  · exact n3546_0_0j6
  · exact n3546_0_0j7
  · exact n3546_0_0j8
  · exact n3546_0_0j9
  · exact n3546_0_0j10
private theorem n3547_0_0j0 : SpanFeatureComponent (atomOwner ⟨3547,by decide⟩) 125 (⟨82495,131072,by decide,by decide⟩ : ℚ) (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3547_0_0v (by simp) n3547_0_0t0
private theorem n3547_0_0j1 : SpanFeatureComponent (atomOwner ⟨3547,by decide⟩) 125 (⟨82495,131072,by decide,by decide⟩ : ℚ) (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3547_0_0v (by simp) n3547_0_0t1
private theorem n3547_0_0j2 : SpanFeatureComponent (atomOwner ⟨3547,by decide⟩) 125 (⟨82495,131072,by decide,by decide⟩ : ℚ) (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3547_0_0v (by simp) n3547_0_0t2
private theorem n3547_0_0j3 : SpanFeatureComponent (atomOwner ⟨3547,by decide⟩) 125 (⟨82495,131072,by decide,by decide⟩ : ℚ) (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3547_0_0v (by simp) n3547_0_0t3
private theorem n3547_0_0j5 : SpanFeatureComponent (atomOwner ⟨3547,by decide⟩) 125 (⟨82495,131072,by decide,by decide⟩ : ℚ) (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3547_0_0v (by simp) n3547_0_0t5
private theorem n3547_0_0j6 : SpanFeatureComponent (atomOwner ⟨3547,by decide⟩) 125 (⟨82495,131072,by decide,by decide⟩ : ℚ) (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3547_0_0v (fun _ => activeSpan125) n3547_0_0t6
private theorem n3547_0_0j7 : SpanFeatureComponent (atomOwner ⟨3547,by decide⟩) 125 (⟨82495,131072,by decide,by decide⟩ : ℚ) (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3547_0_0v (by simp) n3547_0_0t7
private theorem n3547_0_0j8 : SpanFeatureComponent (atomOwner ⟨3547,by decide⟩) 125 (⟨82495,131072,by decide,by decide⟩ : ℚ) (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3547_0_0v (by simp) n3547_0_0t8
private theorem n3547_0_0j9 : SpanFeatureComponent (atomOwner ⟨3547,by decide⟩) 125 (⟨82495,131072,by decide,by decide⟩ : ℚ) (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3547_0_0v (by simp) n3547_0_0t9
private theorem n3547_0_0j4 : SpanFeatureComponent (atomOwner ⟨3547,by decide⟩) 125 (⟨82495,131072,by decide,by decide⟩ : ℚ) (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3547_valid endpointValue3548_valid endpointPass3547_4
private theorem n3547_0_0j10 : SpanFeatureComponent (atomOwner ⟨3547,by decide⟩) 125 (⟨82495,131072,by decide,by decide⟩ : ℚ) (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3547_valid endpointValue3548_valid endpointPass3547_10
theorem atomReplay3547 : Numerics.SpanFeatureBounds (atomOwner ⟨3547,by decide⟩) (atomSpan ⟨3547,by decide⟩) (atomLeft ⟨3547,by decide⟩) (atomRight ⟨3547,by decide⟩) := by
  have hs : atomSpan ⟨3547,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3547,by decide⟩ = (⟨82495,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3547,by decide⟩ = (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3547_0_0j0
  · exact n3547_0_0j1
  · exact n3547_0_0j2
  · exact n3547_0_0j3
  · exact n3547_0_0j4
  · exact n3547_0_0j5
  · exact n3547_0_0j6
  · exact n3547_0_0j7
  · exact n3547_0_0j8
  · exact n3547_0_0j9
  · exact n3547_0_0j10
private theorem n3548_0_0j0 : SpanFeatureComponent (atomOwner ⟨3548,by decide⟩) 125 (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) (⟨142554371,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3548_0_0v (by simp) n3548_0_0t0
private theorem n3548_0_0j1 : SpanFeatureComponent (atomOwner ⟨3548,by decide⟩) 125 (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) (⟨142554371,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3548_0_0v (by simp) n3548_0_0t1
private theorem n3548_0_0j2 : SpanFeatureComponent (atomOwner ⟨3548,by decide⟩) 125 (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) (⟨142554371,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3548_0_0v (by simp) n3548_0_0t2
private theorem n3548_0_0j3 : SpanFeatureComponent (atomOwner ⟨3548,by decide⟩) 125 (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) (⟨142554371,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3548_0_0v (by simp) n3548_0_0t3
private theorem n3548_0_0j5 : SpanFeatureComponent (atomOwner ⟨3548,by decide⟩) 125 (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) (⟨142554371,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3548_0_0v (by simp) n3548_0_0t5
private theorem n3548_0_0j6 : SpanFeatureComponent (atomOwner ⟨3548,by decide⟩) 125 (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) (⟨142554371,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3548_0_0v (fun _ => activeSpan125) n3548_0_0t6
private theorem n3548_0_0j7 : SpanFeatureComponent (atomOwner ⟨3548,by decide⟩) 125 (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) (⟨142554371,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3548_0_0v (by simp) n3548_0_0t7
private theorem n3548_0_0j8 : SpanFeatureComponent (atomOwner ⟨3548,by decide⟩) 125 (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) (⟨142554371,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3548_0_0v (by simp) n3548_0_0t8
private theorem n3548_0_0j9 : SpanFeatureComponent (atomOwner ⟨3548,by decide⟩) 125 (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) (⟨142554371,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3548_0_0v (by simp) n3548_0_0t9
private theorem n3548_0_0j4 : SpanFeatureComponent (atomOwner ⟨3548,by decide⟩) 125 (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) (⟨142554371,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3548_valid endpointValue3549_valid endpointPass3548_4
private theorem n3548_0_0j10 : SpanFeatureComponent (atomOwner ⟨3548,by decide⟩) 125 (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) (⟨142554371,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3548_valid endpointValue3549_valid endpointPass3548_10
theorem atomReplay3548 : Numerics.SpanFeatureBounds (atomOwner ⟨3548,by decide⟩) (atomSpan ⟨3548,by decide⟩) (atomLeft ⟨3548,by decide⟩) (atomRight ⟨3548,by decide⟩) := by
  have hs : atomSpan ⟨3548,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3548,by decide⟩ = (⟨28510573751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3548,by decide⟩ = (⟨142554371,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3548_0_0j0
  · exact n3548_0_0j1
  · exact n3548_0_0j2
  · exact n3548_0_0j3
  · exact n3548_0_0j4
  · exact n3548_0_0j5
  · exact n3548_0_0j6
  · exact n3548_0_0j7
  · exact n3548_0_0j8
  · exact n3548_0_0j9
  · exact n3548_0_0j10
private theorem n3549_0_0j0 : SpanFeatureComponent (atomOwner ⟨3549,by decide⟩) 125 (⟨142554371,226492416,by decide,by decide⟩ : ℚ) (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3549_0_0v (by simp) n3549_0_0t0
private theorem n3549_0_0j1 : SpanFeatureComponent (atomOwner ⟨3549,by decide⟩) 125 (⟨142554371,226492416,by decide,by decide⟩ : ℚ) (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3549_0_0v (by simp) n3549_0_0t1
private theorem n3549_0_0j2 : SpanFeatureComponent (atomOwner ⟨3549,by decide⟩) 125 (⟨142554371,226492416,by decide,by decide⟩ : ℚ) (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3549_0_0v (by simp) n3549_0_0t2
private theorem n3549_0_0j3 : SpanFeatureComponent (atomOwner ⟨3549,by decide⟩) 125 (⟨142554371,226492416,by decide,by decide⟩ : ℚ) (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3549_0_0v (by simp) n3549_0_0t3
private theorem n3549_0_0j5 : SpanFeatureComponent (atomOwner ⟨3549,by decide⟩) 125 (⟨142554371,226492416,by decide,by decide⟩ : ℚ) (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3549_0_0v (by simp) n3549_0_0t5
private theorem n3549_0_0j6 : SpanFeatureComponent (atomOwner ⟨3549,by decide⟩) 125 (⟨142554371,226492416,by decide,by decide⟩ : ℚ) (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3549_0_0v (fun _ => activeSpan125) n3549_0_0t6
private theorem n3549_0_0j7 : SpanFeatureComponent (atomOwner ⟨3549,by decide⟩) 125 (⟨142554371,226492416,by decide,by decide⟩ : ℚ) (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3549_0_0v (by simp) n3549_0_0t7
private theorem n3549_0_0j8 : SpanFeatureComponent (atomOwner ⟨3549,by decide⟩) 125 (⟨142554371,226492416,by decide,by decide⟩ : ℚ) (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3549_0_0v (by simp) n3549_0_0t8
private theorem n3549_0_0j9 : SpanFeatureComponent (atomOwner ⟨3549,by decide⟩) 125 (⟨142554371,226492416,by decide,by decide⟩ : ℚ) (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3549_0_0v (by simp) n3549_0_0t9
private theorem n3549_0_0j4 : SpanFeatureComponent (atomOwner ⟨3549,by decide⟩) 125 (⟨142554371,226492416,by decide,by decide⟩ : ℚ) (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3549_valid endpointValue3550_valid endpointPass3549_4
private theorem n3549_0_0j10 : SpanFeatureComponent (atomOwner ⟨3549,by decide⟩) 125 (⟨142554371,226492416,by decide,by decide⟩ : ℚ) (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3549_valid endpointValue3550_valid endpointPass3549_10
theorem atomReplay3549 : Numerics.SpanFeatureBounds (atomOwner ⟨3549,by decide⟩) (atomSpan ⟨3549,by decide⟩) (atomLeft ⟨3549,by decide⟩) (atomRight ⟨3549,by decide⟩) := by
  have hs : atomSpan ⟨3549,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3549,by decide⟩ = (⟨142554371,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3549,by decide⟩ = (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3549_0_0j0
  · exact n3549_0_0j1
  · exact n3549_0_0j2
  · exact n3549_0_0j3
  · exact n3549_0_0j4
  · exact n3549_0_0j5
  · exact n3549_0_0j6
  · exact n3549_0_0j7
  · exact n3549_0_0j8
  · exact n3549_0_0j9
  · exact n3549_0_0j10
private theorem n3550_0_0j0 : SpanFeatureComponent (atomOwner ⟨3550,by decide⟩) 125 (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) (⟨445491737,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3550_0_0v (by simp) n3550_0_0t0
private theorem n3550_0_0j1 : SpanFeatureComponent (atomOwner ⟨3550,by decide⟩) 125 (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) (⟨445491737,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3550_0_0v (by simp) n3550_0_0t1
private theorem n3550_0_0j2 : SpanFeatureComponent (atomOwner ⟨3550,by decide⟩) 125 (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) (⟨445491737,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3550_0_0v (by simp) n3550_0_0t2
private theorem n3550_0_0j3 : SpanFeatureComponent (atomOwner ⟨3550,by decide⟩) 125 (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) (⟨445491737,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3550_0_0v (by simp) n3550_0_0t3
private theorem n3550_0_0j5 : SpanFeatureComponent (atomOwner ⟨3550,by decide⟩) 125 (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) (⟨445491737,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3550_0_0v (by simp) n3550_0_0t5
private theorem n3550_0_0j6 : SpanFeatureComponent (atomOwner ⟨3550,by decide⟩) 125 (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) (⟨445491737,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3550_0_0v (fun _ => activeSpan125) n3550_0_0t6
private theorem n3550_0_0j7 : SpanFeatureComponent (atomOwner ⟨3550,by decide⟩) 125 (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) (⟨445491737,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3550_0_0v (by simp) n3550_0_0t7
private theorem n3550_0_0j8 : SpanFeatureComponent (atomOwner ⟨3550,by decide⟩) 125 (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) (⟨445491737,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3550_0_0v (by simp) n3550_0_0t8
private theorem n3550_0_0j9 : SpanFeatureComponent (atomOwner ⟨3550,by decide⟩) 125 (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) (⟨445491737,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3550_0_0v (by simp) n3550_0_0t9
private theorem n3550_0_0j4 : SpanFeatureComponent (atomOwner ⟨3550,by decide⟩) 125 (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) (⟨445491737,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3550_valid endpointValue3551_valid endpointPass3550_4
private theorem n3550_0_0j10 : SpanFeatureComponent (atomOwner ⟨3550,by decide⟩) 125 (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) (⟨445491737,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3550_valid endpointValue3551_valid endpointPass3550_10
theorem atomReplay3550 : Numerics.SpanFeatureBounds (atomOwner ⟨3550,by decide⟩) (atomSpan ⟨3550,by decide⟩) (atomLeft ⟨3550,by decide⟩) (atomRight ⟨3550,by decide⟩) := by
  have hs : atomSpan ⟨3550,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3550,by decide⟩ = (⟨1055969383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3550,by decide⟩ = (⟨445491737,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3550_0_0j0
  · exact n3550_0_0j1
  · exact n3550_0_0j2
  · exact n3550_0_0j3
  · exact n3550_0_0j4
  · exact n3550_0_0j5
  · exact n3550_0_0j6
  · exact n3550_0_0j7
  · exact n3550_0_0j8
  · exact n3550_0_0j9
  · exact n3550_0_0j10
private theorem n3551_0_0j0 : SpanFeatureComponent (atomOwner ⟨3551,by decide⟩) 125 (⟨445491737,707788800,by decide,by decide⟩ : ℚ) (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3551_0_0v (by simp) n3551_0_0t0
private theorem n3551_0_0j1 : SpanFeatureComponent (atomOwner ⟨3551,by decide⟩) 125 (⟨445491737,707788800,by decide,by decide⟩ : ℚ) (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3551_0_0v (by simp) n3551_0_0t1
private theorem n3551_0_0j2 : SpanFeatureComponent (atomOwner ⟨3551,by decide⟩) 125 (⟨445491737,707788800,by decide,by decide⟩ : ℚ) (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3551_0_0v (by simp) n3551_0_0t2
private theorem n3551_0_0j3 : SpanFeatureComponent (atomOwner ⟨3551,by decide⟩) 125 (⟨445491737,707788800,by decide,by decide⟩ : ℚ) (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3551_0_0v (by simp) n3551_0_0t3
private theorem n3551_0_0j5 : SpanFeatureComponent (atomOwner ⟨3551,by decide⟩) 125 (⟨445491737,707788800,by decide,by decide⟩ : ℚ) (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3551_0_0v (by simp) n3551_0_0t5
private theorem n3551_0_0j6 : SpanFeatureComponent (atomOwner ⟨3551,by decide⟩) 125 (⟨445491737,707788800,by decide,by decide⟩ : ℚ) (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3551_0_0v (fun _ => activeSpan125) n3551_0_0t6
private theorem n3551_0_0j7 : SpanFeatureComponent (atomOwner ⟨3551,by decide⟩) 125 (⟨445491737,707788800,by decide,by decide⟩ : ℚ) (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3551_0_0v (by simp) n3551_0_0t7
private theorem n3551_0_0j8 : SpanFeatureComponent (atomOwner ⟨3551,by decide⟩) 125 (⟨445491737,707788800,by decide,by decide⟩ : ℚ) (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3551_0_0v (by simp) n3551_0_0t8
private theorem n3551_0_0j9 : SpanFeatureComponent (atomOwner ⟨3551,by decide⟩) 125 (⟨445491737,707788800,by decide,by decide⟩ : ℚ) (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3551_0_0v (by simp) n3551_0_0t9
private theorem n3551_0_0j4 : SpanFeatureComponent (atomOwner ⟨3551,by decide⟩) 125 (⟨445491737,707788800,by decide,by decide⟩ : ℚ) (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3551_valid endpointValue3552_valid endpointPass3551_4
private theorem n3551_0_0j10 : SpanFeatureComponent (atomOwner ⟨3551,by decide⟩) 125 (⟨445491737,707788800,by decide,by decide⟩ : ℚ) (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3551_valid endpointValue3552_valid endpointPass3551_10
theorem atomReplay3551 : Numerics.SpanFeatureBounds (atomOwner ⟨3551,by decide⟩) (atomSpan ⟨3551,by decide⟩) (atomLeft ⟨3551,by decide⟩) (atomRight ⟨3551,by decide⟩) := by
  have hs : atomSpan ⟨3551,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3551,by decide⟩ = (⟨445491737,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3551,by decide⟩ = (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3551_0_0j0
  · exact n3551_0_0j1
  · exact n3551_0_0j2
  · exact n3551_0_0j3
  · exact n3551_0_0j4
  · exact n3551_0_0j5
  · exact n3551_0_0j6
  · exact n3551_0_0j7
  · exact n3551_0_0j8
  · exact n3551_0_0j9
  · exact n3551_0_0j10

theorem replayPart110 : CoversIndices AtomReplayed 3520 3552 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3520 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3520
  · intro h
    exact atomReplay3521
  · intro h
    exact atomReplay3522
  · intro h
    exact atomReplay3523
  · intro h
    exact atomReplay3524
  · intro h
    exact atomReplay3525
  · intro h
    exact atomReplay3526
  · intro h
    exact atomReplay3527
  · intro h
    exact atomReplay3528
  · intro h
    exact atomReplay3529
  · intro h
    exact atomReplay3530
  · intro h
    exact atomReplay3531
  · intro h
    exact atomReplay3532
  · intro h
    exact atomReplay3533
  · intro h
    exact atomReplay3534
  · intro h
    exact atomReplay3535
  · intro h
    exact atomReplay3536
  · intro h
    exact atomReplay3537
  · intro h
    exact atomReplay3538
  · intro h
    exact atomReplay3539
  · intro h
    exact atomReplay3540
  · intro h
    exact atomReplay3541
  · intro h
    exact atomReplay3542
  · intro h
    exact atomReplay3543
  · intro h
    exact atomReplay3544
  · intro h
    exact atomReplay3545
  · intro h
    exact atomReplay3546
  · intro h
    exact atomReplay3547
  · intro h
    exact atomReplay3548
  · intro h
    exact atomReplay3549
  · intro h
    exact atomReplay3550
  · intro h
    exact atomReplay3551
end Frankl.CertificateFeature
