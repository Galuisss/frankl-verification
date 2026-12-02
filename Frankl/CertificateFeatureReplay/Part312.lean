import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part312
import Frankl.CertificateFeatureReplay.Part310
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9984_0_0j0 : SpanFeatureComponent (atomOwner ⟨9984,by decide⟩) 136 (⟨60390143,88473600,by decide,by decide⟩ : ℚ) (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9984_0_0v (by simp) n9984_0_0t0
private theorem n9984_0_0j1 : SpanFeatureComponent (atomOwner ⟨9984,by decide⟩) 136 (⟨60390143,88473600,by decide,by decide⟩ : ℚ) (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9984_0_0v (by simp) n9984_0_0t1
private theorem n9984_0_0j2 : SpanFeatureComponent (atomOwner ⟨9984,by decide⟩) 136 (⟨60390143,88473600,by decide,by decide⟩ : ℚ) (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9984_0_0v (by simp) n9984_0_0t2
private theorem n9984_0_0j3 : SpanFeatureComponent (atomOwner ⟨9984,by decide⟩) 136 (⟨60390143,88473600,by decide,by decide⟩ : ℚ) (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9984_0_0v (by simp) n9984_0_0t3
private theorem n9984_0_0j5 : SpanFeatureComponent (atomOwner ⟨9984,by decide⟩) 136 (⟨60390143,88473600,by decide,by decide⟩ : ℚ) (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9984_0_0v (by simp) n9984_0_0t5
private theorem n9984_0_0j6 : SpanFeatureComponent (atomOwner ⟨9984,by decide⟩) 136 (⟨60390143,88473600,by decide,by decide⟩ : ℚ) (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9984_0_0v (fun _ => activeSpan136) n9984_0_0t6
private theorem n9984_0_0j7 : SpanFeatureComponent (atomOwner ⟨9984,by decide⟩) 136 (⟨60390143,88473600,by decide,by decide⟩ : ℚ) (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9984_0_0v (by simp) n9984_0_0t7
private theorem n9984_0_0j8 : SpanFeatureComponent (atomOwner ⟨9984,by decide⟩) 136 (⟨60390143,88473600,by decide,by decide⟩ : ℚ) (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9984_0_0v (by simp) n9984_0_0t8
private theorem n9984_0_0j9 : SpanFeatureComponent (atomOwner ⟨9984,by decide⟩) 136 (⟨60390143,88473600,by decide,by decide⟩ : ℚ) (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9984_0_0v (by simp) n9984_0_0t9
private theorem n9984_0_0j4 : SpanFeatureComponent (atomOwner ⟨9984,by decide⟩) 136 (⟨60390143,88473600,by decide,by decide⟩ : ℚ) (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9984_valid endpointValue9985_valid endpointPass9984_4
private theorem n9984_0_0j10 : SpanFeatureComponent (atomOwner ⟨9984,by decide⟩) 136 (⟨60390143,88473600,by decide,by decide⟩ : ℚ) (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9984_valid endpointValue9985_valid endpointPass9984_10
theorem atomReplay9984 : Numerics.SpanFeatureBounds (atomOwner ⟨9984,by decide⟩) (atomSpan ⟨9984,by decide⟩) (atomLeft ⟨9984,by decide⟩) (atomRight ⟨9984,by decide⟩) := by
  have hs : atomSpan ⟨9984,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9984,by decide⟩ = (⟨60390143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9984,by decide⟩ = (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9984_0_0j0
  · exact n9984_0_0j1
  · exact n9984_0_0j2
  · exact n9984_0_0j3
  · exact n9984_0_0j4
  · exact n9984_0_0j5
  · exact n9984_0_0j6
  · exact n9984_0_0j7
  · exact n9984_0_0j8
  · exact n9984_0_0j9
  · exact n9984_0_0j10
private theorem n9985_0_0j0 : SpanFeatureComponent (atomOwner ⟨9985,by decide⟩) 136 (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) (⟨17894399,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9985_0_0v (by simp) n9985_0_0t0
private theorem n9985_0_0j1 : SpanFeatureComponent (atomOwner ⟨9985,by decide⟩) 136 (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) (⟨17894399,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9985_0_0v (by simp) n9985_0_0t1
private theorem n9985_0_0j2 : SpanFeatureComponent (atomOwner ⟨9985,by decide⟩) 136 (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) (⟨17894399,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9985_0_0v (by simp) n9985_0_0t2
private theorem n9985_0_0j3 : SpanFeatureComponent (atomOwner ⟨9985,by decide⟩) 136 (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) (⟨17894399,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9985_0_0v (by simp) n9985_0_0t3
private theorem n9985_0_0j5 : SpanFeatureComponent (atomOwner ⟨9985,by decide⟩) 136 (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) (⟨17894399,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9985_0_0v (by simp) n9985_0_0t5
private theorem n9985_0_0j6 : SpanFeatureComponent (atomOwner ⟨9985,by decide⟩) 136 (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) (⟨17894399,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9985_0_0v (fun _ => activeSpan136) n9985_0_0t6
private theorem n9985_0_0j7 : SpanFeatureComponent (atomOwner ⟨9985,by decide⟩) 136 (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) (⟨17894399,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9985_0_0v (by simp) n9985_0_0t7
private theorem n9985_0_0j8 : SpanFeatureComponent (atomOwner ⟨9985,by decide⟩) 136 (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) (⟨17894399,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9985_0_0v (by simp) n9985_0_0t8
private theorem n9985_0_0j9 : SpanFeatureComponent (atomOwner ⟨9985,by decide⟩) 136 (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) (⟨17894399,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9985_0_0v (by simp) n9985_0_0t9
private theorem n9985_0_0j4 : SpanFeatureComponent (atomOwner ⟨9985,by decide⟩) 136 (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) (⟨17894399,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9985_valid endpointValue9986_valid endpointPass9985_4
private theorem n9985_0_0j10 : SpanFeatureComponent (atomOwner ⟨9985,by decide⟩) 136 (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) (⟨17894399,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9985_valid endpointValue9986_valid endpointPass9985_10
theorem atomReplay9985 : Numerics.SpanFeatureBounds (atomOwner ⟨9985,by decide⟩) (atomSpan ⟨9985,by decide⟩) (atomLeft ⟨9985,by decide⟩) (atomRight ⟨9985,by decide⟩) := by
  have hs : atomSpan ⟨9985,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9985,by decide⟩ = (⟨3865079683,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9985,by decide⟩ = (⟨17894399,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9985_0_0j0
  · exact n9985_0_0j1
  · exact n9985_0_0j2
  · exact n9985_0_0j3
  · exact n9985_0_0j4
  · exact n9985_0_0j5
  · exact n9985_0_0j6
  · exact n9985_0_0j7
  · exact n9985_0_0j8
  · exact n9985_0_0j9
  · exact n9985_0_0j10
private theorem n9986_0_0j0 : SpanFeatureComponent (atomOwner ⟨9986,by decide⟩) 136 (⟨17894399,26214400,by decide,by decide⟩ : ℚ) (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9986_0_0v (by simp) n9986_0_0t0
private theorem n9986_0_0j1 : SpanFeatureComponent (atomOwner ⟨9986,by decide⟩) 136 (⟨17894399,26214400,by decide,by decide⟩ : ℚ) (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9986_0_0v (by simp) n9986_0_0t1
private theorem n9986_0_0j2 : SpanFeatureComponent (atomOwner ⟨9986,by decide⟩) 136 (⟨17894399,26214400,by decide,by decide⟩ : ℚ) (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9986_0_0v (by simp) n9986_0_0t2
private theorem n9986_0_0j3 : SpanFeatureComponent (atomOwner ⟨9986,by decide⟩) 136 (⟨17894399,26214400,by decide,by decide⟩ : ℚ) (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9986_0_0v (by simp) n9986_0_0t3
private theorem n9986_0_0j5 : SpanFeatureComponent (atomOwner ⟨9986,by decide⟩) 136 (⟨17894399,26214400,by decide,by decide⟩ : ℚ) (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9986_0_0v (by simp) n9986_0_0t5
private theorem n9986_0_0j6 : SpanFeatureComponent (atomOwner ⟨9986,by decide⟩) 136 (⟨17894399,26214400,by decide,by decide⟩ : ℚ) (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9986_0_0v (fun _ => activeSpan136) n9986_0_0t6
private theorem n9986_0_0j7 : SpanFeatureComponent (atomOwner ⟨9986,by decide⟩) 136 (⟨17894399,26214400,by decide,by decide⟩ : ℚ) (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9986_0_0v (by simp) n9986_0_0t7
private theorem n9986_0_0j8 : SpanFeatureComponent (atomOwner ⟨9986,by decide⟩) 136 (⟨17894399,26214400,by decide,by decide⟩ : ℚ) (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9986_0_0v (by simp) n9986_0_0t8
private theorem n9986_0_0j9 : SpanFeatureComponent (atomOwner ⟨9986,by decide⟩) 136 (⟨17894399,26214400,by decide,by decide⟩ : ℚ) (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9986_0_0v (by simp) n9986_0_0t9
private theorem n9986_0_0j4 : SpanFeatureComponent (atomOwner ⟨9986,by decide⟩) 136 (⟨17894399,26214400,by decide,by decide⟩ : ℚ) (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9986_valid endpointValue9987_valid endpointPass9986_4
private theorem n9986_0_0j10 : SpanFeatureComponent (atomOwner ⟨9986,by decide⟩) 136 (⟨17894399,26214400,by decide,by decide⟩ : ℚ) (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9986_valid endpointValue9987_valid endpointPass9986_10
theorem atomReplay9986 : Numerics.SpanFeatureBounds (atomOwner ⟨9986,by decide⟩) (atomSpan ⟨9986,by decide⟩) (atomLeft ⟨9986,by decide⟩) (atomRight ⟨9986,by decide⟩) := by
  have hs : atomSpan ⟨9986,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9986,by decide⟩ = (⟨17894399,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9986,by decide⟩ = (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9986_0_0j0
  · exact n9986_0_0j1
  · exact n9986_0_0j2
  · exact n9986_0_0j3
  · exact n9986_0_0j4
  · exact n9986_0_0j5
  · exact n9986_0_0j6
  · exact n9986_0_0j7
  · exact n9986_0_0j8
  · exact n9986_0_0j9
  · exact n9986_0_0j10
private theorem n9987_0_0j0 : SpanFeatureComponent (atomOwner ⟨9987,by decide⟩) 136 (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) (⟨7549631,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9987_0_0v (by simp) n9987_0_0t0
private theorem n9987_0_0j1 : SpanFeatureComponent (atomOwner ⟨9987,by decide⟩) 136 (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) (⟨7549631,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9987_0_0v (by simp) n9987_0_0t1
private theorem n9987_0_0j2 : SpanFeatureComponent (atomOwner ⟨9987,by decide⟩) 136 (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) (⟨7549631,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9987_0_0v (by simp) n9987_0_0t2
private theorem n9987_0_0j3 : SpanFeatureComponent (atomOwner ⟨9987,by decide⟩) 136 (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) (⟨7549631,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9987_0_0v (by simp) n9987_0_0t3
private theorem n9987_0_0j5 : SpanFeatureComponent (atomOwner ⟨9987,by decide⟩) 136 (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) (⟨7549631,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9987_0_0v (by simp) n9987_0_0t5
private theorem n9987_0_0j6 : SpanFeatureComponent (atomOwner ⟨9987,by decide⟩) 136 (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) (⟨7549631,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9987_0_0v (fun _ => activeSpan136) n9987_0_0t6
private theorem n9987_0_0j7 : SpanFeatureComponent (atomOwner ⟨9987,by decide⟩) 136 (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) (⟨7549631,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9987_0_0v (by simp) n9987_0_0t7
private theorem n9987_0_0j8 : SpanFeatureComponent (atomOwner ⟨9987,by decide⟩) 136 (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) (⟨7549631,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9987_0_0v (by simp) n9987_0_0t8
private theorem n9987_0_0j9 : SpanFeatureComponent (atomOwner ⟨9987,by decide⟩) 136 (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) (⟨7549631,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9987_0_0v (by simp) n9987_0_0t9
private theorem n9987_0_0j4 : SpanFeatureComponent (atomOwner ⟨9987,by decide⟩) 136 (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) (⟨7549631,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9987_valid endpointValue9988_valid endpointPass9987_4
private theorem n9987_0_0j10 : SpanFeatureComponent (atomOwner ⟨9987,by decide⟩) 136 (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) (⟨7549631,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9987_valid endpointValue9988_valid endpointPass9987_10
theorem atomReplay9987 : Numerics.SpanFeatureBounds (atomOwner ⟨9987,by decide⟩) (atomSpan ⟨9987,by decide⟩) (atomLeft ⟨9987,by decide⟩) (atomRight ⟨9987,by decide⟩) := by
  have hs : atomSpan ⟨9987,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9987,by decide⟩ = (⟨3865300649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9987,by decide⟩ = (⟨7549631,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9987_0_0j0
  · exact n9987_0_0j1
  · exact n9987_0_0j2
  · exact n9987_0_0j3
  · exact n9987_0_0j4
  · exact n9987_0_0j5
  · exact n9987_0_0j6
  · exact n9987_0_0j7
  · exact n9987_0_0j8
  · exact n9987_0_0j9
  · exact n9987_0_0j10
private theorem n9988_0_0j0 : SpanFeatureComponent (atomOwner ⟨9988,by decide⟩) 136 (⟨7549631,11059200,by decide,by decide⟩ : ℚ) (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9988_0_0v (by simp) n9988_0_0t0
private theorem n9988_0_0j1 : SpanFeatureComponent (atomOwner ⟨9988,by decide⟩) 136 (⟨7549631,11059200,by decide,by decide⟩ : ℚ) (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9988_0_0v (by simp) n9988_0_0t1
private theorem n9988_0_0j2 : SpanFeatureComponent (atomOwner ⟨9988,by decide⟩) 136 (⟨7549631,11059200,by decide,by decide⟩ : ℚ) (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9988_0_0v (by simp) n9988_0_0t2
private theorem n9988_0_0j3 : SpanFeatureComponent (atomOwner ⟨9988,by decide⟩) 136 (⟨7549631,11059200,by decide,by decide⟩ : ℚ) (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9988_0_0v (by simp) n9988_0_0t3
private theorem n9988_0_0j5 : SpanFeatureComponent (atomOwner ⟨9988,by decide⟩) 136 (⟨7549631,11059200,by decide,by decide⟩ : ℚ) (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9988_0_0v (by simp) n9988_0_0t5
private theorem n9988_0_0j6 : SpanFeatureComponent (atomOwner ⟨9988,by decide⟩) 136 (⟨7549631,11059200,by decide,by decide⟩ : ℚ) (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9988_0_0v (fun _ => activeSpan136) n9988_0_0t6
private theorem n9988_0_0j7 : SpanFeatureComponent (atomOwner ⟨9988,by decide⟩) 136 (⟨7549631,11059200,by decide,by decide⟩ : ℚ) (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9988_0_0v (by simp) n9988_0_0t7
private theorem n9988_0_0j8 : SpanFeatureComponent (atomOwner ⟨9988,by decide⟩) 136 (⟨7549631,11059200,by decide,by decide⟩ : ℚ) (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9988_0_0v (by simp) n9988_0_0t8
private theorem n9988_0_0j9 : SpanFeatureComponent (atomOwner ⟨9988,by decide⟩) 136 (⟨7549631,11059200,by decide,by decide⟩ : ℚ) (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9988_0_0v (by simp) n9988_0_0t9
private theorem n9988_0_0j4 : SpanFeatureComponent (atomOwner ⟨9988,by decide⟩) 136 (⟨7549631,11059200,by decide,by decide⟩ : ℚ) (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9988_valid endpointValue9989_valid endpointPass9988_4
private theorem n9988_0_0j10 : SpanFeatureComponent (atomOwner ⟨9988,by decide⟩) 136 (⟨7549631,11059200,by decide,by decide⟩ : ℚ) (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9988_valid endpointValue9989_valid endpointPass9988_10
theorem atomReplay9988 : Numerics.SpanFeatureBounds (atomOwner ⟨9988,by decide⟩) (atomSpan ⟨9988,by decide⟩) (atomLeft ⟨9988,by decide⟩) (atomRight ⟨9988,by decide⟩) := by
  have hs : atomSpan ⟨9988,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9988,by decide⟩ = (⟨7549631,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9988,by decide⟩ = (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9988_0_0j0
  · exact n9988_0_0j1
  · exact n9988_0_0j2
  · exact n9988_0_0j3
  · exact n9988_0_0j4
  · exact n9988_0_0j5
  · exact n9988_0_0j6
  · exact n9988_0_0j7
  · exact n9988_0_0j8
  · exact n9988_0_0j9
  · exact n9988_0_0j10
private theorem n9989_0_0j0 : SpanFeatureComponent (atomOwner ⟨9989,by decide⟩) 136 (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) (⟨143167461,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9989_0_0v (by simp) n9989_0_0t0
private theorem n9989_0_0j1 : SpanFeatureComponent (atomOwner ⟨9989,by decide⟩) 136 (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) (⟨143167461,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9989_0_0v (by simp) n9989_0_0t1
private theorem n9989_0_0j2 : SpanFeatureComponent (atomOwner ⟨9989,by decide⟩) 136 (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) (⟨143167461,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9989_0_0v (by simp) n9989_0_0t2
private theorem n9989_0_0j3 : SpanFeatureComponent (atomOwner ⟨9989,by decide⟩) 136 (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) (⟨143167461,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9989_0_0v (by simp) n9989_0_0t3
private theorem n9989_0_0j5 : SpanFeatureComponent (atomOwner ⟨9989,by decide⟩) 136 (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) (⟨143167461,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9989_0_0v (by simp) n9989_0_0t5
private theorem n9989_0_0j6 : SpanFeatureComponent (atomOwner ⟨9989,by decide⟩) 136 (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) (⟨143167461,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9989_0_0v (fun _ => activeSpan136) n9989_0_0t6
private theorem n9989_0_0j7 : SpanFeatureComponent (atomOwner ⟨9989,by decide⟩) 136 (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) (⟨143167461,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9989_0_0v (by simp) n9989_0_0t7
private theorem n9989_0_0j8 : SpanFeatureComponent (atomOwner ⟨9989,by decide⟩) 136 (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) (⟨143167461,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9989_0_0v (by simp) n9989_0_0t8
private theorem n9989_0_0j9 : SpanFeatureComponent (atomOwner ⟨9989,by decide⟩) 136 (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) (⟨143167461,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9989_0_0v (by simp) n9989_0_0t9
private theorem n9989_0_0j4 : SpanFeatureComponent (atomOwner ⟨9989,by decide⟩) 136 (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) (⟨143167461,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9989_valid endpointValue9990_valid endpointPass9989_4
private theorem n9989_0_0j10 : SpanFeatureComponent (atomOwner ⟨9989,by decide⟩) 136 (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) (⟨143167461,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9989_valid endpointValue9990_valid endpointPass9989_10
theorem atomReplay9989 : Numerics.SpanFeatureBounds (atomOwner ⟨9989,by decide⟩) (atomSpan ⟨9989,by decide⟩) (atomLeft ⟨9989,by decide⟩) (atomRight ⟨9989,by decide⟩) := by
  have hs : atomSpan ⟨9989,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9989,by decide⟩ = (⟨30923730127,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9989,by decide⟩ = (⟨143167461,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9989_0_0j0
  · exact n9989_0_0j1
  · exact n9989_0_0j2
  · exact n9989_0_0j3
  · exact n9989_0_0j4
  · exact n9989_0_0j5
  · exact n9989_0_0j6
  · exact n9989_0_0j7
  · exact n9989_0_0j8
  · exact n9989_0_0j9
  · exact n9989_0_0j10
private theorem n9990_0_0j0 : SpanFeatureComponent (atomOwner ⟨9990,by decide⟩) 136 (⟨143167461,209715200,by decide,by decide⟩ : ℚ) (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9990_0_0v (by simp) n9990_0_0t0
private theorem n9990_0_0j1 : SpanFeatureComponent (atomOwner ⟨9990,by decide⟩) 136 (⟨143167461,209715200,by decide,by decide⟩ : ℚ) (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9990_0_0v (by simp) n9990_0_0t1
private theorem n9990_0_0j2 : SpanFeatureComponent (atomOwner ⟨9990,by decide⟩) 136 (⟨143167461,209715200,by decide,by decide⟩ : ℚ) (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9990_0_0v (by simp) n9990_0_0t2
private theorem n9990_0_0j3 : SpanFeatureComponent (atomOwner ⟨9990,by decide⟩) 136 (⟨143167461,209715200,by decide,by decide⟩ : ℚ) (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9990_0_0v (by simp) n9990_0_0t3
private theorem n9990_0_0j5 : SpanFeatureComponent (atomOwner ⟨9990,by decide⟩) 136 (⟨143167461,209715200,by decide,by decide⟩ : ℚ) (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9990_0_0v (by simp) n9990_0_0t5
private theorem n9990_0_0j6 : SpanFeatureComponent (atomOwner ⟨9990,by decide⟩) 136 (⟨143167461,209715200,by decide,by decide⟩ : ℚ) (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9990_0_0v (fun _ => activeSpan136) n9990_0_0t6
private theorem n9990_0_0j7 : SpanFeatureComponent (atomOwner ⟨9990,by decide⟩) 136 (⟨143167461,209715200,by decide,by decide⟩ : ℚ) (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9990_0_0v (by simp) n9990_0_0t7
private theorem n9990_0_0j8 : SpanFeatureComponent (atomOwner ⟨9990,by decide⟩) 136 (⟨143167461,209715200,by decide,by decide⟩ : ℚ) (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9990_0_0v (by simp) n9990_0_0t8
private theorem n9990_0_0j9 : SpanFeatureComponent (atomOwner ⟨9990,by decide⟩) 136 (⟨143167461,209715200,by decide,by decide⟩ : ℚ) (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9990_0_0v (by simp) n9990_0_0t9
private theorem n9990_0_0j4 : SpanFeatureComponent (atomOwner ⟨9990,by decide⟩) 136 (⟨143167461,209715200,by decide,by decide⟩ : ℚ) (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9990_valid endpointValue9991_valid endpointPass9990_4
private theorem n9990_0_0j10 : SpanFeatureComponent (atomOwner ⟨9990,by decide⟩) 136 (⟨143167461,209715200,by decide,by decide⟩ : ℚ) (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9990_valid endpointValue9991_valid endpointPass9990_10
theorem atomReplay9990 : Numerics.SpanFeatureBounds (atomOwner ⟨9990,by decide⟩) (atomSpan ⟨9990,by decide⟩) (atomLeft ⟨9990,by decide⟩) (atomRight ⟨9990,by decide⟩) := by
  have hs : atomSpan ⟨9990,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9990,by decide⟩ = (⟨143167461,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9990,by decide⟩ = (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9990_0_0j0
  · exact n9990_0_0j1
  · exact n9990_0_0j2
  · exact n9990_0_0j3
  · exact n9990_0_0j4
  · exact n9990_0_0j5
  · exact n9990_0_0j6
  · exact n9990_0_0j7
  · exact n9990_0_0j8
  · exact n9990_0_0j9
  · exact n9990_0_0j10
private theorem n9991_0_0j0 : SpanFeatureComponent (atomOwner ⟨9991,by decide⟩) 136 (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) (⟨483203971,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9991_0_0v (by simp) n9991_0_0t0
private theorem n9991_0_0j1 : SpanFeatureComponent (atomOwner ⟨9991,by decide⟩) 136 (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) (⟨483203971,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9991_0_0v (by simp) n9991_0_0t1
private theorem n9991_0_0j2 : SpanFeatureComponent (atomOwner ⟨9991,by decide⟩) 136 (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) (⟨483203971,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9991_0_0v (by simp) n9991_0_0t2
private theorem n9991_0_0j3 : SpanFeatureComponent (atomOwner ⟨9991,by decide⟩) 136 (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) (⟨483203971,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9991_0_0v (by simp) n9991_0_0t3
private theorem n9991_0_0j5 : SpanFeatureComponent (atomOwner ⟨9991,by decide⟩) 136 (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) (⟨483203971,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9991_0_0v (by simp) n9991_0_0t5
private theorem n9991_0_0j6 : SpanFeatureComponent (atomOwner ⟨9991,by decide⟩) 136 (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) (⟨483203971,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9991_0_0v (fun _ => activeSpan136) n9991_0_0t6
private theorem n9991_0_0j7 : SpanFeatureComponent (atomOwner ⟨9991,by decide⟩) 136 (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) (⟨483203971,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9991_0_0v (by simp) n9991_0_0t7
private theorem n9991_0_0j8 : SpanFeatureComponent (atomOwner ⟨9991,by decide⟩) 136 (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) (⟨483203971,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9991_0_0v (by simp) n9991_0_0t8
private theorem n9991_0_0j9 : SpanFeatureComponent (atomOwner ⟨9991,by decide⟩) 136 (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) (⟨483203971,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9991_0_0v (by simp) n9991_0_0t9
private theorem n9991_0_0j4 : SpanFeatureComponent (atomOwner ⟨9991,by decide⟩) 136 (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) (⟨483203971,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9991_valid endpointValue9992_valid endpointPass9991_4
private theorem n9991_0_0j10 : SpanFeatureComponent (atomOwner ⟨9991,by decide⟩) 136 (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) (⟨483203971,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9991_valid endpointValue9992_valid endpointPass9991_10
theorem atomReplay9991 : Numerics.SpanFeatureBounds (atomOwner ⟨9991,by decide⟩) (atomSpan ⟨9991,by decide⟩) (atomLeft ⟨9991,by decide⟩) (atomRight ⟨9991,by decide⟩) := by
  have hs : atomSpan ⟨9991,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9991,by decide⟩ = (⟨30924612917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9991,by decide⟩ = (⟨483203971,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9991_0_0j0
  · exact n9991_0_0j1
  · exact n9991_0_0j2
  · exact n9991_0_0j3
  · exact n9991_0_0j4
  · exact n9991_0_0j5
  · exact n9991_0_0j6
  · exact n9991_0_0j7
  · exact n9991_0_0j8
  · exact n9991_0_0j9
  · exact n9991_0_0j10
private theorem n9992_0_0j0 : SpanFeatureComponent (atomOwner ⟨9992,by decide⟩) 136 (⟨483203971,707788800,by decide,by decide⟩ : ℚ) (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9992_0_0v (by simp) n9992_0_0t0
private theorem n9992_0_0j1 : SpanFeatureComponent (atomOwner ⟨9992,by decide⟩) 136 (⟨483203971,707788800,by decide,by decide⟩ : ℚ) (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9992_0_0v (by simp) n9992_0_0t1
private theorem n9992_0_0j2 : SpanFeatureComponent (atomOwner ⟨9992,by decide⟩) 136 (⟨483203971,707788800,by decide,by decide⟩ : ℚ) (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9992_0_0v (by simp) n9992_0_0t2
private theorem n9992_0_0j3 : SpanFeatureComponent (atomOwner ⟨9992,by decide⟩) 136 (⟨483203971,707788800,by decide,by decide⟩ : ℚ) (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9992_0_0v (by simp) n9992_0_0t3
private theorem n9992_0_0j5 : SpanFeatureComponent (atomOwner ⟨9992,by decide⟩) 136 (⟨483203971,707788800,by decide,by decide⟩ : ℚ) (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9992_0_0v (by simp) n9992_0_0t5
private theorem n9992_0_0j6 : SpanFeatureComponent (atomOwner ⟨9992,by decide⟩) 136 (⟨483203971,707788800,by decide,by decide⟩ : ℚ) (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9992_0_0v (fun _ => activeSpan136) n9992_0_0t6
private theorem n9992_0_0j7 : SpanFeatureComponent (atomOwner ⟨9992,by decide⟩) 136 (⟨483203971,707788800,by decide,by decide⟩ : ℚ) (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9992_0_0v (by simp) n9992_0_0t7
private theorem n9992_0_0j8 : SpanFeatureComponent (atomOwner ⟨9992,by decide⟩) 136 (⟨483203971,707788800,by decide,by decide⟩ : ℚ) (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9992_0_0v (by simp) n9992_0_0t8
private theorem n9992_0_0j9 : SpanFeatureComponent (atomOwner ⟨9992,by decide⟩) 136 (⟨483203971,707788800,by decide,by decide⟩ : ℚ) (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9992_0_0v (by simp) n9992_0_0t9
private theorem n9992_0_0j4 : SpanFeatureComponent (atomOwner ⟨9992,by decide⟩) 136 (⟨483203971,707788800,by decide,by decide⟩ : ℚ) (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9992_valid endpointValue9993_valid endpointPass9992_4
private theorem n9992_0_0j10 : SpanFeatureComponent (atomOwner ⟨9992,by decide⟩) 136 (⟨483203971,707788800,by decide,by decide⟩ : ℚ) (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9992_valid endpointValue9993_valid endpointPass9992_10
theorem atomReplay9992 : Numerics.SpanFeatureBounds (atomOwner ⟨9992,by decide⟩) (atomSpan ⟨9992,by decide⟩) (atomLeft ⟨9992,by decide⟩) (atomRight ⟨9992,by decide⟩) := by
  have hs : atomSpan ⟨9992,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9992,by decide⟩ = (⟨483203971,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9992,by decide⟩ = (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9992_0_0j0
  · exact n9992_0_0j1
  · exact n9992_0_0j2
  · exact n9992_0_0j3
  · exact n9992_0_0j4
  · exact n9992_0_0j5
  · exact n9992_0_0j6
  · exact n9992_0_0j7
  · exact n9992_0_0j8
  · exact n9992_0_0j9
  · exact n9992_0_0j10
private theorem n9993_0_0j0 : SpanFeatureComponent (atomOwner ⟨9993,by decide⟩) 136 (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9993_0_0v (by simp) n9993_0_0t0
private theorem n9993_0_0j1 : SpanFeatureComponent (atomOwner ⟨9993,by decide⟩) 136 (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9993_0_0v (by simp) n9993_0_0t1
private theorem n9993_0_0j2 : SpanFeatureComponent (atomOwner ⟨9993,by decide⟩) 136 (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9993_0_0v (by simp) n9993_0_0t2
private theorem n9993_0_0j3 : SpanFeatureComponent (atomOwner ⟨9993,by decide⟩) 136 (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9993_0_0v (by simp) n9993_0_0t3
private theorem n9993_0_0j5 : SpanFeatureComponent (atomOwner ⟨9993,by decide⟩) 136 (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9993_0_0v (by simp) n9993_0_0t5
private theorem n9993_0_0j6 : SpanFeatureComponent (atomOwner ⟨9993,by decide⟩) 136 (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9993_0_0v (fun _ => activeSpan136) n9993_0_0t6
private theorem n9993_0_0j7 : SpanFeatureComponent (atomOwner ⟨9993,by decide⟩) 136 (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9993_0_0v (by simp) n9993_0_0t7
private theorem n9993_0_0j8 : SpanFeatureComponent (atomOwner ⟨9993,by decide⟩) 136 (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9993_0_0v (by simp) n9993_0_0t8
private theorem n9993_0_0j9 : SpanFeatureComponent (atomOwner ⟨9993,by decide⟩) 136 (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9993_0_0v (by simp) n9993_0_0t9
private theorem n9993_0_0j4 : SpanFeatureComponent (atomOwner ⟨9993,by decide⟩) 136 (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9993_valid endpointValue9994_valid endpointPass9993_4
private theorem n9993_0_0j10 : SpanFeatureComponent (atomOwner ⟨9993,by decide⟩) 136 (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9993_valid endpointValue9994_valid endpointPass9993_10
theorem atomReplay9993 : Numerics.SpanFeatureBounds (atomOwner ⟨9993,by decide⟩) (atomSpan ⟨9993,by decide⟩) (atomLeft ⟨9993,by decide⟩) (atomRight ⟨9993,by decide⟩) := by
  have hs : atomSpan ⟨9993,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9993,by decide⟩ = (⟨1145388713,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9993,by decide⟩ = (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9993_0_0j0
  · exact n9993_0_0j1
  · exact n9993_0_0j2
  · exact n9993_0_0j3
  · exact n9993_0_0j4
  · exact n9993_0_0j5
  · exact n9993_0_0j6
  · exact n9993_0_0j7
  · exact n9993_0_0j8
  · exact n9993_0_0j9
  · exact n9993_0_0j10
private theorem n9994_0_0j0 : SpanFeatureComponent (atomOwner ⟨9994,by decide⟩) 136 (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9994_0_0v (by simp) n9994_0_0t0
private theorem n9994_0_0j1 : SpanFeatureComponent (atomOwner ⟨9994,by decide⟩) 136 (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9994_0_0v (by simp) n9994_0_0t1
private theorem n9994_0_0j2 : SpanFeatureComponent (atomOwner ⟨9994,by decide⟩) 136 (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9994_0_0v (by simp) n9994_0_0t2
private theorem n9994_0_0j3 : SpanFeatureComponent (atomOwner ⟨9994,by decide⟩) 136 (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9994_0_0v (by simp) n9994_0_0t3
private theorem n9994_0_0j5 : SpanFeatureComponent (atomOwner ⟨9994,by decide⟩) 136 (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9994_0_0v (by simp) n9994_0_0t5
private theorem n9994_0_0j6 : SpanFeatureComponent (atomOwner ⟨9994,by decide⟩) 136 (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9994_0_0v (fun _ => activeSpan136) n9994_0_0t6
private theorem n9994_0_0j7 : SpanFeatureComponent (atomOwner ⟨9994,by decide⟩) 136 (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9994_0_0v (by simp) n9994_0_0t7
private theorem n9994_0_0j8 : SpanFeatureComponent (atomOwner ⟨9994,by decide⟩) 136 (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9994_0_0v (by simp) n9994_0_0t8
private theorem n9994_0_0j9 : SpanFeatureComponent (atomOwner ⟨9994,by decide⟩) 136 (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9994_0_0v (by simp) n9994_0_0t9
private theorem n9994_0_0j4 : SpanFeatureComponent (atomOwner ⟨9994,by decide⟩) 136 (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9994_valid endpointValue9995_valid endpointPass9994_4
private theorem n9994_0_0j10 : SpanFeatureComponent (atomOwner ⟨9994,by decide⟩) 136 (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9994_valid endpointValue9995_valid endpointPass9994_10
theorem atomReplay9994 : Numerics.SpanFeatureBounds (atomOwner ⟨9994,by decide⟩) (atomSpan ⟨9994,by decide⟩) (atomLeft ⟨9994,by decide⟩) (atomRight ⟨9994,by decide⟩) := by
  have hs : atomSpan ⟨9994,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9994,by decide⟩ = (⟨3865742029,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9994,by decide⟩ = (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9994_0_0j0
  · exact n9994_0_0j1
  · exact n9994_0_0j2
  · exact n9994_0_0j3
  · exact n9994_0_0j4
  · exact n9994_0_0j5
  · exact n9994_0_0j6
  · exact n9994_0_0j7
  · exact n9994_0_0j8
  · exact n9994_0_0j9
  · exact n9994_0_0j10
private theorem n9995_0_0j0 : SpanFeatureComponent (atomOwner ⟨9995,by decide⟩) 136 (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) (⟨2237183,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9995_0_0v (by simp) n9995_0_0t0
private theorem n9995_0_0j1 : SpanFeatureComponent (atomOwner ⟨9995,by decide⟩) 136 (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) (⟨2237183,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9995_0_0v (by simp) n9995_0_0t1
private theorem n9995_0_0j2 : SpanFeatureComponent (atomOwner ⟨9995,by decide⟩) 136 (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) (⟨2237183,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9995_0_0v (by simp) n9995_0_0t2
private theorem n9995_0_0j3 : SpanFeatureComponent (atomOwner ⟨9995,by decide⟩) 136 (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) (⟨2237183,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9995_0_0v (by simp) n9995_0_0t3
private theorem n9995_0_0j5 : SpanFeatureComponent (atomOwner ⟨9995,by decide⟩) 136 (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) (⟨2237183,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9995_0_0v (by simp) n9995_0_0t5
private theorem n9995_0_0j6 : SpanFeatureComponent (atomOwner ⟨9995,by decide⟩) 136 (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) (⟨2237183,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9995_0_0v (fun _ => activeSpan136) n9995_0_0t6
private theorem n9995_0_0j7 : SpanFeatureComponent (atomOwner ⟨9995,by decide⟩) 136 (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) (⟨2237183,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9995_0_0v (by simp) n9995_0_0t7
private theorem n9995_0_0j8 : SpanFeatureComponent (atomOwner ⟨9995,by decide⟩) 136 (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) (⟨2237183,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9995_0_0v (by simp) n9995_0_0t8
private theorem n9995_0_0j9 : SpanFeatureComponent (atomOwner ⟨9995,by decide⟩) 136 (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) (⟨2237183,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9995_0_0v (by simp) n9995_0_0t9
private theorem n9995_0_0j4 : SpanFeatureComponent (atomOwner ⟨9995,by decide⟩) 136 (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) (⟨2237183,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9995_valid endpointValue9996_valid endpointPass9995_4
private theorem n9995_0_0j10 : SpanFeatureComponent (atomOwner ⟨9995,by decide⟩) 136 (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) (⟨2237183,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9995_valid endpointValue9996_valid endpointPass9995_10
theorem atomReplay9995 : Numerics.SpanFeatureBounds (atomOwner ⟨9995,by decide⟩) (atomSpan ⟨9995,by decide⟩) (atomLeft ⟨9995,by decide⟩) (atomRight ⟨9995,by decide⟩) := by
  have hs : atomSpan ⟨9995,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9995,by decide⟩ = (⟨30926377081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9995,by decide⟩ = (⟨2237183,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9995_0_0j0
  · exact n9995_0_0j1
  · exact n9995_0_0j2
  · exact n9995_0_0j3
  · exact n9995_0_0j4
  · exact n9995_0_0j5
  · exact n9995_0_0j6
  · exact n9995_0_0j7
  · exact n9995_0_0j8
  · exact n9995_0_0j9
  · exact n9995_0_0j10
private theorem n9996_0_0j0 : SpanFeatureComponent (atomOwner ⟨9996,by decide⟩) 136 (⟨2237183,3276800,by decide,by decide⟩ : ℚ) (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9996_0_0v (by simp) n9996_0_0t0
private theorem n9996_0_0j1 : SpanFeatureComponent (atomOwner ⟨9996,by decide⟩) 136 (⟨2237183,3276800,by decide,by decide⟩ : ℚ) (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9996_0_0v (by simp) n9996_0_0t1
private theorem n9996_0_0j2 : SpanFeatureComponent (atomOwner ⟨9996,by decide⟩) 136 (⟨2237183,3276800,by decide,by decide⟩ : ℚ) (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9996_0_0v (by simp) n9996_0_0t2
private theorem n9996_0_0j3 : SpanFeatureComponent (atomOwner ⟨9996,by decide⟩) 136 (⟨2237183,3276800,by decide,by decide⟩ : ℚ) (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9996_0_0v (by simp) n9996_0_0t3
private theorem n9996_0_0j5 : SpanFeatureComponent (atomOwner ⟨9996,by decide⟩) 136 (⟨2237183,3276800,by decide,by decide⟩ : ℚ) (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9996_0_0v (by simp) n9996_0_0t5
private theorem n9996_0_0j6 : SpanFeatureComponent (atomOwner ⟨9996,by decide⟩) 136 (⟨2237183,3276800,by decide,by decide⟩ : ℚ) (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9996_0_0v (fun _ => activeSpan136) n9996_0_0t6
private theorem n9996_0_0j7 : SpanFeatureComponent (atomOwner ⟨9996,by decide⟩) 136 (⟨2237183,3276800,by decide,by decide⟩ : ℚ) (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9996_0_0v (by simp) n9996_0_0t7
private theorem n9996_0_0j8 : SpanFeatureComponent (atomOwner ⟨9996,by decide⟩) 136 (⟨2237183,3276800,by decide,by decide⟩ : ℚ) (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9996_0_0v (by simp) n9996_0_0t8
private theorem n9996_0_0j9 : SpanFeatureComponent (atomOwner ⟨9996,by decide⟩) 136 (⟨2237183,3276800,by decide,by decide⟩ : ℚ) (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9996_0_0v (by simp) n9996_0_0t9
private theorem n9996_0_0j4 : SpanFeatureComponent (atomOwner ⟨9996,by decide⟩) 136 (⟨2237183,3276800,by decide,by decide⟩ : ℚ) (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9996_valid endpointValue9997_valid endpointPass9996_4
private theorem n9996_0_0j10 : SpanFeatureComponent (atomOwner ⟨9996,by decide⟩) 136 (⟨2237183,3276800,by decide,by decide⟩ : ℚ) (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9996_valid endpointValue9997_valid endpointPass9996_10
theorem atomReplay9996 : Numerics.SpanFeatureBounds (atomOwner ⟨9996,by decide⟩) (atomSpan ⟨9996,by decide⟩) (atomLeft ⟨9996,by decide⟩) (atomRight ⟨9996,by decide⟩) := by
  have hs : atomSpan ⟨9996,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9996,by decide⟩ = (⟨2237183,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9996,by decide⟩ = (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9996_0_0j0
  · exact n9996_0_0j1
  · exact n9996_0_0j2
  · exact n9996_0_0j3
  · exact n9996_0_0j4
  · exact n9996_0_0j5
  · exact n9996_0_0j6
  · exact n9996_0_0j7
  · exact n9996_0_0j8
  · exact n9996_0_0j9
  · exact n9996_0_0j10
private theorem n9997_0_0j0 : SpanFeatureComponent (atomOwner ⟨9997,by decide⟩) 136 (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9997_0_0v (by simp) n9997_0_0t0
private theorem n9997_0_0j1 : SpanFeatureComponent (atomOwner ⟨9997,by decide⟩) 136 (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9997_0_0v (by simp) n9997_0_0t1
private theorem n9997_0_0j2 : SpanFeatureComponent (atomOwner ⟨9997,by decide⟩) 136 (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9997_0_0v (by simp) n9997_0_0t2
private theorem n9997_0_0j3 : SpanFeatureComponent (atomOwner ⟨9997,by decide⟩) 136 (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9997_0_0v (by simp) n9997_0_0t3
private theorem n9997_0_0j5 : SpanFeatureComponent (atomOwner ⟨9997,by decide⟩) 136 (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9997_0_0v (by simp) n9997_0_0t5
private theorem n9997_0_0j6 : SpanFeatureComponent (atomOwner ⟨9997,by decide⟩) 136 (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9997_0_0v (fun _ => activeSpan136) n9997_0_0t6
private theorem n9997_0_0j7 : SpanFeatureComponent (atomOwner ⟨9997,by decide⟩) 136 (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9997_0_0v (by simp) n9997_0_0t7
private theorem n9997_0_0j8 : SpanFeatureComponent (atomOwner ⟨9997,by decide⟩) 136 (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9997_0_0v (by simp) n9997_0_0t8
private theorem n9997_0_0j9 : SpanFeatureComponent (atomOwner ⟨9997,by decide⟩) 136 (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9997_0_0v (by simp) n9997_0_0t9
private theorem n9997_0_0j4 : SpanFeatureComponent (atomOwner ⟨9997,by decide⟩) 136 (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9997_valid endpointValue9998_valid endpointPass9997_4
private theorem n9997_0_0j10 : SpanFeatureComponent (atomOwner ⟨9997,by decide⟩) 136 (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9997_valid endpointValue9998_valid endpointPass9997_10
theorem atomReplay9997 : Numerics.SpanFeatureBounds (atomOwner ⟨9997,by decide⟩) (atomSpan ⟨9997,by decide⟩) (atomLeft ⟨9997,by decide⟩) (atomRight ⟨9997,by decide⟩) := by
  have hs : atomSpan ⟨9997,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9997,by decide⟩ = (⟨30927258359,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9997,by decide⟩ = (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9997_0_0j0
  · exact n9997_0_0j1
  · exact n9997_0_0j2
  · exact n9997_0_0j3
  · exact n9997_0_0j4
  · exact n9997_0_0j5
  · exact n9997_0_0j6
  · exact n9997_0_0j7
  · exact n9997_0_0j8
  · exact n9997_0_0j9
  · exact n9997_0_0j10
private theorem n9998_0_0j0 : SpanFeatureComponent (atomOwner ⟨9998,by decide⟩) 136 (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9998_0_0v (by simp) n9998_0_0t0
private theorem n9998_0_0j1 : SpanFeatureComponent (atomOwner ⟨9998,by decide⟩) 136 (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9998_0_0v (by simp) n9998_0_0t1
private theorem n9998_0_0j2 : SpanFeatureComponent (atomOwner ⟨9998,by decide⟩) 136 (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9998_0_0v (by simp) n9998_0_0t2
private theorem n9998_0_0j3 : SpanFeatureComponent (atomOwner ⟨9998,by decide⟩) 136 (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9998_0_0v (by simp) n9998_0_0t3
private theorem n9998_0_0j5 : SpanFeatureComponent (atomOwner ⟨9998,by decide⟩) 136 (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9998_0_0v (by simp) n9998_0_0t5
private theorem n9998_0_0j6 : SpanFeatureComponent (atomOwner ⟨9998,by decide⟩) 136 (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9998_0_0v (fun _ => activeSpan136) n9998_0_0t6
private theorem n9998_0_0j7 : SpanFeatureComponent (atomOwner ⟨9998,by decide⟩) 136 (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9998_0_0v (by simp) n9998_0_0t7
private theorem n9998_0_0j8 : SpanFeatureComponent (atomOwner ⟨9998,by decide⟩) 136 (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9998_0_0v (by simp) n9998_0_0t8
private theorem n9998_0_0j9 : SpanFeatureComponent (atomOwner ⟨9998,by decide⟩) 136 (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9998_0_0v (by simp) n9998_0_0t9
private theorem n9998_0_0j4 : SpanFeatureComponent (atomOwner ⟨9998,by decide⟩) 136 (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9998_valid endpointValue9999_valid endpointPass9998_4
private theorem n9998_0_0j10 : SpanFeatureComponent (atomOwner ⟨9998,by decide⟩) 136 (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9998_valid endpointValue9999_valid endpointPass9998_10
theorem atomReplay9998 : Numerics.SpanFeatureBounds (atomOwner ⟨9998,by decide⟩) (atomSpan ⟨9998,by decide⟩) (atomLeft ⟨9998,by decide⟩) (atomRight ⟨9998,by decide⟩) := by
  have hs : atomSpan ⟨9998,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9998,by decide⟩ = (⟨3865962347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9998,by decide⟩ = (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9998_0_0j0
  · exact n9998_0_0j1
  · exact n9998_0_0j2
  · exact n9998_0_0j3
  · exact n9998_0_0j4
  · exact n9998_0_0j5
  · exact n9998_0_0j6
  · exact n9998_0_0j7
  · exact n9998_0_0j8
  · exact n9998_0_0j9
  · exact n9998_0_0j10
private theorem n9999_0_0j0 : SpanFeatureComponent (atomOwner ⟨9999,by decide⟩) 136 (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) (⟨483259049,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9999_0_0v (by simp) n9999_0_0t0
private theorem n9999_0_0j1 : SpanFeatureComponent (atomOwner ⟨9999,by decide⟩) 136 (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) (⟨483259049,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9999_0_0v (by simp) n9999_0_0t1
private theorem n9999_0_0j2 : SpanFeatureComponent (atomOwner ⟨9999,by decide⟩) 136 (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) (⟨483259049,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9999_0_0v (by simp) n9999_0_0t2
private theorem n9999_0_0j3 : SpanFeatureComponent (atomOwner ⟨9999,by decide⟩) 136 (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) (⟨483259049,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9999_0_0v (by simp) n9999_0_0t3
private theorem n9999_0_0j5 : SpanFeatureComponent (atomOwner ⟨9999,by decide⟩) 136 (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) (⟨483259049,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9999_0_0v (by simp) n9999_0_0t5
private theorem n9999_0_0j6 : SpanFeatureComponent (atomOwner ⟨9999,by decide⟩) 136 (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) (⟨483259049,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9999_0_0v (fun _ => activeSpan136) n9999_0_0t6
private theorem n9999_0_0j7 : SpanFeatureComponent (atomOwner ⟨9999,by decide⟩) 136 (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) (⟨483259049,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9999_0_0v (by simp) n9999_0_0t7
private theorem n9999_0_0j8 : SpanFeatureComponent (atomOwner ⟨9999,by decide⟩) 136 (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) (⟨483259049,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9999_0_0v (by simp) n9999_0_0t8
private theorem n9999_0_0j9 : SpanFeatureComponent (atomOwner ⟨9999,by decide⟩) 136 (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) (⟨483259049,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9999_0_0v (by simp) n9999_0_0t9
private theorem n9999_0_0j4 : SpanFeatureComponent (atomOwner ⟨9999,by decide⟩) 136 (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) (⟨483259049,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9999_valid endpointValue10000_valid endpointPass9999_4
private theorem n9999_0_0j10 : SpanFeatureComponent (atomOwner ⟨9999,by decide⟩) 136 (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) (⟨483259049,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9999_valid endpointValue10000_valid endpointPass9999_10
theorem atomReplay9999 : Numerics.SpanFeatureBounds (atomOwner ⟨9999,by decide⟩) (atomSpan ⟨9999,by decide⟩) (atomLeft ⟨9999,by decide⟩) (atomRight ⟨9999,by decide⟩) := by
  have hs : atomSpan ⟨9999,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9999,by decide⟩ = (⟨1145486631,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9999,by decide⟩ = (⟨483259049,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9999_0_0j0
  · exact n9999_0_0j1
  · exact n9999_0_0j2
  · exact n9999_0_0j3
  · exact n9999_0_0j4
  · exact n9999_0_0j5
  · exact n9999_0_0j6
  · exact n9999_0_0j7
  · exact n9999_0_0j8
  · exact n9999_0_0j9
  · exact n9999_0_0j10
private theorem n10000_0_0j0 : SpanFeatureComponent (atomOwner ⟨10000,by decide⟩) 136 (⟨483259049,707788800,by decide,by decide⟩ : ℚ) (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10000_0_0v (by simp) n10000_0_0t0
private theorem n10000_0_0j1 : SpanFeatureComponent (atomOwner ⟨10000,by decide⟩) 136 (⟨483259049,707788800,by decide,by decide⟩ : ℚ) (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10000_0_0v (by simp) n10000_0_0t1
private theorem n10000_0_0j2 : SpanFeatureComponent (atomOwner ⟨10000,by decide⟩) 136 (⟨483259049,707788800,by decide,by decide⟩ : ℚ) (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10000_0_0v (by simp) n10000_0_0t2
private theorem n10000_0_0j3 : SpanFeatureComponent (atomOwner ⟨10000,by decide⟩) 136 (⟨483259049,707788800,by decide,by decide⟩ : ℚ) (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10000_0_0v (by simp) n10000_0_0t3
private theorem n10000_0_0j5 : SpanFeatureComponent (atomOwner ⟨10000,by decide⟩) 136 (⟨483259049,707788800,by decide,by decide⟩ : ℚ) (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10000_0_0v (by simp) n10000_0_0t5
private theorem n10000_0_0j6 : SpanFeatureComponent (atomOwner ⟨10000,by decide⟩) 136 (⟨483259049,707788800,by decide,by decide⟩ : ℚ) (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10000_0_0v (fun _ => activeSpan136) n10000_0_0t6
private theorem n10000_0_0j7 : SpanFeatureComponent (atomOwner ⟨10000,by decide⟩) 136 (⟨483259049,707788800,by decide,by decide⟩ : ℚ) (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10000_0_0v (by simp) n10000_0_0t7
private theorem n10000_0_0j8 : SpanFeatureComponent (atomOwner ⟨10000,by decide⟩) 136 (⟨483259049,707788800,by decide,by decide⟩ : ℚ) (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10000_0_0v (by simp) n10000_0_0t8
private theorem n10000_0_0j9 : SpanFeatureComponent (atomOwner ⟨10000,by decide⟩) 136 (⟨483259049,707788800,by decide,by decide⟩ : ℚ) (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10000_0_0v (by simp) n10000_0_0t9
private theorem n10000_0_0j4 : SpanFeatureComponent (atomOwner ⟨10000,by decide⟩) 136 (⟨483259049,707788800,by decide,by decide⟩ : ℚ) (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10000_valid endpointValue10001_valid endpointPass10000_4
private theorem n10000_0_0j10 : SpanFeatureComponent (atomOwner ⟨10000,by decide⟩) 136 (⟨483259049,707788800,by decide,by decide⟩ : ℚ) (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10000_valid endpointValue10001_valid endpointPass10000_10
theorem atomReplay10000 : Numerics.SpanFeatureBounds (atomOwner ⟨10000,by decide⟩) (atomSpan ⟨10000,by decide⟩) (atomLeft ⟨10000,by decide⟩) (atomRight ⟨10000,by decide⟩) := by
  have hs : atomSpan ⟨10000,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10000,by decide⟩ = (⟨483259049,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10000,by decide⟩ = (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10000_0_0j0
  · exact n10000_0_0j1
  · exact n10000_0_0j2
  · exact n10000_0_0j3
  · exact n10000_0_0j4
  · exact n10000_0_0j5
  · exact n10000_0_0j6
  · exact n10000_0_0j7
  · exact n10000_0_0j8
  · exact n10000_0_0j9
  · exact n10000_0_0j10
private theorem n10001_0_0j0 : SpanFeatureComponent (atomOwner ⟨10001,by decide⟩) 136 (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) (⟨143191939,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10001_0_0v (by simp) n10001_0_0t0
private theorem n10001_0_0j1 : SpanFeatureComponent (atomOwner ⟨10001,by decide⟩) 136 (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) (⟨143191939,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10001_0_0v (by simp) n10001_0_0t1
private theorem n10001_0_0j2 : SpanFeatureComponent (atomOwner ⟨10001,by decide⟩) 136 (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) (⟨143191939,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10001_0_0v (by simp) n10001_0_0t2
private theorem n10001_0_0j3 : SpanFeatureComponent (atomOwner ⟨10001,by decide⟩) 136 (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) (⟨143191939,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10001_0_0v (by simp) n10001_0_0t3
private theorem n10001_0_0j5 : SpanFeatureComponent (atomOwner ⟨10001,by decide⟩) 136 (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) (⟨143191939,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10001_0_0v (by simp) n10001_0_0t5
private theorem n10001_0_0j6 : SpanFeatureComponent (atomOwner ⟨10001,by decide⟩) 136 (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) (⟨143191939,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10001_0_0v (fun _ => activeSpan136) n10001_0_0t6
private theorem n10001_0_0j7 : SpanFeatureComponent (atomOwner ⟨10001,by decide⟩) 136 (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) (⟨143191939,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10001_0_0v (by simp) n10001_0_0t7
private theorem n10001_0_0j8 : SpanFeatureComponent (atomOwner ⟨10001,by decide⟩) 136 (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) (⟨143191939,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10001_0_0v (by simp) n10001_0_0t8
private theorem n10001_0_0j9 : SpanFeatureComponent (atomOwner ⟨10001,by decide⟩) 136 (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) (⟨143191939,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10001_0_0v (by simp) n10001_0_0t9
private theorem n10001_0_0j4 : SpanFeatureComponent (atomOwner ⟨10001,by decide⟩) 136 (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) (⟨143191939,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10001_valid endpointValue10002_valid endpointPass10001_4
private theorem n10001_0_0j10 : SpanFeatureComponent (atomOwner ⟨10001,by decide⟩) 136 (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) (⟨143191939,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10001_valid endpointValue10002_valid endpointPass10001_10
theorem atomReplay10001 : Numerics.SpanFeatureBounds (atomOwner ⟨10001,by decide⟩) (atomSpan ⟨10001,by decide⟩) (atomLeft ⟨10001,by decide⟩) (atomRight ⟨10001,by decide⟩) := by
  have hs : atomSpan ⟨10001,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10001,by decide⟩ = (⟨30929019067,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10001,by decide⟩ = (⟨143191939,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10001_0_0j0
  · exact n10001_0_0j1
  · exact n10001_0_0j2
  · exact n10001_0_0j3
  · exact n10001_0_0j4
  · exact n10001_0_0j5
  · exact n10001_0_0j6
  · exact n10001_0_0j7
  · exact n10001_0_0j8
  · exact n10001_0_0j9
  · exact n10001_0_0j10
private theorem n10002_0_0j0 : SpanFeatureComponent (atomOwner ⟨10002,by decide⟩) 136 (⟨143191939,209715200,by decide,by decide⟩ : ℚ) (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10002_0_0v (by simp) n10002_0_0t0
private theorem n10002_0_0j1 : SpanFeatureComponent (atomOwner ⟨10002,by decide⟩) 136 (⟨143191939,209715200,by decide,by decide⟩ : ℚ) (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10002_0_0v (by simp) n10002_0_0t1
private theorem n10002_0_0j2 : SpanFeatureComponent (atomOwner ⟨10002,by decide⟩) 136 (⟨143191939,209715200,by decide,by decide⟩ : ℚ) (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10002_0_0v (by simp) n10002_0_0t2
private theorem n10002_0_0j3 : SpanFeatureComponent (atomOwner ⟨10002,by decide⟩) 136 (⟨143191939,209715200,by decide,by decide⟩ : ℚ) (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10002_0_0v (by simp) n10002_0_0t3
private theorem n10002_0_0j5 : SpanFeatureComponent (atomOwner ⟨10002,by decide⟩) 136 (⟨143191939,209715200,by decide,by decide⟩ : ℚ) (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10002_0_0v (by simp) n10002_0_0t5
private theorem n10002_0_0j6 : SpanFeatureComponent (atomOwner ⟨10002,by decide⟩) 136 (⟨143191939,209715200,by decide,by decide⟩ : ℚ) (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10002_0_0v (fun _ => activeSpan136) n10002_0_0t6
private theorem n10002_0_0j7 : SpanFeatureComponent (atomOwner ⟨10002,by decide⟩) 136 (⟨143191939,209715200,by decide,by decide⟩ : ℚ) (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10002_0_0v (by simp) n10002_0_0t7
private theorem n10002_0_0j8 : SpanFeatureComponent (atomOwner ⟨10002,by decide⟩) 136 (⟨143191939,209715200,by decide,by decide⟩ : ℚ) (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10002_0_0v (by simp) n10002_0_0t8
private theorem n10002_0_0j9 : SpanFeatureComponent (atomOwner ⟨10002,by decide⟩) 136 (⟨143191939,209715200,by decide,by decide⟩ : ℚ) (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10002_0_0v (by simp) n10002_0_0t9
private theorem n10002_0_0j4 : SpanFeatureComponent (atomOwner ⟨10002,by decide⟩) 136 (⟨143191939,209715200,by decide,by decide⟩ : ℚ) (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10002_valid endpointValue10003_valid endpointPass10002_4
private theorem n10002_0_0j10 : SpanFeatureComponent (atomOwner ⟨10002,by decide⟩) 136 (⟨143191939,209715200,by decide,by decide⟩ : ℚ) (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10002_valid endpointValue10003_valid endpointPass10002_10
theorem atomReplay10002 : Numerics.SpanFeatureBounds (atomOwner ⟨10002,by decide⟩) (atomSpan ⟨10002,by decide⟩) (atomLeft ⟨10002,by decide⟩) (atomRight ⟨10002,by decide⟩) := by
  have hs : atomSpan ⟨10002,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10002,by decide⟩ = (⟨143191939,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10002,by decide⟩ = (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10002_0_0j0
  · exact n10002_0_0j1
  · exact n10002_0_0j2
  · exact n10002_0_0j3
  · exact n10002_0_0j4
  · exact n10002_0_0j5
  · exact n10002_0_0j6
  · exact n10002_0_0j7
  · exact n10002_0_0j8
  · exact n10002_0_0j9
  · exact n10002_0_0j10
private theorem n10003_0_0j0 : SpanFeatureComponent (atomOwner ⟨10003,by decide⟩) 136 (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) (⟨943919,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10003_0_0v (by simp) n10003_0_0t0
private theorem n10003_0_0j1 : SpanFeatureComponent (atomOwner ⟨10003,by decide⟩) 136 (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) (⟨943919,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10003_0_0v (by simp) n10003_0_0t1
private theorem n10003_0_0j2 : SpanFeatureComponent (atomOwner ⟨10003,by decide⟩) 136 (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) (⟨943919,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10003_0_0v (by simp) n10003_0_0t2
private theorem n10003_0_0j3 : SpanFeatureComponent (atomOwner ⟨10003,by decide⟩) 136 (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) (⟨943919,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10003_0_0v (by simp) n10003_0_0t3
private theorem n10003_0_0j5 : SpanFeatureComponent (atomOwner ⟨10003,by decide⟩) 136 (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) (⟨943919,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10003_0_0v (by simp) n10003_0_0t5
private theorem n10003_0_0j6 : SpanFeatureComponent (atomOwner ⟨10003,by decide⟩) 136 (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) (⟨943919,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10003_0_0v (fun _ => activeSpan136) n10003_0_0t6
private theorem n10003_0_0j7 : SpanFeatureComponent (atomOwner ⟨10003,by decide⟩) 136 (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) (⟨943919,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10003_0_0v (by simp) n10003_0_0t7
private theorem n10003_0_0j8 : SpanFeatureComponent (atomOwner ⟨10003,by decide⟩) 136 (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) (⟨943919,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10003_0_0v (by simp) n10003_0_0t8
private theorem n10003_0_0j9 : SpanFeatureComponent (atomOwner ⟨10003,by decide⟩) 136 (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) (⟨943919,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10003_0_0v (by simp) n10003_0_0t9
private theorem n10003_0_0j4 : SpanFeatureComponent (atomOwner ⟨10003,by decide⟩) 136 (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) (⟨943919,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10003_valid endpointValue10004_valid endpointPass10003_4
private theorem n10003_0_0j10 : SpanFeatureComponent (atomOwner ⟨10003,by decide⟩) 136 (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) (⟨943919,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10003_valid endpointValue10004_valid endpointPass10003_10
theorem atomReplay10003 : Numerics.SpanFeatureBounds (atomOwner ⟨10003,by decide⟩) (atomSpan ⟨10003,by decide⟩) (atomLeft ⟨10003,by decide⟩) (atomRight ⟨10003,by decide⟩) := by
  have hs : atomSpan ⟨10003,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10003,by decide⟩ = (⟨30929898401,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10003,by decide⟩ = (⟨943919,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10003_0_0j0
  · exact n10003_0_0j1
  · exact n10003_0_0j2
  · exact n10003_0_0j3
  · exact n10003_0_0j4
  · exact n10003_0_0j5
  · exact n10003_0_0j6
  · exact n10003_0_0j7
  · exact n10003_0_0j8
  · exact n10003_0_0j9
  · exact n10003_0_0j10
private theorem n10004_0_0j0 : SpanFeatureComponent (atomOwner ⟨10004,by decide⟩) 136 (⟨943919,1382400,by decide,by decide⟩ : ℚ) (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10004_0_0v (by simp) n10004_0_0t0
private theorem n10004_0_0j1 : SpanFeatureComponent (atomOwner ⟨10004,by decide⟩) 136 (⟨943919,1382400,by decide,by decide⟩ : ℚ) (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10004_0_0v (by simp) n10004_0_0t1
private theorem n10004_0_0j2 : SpanFeatureComponent (atomOwner ⟨10004,by decide⟩) 136 (⟨943919,1382400,by decide,by decide⟩ : ℚ) (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10004_0_0v (by simp) n10004_0_0t2
private theorem n10004_0_0j3 : SpanFeatureComponent (atomOwner ⟨10004,by decide⟩) 136 (⟨943919,1382400,by decide,by decide⟩ : ℚ) (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10004_0_0v (by simp) n10004_0_0t3
private theorem n10004_0_0j5 : SpanFeatureComponent (atomOwner ⟨10004,by decide⟩) 136 (⟨943919,1382400,by decide,by decide⟩ : ℚ) (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10004_0_0v (by simp) n10004_0_0t5
private theorem n10004_0_0j6 : SpanFeatureComponent (atomOwner ⟨10004,by decide⟩) 136 (⟨943919,1382400,by decide,by decide⟩ : ℚ) (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10004_0_0v (fun _ => activeSpan136) n10004_0_0t6
private theorem n10004_0_0j7 : SpanFeatureComponent (atomOwner ⟨10004,by decide⟩) 136 (⟨943919,1382400,by decide,by decide⟩ : ℚ) (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10004_0_0v (by simp) n10004_0_0t7
private theorem n10004_0_0j8 : SpanFeatureComponent (atomOwner ⟨10004,by decide⟩) 136 (⟨943919,1382400,by decide,by decide⟩ : ℚ) (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10004_0_0v (by simp) n10004_0_0t8
private theorem n10004_0_0j9 : SpanFeatureComponent (atomOwner ⟨10004,by decide⟩) 136 (⟨943919,1382400,by decide,by decide⟩ : ℚ) (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10004_0_0v (by simp) n10004_0_0t9
private theorem n10004_0_0j4 : SpanFeatureComponent (atomOwner ⟨10004,by decide⟩) 136 (⟨943919,1382400,by decide,by decide⟩ : ℚ) (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10004_valid endpointValue10005_valid endpointPass10004_4
private theorem n10004_0_0j10 : SpanFeatureComponent (atomOwner ⟨10004,by decide⟩) 136 (⟨943919,1382400,by decide,by decide⟩ : ℚ) (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10004_valid endpointValue10005_valid endpointPass10004_10
theorem atomReplay10004 : Numerics.SpanFeatureBounds (atomOwner ⟨10004,by decide⟩) (atomSpan ⟨10004,by decide⟩) (atomLeft ⟨10004,by decide⟩) (atomRight ⟨10004,by decide⟩) := by
  have hs : atomSpan ⟨10004,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10004,by decide⟩ = (⟨943919,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10004,by decide⟩ = (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10004_0_0j0
  · exact n10004_0_0j1
  · exact n10004_0_0j2
  · exact n10004_0_0j3
  · exact n10004_0_0j4
  · exact n10004_0_0j5
  · exact n10004_0_0j6
  · exact n10004_0_0j7
  · exact n10004_0_0j8
  · exact n10004_0_0j9
  · exact n10004_0_0j10
private theorem n10005_0_0j0 : SpanFeatureComponent (atomOwner ⟨10005,by decide⟩) 136 (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10005_0_0v (by simp) n10005_0_0t0
private theorem n10005_0_0j1 : SpanFeatureComponent (atomOwner ⟨10005,by decide⟩) 136 (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10005_0_0v (by simp) n10005_0_0t1
private theorem n10005_0_0j2 : SpanFeatureComponent (atomOwner ⟨10005,by decide⟩) 136 (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10005_0_0v (by simp) n10005_0_0t2
private theorem n10005_0_0j3 : SpanFeatureComponent (atomOwner ⟨10005,by decide⟩) 136 (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10005_0_0v (by simp) n10005_0_0t3
private theorem n10005_0_0j5 : SpanFeatureComponent (atomOwner ⟨10005,by decide⟩) 136 (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10005_0_0v (by simp) n10005_0_0t5
private theorem n10005_0_0j6 : SpanFeatureComponent (atomOwner ⟨10005,by decide⟩) 136 (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10005_0_0v (fun _ => activeSpan136) n10005_0_0t6
private theorem n10005_0_0j7 : SpanFeatureComponent (atomOwner ⟨10005,by decide⟩) 136 (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10005_0_0v (by simp) n10005_0_0t7
private theorem n10005_0_0j8 : SpanFeatureComponent (atomOwner ⟨10005,by decide⟩) 136 (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10005_0_0v (by simp) n10005_0_0t8
private theorem n10005_0_0j9 : SpanFeatureComponent (atomOwner ⟨10005,by decide⟩) 136 (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10005_0_0v (by simp) n10005_0_0t9
private theorem n10005_0_0j4 : SpanFeatureComponent (atomOwner ⟨10005,by decide⟩) 136 (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10005_valid endpointValue10006_valid endpointPass10005_4
private theorem n10005_0_0j10 : SpanFeatureComponent (atomOwner ⟨10005,by decide⟩) 136 (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10005_valid endpointValue10006_valid endpointPass10005_10
theorem atomReplay10005 : Numerics.SpanFeatureBounds (atomOwner ⟨10005,by decide⟩) (atomSpan ⟨10005,by decide⟩) (atomLeft ⟨10005,by decide⟩) (atomRight ⟨10005,by decide⟩) := by
  have hs : atomSpan ⟨10005,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10005,by decide⟩ = (⟨1145584333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10005,by decide⟩ = (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10005_0_0j0
  · exact n10005_0_0j1
  · exact n10005_0_0j2
  · exact n10005_0_0j3
  · exact n10005_0_0j4
  · exact n10005_0_0j5
  · exact n10005_0_0j6
  · exact n10005_0_0j7
  · exact n10005_0_0j8
  · exact n10005_0_0j9
  · exact n10005_0_0j10
private theorem n10006_0_0j0 : SpanFeatureComponent (atomOwner ⟨10006,by decide⟩) 136 (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10006_0_0v (by simp) n10006_0_0t0
private theorem n10006_0_0j1 : SpanFeatureComponent (atomOwner ⟨10006,by decide⟩) 136 (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10006_0_0v (by simp) n10006_0_0t1
private theorem n10006_0_0j2 : SpanFeatureComponent (atomOwner ⟨10006,by decide⟩) 136 (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10006_0_0v (by simp) n10006_0_0t2
private theorem n10006_0_0j3 : SpanFeatureComponent (atomOwner ⟨10006,by decide⟩) 136 (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10006_0_0v (by simp) n10006_0_0t3
private theorem n10006_0_0j5 : SpanFeatureComponent (atomOwner ⟨10006,by decide⟩) 136 (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10006_0_0v (by simp) n10006_0_0t5
private theorem n10006_0_0j6 : SpanFeatureComponent (atomOwner ⟨10006,by decide⟩) 136 (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10006_0_0v (fun _ => activeSpan136) n10006_0_0t6
private theorem n10006_0_0j7 : SpanFeatureComponent (atomOwner ⟨10006,by decide⟩) 136 (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10006_0_0v (by simp) n10006_0_0t7
private theorem n10006_0_0j8 : SpanFeatureComponent (atomOwner ⟨10006,by decide⟩) 136 (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10006_0_0v (by simp) n10006_0_0t8
private theorem n10006_0_0j9 : SpanFeatureComponent (atomOwner ⟨10006,by decide⟩) 136 (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10006_0_0v (by simp) n10006_0_0t9
private theorem n10006_0_0j4 : SpanFeatureComponent (atomOwner ⟨10006,by decide⟩) 136 (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10006_valid endpointValue10007_valid endpointPass10006_4
private theorem n10006_0_0j10 : SpanFeatureComponent (atomOwner ⟨10006,by decide⟩) 136 (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10006_valid endpointValue10007_valid endpointPass10006_10
theorem atomReplay10006 : Numerics.SpanFeatureBounds (atomOwner ⟨10006,by decide⟩) (atomSpan ⟨10006,by decide⟩) (atomLeft ⟨10006,by decide⟩) (atomRight ⟨10006,by decide⟩) := by
  have hs : atomSpan ⟨10006,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10006,by decide⟩ = (⟨3866401999,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10006,by decide⟩ = (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10006_0_0j0
  · exact n10006_0_0j1
  · exact n10006_0_0j2
  · exact n10006_0_0j3
  · exact n10006_0_0j4
  · exact n10006_0_0j5
  · exact n10006_0_0j6
  · exact n10006_0_0j7
  · exact n10006_0_0j8
  · exact n10006_0_0j9
  · exact n10006_0_0j10
private theorem n10007_0_0j0 : SpanFeatureComponent (atomOwner ⟨10007,by decide⟩) 136 (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) (⟨17900517,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10007_0_0v (by simp) n10007_0_0t0
private theorem n10007_0_0j1 : SpanFeatureComponent (atomOwner ⟨10007,by decide⟩) 136 (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) (⟨17900517,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10007_0_0v (by simp) n10007_0_0t1
private theorem n10007_0_0j2 : SpanFeatureComponent (atomOwner ⟨10007,by decide⟩) 136 (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) (⟨17900517,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10007_0_0v (by simp) n10007_0_0t2
private theorem n10007_0_0j3 : SpanFeatureComponent (atomOwner ⟨10007,by decide⟩) 136 (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) (⟨17900517,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10007_0_0v (by simp) n10007_0_0t3
private theorem n10007_0_0j5 : SpanFeatureComponent (atomOwner ⟨10007,by decide⟩) 136 (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) (⟨17900517,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10007_0_0v (by simp) n10007_0_0t5
private theorem n10007_0_0j6 : SpanFeatureComponent (atomOwner ⟨10007,by decide⟩) 136 (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) (⟨17900517,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10007_0_0v (fun _ => activeSpan136) n10007_0_0t6
private theorem n10007_0_0j7 : SpanFeatureComponent (atomOwner ⟨10007,by decide⟩) 136 (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) (⟨17900517,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10007_0_0v (by simp) n10007_0_0t7
private theorem n10007_0_0j8 : SpanFeatureComponent (atomOwner ⟨10007,by decide⟩) 136 (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) (⟨17900517,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10007_0_0v (by simp) n10007_0_0t8
private theorem n10007_0_0j9 : SpanFeatureComponent (atomOwner ⟨10007,by decide⟩) 136 (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) (⟨17900517,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10007_0_0v (by simp) n10007_0_0t9
private theorem n10007_0_0j4 : SpanFeatureComponent (atomOwner ⟨10007,by decide⟩) 136 (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) (⟨17900517,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10007_valid endpointValue10008_valid endpointPass10007_4
private theorem n10007_0_0j10 : SpanFeatureComponent (atomOwner ⟨10007,by decide⟩) 136 (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) (⟨17900517,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10007_valid endpointValue10008_valid endpointPass10007_10
theorem atomReplay10007 : Numerics.SpanFeatureBounds (atomOwner ⟨10007,by decide⟩) (atomSpan ⟨10007,by decide⟩) (atomLeft ⟨10007,by decide⟩) (atomRight ⟨10007,by decide⟩) := by
  have hs : atomSpan ⟨10007,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10007,by decide⟩ = (⟨30931654789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10007,by decide⟩ = (⟨17900517,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10007_0_0j0
  · exact n10007_0_0j1
  · exact n10007_0_0j2
  · exact n10007_0_0j3
  · exact n10007_0_0j4
  · exact n10007_0_0j5
  · exact n10007_0_0j6
  · exact n10007_0_0j7
  · exact n10007_0_0j8
  · exact n10007_0_0j9
  · exact n10007_0_0j10
private theorem n10008_0_0j0 : SpanFeatureComponent (atomOwner ⟨10008,by decide⟩) 136 (⟨17900517,26214400,by decide,by decide⟩ : ℚ) (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10008_0_0v (by simp) n10008_0_0t0
private theorem n10008_0_0j1 : SpanFeatureComponent (atomOwner ⟨10008,by decide⟩) 136 (⟨17900517,26214400,by decide,by decide⟩ : ℚ) (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10008_0_0v (by simp) n10008_0_0t1
private theorem n10008_0_0j2 : SpanFeatureComponent (atomOwner ⟨10008,by decide⟩) 136 (⟨17900517,26214400,by decide,by decide⟩ : ℚ) (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10008_0_0v (by simp) n10008_0_0t2
private theorem n10008_0_0j3 : SpanFeatureComponent (atomOwner ⟨10008,by decide⟩) 136 (⟨17900517,26214400,by decide,by decide⟩ : ℚ) (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10008_0_0v (by simp) n10008_0_0t3
private theorem n10008_0_0j5 : SpanFeatureComponent (atomOwner ⟨10008,by decide⟩) 136 (⟨17900517,26214400,by decide,by decide⟩ : ℚ) (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10008_0_0v (by simp) n10008_0_0t5
private theorem n10008_0_0j6 : SpanFeatureComponent (atomOwner ⟨10008,by decide⟩) 136 (⟨17900517,26214400,by decide,by decide⟩ : ℚ) (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10008_0_0v (fun _ => activeSpan136) n10008_0_0t6
private theorem n10008_0_0j7 : SpanFeatureComponent (atomOwner ⟨10008,by decide⟩) 136 (⟨17900517,26214400,by decide,by decide⟩ : ℚ) (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10008_0_0v (by simp) n10008_0_0t7
private theorem n10008_0_0j8 : SpanFeatureComponent (atomOwner ⟨10008,by decide⟩) 136 (⟨17900517,26214400,by decide,by decide⟩ : ℚ) (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10008_0_0v (by simp) n10008_0_0t8
private theorem n10008_0_0j9 : SpanFeatureComponent (atomOwner ⟨10008,by decide⟩) 136 (⟨17900517,26214400,by decide,by decide⟩ : ℚ) (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10008_0_0v (by simp) n10008_0_0t9
private theorem n10008_0_0j4 : SpanFeatureComponent (atomOwner ⟨10008,by decide⟩) 136 (⟨17900517,26214400,by decide,by decide⟩ : ℚ) (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10008_valid endpointValue10009_valid endpointPass10008_4
private theorem n10008_0_0j10 : SpanFeatureComponent (atomOwner ⟨10008,by decide⟩) 136 (⟨17900517,26214400,by decide,by decide⟩ : ℚ) (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10008_valid endpointValue10009_valid endpointPass10008_10
theorem atomReplay10008 : Numerics.SpanFeatureBounds (atomOwner ⟨10008,by decide⟩) (atomSpan ⟨10008,by decide⟩) (atomLeft ⟨10008,by decide⟩) (atomRight ⟨10008,by decide⟩) := by
  have hs : atomSpan ⟨10008,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10008,by decide⟩ = (⟨17900517,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10008,by decide⟩ = (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10008_0_0j0
  · exact n10008_0_0j1
  · exact n10008_0_0j2
  · exact n10008_0_0j3
  · exact n10008_0_0j4
  · exact n10008_0_0j5
  · exact n10008_0_0j6
  · exact n10008_0_0j7
  · exact n10008_0_0j8
  · exact n10008_0_0j9
  · exact n10008_0_0j10
private theorem n10009_0_0j0 : SpanFeatureComponent (atomOwner ⟨10009,by decide⟩) 136 (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10009_0_0v (by simp) n10009_0_0t0
private theorem n10009_0_0j1 : SpanFeatureComponent (atomOwner ⟨10009,by decide⟩) 136 (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10009_0_0v (by simp) n10009_0_0t1
private theorem n10009_0_0j2 : SpanFeatureComponent (atomOwner ⟨10009,by decide⟩) 136 (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10009_0_0v (by simp) n10009_0_0t2
private theorem n10009_0_0j3 : SpanFeatureComponent (atomOwner ⟨10009,by decide⟩) 136 (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10009_0_0v (by simp) n10009_0_0t3
private theorem n10009_0_0j5 : SpanFeatureComponent (atomOwner ⟨10009,by decide⟩) 136 (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10009_0_0v (by simp) n10009_0_0t5
private theorem n10009_0_0j6 : SpanFeatureComponent (atomOwner ⟨10009,by decide⟩) 136 (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10009_0_0v (fun _ => activeSpan136) n10009_0_0t6
private theorem n10009_0_0j7 : SpanFeatureComponent (atomOwner ⟨10009,by decide⟩) 136 (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10009_0_0v (by simp) n10009_0_0t7
private theorem n10009_0_0j8 : SpanFeatureComponent (atomOwner ⟨10009,by decide⟩) 136 (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10009_0_0v (by simp) n10009_0_0t8
private theorem n10009_0_0j9 : SpanFeatureComponent (atomOwner ⟨10009,by decide⟩) 136 (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10009_0_0v (by simp) n10009_0_0t9
private theorem n10009_0_0j4 : SpanFeatureComponent (atomOwner ⟨10009,by decide⟩) 136 (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10009_valid endpointValue10010_valid endpointPass10009_4
private theorem n10009_0_0j10 : SpanFeatureComponent (atomOwner ⟨10009,by decide⟩) 136 (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10009_valid endpointValue10010_valid endpointPass10009_10
theorem atomReplay10009 : Numerics.SpanFeatureBounds (atomOwner ⟨10009,by decide⟩) (atomSpan ⟨10009,by decide⟩) (atomLeft ⟨10009,by decide⟩) (atomRight ⟨10009,by decide⟩) := by
  have hs : atomSpan ⟨10009,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10009,by decide⟩ = (⟨30932531747,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10009,by decide⟩ = (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10009_0_0j0
  · exact n10009_0_0j1
  · exact n10009_0_0j2
  · exact n10009_0_0j3
  · exact n10009_0_0j4
  · exact n10009_0_0j5
  · exact n10009_0_0j6
  · exact n10009_0_0j7
  · exact n10009_0_0j8
  · exact n10009_0_0j9
  · exact n10009_0_0j10
private theorem n10010_0_0j0 : SpanFeatureComponent (atomOwner ⟨10010,by decide⟩) 136 (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10010_0_0v (by simp) n10010_0_0t0
private theorem n10010_0_0j1 : SpanFeatureComponent (atomOwner ⟨10010,by decide⟩) 136 (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10010_0_0v (by simp) n10010_0_0t1
private theorem n10010_0_0j2 : SpanFeatureComponent (atomOwner ⟨10010,by decide⟩) 136 (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10010_0_0v (by simp) n10010_0_0t2
private theorem n10010_0_0j3 : SpanFeatureComponent (atomOwner ⟨10010,by decide⟩) 136 (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10010_0_0v (by simp) n10010_0_0t3
private theorem n10010_0_0j5 : SpanFeatureComponent (atomOwner ⟨10010,by decide⟩) 136 (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10010_0_0v (by simp) n10010_0_0t5
private theorem n10010_0_0j6 : SpanFeatureComponent (atomOwner ⟨10010,by decide⟩) 136 (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10010_0_0v (fun _ => activeSpan136) n10010_0_0t6
private theorem n10010_0_0j7 : SpanFeatureComponent (atomOwner ⟨10010,by decide⟩) 136 (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10010_0_0v (by simp) n10010_0_0t7
private theorem n10010_0_0j8 : SpanFeatureComponent (atomOwner ⟨10010,by decide⟩) 136 (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10010_0_0v (by simp) n10010_0_0t8
private theorem n10010_0_0j9 : SpanFeatureComponent (atomOwner ⟨10010,by decide⟩) 136 (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10010_0_0v (by simp) n10010_0_0t9
private theorem n10010_0_0j4 : SpanFeatureComponent (atomOwner ⟨10010,by decide⟩) 136 (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10010_valid endpointValue10011_valid endpointPass10010_4
private theorem n10010_0_0j10 : SpanFeatureComponent (atomOwner ⟨10010,by decide⟩) 136 (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10010_valid endpointValue10011_valid endpointPass10010_10
theorem atomReplay10010 : Numerics.SpanFeatureBounds (atomOwner ⟨10010,by decide⟩) (atomSpan ⟨10010,by decide⟩) (atomLeft ⟨10010,by decide⟩) (atomRight ⟨10010,by decide⟩) := by
  have hs : atomSpan ⟨10010,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10010,by decide⟩ = (⟨3866621237,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10010,by decide⟩ = (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10010_0_0j0
  · exact n10010_0_0j1
  · exact n10010_0_0j2
  · exact n10010_0_0j3
  · exact n10010_0_0j4
  · exact n10010_0_0j5
  · exact n10010_0_0j6
  · exact n10010_0_0j7
  · exact n10010_0_0j8
  · exact n10010_0_0j9
  · exact n10010_0_0j10
private theorem n10011_0_0j0 : SpanFeatureComponent (atomOwner ⟨10011,by decide⟩) 136 (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) (⟨60417667,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10011_0_0v (by simp) n10011_0_0t0
private theorem n10011_0_0j1 : SpanFeatureComponent (atomOwner ⟨10011,by decide⟩) 136 (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) (⟨60417667,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10011_0_0v (by simp) n10011_0_0t1
private theorem n10011_0_0j2 : SpanFeatureComponent (atomOwner ⟨10011,by decide⟩) 136 (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) (⟨60417667,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10011_0_0v (by simp) n10011_0_0t2
private theorem n10011_0_0j3 : SpanFeatureComponent (atomOwner ⟨10011,by decide⟩) 136 (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) (⟨60417667,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10011_0_0v (by simp) n10011_0_0t3
private theorem n10011_0_0j5 : SpanFeatureComponent (atomOwner ⟨10011,by decide⟩) 136 (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) (⟨60417667,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10011_0_0v (by simp) n10011_0_0t5
private theorem n10011_0_0j6 : SpanFeatureComponent (atomOwner ⟨10011,by decide⟩) 136 (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) (⟨60417667,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10011_0_0v (fun _ => activeSpan136) n10011_0_0t6
private theorem n10011_0_0j7 : SpanFeatureComponent (atomOwner ⟨10011,by decide⟩) 136 (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) (⟨60417667,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10011_0_0v (by simp) n10011_0_0t7
private theorem n10011_0_0j8 : SpanFeatureComponent (atomOwner ⟨10011,by decide⟩) 136 (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) (⟨60417667,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10011_0_0v (by simp) n10011_0_0t8
private theorem n10011_0_0j9 : SpanFeatureComponent (atomOwner ⟨10011,by decide⟩) 136 (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) (⟨60417667,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10011_0_0v (by simp) n10011_0_0t9
private theorem n10011_0_0j4 : SpanFeatureComponent (atomOwner ⟨10011,by decide⟩) 136 (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) (⟨60417667,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10011_valid endpointValue10012_valid endpointPass10011_4
private theorem n10011_0_0j10 : SpanFeatureComponent (atomOwner ⟨10011,by decide⟩) 136 (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) (⟨60417667,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10011_valid endpointValue10012_valid endpointPass10011_10
theorem atomReplay10011 : Numerics.SpanFeatureBounds (atomOwner ⟨10011,by decide⟩) (atomSpan ⟨10011,by decide⟩) (atomLeft ⟨10011,by decide⟩) (atomRight ⟨10011,by decide⟩) := by
  have hs : atomSpan ⟨10011,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10011,by decide⟩ = (⟨1145681771,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10011,by decide⟩ = (⟨60417667,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10011_0_0j0
  · exact n10011_0_0j1
  · exact n10011_0_0j2
  · exact n10011_0_0j3
  · exact n10011_0_0j4
  · exact n10011_0_0j5
  · exact n10011_0_0j6
  · exact n10011_0_0j7
  · exact n10011_0_0j8
  · exact n10011_0_0j9
  · exact n10011_0_0j10
private theorem n10012_0_0j0 : SpanFeatureComponent (atomOwner ⟨10012,by decide⟩) 136 (⟨60417667,88473600,by decide,by decide⟩ : ℚ) (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10012_0_0v (by simp) n10012_0_0t0
private theorem n10012_0_0j1 : SpanFeatureComponent (atomOwner ⟨10012,by decide⟩) 136 (⟨60417667,88473600,by decide,by decide⟩ : ℚ) (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10012_0_0v (by simp) n10012_0_0t1
private theorem n10012_0_0j2 : SpanFeatureComponent (atomOwner ⟨10012,by decide⟩) 136 (⟨60417667,88473600,by decide,by decide⟩ : ℚ) (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10012_0_0v (by simp) n10012_0_0t2
private theorem n10012_0_0j3 : SpanFeatureComponent (atomOwner ⟨10012,by decide⟩) 136 (⟨60417667,88473600,by decide,by decide⟩ : ℚ) (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10012_0_0v (by simp) n10012_0_0t3
private theorem n10012_0_0j5 : SpanFeatureComponent (atomOwner ⟨10012,by decide⟩) 136 (⟨60417667,88473600,by decide,by decide⟩ : ℚ) (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10012_0_0v (by simp) n10012_0_0t5
private theorem n10012_0_0j6 : SpanFeatureComponent (atomOwner ⟨10012,by decide⟩) 136 (⟨60417667,88473600,by decide,by decide⟩ : ℚ) (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10012_0_0v (fun _ => activeSpan136) n10012_0_0t6
private theorem n10012_0_0j7 : SpanFeatureComponent (atomOwner ⟨10012,by decide⟩) 136 (⟨60417667,88473600,by decide,by decide⟩ : ℚ) (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10012_0_0v (by simp) n10012_0_0t7
private theorem n10012_0_0j8 : SpanFeatureComponent (atomOwner ⟨10012,by decide⟩) 136 (⟨60417667,88473600,by decide,by decide⟩ : ℚ) (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10012_0_0v (by simp) n10012_0_0t8
private theorem n10012_0_0j9 : SpanFeatureComponent (atomOwner ⟨10012,by decide⟩) 136 (⟨60417667,88473600,by decide,by decide⟩ : ℚ) (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10012_0_0v (by simp) n10012_0_0t9
private theorem n10012_0_0j4 : SpanFeatureComponent (atomOwner ⟨10012,by decide⟩) 136 (⟨60417667,88473600,by decide,by decide⟩ : ℚ) (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10012_valid endpointValue10013_valid endpointPass10012_4
private theorem n10012_0_0j10 : SpanFeatureComponent (atomOwner ⟨10012,by decide⟩) 136 (⟨60417667,88473600,by decide,by decide⟩ : ℚ) (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10012_valid endpointValue10013_valid endpointPass10012_10
theorem atomReplay10012 : Numerics.SpanFeatureBounds (atomOwner ⟨10012,by decide⟩) (atomSpan ⟨10012,by decide⟩) (atomLeft ⟨10012,by decide⟩) (atomRight ⟨10012,by decide⟩) := by
  have hs : atomSpan ⟨10012,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10012,by decide⟩ = (⟨60417667,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10012,by decide⟩ = (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10012_0_0j0
  · exact n10012_0_0j1
  · exact n10012_0_0j2
  · exact n10012_0_0j3
  · exact n10012_0_0j4
  · exact n10012_0_0j5
  · exact n10012_0_0j6
  · exact n10012_0_0j7
  · exact n10012_0_0j8
  · exact n10012_0_0j9
  · exact n10012_0_0j10
private theorem n10013_0_0j0 : SpanFeatureComponent (atomOwner ⟨10013,by decide⟩) 136 (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) (⟨143216297,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10013_0_0v (by simp) n10013_0_0t0
private theorem n10013_0_0j1 : SpanFeatureComponent (atomOwner ⟨10013,by decide⟩) 136 (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) (⟨143216297,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10013_0_0v (by simp) n10013_0_0t1
private theorem n10013_0_0j2 : SpanFeatureComponent (atomOwner ⟨10013,by decide⟩) 136 (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) (⟨143216297,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10013_0_0v (by simp) n10013_0_0t2
private theorem n10013_0_0j3 : SpanFeatureComponent (atomOwner ⟨10013,by decide⟩) 136 (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) (⟨143216297,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10013_0_0v (by simp) n10013_0_0t3
private theorem n10013_0_0j5 : SpanFeatureComponent (atomOwner ⟨10013,by decide⟩) 136 (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) (⟨143216297,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10013_0_0v (by simp) n10013_0_0t5
private theorem n10013_0_0j6 : SpanFeatureComponent (atomOwner ⟨10013,by decide⟩) 136 (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) (⟨143216297,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10013_0_0v (fun _ => activeSpan136) n10013_0_0t6
private theorem n10013_0_0j7 : SpanFeatureComponent (atomOwner ⟨10013,by decide⟩) 136 (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) (⟨143216297,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10013_0_0v (by simp) n10013_0_0t7
private theorem n10013_0_0j8 : SpanFeatureComponent (atomOwner ⟨10013,by decide⟩) 136 (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) (⟨143216297,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10013_0_0v (by simp) n10013_0_0t8
private theorem n10013_0_0j9 : SpanFeatureComponent (atomOwner ⟨10013,by decide⟩) 136 (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) (⟨143216297,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10013_0_0v (by simp) n10013_0_0t9
private theorem n10013_0_0j4 : SpanFeatureComponent (atomOwner ⟨10013,by decide⟩) 136 (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) (⟨143216297,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10013_valid endpointValue10014_valid endpointPass10013_4
private theorem n10013_0_0j10 : SpanFeatureComponent (atomOwner ⟨10013,by decide⟩) 136 (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) (⟨143216297,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10013_valid endpointValue10014_valid endpointPass10013_10
theorem atomReplay10013 : Numerics.SpanFeatureBounds (atomOwner ⟨10013,by decide⟩) (atomSpan ⟨10013,by decide⟩) (atomLeft ⟨10013,by decide⟩) (atomRight ⟨10013,by decide⟩) := by
  have hs : atomSpan ⟨10013,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10013,by decide⟩ = (⟨30934282951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10013,by decide⟩ = (⟨143216297,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10013_0_0j0
  · exact n10013_0_0j1
  · exact n10013_0_0j2
  · exact n10013_0_0j3
  · exact n10013_0_0j4
  · exact n10013_0_0j5
  · exact n10013_0_0j6
  · exact n10013_0_0j7
  · exact n10013_0_0j8
  · exact n10013_0_0j9
  · exact n10013_0_0j10
private theorem n10014_0_0j0 : SpanFeatureComponent (atomOwner ⟨10014,by decide⟩) 136 (⟨143216297,209715200,by decide,by decide⟩ : ℚ) (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10014_0_0v (by simp) n10014_0_0t0
private theorem n10014_0_0j1 : SpanFeatureComponent (atomOwner ⟨10014,by decide⟩) 136 (⟨143216297,209715200,by decide,by decide⟩ : ℚ) (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10014_0_0v (by simp) n10014_0_0t1
private theorem n10014_0_0j2 : SpanFeatureComponent (atomOwner ⟨10014,by decide⟩) 136 (⟨143216297,209715200,by decide,by decide⟩ : ℚ) (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10014_0_0v (by simp) n10014_0_0t2
private theorem n10014_0_0j3 : SpanFeatureComponent (atomOwner ⟨10014,by decide⟩) 136 (⟨143216297,209715200,by decide,by decide⟩ : ℚ) (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10014_0_0v (by simp) n10014_0_0t3
private theorem n10014_0_0j5 : SpanFeatureComponent (atomOwner ⟨10014,by decide⟩) 136 (⟨143216297,209715200,by decide,by decide⟩ : ℚ) (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10014_0_0v (by simp) n10014_0_0t5
private theorem n10014_0_0j6 : SpanFeatureComponent (atomOwner ⟨10014,by decide⟩) 136 (⟨143216297,209715200,by decide,by decide⟩ : ℚ) (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10014_0_0v (fun _ => activeSpan136) n10014_0_0t6
private theorem n10014_0_0j7 : SpanFeatureComponent (atomOwner ⟨10014,by decide⟩) 136 (⟨143216297,209715200,by decide,by decide⟩ : ℚ) (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10014_0_0v (by simp) n10014_0_0t7
private theorem n10014_0_0j8 : SpanFeatureComponent (atomOwner ⟨10014,by decide⟩) 136 (⟨143216297,209715200,by decide,by decide⟩ : ℚ) (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10014_0_0v (by simp) n10014_0_0t8
private theorem n10014_0_0j9 : SpanFeatureComponent (atomOwner ⟨10014,by decide⟩) 136 (⟨143216297,209715200,by decide,by decide⟩ : ℚ) (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10014_0_0v (by simp) n10014_0_0t9
private theorem n10014_0_0j4 : SpanFeatureComponent (atomOwner ⟨10014,by decide⟩) 136 (⟨143216297,209715200,by decide,by decide⟩ : ℚ) (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10014_valid endpointValue10015_valid endpointPass10014_4
private theorem n10014_0_0j10 : SpanFeatureComponent (atomOwner ⟨10014,by decide⟩) 136 (⟨143216297,209715200,by decide,by decide⟩ : ℚ) (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10014_valid endpointValue10015_valid endpointPass10014_10
theorem atomReplay10014 : Numerics.SpanFeatureBounds (atomOwner ⟨10014,by decide⟩) (atomSpan ⟨10014,by decide⟩) (atomLeft ⟨10014,by decide⟩) (atomRight ⟨10014,by decide⟩) := by
  have hs : atomSpan ⟨10014,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10014,by decide⟩ = (⟨143216297,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10014,by decide⟩ = (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10014_0_0j0
  · exact n10014_0_0j1
  · exact n10014_0_0j2
  · exact n10014_0_0j3
  · exact n10014_0_0j4
  · exact n10014_0_0j5
  · exact n10014_0_0j6
  · exact n10014_0_0j7
  · exact n10014_0_0j8
  · exact n10014_0_0j9
  · exact n10014_0_0j10
private theorem n10015_0_0j0 : SpanFeatureComponent (atomOwner ⟨10015,by decide⟩) 136 (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) (⟨483368653,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10015_0_0v (by simp) n10015_0_0t0
private theorem n10015_0_0j1 : SpanFeatureComponent (atomOwner ⟨10015,by decide⟩) 136 (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) (⟨483368653,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10015_0_0v (by simp) n10015_0_0t1
private theorem n10015_0_0j2 : SpanFeatureComponent (atomOwner ⟨10015,by decide⟩) 136 (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) (⟨483368653,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10015_0_0v (by simp) n10015_0_0t2
private theorem n10015_0_0j3 : SpanFeatureComponent (atomOwner ⟨10015,by decide⟩) 136 (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) (⟨483368653,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10015_0_0v (by simp) n10015_0_0t3
private theorem n10015_0_0j5 : SpanFeatureComponent (atomOwner ⟨10015,by decide⟩) 136 (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) (⟨483368653,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10015_0_0v (by simp) n10015_0_0t5
private theorem n10015_0_0j6 : SpanFeatureComponent (atomOwner ⟨10015,by decide⟩) 136 (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) (⟨483368653,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10015_0_0v (fun _ => activeSpan136) n10015_0_0t6
private theorem n10015_0_0j7 : SpanFeatureComponent (atomOwner ⟨10015,by decide⟩) 136 (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) (⟨483368653,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10015_0_0v (by simp) n10015_0_0t7
private theorem n10015_0_0j8 : SpanFeatureComponent (atomOwner ⟨10015,by decide⟩) 136 (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) (⟨483368653,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10015_0_0v (by simp) n10015_0_0t8
private theorem n10015_0_0j9 : SpanFeatureComponent (atomOwner ⟨10015,by decide⟩) 136 (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) (⟨483368653,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10015_0_0v (by simp) n10015_0_0t9
private theorem n10015_0_0j4 : SpanFeatureComponent (atomOwner ⟨10015,by decide⟩) 136 (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) (⟨483368653,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10015_valid endpointValue10016_valid endpointPass10015_4
private theorem n10015_0_0j10 : SpanFeatureComponent (atomOwner ⟨10015,by decide⟩) 136 (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) (⟨483368653,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10015_valid endpointValue10016_valid endpointPass10015_10
theorem atomReplay10015 : Numerics.SpanFeatureBounds (atomOwner ⟨10015,by decide⟩) (atomSpan ⟨10015,by decide⟩) (atomLeft ⟨10015,by decide⟩) (atomRight ⟨10015,by decide⟩) := by
  have hs : atomSpan ⟨10015,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10015,by decide⟩ = (⟨30935157101,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10015,by decide⟩ = (⟨483368653,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10015_0_0j0
  · exact n10015_0_0j1
  · exact n10015_0_0j2
  · exact n10015_0_0j3
  · exact n10015_0_0j4
  · exact n10015_0_0j5
  · exact n10015_0_0j6
  · exact n10015_0_0j7
  · exact n10015_0_0j8
  · exact n10015_0_0j9
  · exact n10015_0_0j10

theorem replayPart312 : CoversIndices AtomReplayed 9984 10016 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9984 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9984
  · intro h
    exact atomReplay9985
  · intro h
    exact atomReplay9986
  · intro h
    exact atomReplay9987
  · intro h
    exact atomReplay9988
  · intro h
    exact atomReplay9989
  · intro h
    exact atomReplay9990
  · intro h
    exact atomReplay9991
  · intro h
    exact atomReplay9992
  · intro h
    exact atomReplay9993
  · intro h
    exact atomReplay9994
  · intro h
    exact atomReplay9995
  · intro h
    exact atomReplay9996
  · intro h
    exact atomReplay9997
  · intro h
    exact atomReplay9998
  · intro h
    exact atomReplay9999
  · intro h
    exact atomReplay10000
  · intro h
    exact atomReplay10001
  · intro h
    exact atomReplay10002
  · intro h
    exact atomReplay10003
  · intro h
    exact atomReplay10004
  · intro h
    exact atomReplay10005
  · intro h
    exact atomReplay10006
  · intro h
    exact atomReplay10007
  · intro h
    exact atomReplay10008
  · intro h
    exact atomReplay10009
  · intro h
    exact atomReplay10010
  · intro h
    exact atomReplay10011
  · intro h
    exact atomReplay10012
  · intro h
    exact atomReplay10013
  · intro h
    exact atomReplay10014
  · intro h
    exact atomReplay10015
end Frankl.CertificateFeature
