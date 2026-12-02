import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part170
import Frankl.CertificateFeatureReplay.Part168
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5440_0_0j0 : SpanFeatureComponent (atomOwner ⟨5440,by decide⟩) 128 (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5440_0_0v (by simp) n5440_0_0t0
private theorem n5440_0_0j1 : SpanFeatureComponent (atomOwner ⟨5440,by decide⟩) 128 (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5440_0_0v (by simp) n5440_0_0t1
private theorem n5440_0_0j2 : SpanFeatureComponent (atomOwner ⟨5440,by decide⟩) 128 (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5440_0_0v (by simp) n5440_0_0t2
private theorem n5440_0_0j3 : SpanFeatureComponent (atomOwner ⟨5440,by decide⟩) 128 (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5440_0_0v (by simp) n5440_0_0t3
private theorem n5440_0_0j5 : SpanFeatureComponent (atomOwner ⟨5440,by decide⟩) 128 (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5440_0_0v (by simp) n5440_0_0t5
private theorem n5440_0_0j6 : SpanFeatureComponent (atomOwner ⟨5440,by decide⟩) 128 (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5440_0_0v (fun _ => activeSpan128) n5440_0_0t6
private theorem n5440_0_0j7 : SpanFeatureComponent (atomOwner ⟨5440,by decide⟩) 128 (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5440_0_0v (by simp) n5440_0_0t7
private theorem n5440_0_0j8 : SpanFeatureComponent (atomOwner ⟨5440,by decide⟩) 128 (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5440_0_0v (by simp) n5440_0_0t8
private theorem n5440_0_0j9 : SpanFeatureComponent (atomOwner ⟨5440,by decide⟩) 128 (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5440_0_0v (by simp) n5440_0_0t9
private theorem n5440_0_0j4 : SpanFeatureComponent (atomOwner ⟨5440,by decide⟩) 128 (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5440_valid endpointValue5441_valid endpointPass5440_4
private theorem n5440_0_0j10 : SpanFeatureComponent (atomOwner ⟨5440,by decide⟩) 128 (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5440_valid endpointValue5441_valid endpointPass5440_10
theorem atomReplay5440 : Numerics.SpanFeatureBounds (atomOwner ⟨5440,by decide⟩) (atomSpan ⟨5440,by decide⟩) (atomLeft ⟨5440,by decide⟩) (atomRight ⟨5440,by decide⟩) := by
  have hs : atomSpan ⟨5440,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5440,by decide⟩ = (⟨1081443957,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5440,by decide⟩ = (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5440_0_0j0
  · exact n5440_0_0j1
  · exact n5440_0_0j2
  · exact n5440_0_0j3
  · exact n5440_0_0j4
  · exact n5440_0_0j5
  · exact n5440_0_0j6
  · exact n5440_0_0j7
  · exact n5440_0_0j8
  · exact n5440_0_0j9
  · exact n5440_0_0j10
private theorem n5441_0_0j0 : SpanFeatureComponent (atomOwner ⟨5441,by decide⟩) 128 (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5441_0_0v (by simp) n5441_0_0t0
private theorem n5441_0_0j1 : SpanFeatureComponent (atomOwner ⟨5441,by decide⟩) 128 (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5441_0_0v (by simp) n5441_0_0t1
private theorem n5441_0_0j2 : SpanFeatureComponent (atomOwner ⟨5441,by decide⟩) 128 (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5441_0_0v (by simp) n5441_0_0t2
private theorem n5441_0_0j3 : SpanFeatureComponent (atomOwner ⟨5441,by decide⟩) 128 (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5441_0_0v (by simp) n5441_0_0t3
private theorem n5441_0_0j5 : SpanFeatureComponent (atomOwner ⟨5441,by decide⟩) 128 (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5441_0_0v (by simp) n5441_0_0t5
private theorem n5441_0_0j6 : SpanFeatureComponent (atomOwner ⟨5441,by decide⟩) 128 (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5441_0_0v (fun _ => activeSpan128) n5441_0_0t6
private theorem n5441_0_0j7 : SpanFeatureComponent (atomOwner ⟨5441,by decide⟩) 128 (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5441_0_0v (by simp) n5441_0_0t7
private theorem n5441_0_0j8 : SpanFeatureComponent (atomOwner ⟨5441,by decide⟩) 128 (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5441_0_0v (by simp) n5441_0_0t8
private theorem n5441_0_0j9 : SpanFeatureComponent (atomOwner ⟨5441,by decide⟩) 128 (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5441_0_0v (by simp) n5441_0_0t9
private theorem n5441_0_0j4 : SpanFeatureComponent (atomOwner ⟨5441,by decide⟩) 128 (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5441_valid endpointValue5442_valid endpointPass5441_4
private theorem n5441_0_0j10 : SpanFeatureComponent (atomOwner ⟨5441,by decide⟩) 128 (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5441_valid endpointValue5442_valid endpointPass5441_10
theorem atomReplay5441 : Numerics.SpanFeatureBounds (atomOwner ⟨5441,by decide⟩) (atomSpan ⟨5441,by decide⟩) (atomLeft ⟨5441,by decide⟩) (atomRight ⟨5441,by decide⟩) := by
  have hs : atomSpan ⟨5441,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5441,by decide⟩ = (⟨3649905307,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5441,by decide⟩ = (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5441_0_0j0
  · exact n5441_0_0j1
  · exact n5441_0_0j2
  · exact n5441_0_0j3
  · exact n5441_0_0j4
  · exact n5441_0_0j5
  · exact n5441_0_0j6
  · exact n5441_0_0j7
  · exact n5441_0_0j8
  · exact n5441_0_0j9
  · exact n5441_0_0j10
private theorem n5442_0_0j0 : SpanFeatureComponent (atomOwner ⟨5442,by decide⟩) 128 (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) (⟨16898003,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5442_0_0v (by simp) n5442_0_0t0
private theorem n5442_0_0j1 : SpanFeatureComponent (atomOwner ⟨5442,by decide⟩) 128 (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) (⟨16898003,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5442_0_0v (by simp) n5442_0_0t1
private theorem n5442_0_0j2 : SpanFeatureComponent (atomOwner ⟨5442,by decide⟩) 128 (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) (⟨16898003,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5442_0_0v (by simp) n5442_0_0t2
private theorem n5442_0_0j3 : SpanFeatureComponent (atomOwner ⟨5442,by decide⟩) 128 (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) (⟨16898003,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5442_0_0v (by simp) n5442_0_0t3
private theorem n5442_0_0j5 : SpanFeatureComponent (atomOwner ⟨5442,by decide⟩) 128 (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) (⟨16898003,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5442_0_0v (by simp) n5442_0_0t5
private theorem n5442_0_0j6 : SpanFeatureComponent (atomOwner ⟨5442,by decide⟩) 128 (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) (⟨16898003,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5442_0_0v (fun _ => activeSpan128) n5442_0_0t6
private theorem n5442_0_0j7 : SpanFeatureComponent (atomOwner ⟨5442,by decide⟩) 128 (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) (⟨16898003,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5442_0_0v (by simp) n5442_0_0t7
private theorem n5442_0_0j8 : SpanFeatureComponent (atomOwner ⟨5442,by decide⟩) 128 (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) (⟨16898003,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5442_0_0v (by simp) n5442_0_0t8
private theorem n5442_0_0j9 : SpanFeatureComponent (atomOwner ⟨5442,by decide⟩) 128 (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) (⟨16898003,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5442_0_0v (by simp) n5442_0_0t9
private theorem n5442_0_0j4 : SpanFeatureComponent (atomOwner ⟨5442,by decide⟩) 128 (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) (⟨16898003,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5442_valid endpointValue5443_valid endpointPass5442_4
private theorem n5442_0_0j10 : SpanFeatureComponent (atomOwner ⟨5442,by decide⟩) 128 (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) (⟨16898003,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5442_valid endpointValue5443_valid endpointPass5442_10
theorem atomReplay5442 : Numerics.SpanFeatureBounds (atomOwner ⟨5442,by decide⟩) (atomSpan ⟨5442,by decide⟩) (atomLeft ⟨5442,by decide⟩) (atomRight ⟨5442,by decide⟩) := by
  have hs : atomSpan ⟨5442,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5442,by decide⟩ = (⟨29199496573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5442,by decide⟩ = (⟨16898003,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5442_0_0j0
  · exact n5442_0_0j1
  · exact n5442_0_0j2
  · exact n5442_0_0j3
  · exact n5442_0_0j4
  · exact n5442_0_0j5
  · exact n5442_0_0j6
  · exact n5442_0_0j7
  · exact n5442_0_0j8
  · exact n5442_0_0j9
  · exact n5442_0_0j10
private theorem n5443_0_0j0 : SpanFeatureComponent (atomOwner ⟨5443,by decide⟩) 128 (⟨16898003,26214400,by decide,by decide⟩ : ℚ) (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5443_0_0v (by simp) n5443_0_0t0
private theorem n5443_0_0j1 : SpanFeatureComponent (atomOwner ⟨5443,by decide⟩) 128 (⟨16898003,26214400,by decide,by decide⟩ : ℚ) (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5443_0_0v (by simp) n5443_0_0t1
private theorem n5443_0_0j2 : SpanFeatureComponent (atomOwner ⟨5443,by decide⟩) 128 (⟨16898003,26214400,by decide,by decide⟩ : ℚ) (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5443_0_0v (by simp) n5443_0_0t2
private theorem n5443_0_0j3 : SpanFeatureComponent (atomOwner ⟨5443,by decide⟩) 128 (⟨16898003,26214400,by decide,by decide⟩ : ℚ) (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5443_0_0v (by simp) n5443_0_0t3
private theorem n5443_0_0j5 : SpanFeatureComponent (atomOwner ⟨5443,by decide⟩) 128 (⟨16898003,26214400,by decide,by decide⟩ : ℚ) (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5443_0_0v (by simp) n5443_0_0t5
private theorem n5443_0_0j6 : SpanFeatureComponent (atomOwner ⟨5443,by decide⟩) 128 (⟨16898003,26214400,by decide,by decide⟩ : ℚ) (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5443_0_0v (fun _ => activeSpan128) n5443_0_0t6
private theorem n5443_0_0j7 : SpanFeatureComponent (atomOwner ⟨5443,by decide⟩) 128 (⟨16898003,26214400,by decide,by decide⟩ : ℚ) (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5443_0_0v (by simp) n5443_0_0t7
private theorem n5443_0_0j8 : SpanFeatureComponent (atomOwner ⟨5443,by decide⟩) 128 (⟨16898003,26214400,by decide,by decide⟩ : ℚ) (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5443_0_0v (by simp) n5443_0_0t8
private theorem n5443_0_0j9 : SpanFeatureComponent (atomOwner ⟨5443,by decide⟩) 128 (⟨16898003,26214400,by decide,by decide⟩ : ℚ) (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5443_0_0v (by simp) n5443_0_0t9
private theorem n5443_0_0j4 : SpanFeatureComponent (atomOwner ⟨5443,by decide⟩) 128 (⟨16898003,26214400,by decide,by decide⟩ : ℚ) (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5443_valid endpointValue5444_valid endpointPass5443_4
private theorem n5443_0_0j10 : SpanFeatureComponent (atomOwner ⟨5443,by decide⟩) 128 (⟨16898003,26214400,by decide,by decide⟩ : ℚ) (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5443_valid endpointValue5444_valid endpointPass5443_10
theorem atomReplay5443 : Numerics.SpanFeatureBounds (atomOwner ⟨5443,by decide⟩) (atomSpan ⟨5443,by decide⟩) (atomLeft ⟨5443,by decide⟩) (atomRight ⟨5443,by decide⟩) := by
  have hs : atomSpan ⟨5443,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5443,by decide⟩ = (⟨16898003,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5443,by decide⟩ = (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5443_0_0j0
  · exact n5443_0_0j1
  · exact n5443_0_0j2
  · exact n5443_0_0j3
  · exact n5443_0_0j4
  · exact n5443_0_0j5
  · exact n5443_0_0j6
  · exact n5443_0_0j7
  · exact n5443_0_0j8
  · exact n5443_0_0j9
  · exact n5443_0_0j10
private theorem n5444_0_0j0 : SpanFeatureComponent (atomOwner ⟨5444,by decide⟩) 128 (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5444_0_0v (by simp) n5444_0_0t0
private theorem n5444_0_0j1 : SpanFeatureComponent (atomOwner ⟨5444,by decide⟩) 128 (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5444_0_0v (by simp) n5444_0_0t1
private theorem n5444_0_0j2 : SpanFeatureComponent (atomOwner ⟨5444,by decide⟩) 128 (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5444_0_0v (by simp) n5444_0_0t2
private theorem n5444_0_0j3 : SpanFeatureComponent (atomOwner ⟨5444,by decide⟩) 128 (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5444_0_0v (by simp) n5444_0_0t3
private theorem n5444_0_0j5 : SpanFeatureComponent (atomOwner ⟨5444,by decide⟩) 128 (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5444_0_0v (by simp) n5444_0_0t5
private theorem n5444_0_0j6 : SpanFeatureComponent (atomOwner ⟨5444,by decide⟩) 128 (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5444_0_0v (fun _ => activeSpan128) n5444_0_0t6
private theorem n5444_0_0j7 : SpanFeatureComponent (atomOwner ⟨5444,by decide⟩) 128 (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5444_0_0v (by simp) n5444_0_0t7
private theorem n5444_0_0j8 : SpanFeatureComponent (atomOwner ⟨5444,by decide⟩) 128 (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5444_0_0v (by simp) n5444_0_0t8
private theorem n5444_0_0j9 : SpanFeatureComponent (atomOwner ⟨5444,by decide⟩) 128 (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5444_0_0v (by simp) n5444_0_0t9
private theorem n5444_0_0j4 : SpanFeatureComponent (atomOwner ⟨5444,by decide⟩) 128 (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5444_valid endpointValue5445_valid endpointPass5444_4
private theorem n5444_0_0j10 : SpanFeatureComponent (atomOwner ⟨5444,by decide⟩) 128 (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5444_valid endpointValue5445_valid endpointPass5444_10
theorem atomReplay5444 : Numerics.SpanFeatureBounds (atomOwner ⟨5444,by decide⟩) (atomSpan ⟨5444,by decide⟩) (atomLeft ⟨5444,by decide⟩) (atomRight ⟨5444,by decide⟩) := by
  have hs : atomSpan ⟨5444,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5444,by decide⟩ = (⟨29200000283,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5444,by decide⟩ = (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5444_0_0j0
  · exact n5444_0_0j1
  · exact n5444_0_0j2
  · exact n5444_0_0j3
  · exact n5444_0_0j4
  · exact n5444_0_0j5
  · exact n5444_0_0j6
  · exact n5444_0_0j7
  · exact n5444_0_0j8
  · exact n5444_0_0j9
  · exact n5444_0_0j10
private theorem n5445_0_0j0 : SpanFeatureComponent (atomOwner ⟨5445,by decide⟩) 128 (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5445_0_0v (by simp) n5445_0_0t0
private theorem n5445_0_0j1 : SpanFeatureComponent (atomOwner ⟨5445,by decide⟩) 128 (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5445_0_0v (by simp) n5445_0_0t1
private theorem n5445_0_0j2 : SpanFeatureComponent (atomOwner ⟨5445,by decide⟩) 128 (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5445_0_0v (by simp) n5445_0_0t2
private theorem n5445_0_0j3 : SpanFeatureComponent (atomOwner ⟨5445,by decide⟩) 128 (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5445_0_0v (by simp) n5445_0_0t3
private theorem n5445_0_0j5 : SpanFeatureComponent (atomOwner ⟨5445,by decide⟩) 128 (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5445_0_0v (by simp) n5445_0_0t5
private theorem n5445_0_0j6 : SpanFeatureComponent (atomOwner ⟨5445,by decide⟩) 128 (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5445_0_0v (fun _ => activeSpan128) n5445_0_0t6
private theorem n5445_0_0j7 : SpanFeatureComponent (atomOwner ⟨5445,by decide⟩) 128 (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5445_0_0v (by simp) n5445_0_0t7
private theorem n5445_0_0j8 : SpanFeatureComponent (atomOwner ⟨5445,by decide⟩) 128 (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5445_0_0v (by simp) n5445_0_0t8
private theorem n5445_0_0j9 : SpanFeatureComponent (atomOwner ⟨5445,by decide⟩) 128 (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5445_0_0v (by simp) n5445_0_0t9
private theorem n5445_0_0j4 : SpanFeatureComponent (atomOwner ⟨5445,by decide⟩) 128 (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5445_valid endpointValue5446_valid endpointPass5445_4
private theorem n5445_0_0j10 : SpanFeatureComponent (atomOwner ⟨5445,by decide⟩) 128 (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5445_valid endpointValue5446_valid endpointPass5445_10
theorem atomReplay5445 : Numerics.SpanFeatureBounds (atomOwner ⟨5445,by decide⟩) (atomSpan ⟨5445,by decide⟩) (atomLeft ⟨5445,by decide⟩) (atomRight ⟨5445,by decide⟩) := by
  have hs : atomSpan ⟨5445,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5445,by decide⟩ = (⟨3650031233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5445,by decide⟩ = (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5445_0_0j0
  · exact n5445_0_0j1
  · exact n5445_0_0j2
  · exact n5445_0_0j3
  · exact n5445_0_0j4
  · exact n5445_0_0j5
  · exact n5445_0_0j6
  · exact n5445_0_0j7
  · exact n5445_0_0j8
  · exact n5445_0_0j9
  · exact n5445_0_0j10
private theorem n5446_0_0j0 : SpanFeatureComponent (atomOwner ⟨5446,by decide⟩) 128 (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) (⟨3481,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5446_0_0v (by simp) n5446_0_0t0
private theorem n5446_0_0j1 : SpanFeatureComponent (atomOwner ⟨5446,by decide⟩) 128 (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) (⟨3481,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5446_0_0v (by simp) n5446_0_0t1
private theorem n5446_0_0j2 : SpanFeatureComponent (atomOwner ⟨5446,by decide⟩) 128 (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) (⟨3481,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5446_0_0v (by simp) n5446_0_0t2
private theorem n5446_0_0j3 : SpanFeatureComponent (atomOwner ⟨5446,by decide⟩) 128 (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) (⟨3481,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5446_0_0v (by simp) n5446_0_0t3
private theorem n5446_0_0j5 : SpanFeatureComponent (atomOwner ⟨5446,by decide⟩) 128 (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) (⟨3481,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5446_0_0v (by simp) n5446_0_0t5
private theorem n5446_0_0j6 : SpanFeatureComponent (atomOwner ⟨5446,by decide⟩) 128 (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) (⟨3481,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5446_0_0v (fun _ => activeSpan128) n5446_0_0t6
private theorem n5446_0_0j7 : SpanFeatureComponent (atomOwner ⟨5446,by decide⟩) 128 (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) (⟨3481,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5446_0_0v (by simp) n5446_0_0t7
private theorem n5446_0_0j8 : SpanFeatureComponent (atomOwner ⟨5446,by decide⟩) 128 (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) (⟨3481,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5446_0_0v (by simp) n5446_0_0t8
private theorem n5446_0_0j9 : SpanFeatureComponent (atomOwner ⟨5446,by decide⟩) 128 (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) (⟨3481,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5446_0_0v (by simp) n5446_0_0t9
private theorem n5446_0_0j4 : SpanFeatureComponent (atomOwner ⟨5446,by decide⟩) 128 (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) (⟨3481,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5446_valid endpointValue5447_valid endpointPass5446_4
private theorem n5446_0_0j10 : SpanFeatureComponent (atomOwner ⟨5446,by decide⟩) 128 (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) (⟨3481,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5446_valid endpointValue5447_valid endpointPass5446_10
theorem atomReplay5446 : Numerics.SpanFeatureBounds (atomOwner ⟨5446,by decide⟩) (atomSpan ⟨5446,by decide⟩) (atomLeft ⟨5446,by decide⟩) (atomRight ⟨5446,by decide⟩) := by
  have hs : atomSpan ⟨5446,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5446,by decide⟩ = (⟨1081499923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5446,by decide⟩ = (⟨3481,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5446_0_0j0
  · exact n5446_0_0j1
  · exact n5446_0_0j2
  · exact n5446_0_0j3
  · exact n5446_0_0j4
  · exact n5446_0_0j5
  · exact n5446_0_0j6
  · exact n5446_0_0j7
  · exact n5446_0_0j8
  · exact n5446_0_0j9
  · exact n5446_0_0j10
private theorem n5447_0_0j0 : SpanFeatureComponent (atomOwner ⟨5447,by decide⟩) 128 (⟨3481,5400,by decide,by decide⟩ : ℚ) (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5447_0_0v (by simp) n5447_0_0t0
private theorem n5447_0_0j1 : SpanFeatureComponent (atomOwner ⟨5447,by decide⟩) 128 (⟨3481,5400,by decide,by decide⟩ : ℚ) (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5447_0_0v (by simp) n5447_0_0t1
private theorem n5447_0_0j2 : SpanFeatureComponent (atomOwner ⟨5447,by decide⟩) 128 (⟨3481,5400,by decide,by decide⟩ : ℚ) (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5447_0_0v (by simp) n5447_0_0t2
private theorem n5447_0_0j3 : SpanFeatureComponent (atomOwner ⟨5447,by decide⟩) 128 (⟨3481,5400,by decide,by decide⟩ : ℚ) (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5447_0_0v (by simp) n5447_0_0t3
private theorem n5447_0_0j5 : SpanFeatureComponent (atomOwner ⟨5447,by decide⟩) 128 (⟨3481,5400,by decide,by decide⟩ : ℚ) (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5447_0_0v (by simp) n5447_0_0t5
private theorem n5447_0_0j6 : SpanFeatureComponent (atomOwner ⟨5447,by decide⟩) 128 (⟨3481,5400,by decide,by decide⟩ : ℚ) (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5447_0_0v (fun _ => activeSpan128) n5447_0_0t6
private theorem n5447_0_0j7 : SpanFeatureComponent (atomOwner ⟨5447,by decide⟩) 128 (⟨3481,5400,by decide,by decide⟩ : ℚ) (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5447_0_0v (by simp) n5447_0_0t7
private theorem n5447_0_0j8 : SpanFeatureComponent (atomOwner ⟨5447,by decide⟩) 128 (⟨3481,5400,by decide,by decide⟩ : ℚ) (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5447_0_0v (by simp) n5447_0_0t8
private theorem n5447_0_0j9 : SpanFeatureComponent (atomOwner ⟨5447,by decide⟩) 128 (⟨3481,5400,by decide,by decide⟩ : ℚ) (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5447_0_0v (by simp) n5447_0_0t9
private theorem n5447_0_0j4 : SpanFeatureComponent (atomOwner ⟨5447,by decide⟩) 128 (⟨3481,5400,by decide,by decide⟩ : ℚ) (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5447_valid endpointValue5448_valid endpointPass5447_4
private theorem n5447_0_0j10 : SpanFeatureComponent (atomOwner ⟨5447,by decide⟩) 128 (⟨3481,5400,by decide,by decide⟩ : ℚ) (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5447_valid endpointValue5448_valid endpointPass5447_10
theorem atomReplay5447 : Numerics.SpanFeatureBounds (atomOwner ⟨5447,by decide⟩) (atomSpan ⟨5447,by decide⟩) (atomLeft ⟨5447,by decide⟩) (atomRight ⟨5447,by decide⟩) := by
  have hs : atomSpan ⟨5447,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5447,by decide⟩ = (⟨3481,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5447,by decide⟩ = (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5447_0_0j0
  · exact n5447_0_0j1
  · exact n5447_0_0j2
  · exact n5447_0_0j3
  · exact n5447_0_0j4
  · exact n5447_0_0j5
  · exact n5447_0_0j6
  · exact n5447_0_0j7
  · exact n5447_0_0j8
  · exact n5447_0_0j9
  · exact n5447_0_0j10
private theorem n5448_0_0j0 : SpanFeatureComponent (atomOwner ⟨5448,by decide⟩) 128 (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) (⟨135190893,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5448_0_0v (by simp) n5448_0_0t0
private theorem n5448_0_0j1 : SpanFeatureComponent (atomOwner ⟨5448,by decide⟩) 128 (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) (⟨135190893,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5448_0_0v (by simp) n5448_0_0t1
private theorem n5448_0_0j2 : SpanFeatureComponent (atomOwner ⟨5448,by decide⟩) 128 (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) (⟨135190893,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5448_0_0v (by simp) n5448_0_0t2
private theorem n5448_0_0j3 : SpanFeatureComponent (atomOwner ⟨5448,by decide⟩) 128 (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) (⟨135190893,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5448_0_0v (by simp) n5448_0_0t3
private theorem n5448_0_0j5 : SpanFeatureComponent (atomOwner ⟨5448,by decide⟩) 128 (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) (⟨135190893,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5448_0_0v (by simp) n5448_0_0t5
private theorem n5448_0_0j6 : SpanFeatureComponent (atomOwner ⟨5448,by decide⟩) 128 (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) (⟨135190893,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5448_0_0v (fun _ => activeSpan128) n5448_0_0t6
private theorem n5448_0_0j7 : SpanFeatureComponent (atomOwner ⟨5448,by decide⟩) 128 (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) (⟨135190893,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5448_0_0v (by simp) n5448_0_0t7
private theorem n5448_0_0j8 : SpanFeatureComponent (atomOwner ⟨5448,by decide⟩) 128 (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) (⟨135190893,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5448_0_0v (by simp) n5448_0_0t8
private theorem n5448_0_0j9 : SpanFeatureComponent (atomOwner ⟨5448,by decide⟩) 128 (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) (⟨135190893,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5448_0_0v (by simp) n5448_0_0t9
private theorem n5448_0_0j4 : SpanFeatureComponent (atomOwner ⟨5448,by decide⟩) 128 (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) (⟨135190893,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5448_valid endpointValue5449_valid endpointPass5448_4
private theorem n5448_0_0j10 : SpanFeatureComponent (atomOwner ⟨5448,by decide⟩) 128 (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) (⟨135190893,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5448_valid endpointValue5449_valid endpointPass5448_10
theorem atomReplay5448 : Numerics.SpanFeatureBounds (atomOwner ⟨5448,by decide⟩) (atomSpan ⟨5448,by decide⟩) (atomLeft ⟨5448,by decide⟩) (atomRight ⟨5448,by decide⟩) := by
  have hs : atomSpan ⟨5448,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5448,by decide⟩ = (⟨29200989439,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5448,by decide⟩ = (⟨135190893,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5448_0_0j0
  · exact n5448_0_0j1
  · exact n5448_0_0j2
  · exact n5448_0_0j3
  · exact n5448_0_0j4
  · exact n5448_0_0j5
  · exact n5448_0_0j6
  · exact n5448_0_0j7
  · exact n5448_0_0j8
  · exact n5448_0_0j9
  · exact n5448_0_0j10
private theorem n5449_0_0j0 : SpanFeatureComponent (atomOwner ⟨5449,by decide⟩) 128 (⟨135190893,209715200,by decide,by decide⟩ : ℚ) (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5449_0_0v (by simp) n5449_0_0t0
private theorem n5449_0_0j1 : SpanFeatureComponent (atomOwner ⟨5449,by decide⟩) 128 (⟨135190893,209715200,by decide,by decide⟩ : ℚ) (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5449_0_0v (by simp) n5449_0_0t1
private theorem n5449_0_0j2 : SpanFeatureComponent (atomOwner ⟨5449,by decide⟩) 128 (⟨135190893,209715200,by decide,by decide⟩ : ℚ) (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5449_0_0v (by simp) n5449_0_0t2
private theorem n5449_0_0j3 : SpanFeatureComponent (atomOwner ⟨5449,by decide⟩) 128 (⟨135190893,209715200,by decide,by decide⟩ : ℚ) (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5449_0_0v (by simp) n5449_0_0t3
private theorem n5449_0_0j5 : SpanFeatureComponent (atomOwner ⟨5449,by decide⟩) 128 (⟨135190893,209715200,by decide,by decide⟩ : ℚ) (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5449_0_0v (by simp) n5449_0_0t5
private theorem n5449_0_0j6 : SpanFeatureComponent (atomOwner ⟨5449,by decide⟩) 128 (⟨135190893,209715200,by decide,by decide⟩ : ℚ) (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5449_0_0v (fun _ => activeSpan128) n5449_0_0t6
private theorem n5449_0_0j7 : SpanFeatureComponent (atomOwner ⟨5449,by decide⟩) 128 (⟨135190893,209715200,by decide,by decide⟩ : ℚ) (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5449_0_0v (by simp) n5449_0_0t7
private theorem n5449_0_0j8 : SpanFeatureComponent (atomOwner ⟨5449,by decide⟩) 128 (⟨135190893,209715200,by decide,by decide⟩ : ℚ) (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5449_0_0v (by simp) n5449_0_0t8
private theorem n5449_0_0j9 : SpanFeatureComponent (atomOwner ⟨5449,by decide⟩) 128 (⟨135190893,209715200,by decide,by decide⟩ : ℚ) (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5449_0_0v (by simp) n5449_0_0t9
private theorem n5449_0_0j4 : SpanFeatureComponent (atomOwner ⟨5449,by decide⟩) 128 (⟨135190893,209715200,by decide,by decide⟩ : ℚ) (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5449_valid endpointValue5450_valid endpointPass5449_4
private theorem n5449_0_0j10 : SpanFeatureComponent (atomOwner ⟨5449,by decide⟩) 128 (⟨135190893,209715200,by decide,by decide⟩ : ℚ) (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5449_valid endpointValue5450_valid endpointPass5449_10
theorem atomReplay5449 : Numerics.SpanFeatureBounds (atomOwner ⟨5449,by decide⟩) (atomSpan ⟨5449,by decide⟩) (atomLeft ⟨5449,by decide⟩) (atomRight ⟨5449,by decide⟩) := by
  have hs : atomSpan ⟨5449,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5449,by decide⟩ = (⟨135190893,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5449,by decide⟩ = (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5449_0_0j0
  · exact n5449_0_0j1
  · exact n5449_0_0j2
  · exact n5449_0_0j3
  · exact n5449_0_0j4
  · exact n5449_0_0j5
  · exact n5449_0_0j6
  · exact n5449_0_0j7
  · exact n5449_0_0j8
  · exact n5449_0_0j9
  · exact n5449_0_0j10
private theorem n5450_0_0j0 : SpanFeatureComponent (atomOwner ⟨5450,by decide⟩) 128 (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) (⟨456276799,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5450_0_0v (by simp) n5450_0_0t0
private theorem n5450_0_0j1 : SpanFeatureComponent (atomOwner ⟨5450,by decide⟩) 128 (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) (⟨456276799,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5450_0_0v (by simp) n5450_0_0t1
private theorem n5450_0_0j2 : SpanFeatureComponent (atomOwner ⟨5450,by decide⟩) 128 (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) (⟨456276799,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5450_0_0v (by simp) n5450_0_0t2
private theorem n5450_0_0j3 : SpanFeatureComponent (atomOwner ⟨5450,by decide⟩) 128 (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) (⟨456276799,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5450_0_0v (by simp) n5450_0_0t3
private theorem n5450_0_0j5 : SpanFeatureComponent (atomOwner ⟨5450,by decide⟩) 128 (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) (⟨456276799,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5450_0_0v (by simp) n5450_0_0t5
private theorem n5450_0_0j6 : SpanFeatureComponent (atomOwner ⟨5450,by decide⟩) 128 (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) (⟨456276799,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5450_0_0v (fun _ => activeSpan128) n5450_0_0t6
private theorem n5450_0_0j7 : SpanFeatureComponent (atomOwner ⟨5450,by decide⟩) 128 (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) (⟨456276799,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5450_0_0v (by simp) n5450_0_0t7
private theorem n5450_0_0j8 : SpanFeatureComponent (atomOwner ⟨5450,by decide⟩) 128 (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) (⟨456276799,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5450_0_0v (by simp) n5450_0_0t8
private theorem n5450_0_0j9 : SpanFeatureComponent (atomOwner ⟨5450,by decide⟩) 128 (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) (⟨456276799,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5450_0_0v (by simp) n5450_0_0t9
private theorem n5450_0_0j4 : SpanFeatureComponent (atomOwner ⟨5450,by decide⟩) 128 (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) (⟨456276799,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5450_valid endpointValue5451_valid endpointPass5450_4
private theorem n5450_0_0j10 : SpanFeatureComponent (atomOwner ⟨5450,by decide⟩) 128 (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) (⟨456276799,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5450_valid endpointValue5451_valid endpointPass5450_10
theorem atomReplay5450 : Numerics.SpanFeatureBounds (atomOwner ⟨5450,by decide⟩) (atomSpan ⟨5450,by decide⟩) (atomLeft ⟨5450,by decide⟩) (atomRight ⟨5450,by decide⟩) := by
  have hs : atomSpan ⟨5450,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5450,by decide⟩ = (⟨29201474789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5450,by decide⟩ = (⟨456276799,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5450_0_0j0
  · exact n5450_0_0j1
  · exact n5450_0_0j2
  · exact n5450_0_0j3
  · exact n5450_0_0j4
  · exact n5450_0_0j5
  · exact n5450_0_0j6
  · exact n5450_0_0j7
  · exact n5450_0_0j8
  · exact n5450_0_0j9
  · exact n5450_0_0j10
private theorem n5451_0_0j0 : SpanFeatureComponent (atomOwner ⟨5451,by decide⟩) 128 (⟨456276799,707788800,by decide,by decide⟩ : ℚ) (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5451_0_0v (by simp) n5451_0_0t0
private theorem n5451_0_0j1 : SpanFeatureComponent (atomOwner ⟨5451,by decide⟩) 128 (⟨456276799,707788800,by decide,by decide⟩ : ℚ) (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5451_0_0v (by simp) n5451_0_0t1
private theorem n5451_0_0j2 : SpanFeatureComponent (atomOwner ⟨5451,by decide⟩) 128 (⟨456276799,707788800,by decide,by decide⟩ : ℚ) (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5451_0_0v (by simp) n5451_0_0t2
private theorem n5451_0_0j3 : SpanFeatureComponent (atomOwner ⟨5451,by decide⟩) 128 (⟨456276799,707788800,by decide,by decide⟩ : ℚ) (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5451_0_0v (by simp) n5451_0_0t3
private theorem n5451_0_0j5 : SpanFeatureComponent (atomOwner ⟨5451,by decide⟩) 128 (⟨456276799,707788800,by decide,by decide⟩ : ℚ) (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5451_0_0v (by simp) n5451_0_0t5
private theorem n5451_0_0j6 : SpanFeatureComponent (atomOwner ⟨5451,by decide⟩) 128 (⟨456276799,707788800,by decide,by decide⟩ : ℚ) (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5451_0_0v (fun _ => activeSpan128) n5451_0_0t6
private theorem n5451_0_0j7 : SpanFeatureComponent (atomOwner ⟨5451,by decide⟩) 128 (⟨456276799,707788800,by decide,by decide⟩ : ℚ) (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5451_0_0v (by simp) n5451_0_0t7
private theorem n5451_0_0j8 : SpanFeatureComponent (atomOwner ⟨5451,by decide⟩) 128 (⟨456276799,707788800,by decide,by decide⟩ : ℚ) (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5451_0_0v (by simp) n5451_0_0t8
private theorem n5451_0_0j9 : SpanFeatureComponent (atomOwner ⟨5451,by decide⟩) 128 (⟨456276799,707788800,by decide,by decide⟩ : ℚ) (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5451_0_0v (by simp) n5451_0_0t9
private theorem n5451_0_0j4 : SpanFeatureComponent (atomOwner ⟨5451,by decide⟩) 128 (⟨456276799,707788800,by decide,by decide⟩ : ℚ) (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5451_valid endpointValue5452_valid endpointPass5451_4
private theorem n5451_0_0j10 : SpanFeatureComponent (atomOwner ⟨5451,by decide⟩) 128 (⟨456276799,707788800,by decide,by decide⟩ : ℚ) (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5451_valid endpointValue5452_valid endpointPass5451_10
theorem atomReplay5451 : Numerics.SpanFeatureBounds (atomOwner ⟨5451,by decide⟩) (atomSpan ⟨5451,by decide⟩) (atomLeft ⟨5451,by decide⟩) (atomRight ⟨5451,by decide⟩) := by
  have hs : atomSpan ⟨5451,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5451,by decide⟩ = (⟨456276799,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5451,by decide⟩ = (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5451_0_0j0
  · exact n5451_0_0j1
  · exact n5451_0_0j2
  · exact n5451_0_0j3
  · exact n5451_0_0j4
  · exact n5451_0_0j5
  · exact n5451_0_0j6
  · exact n5451_0_0j7
  · exact n5451_0_0j8
  · exact n5451_0_0j9
  · exact n5451_0_0j10
private theorem n5452_0_0j0 : SpanFeatureComponent (atomOwner ⟨5452,by decide⟩) 128 (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5452_0_0v (by simp) n5452_0_0t0
private theorem n5452_0_0j1 : SpanFeatureComponent (atomOwner ⟨5452,by decide⟩) 128 (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5452_0_0v (by simp) n5452_0_0t1
private theorem n5452_0_0j2 : SpanFeatureComponent (atomOwner ⟨5452,by decide⟩) 128 (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5452_0_0v (by simp) n5452_0_0t2
private theorem n5452_0_0j3 : SpanFeatureComponent (atomOwner ⟨5452,by decide⟩) 128 (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5452_0_0v (by simp) n5452_0_0t3
private theorem n5452_0_0j5 : SpanFeatureComponent (atomOwner ⟨5452,by decide⟩) 128 (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5452_0_0v (by simp) n5452_0_0t5
private theorem n5452_0_0j6 : SpanFeatureComponent (atomOwner ⟨5452,by decide⟩) 128 (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5452_0_0v (fun _ => activeSpan128) n5452_0_0t6
private theorem n5452_0_0j7 : SpanFeatureComponent (atomOwner ⟨5452,by decide⟩) 128 (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5452_0_0v (by simp) n5452_0_0t7
private theorem n5452_0_0j8 : SpanFeatureComponent (atomOwner ⟨5452,by decide⟩) 128 (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5452_0_0v (by simp) n5452_0_0t8
private theorem n5452_0_0j9 : SpanFeatureComponent (atomOwner ⟨5452,by decide⟩) 128 (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5452_0_0v (by simp) n5452_0_0t9
private theorem n5452_0_0j4 : SpanFeatureComponent (atomOwner ⟨5452,by decide⟩) 128 (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5452_valid endpointValue5453_valid endpointPass5452_4
private theorem n5452_0_0j10 : SpanFeatureComponent (atomOwner ⟨5452,by decide⟩) 128 (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5452_valid endpointValue5453_valid endpointPass5452_10
theorem atomReplay5452 : Numerics.SpanFeatureBounds (atomOwner ⟨5452,by decide⟩) (atomSpan ⟨5452,by decide⟩) (atomLeft ⟨5452,by decide⟩) (atomRight ⟨5452,by decide⟩) := by
  have hs : atomSpan ⟨5452,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5452,by decide⟩ = (⟨1081553849,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5452,by decide⟩ = (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5452_0_0j0
  · exact n5452_0_0j1
  · exact n5452_0_0j2
  · exact n5452_0_0j3
  · exact n5452_0_0j4
  · exact n5452_0_0j5
  · exact n5452_0_0j6
  · exact n5452_0_0j7
  · exact n5452_0_0j8
  · exact n5452_0_0j9
  · exact n5452_0_0j10
private theorem n5453_0_0j0 : SpanFeatureComponent (atomOwner ⟨5453,by decide⟩) 128 (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5453_0_0v (by simp) n5453_0_0t0
private theorem n5453_0_0j1 : SpanFeatureComponent (atomOwner ⟨5453,by decide⟩) 128 (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5453_0_0v (by simp) n5453_0_0t1
private theorem n5453_0_0j2 : SpanFeatureComponent (atomOwner ⟨5453,by decide⟩) 128 (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5453_0_0v (by simp) n5453_0_0t2
private theorem n5453_0_0j3 : SpanFeatureComponent (atomOwner ⟨5453,by decide⟩) 128 (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5453_0_0v (by simp) n5453_0_0t3
private theorem n5453_0_0j5 : SpanFeatureComponent (atomOwner ⟨5453,by decide⟩) 128 (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5453_0_0v (by simp) n5453_0_0t5
private theorem n5453_0_0j6 : SpanFeatureComponent (atomOwner ⟨5453,by decide⟩) 128 (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5453_0_0v (fun _ => activeSpan128) n5453_0_0t6
private theorem n5453_0_0j7 : SpanFeatureComponent (atomOwner ⟨5453,by decide⟩) 128 (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5453_0_0v (by simp) n5453_0_0t7
private theorem n5453_0_0j8 : SpanFeatureComponent (atomOwner ⟨5453,by decide⟩) 128 (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5453_0_0v (by simp) n5453_0_0t8
private theorem n5453_0_0j9 : SpanFeatureComponent (atomOwner ⟨5453,by decide⟩) 128 (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5453_0_0v (by simp) n5453_0_0t9
private theorem n5453_0_0j4 : SpanFeatureComponent (atomOwner ⟨5453,by decide⟩) 128 (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5453_valid endpointValue5454_valid endpointPass5453_4
private theorem n5453_0_0j10 : SpanFeatureComponent (atomOwner ⟨5453,by decide⟩) 128 (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5453_valid endpointValue5454_valid endpointPass5453_10
theorem atomReplay5453 : Numerics.SpanFeatureBounds (atomOwner ⟨5453,by decide⟩) (atomSpan ⟨5453,by decide⟩) (atomLeft ⟨5453,by decide⟩) (atomRight ⟨5453,by decide⟩) := by
  have hs : atomSpan ⟨5453,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5453,by decide⟩ = (⟨3650273893,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5453,by decide⟩ = (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5453_0_0j0
  · exact n5453_0_0j1
  · exact n5453_0_0j2
  · exact n5453_0_0j3
  · exact n5453_0_0j4
  · exact n5453_0_0j5
  · exact n5453_0_0j6
  · exact n5453_0_0j7
  · exact n5453_0_0j8
  · exact n5453_0_0j9
  · exact n5453_0_0j10
private theorem n5454_0_0j0 : SpanFeatureComponent (atomOwner ⟨5454,by decide⟩) 128 (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) (⟨2112461,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5454_0_0v (by simp) n5454_0_0t0
private theorem n5454_0_0j1 : SpanFeatureComponent (atomOwner ⟨5454,by decide⟩) 128 (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) (⟨2112461,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5454_0_0v (by simp) n5454_0_0t1
private theorem n5454_0_0j2 : SpanFeatureComponent (atomOwner ⟨5454,by decide⟩) 128 (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) (⟨2112461,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5454_0_0v (by simp) n5454_0_0t2
private theorem n5454_0_0j3 : SpanFeatureComponent (atomOwner ⟨5454,by decide⟩) 128 (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) (⟨2112461,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5454_0_0v (by simp) n5454_0_0t3
private theorem n5454_0_0j5 : SpanFeatureComponent (atomOwner ⟨5454,by decide⟩) 128 (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) (⟨2112461,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5454_0_0v (by simp) n5454_0_0t5
private theorem n5454_0_0j6 : SpanFeatureComponent (atomOwner ⟨5454,by decide⟩) 128 (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) (⟨2112461,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5454_0_0v (fun _ => activeSpan128) n5454_0_0t6
private theorem n5454_0_0j7 : SpanFeatureComponent (atomOwner ⟨5454,by decide⟩) 128 (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) (⟨2112461,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5454_0_0v (by simp) n5454_0_0t7
private theorem n5454_0_0j8 : SpanFeatureComponent (atomOwner ⟨5454,by decide⟩) 128 (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) (⟨2112461,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5454_0_0v (by simp) n5454_0_0t8
private theorem n5454_0_0j9 : SpanFeatureComponent (atomOwner ⟨5454,by decide⟩) 128 (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) (⟨2112461,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5454_0_0v (by simp) n5454_0_0t9
private theorem n5454_0_0j4 : SpanFeatureComponent (atomOwner ⟨5454,by decide⟩) 128 (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) (⟨2112461,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5454_valid endpointValue5455_valid endpointPass5454_4
private theorem n5454_0_0j10 : SpanFeatureComponent (atomOwner ⟨5454,by decide⟩) 128 (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) (⟨2112461,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5454_valid endpointValue5455_valid endpointPass5454_10
theorem atomReplay5454 : Numerics.SpanFeatureBounds (atomOwner ⟨5454,by decide⟩) (atomSpan ⟨5454,by decide⟩) (atomLeft ⟨5454,by decide⟩) (atomRight ⟨5454,by decide⟩) := by
  have hs : atomSpan ⟨5454,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5454,by decide⟩ = (⟨29202426793,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5454,by decide⟩ = (⟨2112461,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5454_0_0j0
  · exact n5454_0_0j1
  · exact n5454_0_0j2
  · exact n5454_0_0j3
  · exact n5454_0_0j4
  · exact n5454_0_0j5
  · exact n5454_0_0j6
  · exact n5454_0_0j7
  · exact n5454_0_0j8
  · exact n5454_0_0j9
  · exact n5454_0_0j10
private theorem n5455_0_0j0 : SpanFeatureComponent (atomOwner ⟨5455,by decide⟩) 128 (⟨2112461,3276800,by decide,by decide⟩ : ℚ) (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5455_0_0v (by simp) n5455_0_0t0
private theorem n5455_0_0j1 : SpanFeatureComponent (atomOwner ⟨5455,by decide⟩) 128 (⟨2112461,3276800,by decide,by decide⟩ : ℚ) (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5455_0_0v (by simp) n5455_0_0t1
private theorem n5455_0_0j2 : SpanFeatureComponent (atomOwner ⟨5455,by decide⟩) 128 (⟨2112461,3276800,by decide,by decide⟩ : ℚ) (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5455_0_0v (by simp) n5455_0_0t2
private theorem n5455_0_0j3 : SpanFeatureComponent (atomOwner ⟨5455,by decide⟩) 128 (⟨2112461,3276800,by decide,by decide⟩ : ℚ) (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5455_0_0v (by simp) n5455_0_0t3
private theorem n5455_0_0j5 : SpanFeatureComponent (atomOwner ⟨5455,by decide⟩) 128 (⟨2112461,3276800,by decide,by decide⟩ : ℚ) (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5455_0_0v (by simp) n5455_0_0t5
private theorem n5455_0_0j6 : SpanFeatureComponent (atomOwner ⟨5455,by decide⟩) 128 (⟨2112461,3276800,by decide,by decide⟩ : ℚ) (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5455_0_0v (fun _ => activeSpan128) n5455_0_0t6
private theorem n5455_0_0j7 : SpanFeatureComponent (atomOwner ⟨5455,by decide⟩) 128 (⟨2112461,3276800,by decide,by decide⟩ : ℚ) (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5455_0_0v (by simp) n5455_0_0t7
private theorem n5455_0_0j8 : SpanFeatureComponent (atomOwner ⟨5455,by decide⟩) 128 (⟨2112461,3276800,by decide,by decide⟩ : ℚ) (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5455_0_0v (by simp) n5455_0_0t8
private theorem n5455_0_0j9 : SpanFeatureComponent (atomOwner ⟨5455,by decide⟩) 128 (⟨2112461,3276800,by decide,by decide⟩ : ℚ) (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5455_0_0v (by simp) n5455_0_0t9
private theorem n5455_0_0j4 : SpanFeatureComponent (atomOwner ⟨5455,by decide⟩) 128 (⟨2112461,3276800,by decide,by decide⟩ : ℚ) (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5455_valid endpointValue5456_valid endpointPass5455_4
private theorem n5455_0_0j10 : SpanFeatureComponent (atomOwner ⟨5455,by decide⟩) 128 (⟨2112461,3276800,by decide,by decide⟩ : ℚ) (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5455_valid endpointValue5456_valid endpointPass5455_10
theorem atomReplay5455 : Numerics.SpanFeatureBounds (atomOwner ⟨5455,by decide⟩) (atomSpan ⟨5455,by decide⟩) (atomLeft ⟨5455,by decide⟩) (atomRight ⟨5455,by decide⟩) := by
  have hs : atomSpan ⟨5455,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5455,by decide⟩ = (⟨2112461,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5455,by decide⟩ = (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5455_0_0j0
  · exact n5455_0_0j1
  · exact n5455_0_0j2
  · exact n5455_0_0j3
  · exact n5455_0_0j4
  · exact n5455_0_0j5
  · exact n5455_0_0j6
  · exact n5455_0_0j7
  · exact n5455_0_0j8
  · exact n5455_0_0j9
  · exact n5455_0_0j10
private theorem n5456_0_0j0 : SpanFeatureComponent (atomOwner ⟨5456,by decide⟩) 128 (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5456_0_0v (by simp) n5456_0_0t0
private theorem n5456_0_0j1 : SpanFeatureComponent (atomOwner ⟨5456,by decide⟩) 128 (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5456_0_0v (by simp) n5456_0_0t1
private theorem n5456_0_0j2 : SpanFeatureComponent (atomOwner ⟨5456,by decide⟩) 128 (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5456_0_0v (by simp) n5456_0_0t2
private theorem n5456_0_0j3 : SpanFeatureComponent (atomOwner ⟨5456,by decide⟩) 128 (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5456_0_0v (by simp) n5456_0_0t3
private theorem n5456_0_0j5 : SpanFeatureComponent (atomOwner ⟨5456,by decide⟩) 128 (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5456_0_0v (by simp) n5456_0_0t5
private theorem n5456_0_0j6 : SpanFeatureComponent (atomOwner ⟨5456,by decide⟩) 128 (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5456_0_0v (fun _ => activeSpan128) n5456_0_0t6
private theorem n5456_0_0j7 : SpanFeatureComponent (atomOwner ⟨5456,by decide⟩) 128 (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5456_0_0v (by simp) n5456_0_0t7
private theorem n5456_0_0j8 : SpanFeatureComponent (atomOwner ⟨5456,by decide⟩) 128 (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5456_0_0v (by simp) n5456_0_0t8
private theorem n5456_0_0j9 : SpanFeatureComponent (atomOwner ⟨5456,by decide⟩) 128 (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5456_0_0v (by simp) n5456_0_0t9
private theorem n5456_0_0j4 : SpanFeatureComponent (atomOwner ⟨5456,by decide⟩) 128 (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5456_valid endpointValue5457_valid endpointPass5456_4
private theorem n5456_0_0j10 : SpanFeatureComponent (atomOwner ⟨5456,by decide⟩) 128 (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5456_valid endpointValue5457_valid endpointPass5456_10
theorem atomReplay5456 : Numerics.SpanFeatureBounds (atomOwner ⟨5456,by decide⟩) (atomSpan ⟨5456,by decide⟩) (atomLeft ⟨5456,by decide⟩) (atomRight ⟨5456,by decide⟩) := by
  have hs : atomSpan ⟨5456,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5456,by decide⟩ = (⟨29202893351,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5456,by decide⟩ = (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5456_0_0j0
  · exact n5456_0_0j1
  · exact n5456_0_0j2
  · exact n5456_0_0j3
  · exact n5456_0_0j4
  · exact n5456_0_0j5
  · exact n5456_0_0j6
  · exact n5456_0_0j7
  · exact n5456_0_0j8
  · exact n5456_0_0j9
  · exact n5456_0_0j10
private theorem n5457_0_0j0 : SpanFeatureComponent (atomOwner ⟨5457,by decide⟩) 128 (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5457_0_0v (by simp) n5457_0_0t0
private theorem n5457_0_0j1 : SpanFeatureComponent (atomOwner ⟨5457,by decide⟩) 128 (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5457_0_0v (by simp) n5457_0_0t1
private theorem n5457_0_0j2 : SpanFeatureComponent (atomOwner ⟨5457,by decide⟩) 128 (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5457_0_0v (by simp) n5457_0_0t2
private theorem n5457_0_0j3 : SpanFeatureComponent (atomOwner ⟨5457,by decide⟩) 128 (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5457_0_0v (by simp) n5457_0_0t3
private theorem n5457_0_0j5 : SpanFeatureComponent (atomOwner ⟨5457,by decide⟩) 128 (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5457_0_0v (by simp) n5457_0_0t5
private theorem n5457_0_0j6 : SpanFeatureComponent (atomOwner ⟨5457,by decide⟩) 128 (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5457_0_0v (fun _ => activeSpan128) n5457_0_0t6
private theorem n5457_0_0j7 : SpanFeatureComponent (atomOwner ⟨5457,by decide⟩) 128 (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5457_0_0v (by simp) n5457_0_0t7
private theorem n5457_0_0j8 : SpanFeatureComponent (atomOwner ⟨5457,by decide⟩) 128 (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5457_0_0v (by simp) n5457_0_0t8
private theorem n5457_0_0j9 : SpanFeatureComponent (atomOwner ⟨5457,by decide⟩) 128 (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5457_0_0v (by simp) n5457_0_0t9
private theorem n5457_0_0j4 : SpanFeatureComponent (atomOwner ⟨5457,by decide⟩) 128 (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5457_valid endpointValue5458_valid endpointPass5457_4
private theorem n5457_0_0j10 : SpanFeatureComponent (atomOwner ⟨5457,by decide⟩) 128 (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5457_valid endpointValue5458_valid endpointPass5457_10
theorem atomReplay5457 : Numerics.SpanFeatureBounds (atomOwner ⟨5457,by decide⟩) (atomSpan ⟨5457,by decide⟩) (atomLeft ⟨5457,by decide⟩) (atomRight ⟨5457,by decide⟩) := by
  have hs : atomSpan ⟨5457,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5457,by decide⟩ = (⟨3650390531,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5457,by decide⟩ = (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5457_0_0j0
  · exact n5457_0_0j1
  · exact n5457_0_0j2
  · exact n5457_0_0j3
  · exact n5457_0_0j4
  · exact n5457_0_0j5
  · exact n5457_0_0j6
  · exact n5457_0_0j7
  · exact n5457_0_0j8
  · exact n5457_0_0j9
  · exact n5457_0_0j10
private theorem n5458_0_0j0 : SpanFeatureComponent (atomOwner ⟨5458,by decide⟩) 128 (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) (⟨456305957,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5458_0_0v (by simp) n5458_0_0t0
private theorem n5458_0_0j1 : SpanFeatureComponent (atomOwner ⟨5458,by decide⟩) 128 (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) (⟨456305957,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5458_0_0v (by simp) n5458_0_0t1
private theorem n5458_0_0j2 : SpanFeatureComponent (atomOwner ⟨5458,by decide⟩) 128 (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) (⟨456305957,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5458_0_0v (by simp) n5458_0_0t2
private theorem n5458_0_0j3 : SpanFeatureComponent (atomOwner ⟨5458,by decide⟩) 128 (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) (⟨456305957,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5458_0_0v (by simp) n5458_0_0t3
private theorem n5458_0_0j5 : SpanFeatureComponent (atomOwner ⟨5458,by decide⟩) 128 (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) (⟨456305957,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5458_0_0v (by simp) n5458_0_0t5
private theorem n5458_0_0j6 : SpanFeatureComponent (atomOwner ⟨5458,by decide⟩) 128 (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) (⟨456305957,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5458_0_0v (fun _ => activeSpan128) n5458_0_0t6
private theorem n5458_0_0j7 : SpanFeatureComponent (atomOwner ⟨5458,by decide⟩) 128 (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) (⟨456305957,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5458_0_0v (by simp) n5458_0_0t7
private theorem n5458_0_0j8 : SpanFeatureComponent (atomOwner ⟨5458,by decide⟩) 128 (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) (⟨456305957,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5458_0_0v (by simp) n5458_0_0t8
private theorem n5458_0_0j9 : SpanFeatureComponent (atomOwner ⟨5458,by decide⟩) 128 (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) (⟨456305957,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5458_0_0v (by simp) n5458_0_0t9
private theorem n5458_0_0j4 : SpanFeatureComponent (atomOwner ⟨5458,by decide⟩) 128 (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) (⟨456305957,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5458_valid endpointValue5459_valid endpointPass5458_4
private theorem n5458_0_0j10 : SpanFeatureComponent (atomOwner ⟨5458,by decide⟩) 128 (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) (⟨456305957,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5458_valid endpointValue5459_valid endpointPass5458_10
theorem atomReplay5458 : Numerics.SpanFeatureBounds (atomOwner ⟨5458,by decide⟩) (atomSpan ⟨5458,by decide⟩) (atomLeft ⟨5458,by decide⟩) (atomRight ⟨5458,by decide⟩) := by
  have hs : atomSpan ⟨5458,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5458,by decide⟩ = (⟨1081605687,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5458,by decide⟩ = (⟨456305957,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5458_0_0j0
  · exact n5458_0_0j1
  · exact n5458_0_0j2
  · exact n5458_0_0j3
  · exact n5458_0_0j4
  · exact n5458_0_0j5
  · exact n5458_0_0j6
  · exact n5458_0_0j7
  · exact n5458_0_0j8
  · exact n5458_0_0j9
  · exact n5458_0_0j10
private theorem n5459_0_0j0 : SpanFeatureComponent (atomOwner ⟨5459,by decide⟩) 128 (⟨456305957,707788800,by decide,by decide⟩ : ℚ) (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5459_0_0v (by simp) n5459_0_0t0
private theorem n5459_0_0j1 : SpanFeatureComponent (atomOwner ⟨5459,by decide⟩) 128 (⟨456305957,707788800,by decide,by decide⟩ : ℚ) (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5459_0_0v (by simp) n5459_0_0t1
private theorem n5459_0_0j2 : SpanFeatureComponent (atomOwner ⟨5459,by decide⟩) 128 (⟨456305957,707788800,by decide,by decide⟩ : ℚ) (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5459_0_0v (by simp) n5459_0_0t2
private theorem n5459_0_0j3 : SpanFeatureComponent (atomOwner ⟨5459,by decide⟩) 128 (⟨456305957,707788800,by decide,by decide⟩ : ℚ) (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5459_0_0v (by simp) n5459_0_0t3
private theorem n5459_0_0j5 : SpanFeatureComponent (atomOwner ⟨5459,by decide⟩) 128 (⟨456305957,707788800,by decide,by decide⟩ : ℚ) (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5459_0_0v (by simp) n5459_0_0t5
private theorem n5459_0_0j6 : SpanFeatureComponent (atomOwner ⟨5459,by decide⟩) 128 (⟨456305957,707788800,by decide,by decide⟩ : ℚ) (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5459_0_0v (fun _ => activeSpan128) n5459_0_0t6
private theorem n5459_0_0j7 : SpanFeatureComponent (atomOwner ⟨5459,by decide⟩) 128 (⟨456305957,707788800,by decide,by decide⟩ : ℚ) (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5459_0_0v (by simp) n5459_0_0t7
private theorem n5459_0_0j8 : SpanFeatureComponent (atomOwner ⟨5459,by decide⟩) 128 (⟨456305957,707788800,by decide,by decide⟩ : ℚ) (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5459_0_0v (by simp) n5459_0_0t8
private theorem n5459_0_0j9 : SpanFeatureComponent (atomOwner ⟨5459,by decide⟩) 128 (⟨456305957,707788800,by decide,by decide⟩ : ℚ) (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5459_0_0v (by simp) n5459_0_0t9
private theorem n5459_0_0j4 : SpanFeatureComponent (atomOwner ⟨5459,by decide⟩) 128 (⟨456305957,707788800,by decide,by decide⟩ : ℚ) (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5459_valid endpointValue5460_valid endpointPass5459_4
private theorem n5459_0_0j10 : SpanFeatureComponent (atomOwner ⟨5459,by decide⟩) 128 (⟨456305957,707788800,by decide,by decide⟩ : ℚ) (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5459_valid endpointValue5460_valid endpointPass5459_10
theorem atomReplay5459 : Numerics.SpanFeatureBounds (atomOwner ⟨5459,by decide⟩) (atomSpan ⟨5459,by decide⟩) (atomLeft ⟨5459,by decide⟩) (atomRight ⟨5459,by decide⟩) := by
  have hs : atomSpan ⟨5459,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5459,by decide⟩ = (⟨456305957,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5459,by decide⟩ = (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5459_0_0j0
  · exact n5459_0_0j1
  · exact n5459_0_0j2
  · exact n5459_0_0j3
  · exact n5459_0_0j4
  · exact n5459_0_0j5
  · exact n5459_0_0j6
  · exact n5459_0_0j7
  · exact n5459_0_0j8
  · exact n5459_0_0j9
  · exact n5459_0_0j10
private theorem n5460_0_0j0 : SpanFeatureComponent (atomOwner ⟨5460,by decide⟩) 128 (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) (⟨135203851,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5460_0_0v (by simp) n5460_0_0t0
private theorem n5460_0_0j1 : SpanFeatureComponent (atomOwner ⟨5460,by decide⟩) 128 (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) (⟨135203851,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5460_0_0v (by simp) n5460_0_0t1
private theorem n5460_0_0j2 : SpanFeatureComponent (atomOwner ⟨5460,by decide⟩) 128 (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) (⟨135203851,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5460_0_0v (by simp) n5460_0_0t2
private theorem n5460_0_0j3 : SpanFeatureComponent (atomOwner ⟨5460,by decide⟩) 128 (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) (⟨135203851,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5460_0_0v (by simp) n5460_0_0t3
private theorem n5460_0_0j5 : SpanFeatureComponent (atomOwner ⟨5460,by decide⟩) 128 (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) (⟨135203851,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5460_0_0v (by simp) n5460_0_0t5
private theorem n5460_0_0j6 : SpanFeatureComponent (atomOwner ⟨5460,by decide⟩) 128 (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) (⟨135203851,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5460_0_0v (fun _ => activeSpan128) n5460_0_0t6
private theorem n5460_0_0j7 : SpanFeatureComponent (atomOwner ⟨5460,by decide⟩) 128 (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) (⟨135203851,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5460_0_0v (by simp) n5460_0_0t7
private theorem n5460_0_0j8 : SpanFeatureComponent (atomOwner ⟨5460,by decide⟩) 128 (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) (⟨135203851,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5460_0_0v (by simp) n5460_0_0t8
private theorem n5460_0_0j9 : SpanFeatureComponent (atomOwner ⟨5460,by decide⟩) 128 (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) (⟨135203851,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5460_0_0v (by simp) n5460_0_0t9
private theorem n5460_0_0j4 : SpanFeatureComponent (atomOwner ⟨5460,by decide⟩) 128 (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) (⟨135203851,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5460_valid endpointValue5461_valid endpointPass5460_4
private theorem n5460_0_0j10 : SpanFeatureComponent (atomOwner ⟨5460,by decide⟩) 128 (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) (⟨135203851,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5460_valid endpointValue5461_valid endpointPass5460_10
theorem atomReplay5460 : Numerics.SpanFeatureBounds (atomOwner ⟨5460,by decide⟩) (atomSpan ⟨5460,by decide⟩) (atomLeft ⟨5460,by decide⟩) (atomRight ⟨5460,by decide⟩) := by
  have hs : atomSpan ⟨5460,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5460,by decide⟩ = (⟨29203807339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5460,by decide⟩ = (⟨135203851,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5460_0_0j0
  · exact n5460_0_0j1
  · exact n5460_0_0j2
  · exact n5460_0_0j3
  · exact n5460_0_0j4
  · exact n5460_0_0j5
  · exact n5460_0_0j6
  · exact n5460_0_0j7
  · exact n5460_0_0j8
  · exact n5460_0_0j9
  · exact n5460_0_0j10
private theorem n5461_0_0j0 : SpanFeatureComponent (atomOwner ⟨5461,by decide⟩) 128 (⟨135203851,209715200,by decide,by decide⟩ : ℚ) (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5461_0_0v (by simp) n5461_0_0t0
private theorem n5461_0_0j1 : SpanFeatureComponent (atomOwner ⟨5461,by decide⟩) 128 (⟨135203851,209715200,by decide,by decide⟩ : ℚ) (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5461_0_0v (by simp) n5461_0_0t1
private theorem n5461_0_0j2 : SpanFeatureComponent (atomOwner ⟨5461,by decide⟩) 128 (⟨135203851,209715200,by decide,by decide⟩ : ℚ) (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5461_0_0v (by simp) n5461_0_0t2
private theorem n5461_0_0j3 : SpanFeatureComponent (atomOwner ⟨5461,by decide⟩) 128 (⟨135203851,209715200,by decide,by decide⟩ : ℚ) (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5461_0_0v (by simp) n5461_0_0t3
private theorem n5461_0_0j5 : SpanFeatureComponent (atomOwner ⟨5461,by decide⟩) 128 (⟨135203851,209715200,by decide,by decide⟩ : ℚ) (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5461_0_0v (by simp) n5461_0_0t5
private theorem n5461_0_0j6 : SpanFeatureComponent (atomOwner ⟨5461,by decide⟩) 128 (⟨135203851,209715200,by decide,by decide⟩ : ℚ) (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5461_0_0v (fun _ => activeSpan128) n5461_0_0t6
private theorem n5461_0_0j7 : SpanFeatureComponent (atomOwner ⟨5461,by decide⟩) 128 (⟨135203851,209715200,by decide,by decide⟩ : ℚ) (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5461_0_0v (by simp) n5461_0_0t7
private theorem n5461_0_0j8 : SpanFeatureComponent (atomOwner ⟨5461,by decide⟩) 128 (⟨135203851,209715200,by decide,by decide⟩ : ℚ) (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5461_0_0v (by simp) n5461_0_0t8
private theorem n5461_0_0j9 : SpanFeatureComponent (atomOwner ⟨5461,by decide⟩) 128 (⟨135203851,209715200,by decide,by decide⟩ : ℚ) (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5461_0_0v (by simp) n5461_0_0t9
private theorem n5461_0_0j4 : SpanFeatureComponent (atomOwner ⟨5461,by decide⟩) 128 (⟨135203851,209715200,by decide,by decide⟩ : ℚ) (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5461_valid endpointValue5462_valid endpointPass5461_4
private theorem n5461_0_0j10 : SpanFeatureComponent (atomOwner ⟨5461,by decide⟩) 128 (⟨135203851,209715200,by decide,by decide⟩ : ℚ) (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5461_valid endpointValue5462_valid endpointPass5461_10
theorem atomReplay5461 : Numerics.SpanFeatureBounds (atomOwner ⟨5461,by decide⟩) (atomSpan ⟨5461,by decide⟩) (atomLeft ⟨5461,by decide⟩) (atomRight ⟨5461,by decide⟩) := by
  have hs : atomSpan ⟨5461,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5461,by decide⟩ = (⟨135203851,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5461,by decide⟩ = (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5461_0_0j0
  · exact n5461_0_0j1
  · exact n5461_0_0j2
  · exact n5461_0_0j3
  · exact n5461_0_0j4
  · exact n5461_0_0j5
  · exact n5461_0_0j6
  · exact n5461_0_0j7
  · exact n5461_0_0j8
  · exact n5461_0_0j9
  · exact n5461_0_0j10
private theorem n5462_0_0j0 : SpanFeatureComponent (atomOwner ⟨5462,by decide⟩) 128 (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) (⟨7129999,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5462_0_0v (by simp) n5462_0_0t0
private theorem n5462_0_0j1 : SpanFeatureComponent (atomOwner ⟨5462,by decide⟩) 128 (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) (⟨7129999,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5462_0_0v (by simp) n5462_0_0t1
private theorem n5462_0_0j2 : SpanFeatureComponent (atomOwner ⟨5462,by decide⟩) 128 (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) (⟨7129999,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5462_0_0v (by simp) n5462_0_0t2
private theorem n5462_0_0j3 : SpanFeatureComponent (atomOwner ⟨5462,by decide⟩) 128 (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) (⟨7129999,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5462_0_0v (by simp) n5462_0_0t3
private theorem n5462_0_0j5 : SpanFeatureComponent (atomOwner ⟨5462,by decide⟩) 128 (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) (⟨7129999,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5462_0_0v (by simp) n5462_0_0t5
private theorem n5462_0_0j6 : SpanFeatureComponent (atomOwner ⟨5462,by decide⟩) 128 (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) (⟨7129999,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5462_0_0v (fun _ => activeSpan128) n5462_0_0t6
private theorem n5462_0_0j7 : SpanFeatureComponent (atomOwner ⟨5462,by decide⟩) 128 (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) (⟨7129999,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5462_0_0v (by simp) n5462_0_0t7
private theorem n5462_0_0j8 : SpanFeatureComponent (atomOwner ⟨5462,by decide⟩) 128 (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) (⟨7129999,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5462_0_0v (by simp) n5462_0_0t8
private theorem n5462_0_0j9 : SpanFeatureComponent (atomOwner ⟨5462,by decide⟩) 128 (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) (⟨7129999,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5462_0_0v (by simp) n5462_0_0t9
private theorem n5462_0_0j4 : SpanFeatureComponent (atomOwner ⟨5462,by decide⟩) 128 (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) (⟨7129999,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5462_valid endpointValue5463_valid endpointPass5462_4
private theorem n5462_0_0j10 : SpanFeatureComponent (atomOwner ⟨5462,by decide⟩) 128 (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) (⟨7129999,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5462_valid endpointValue5463_valid endpointPass5462_10
theorem atomReplay5462 : Numerics.SpanFeatureBounds (atomOwner ⟨5462,by decide⟩) (atomSpan ⟨5462,by decide⟩) (atomLeft ⟨5462,by decide⟩) (atomRight ⟨5462,by decide⟩) := by
  have hs : atomSpan ⟨5462,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5462,by decide⟩ = (⟨29204254673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5462,by decide⟩ = (⟨7129999,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5462_0_0j0
  · exact n5462_0_0j1
  · exact n5462_0_0j2
  · exact n5462_0_0j3
  · exact n5462_0_0j4
  · exact n5462_0_0j5
  · exact n5462_0_0j6
  · exact n5462_0_0j7
  · exact n5462_0_0j8
  · exact n5462_0_0j9
  · exact n5462_0_0j10
private theorem n5463_0_0j0 : SpanFeatureComponent (atomOwner ⟨5463,by decide⟩) 128 (⟨7129999,11059200,by decide,by decide⟩ : ℚ) (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5463_0_0v (by simp) n5463_0_0t0
private theorem n5463_0_0j1 : SpanFeatureComponent (atomOwner ⟨5463,by decide⟩) 128 (⟨7129999,11059200,by decide,by decide⟩ : ℚ) (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5463_0_0v (by simp) n5463_0_0t1
private theorem n5463_0_0j2 : SpanFeatureComponent (atomOwner ⟨5463,by decide⟩) 128 (⟨7129999,11059200,by decide,by decide⟩ : ℚ) (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5463_0_0v (by simp) n5463_0_0t2
private theorem n5463_0_0j3 : SpanFeatureComponent (atomOwner ⟨5463,by decide⟩) 128 (⟨7129999,11059200,by decide,by decide⟩ : ℚ) (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5463_0_0v (by simp) n5463_0_0t3
private theorem n5463_0_0j5 : SpanFeatureComponent (atomOwner ⟨5463,by decide⟩) 128 (⟨7129999,11059200,by decide,by decide⟩ : ℚ) (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5463_0_0v (by simp) n5463_0_0t5
private theorem n5463_0_0j6 : SpanFeatureComponent (atomOwner ⟨5463,by decide⟩) 128 (⟨7129999,11059200,by decide,by decide⟩ : ℚ) (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5463_0_0v (fun _ => activeSpan128) n5463_0_0t6
private theorem n5463_0_0j7 : SpanFeatureComponent (atomOwner ⟨5463,by decide⟩) 128 (⟨7129999,11059200,by decide,by decide⟩ : ℚ) (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5463_0_0v (by simp) n5463_0_0t7
private theorem n5463_0_0j8 : SpanFeatureComponent (atomOwner ⟨5463,by decide⟩) 128 (⟨7129999,11059200,by decide,by decide⟩ : ℚ) (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5463_0_0v (by simp) n5463_0_0t8
private theorem n5463_0_0j9 : SpanFeatureComponent (atomOwner ⟨5463,by decide⟩) 128 (⟨7129999,11059200,by decide,by decide⟩ : ℚ) (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5463_0_0v (by simp) n5463_0_0t9
private theorem n5463_0_0j4 : SpanFeatureComponent (atomOwner ⟨5463,by decide⟩) 128 (⟨7129999,11059200,by decide,by decide⟩ : ℚ) (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5463_valid endpointValue5464_valid endpointPass5463_4
private theorem n5463_0_0j10 : SpanFeatureComponent (atomOwner ⟨5463,by decide⟩) 128 (⟨7129999,11059200,by decide,by decide⟩ : ℚ) (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5463_valid endpointValue5464_valid endpointPass5463_10
theorem atomReplay5463 : Numerics.SpanFeatureBounds (atomOwner ⟨5463,by decide⟩) (atomSpan ⟨5463,by decide⟩) (atomLeft ⟨5463,by decide⟩) (atomRight ⟨5463,by decide⟩) := by
  have hs : atomSpan ⟨5463,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5463,by decide⟩ = (⟨7129999,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5463,by decide⟩ = (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5463_0_0j0
  · exact n5463_0_0j1
  · exact n5463_0_0j2
  · exact n5463_0_0j3
  · exact n5463_0_0j4
  · exact n5463_0_0j5
  · exact n5463_0_0j6
  · exact n5463_0_0j7
  · exact n5463_0_0j8
  · exact n5463_0_0j9
  · exact n5463_0_0j10
private theorem n5464_0_0j0 : SpanFeatureComponent (atomOwner ⟨5464,by decide⟩) 128 (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5464_0_0v (by simp) n5464_0_0t0
private theorem n5464_0_0j1 : SpanFeatureComponent (atomOwner ⟨5464,by decide⟩) 128 (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5464_0_0v (by simp) n5464_0_0t1
private theorem n5464_0_0j2 : SpanFeatureComponent (atomOwner ⟨5464,by decide⟩) 128 (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5464_0_0v (by simp) n5464_0_0t2
private theorem n5464_0_0j3 : SpanFeatureComponent (atomOwner ⟨5464,by decide⟩) 128 (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5464_0_0v (by simp) n5464_0_0t3
private theorem n5464_0_0j5 : SpanFeatureComponent (atomOwner ⟨5464,by decide⟩) 128 (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5464_0_0v (by simp) n5464_0_0t5
private theorem n5464_0_0j6 : SpanFeatureComponent (atomOwner ⟨5464,by decide⟩) 128 (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5464_0_0v (fun _ => activeSpan128) n5464_0_0t6
private theorem n5464_0_0j7 : SpanFeatureComponent (atomOwner ⟨5464,by decide⟩) 128 (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5464_0_0v (by simp) n5464_0_0t7
private theorem n5464_0_0j8 : SpanFeatureComponent (atomOwner ⟨5464,by decide⟩) 128 (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5464_0_0v (by simp) n5464_0_0t8
private theorem n5464_0_0j9 : SpanFeatureComponent (atomOwner ⟨5464,by decide⟩) 128 (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5464_0_0v (by simp) n5464_0_0t9
private theorem n5464_0_0j4 : SpanFeatureComponent (atomOwner ⟨5464,by decide⟩) 128 (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5464_valid endpointValue5465_valid endpointPass5464_4
private theorem n5464_0_0j10 : SpanFeatureComponent (atomOwner ⟨5464,by decide⟩) 128 (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5464_valid endpointValue5465_valid endpointPass5464_10
theorem atomReplay5464 : Numerics.SpanFeatureBounds (atomOwner ⟨5464,by decide⟩) (atomSpan ⟨5464,by decide⟩) (atomLeft ⟨5464,by decide⟩) (atomRight ⟨5464,by decide⟩) := by
  have hs : atomSpan ⟨5464,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5464,by decide⟩ = (⟨3650614183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5464,by decide⟩ = (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5464_0_0j0
  · exact n5464_0_0j1
  · exact n5464_0_0j2
  · exact n5464_0_0j3
  · exact n5464_0_0j4
  · exact n5464_0_0j5
  · exact n5464_0_0j6
  · exact n5464_0_0j7
  · exact n5464_0_0j8
  · exact n5464_0_0j9
  · exact n5464_0_0j10
private theorem n5465_0_0j0 : SpanFeatureComponent (atomOwner ⟨5465,by decide⟩) 128 (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) (⟨16901241,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5465_0_0v (by simp) n5465_0_0t0
private theorem n5465_0_0j1 : SpanFeatureComponent (atomOwner ⟨5465,by decide⟩) 128 (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) (⟨16901241,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5465_0_0v (by simp) n5465_0_0t1
private theorem n5465_0_0j2 : SpanFeatureComponent (atomOwner ⟨5465,by decide⟩) 128 (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) (⟨16901241,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5465_0_0v (by simp) n5465_0_0t2
private theorem n5465_0_0j3 : SpanFeatureComponent (atomOwner ⟨5465,by decide⟩) 128 (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) (⟨16901241,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5465_0_0v (by simp) n5465_0_0t3
private theorem n5465_0_0j5 : SpanFeatureComponent (atomOwner ⟨5465,by decide⟩) 128 (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) (⟨16901241,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5465_0_0v (by simp) n5465_0_0t5
private theorem n5465_0_0j6 : SpanFeatureComponent (atomOwner ⟨5465,by decide⟩) 128 (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) (⟨16901241,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5465_0_0v (fun _ => activeSpan128) n5465_0_0t6
private theorem n5465_0_0j7 : SpanFeatureComponent (atomOwner ⟨5465,by decide⟩) 128 (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) (⟨16901241,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5465_0_0v (by simp) n5465_0_0t7
private theorem n5465_0_0j8 : SpanFeatureComponent (atomOwner ⟨5465,by decide⟩) 128 (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) (⟨16901241,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5465_0_0v (by simp) n5465_0_0t8
private theorem n5465_0_0j9 : SpanFeatureComponent (atomOwner ⟨5465,by decide⟩) 128 (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) (⟨16901241,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5465_0_0v (by simp) n5465_0_0t9
private theorem n5465_0_0j4 : SpanFeatureComponent (atomOwner ⟨5465,by decide⟩) 128 (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) (⟨16901241,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5465_valid endpointValue5466_valid endpointPass5465_4
private theorem n5465_0_0j10 : SpanFeatureComponent (atomOwner ⟨5465,by decide⟩) 128 (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) (⟨16901241,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5465_valid endpointValue5466_valid endpointPass5465_10
theorem atomReplay5465 : Numerics.SpanFeatureBounds (atomOwner ⟨5465,by decide⟩) (atomSpan ⟨5465,by decide⟩) (atomLeft ⟨5465,by decide⟩) (atomRight ⟨5465,by decide⟩) := by
  have hs : atomSpan ⟨5465,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5465,by decide⟩ = (⟨29205129781,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5465,by decide⟩ = (⟨16901241,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5465_0_0j0
  · exact n5465_0_0j1
  · exact n5465_0_0j2
  · exact n5465_0_0j3
  · exact n5465_0_0j4
  · exact n5465_0_0j5
  · exact n5465_0_0j6
  · exact n5465_0_0j7
  · exact n5465_0_0j8
  · exact n5465_0_0j9
  · exact n5465_0_0j10
private theorem n5466_0_0j0 : SpanFeatureComponent (atomOwner ⟨5466,by decide⟩) 128 (⟨16901241,26214400,by decide,by decide⟩ : ℚ) (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5466_0_0v (by simp) n5466_0_0t0
private theorem n5466_0_0j1 : SpanFeatureComponent (atomOwner ⟨5466,by decide⟩) 128 (⟨16901241,26214400,by decide,by decide⟩ : ℚ) (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5466_0_0v (by simp) n5466_0_0t1
private theorem n5466_0_0j2 : SpanFeatureComponent (atomOwner ⟨5466,by decide⟩) 128 (⟨16901241,26214400,by decide,by decide⟩ : ℚ) (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5466_0_0v (by simp) n5466_0_0t2
private theorem n5466_0_0j3 : SpanFeatureComponent (atomOwner ⟨5466,by decide⟩) 128 (⟨16901241,26214400,by decide,by decide⟩ : ℚ) (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5466_0_0v (by simp) n5466_0_0t3
private theorem n5466_0_0j5 : SpanFeatureComponent (atomOwner ⟨5466,by decide⟩) 128 (⟨16901241,26214400,by decide,by decide⟩ : ℚ) (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5466_0_0v (by simp) n5466_0_0t5
private theorem n5466_0_0j6 : SpanFeatureComponent (atomOwner ⟨5466,by decide⟩) 128 (⟨16901241,26214400,by decide,by decide⟩ : ℚ) (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5466_0_0v (fun _ => activeSpan128) n5466_0_0t6
private theorem n5466_0_0j7 : SpanFeatureComponent (atomOwner ⟨5466,by decide⟩) 128 (⟨16901241,26214400,by decide,by decide⟩ : ℚ) (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5466_0_0v (by simp) n5466_0_0t7
private theorem n5466_0_0j8 : SpanFeatureComponent (atomOwner ⟨5466,by decide⟩) 128 (⟨16901241,26214400,by decide,by decide⟩ : ℚ) (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5466_0_0v (by simp) n5466_0_0t8
private theorem n5466_0_0j9 : SpanFeatureComponent (atomOwner ⟨5466,by decide⟩) 128 (⟨16901241,26214400,by decide,by decide⟩ : ℚ) (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5466_0_0v (by simp) n5466_0_0t9
private theorem n5466_0_0j4 : SpanFeatureComponent (atomOwner ⟨5466,by decide⟩) 128 (⟨16901241,26214400,by decide,by decide⟩ : ℚ) (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5466_valid endpointValue5467_valid endpointPass5466_4
private theorem n5466_0_0j10 : SpanFeatureComponent (atomOwner ⟨5466,by decide⟩) 128 (⟨16901241,26214400,by decide,by decide⟩ : ℚ) (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5466_valid endpointValue5467_valid endpointPass5466_10
theorem atomReplay5466 : Numerics.SpanFeatureBounds (atomOwner ⟨5466,by decide⟩) (atomSpan ⟨5466,by decide⟩) (atomLeft ⟨5466,by decide⟩) (atomRight ⟨5466,by decide⟩) := by
  have hs : atomSpan ⟨5466,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5466,by decide⟩ = (⟨16901241,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5466,by decide⟩ = (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5466_0_0j0
  · exact n5466_0_0j1
  · exact n5466_0_0j2
  · exact n5466_0_0j3
  · exact n5466_0_0j4
  · exact n5466_0_0j5
  · exact n5466_0_0j6
  · exact n5466_0_0j7
  · exact n5466_0_0j8
  · exact n5466_0_0j9
  · exact n5466_0_0j10
private theorem n5467_0_0j0 : SpanFeatureComponent (atomOwner ⟨5467,by decide⟩) 128 (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) (⟨57043333,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5467_0_0v (by simp) n5467_0_0t0
private theorem n5467_0_0j1 : SpanFeatureComponent (atomOwner ⟨5467,by decide⟩) 128 (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) (⟨57043333,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5467_0_0v (by simp) n5467_0_0t1
private theorem n5467_0_0j2 : SpanFeatureComponent (atomOwner ⟨5467,by decide⟩) 128 (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) (⟨57043333,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5467_0_0v (by simp) n5467_0_0t2
private theorem n5467_0_0j3 : SpanFeatureComponent (atomOwner ⟨5467,by decide⟩) 128 (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) (⟨57043333,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5467_0_0v (by simp) n5467_0_0t3
private theorem n5467_0_0j5 : SpanFeatureComponent (atomOwner ⟨5467,by decide⟩) 128 (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) (⟨57043333,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5467_0_0v (by simp) n5467_0_0t5
private theorem n5467_0_0j6 : SpanFeatureComponent (atomOwner ⟨5467,by decide⟩) 128 (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) (⟨57043333,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5467_0_0v (fun _ => activeSpan128) n5467_0_0t6
private theorem n5467_0_0j7 : SpanFeatureComponent (atomOwner ⟨5467,by decide⟩) 128 (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) (⟨57043333,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5467_0_0v (by simp) n5467_0_0t7
private theorem n5467_0_0j8 : SpanFeatureComponent (atomOwner ⟨5467,by decide⟩) 128 (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) (⟨57043333,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5467_0_0v (by simp) n5467_0_0t8
private theorem n5467_0_0j9 : SpanFeatureComponent (atomOwner ⟨5467,by decide⟩) 128 (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) (⟨57043333,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5467_0_0v (by simp) n5467_0_0t9
private theorem n5467_0_0j4 : SpanFeatureComponent (atomOwner ⟨5467,by decide⟩) 128 (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) (⟨57043333,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5467_valid endpointValue5468_valid endpointPass5467_4
private theorem n5467_0_0j10 : SpanFeatureComponent (atomOwner ⟨5467,by decide⟩) 128 (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) (⟨57043333,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5467_valid endpointValue5468_valid endpointPass5467_10
theorem atomReplay5467 : Numerics.SpanFeatureBounds (atomOwner ⟨5467,by decide⟩) (atomSpan ⟨5467,by decide⟩) (atomLeft ⟨5467,by decide⟩) (atomRight ⟨5467,by decide⟩) := by
  have hs : atomSpan ⟨5467,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5467,by decide⟩ = (⟨3650721101,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5467,by decide⟩ = (⟨57043333,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5467_0_0j0
  · exact n5467_0_0j1
  · exact n5467_0_0j2
  · exact n5467_0_0j3
  · exact n5467_0_0j4
  · exact n5467_0_0j5
  · exact n5467_0_0j6
  · exact n5467_0_0j7
  · exact n5467_0_0j8
  · exact n5467_0_0j9
  · exact n5467_0_0j10
private theorem n5468_0_0j0 : SpanFeatureComponent (atomOwner ⟨5468,by decide⟩) 128 (⟨57043333,88473600,by decide,by decide⟩ : ℚ) (⟨135215729,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5468_0_0v (by simp) n5468_0_0t0
private theorem n5468_0_0j1 : SpanFeatureComponent (atomOwner ⟨5468,by decide⟩) 128 (⟨57043333,88473600,by decide,by decide⟩ : ℚ) (⟨135215729,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5468_0_0v (by simp) n5468_0_0t1
private theorem n5468_0_0j2 : SpanFeatureComponent (atomOwner ⟨5468,by decide⟩) 128 (⟨57043333,88473600,by decide,by decide⟩ : ℚ) (⟨135215729,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5468_0_0v (by simp) n5468_0_0t2
private theorem n5468_0_0j3 : SpanFeatureComponent (atomOwner ⟨5468,by decide⟩) 128 (⟨57043333,88473600,by decide,by decide⟩ : ℚ) (⟨135215729,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5468_0_0v (by simp) n5468_0_0t3
private theorem n5468_0_0j5 : SpanFeatureComponent (atomOwner ⟨5468,by decide⟩) 128 (⟨57043333,88473600,by decide,by decide⟩ : ℚ) (⟨135215729,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5468_0_0v (by simp) n5468_0_0t5
private theorem n5468_0_0j6 : SpanFeatureComponent (atomOwner ⟨5468,by decide⟩) 128 (⟨57043333,88473600,by decide,by decide⟩ : ℚ) (⟨135215729,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5468_0_0v (fun _ => activeSpan128) n5468_0_0t6
private theorem n5468_0_0j7 : SpanFeatureComponent (atomOwner ⟨5468,by decide⟩) 128 (⟨57043333,88473600,by decide,by decide⟩ : ℚ) (⟨135215729,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5468_0_0v (by simp) n5468_0_0t7
private theorem n5468_0_0j8 : SpanFeatureComponent (atomOwner ⟨5468,by decide⟩) 128 (⟨57043333,88473600,by decide,by decide⟩ : ℚ) (⟨135215729,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5468_0_0v (by simp) n5468_0_0t8
private theorem n5468_0_0j9 : SpanFeatureComponent (atomOwner ⟨5468,by decide⟩) 128 (⟨57043333,88473600,by decide,by decide⟩ : ℚ) (⟨135215729,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5468_0_0v (by simp) n5468_0_0t9
private theorem n5468_0_0j4 : SpanFeatureComponent (atomOwner ⟨5468,by decide⟩) 128 (⟨57043333,88473600,by decide,by decide⟩ : ℚ) (⟨135215729,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5468_valid endpointValue5469_valid endpointPass5468_4
private theorem n5468_0_0j10 : SpanFeatureComponent (atomOwner ⟨5468,by decide⟩) 128 (⟨57043333,88473600,by decide,by decide⟩ : ℚ) (⟨135215729,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5468_valid endpointValue5469_valid endpointPass5468_10
theorem atomReplay5468 : Numerics.SpanFeatureBounds (atomOwner ⟨5468,by decide⟩) (atomSpan ⟨5468,by decide⟩) (atomLeft ⟨5468,by decide⟩) (atomRight ⟨5468,by decide⟩) := by
  have hs : atomSpan ⟨5468,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5468,by decide⟩ = (⟨57043333,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5468,by decide⟩ = (⟨135215729,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5468_0_0j0
  · exact n5468_0_0j1
  · exact n5468_0_0j2
  · exact n5468_0_0j3
  · exact n5468_0_0j4
  · exact n5468_0_0j5
  · exact n5468_0_0j6
  · exact n5468_0_0j7
  · exact n5468_0_0j8
  · exact n5468_0_0j9
  · exact n5468_0_0j10
private theorem n5469_0_0j0 : SpanFeatureComponent (atomOwner ⟨5469,by decide⟩) 128 (⟨135215729,209715200,by decide,by decide⟩ : ℚ) (⟨456359401,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5469_0_0v (by simp) n5469_0_0t0
private theorem n5469_0_0j1 : SpanFeatureComponent (atomOwner ⟨5469,by decide⟩) 128 (⟨135215729,209715200,by decide,by decide⟩ : ℚ) (⟨456359401,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5469_0_0v (by simp) n5469_0_0t1
private theorem n5469_0_0j2 : SpanFeatureComponent (atomOwner ⟨5469,by decide⟩) 128 (⟨135215729,209715200,by decide,by decide⟩ : ℚ) (⟨456359401,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5469_0_0v (by simp) n5469_0_0t2
private theorem n5469_0_0j3 : SpanFeatureComponent (atomOwner ⟨5469,by decide⟩) 128 (⟨135215729,209715200,by decide,by decide⟩ : ℚ) (⟨456359401,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5469_0_0v (by simp) n5469_0_0t3
private theorem n5469_0_0j5 : SpanFeatureComponent (atomOwner ⟨5469,by decide⟩) 128 (⟨135215729,209715200,by decide,by decide⟩ : ℚ) (⟨456359401,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5469_0_0v (by simp) n5469_0_0t5
private theorem n5469_0_0j6 : SpanFeatureComponent (atomOwner ⟨5469,by decide⟩) 128 (⟨135215729,209715200,by decide,by decide⟩ : ℚ) (⟨456359401,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5469_0_0v (fun _ => activeSpan128) n5469_0_0t6
private theorem n5469_0_0j7 : SpanFeatureComponent (atomOwner ⟨5469,by decide⟩) 128 (⟨135215729,209715200,by decide,by decide⟩ : ℚ) (⟨456359401,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5469_0_0v (by simp) n5469_0_0t7
private theorem n5469_0_0j8 : SpanFeatureComponent (atomOwner ⟨5469,by decide⟩) 128 (⟨135215729,209715200,by decide,by decide⟩ : ℚ) (⟨456359401,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5469_0_0v (by simp) n5469_0_0t8
private theorem n5469_0_0j9 : SpanFeatureComponent (atomOwner ⟨5469,by decide⟩) 128 (⟨135215729,209715200,by decide,by decide⟩ : ℚ) (⟨456359401,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5469_0_0v (by simp) n5469_0_0t9
private theorem n5469_0_0j4 : SpanFeatureComponent (atomOwner ⟨5469,by decide⟩) 128 (⟨135215729,209715200,by decide,by decide⟩ : ℚ) (⟨456359401,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5469_valid endpointValue5470_valid endpointPass5469_4
private theorem n5469_0_0j10 : SpanFeatureComponent (atomOwner ⟨5469,by decide⟩) 128 (⟨135215729,209715200,by decide,by decide⟩ : ℚ) (⟨456359401,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5469_valid endpointValue5470_valid endpointPass5469_10
theorem atomReplay5469 : Numerics.SpanFeatureBounds (atomOwner ⟨5469,by decide⟩) (atomSpan ⟨5469,by decide⟩) (atomLeft ⟨5469,by decide⟩) (atomRight ⟨5469,by decide⟩) := by
  have hs : atomSpan ⟨5469,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5469,by decide⟩ = (⟨135215729,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5469,by decide⟩ = (⟨456359401,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5469_0_0j0
  · exact n5469_0_0j1
  · exact n5469_0_0j2
  · exact n5469_0_0j3
  · exact n5469_0_0j4
  · exact n5469_0_0j5
  · exact n5469_0_0j6
  · exact n5469_0_0j7
  · exact n5469_0_0j8
  · exact n5469_0_0j9
  · exact n5469_0_0j10
private theorem n5470_0_0j0 : SpanFeatureComponent (atomOwner ⟨5470,by decide⟩) 128 (⟨456359401,707788800,by decide,by decide⟩ : ℚ) (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5470_0_0v (by simp) n5470_0_0t0
private theorem n5470_0_0j1 : SpanFeatureComponent (atomOwner ⟨5470,by decide⟩) 128 (⟨456359401,707788800,by decide,by decide⟩ : ℚ) (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5470_0_0v (by simp) n5470_0_0t1
private theorem n5470_0_0j2 : SpanFeatureComponent (atomOwner ⟨5470,by decide⟩) 128 (⟨456359401,707788800,by decide,by decide⟩ : ℚ) (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5470_0_0v (by simp) n5470_0_0t2
private theorem n5470_0_0j3 : SpanFeatureComponent (atomOwner ⟨5470,by decide⟩) 128 (⟨456359401,707788800,by decide,by decide⟩ : ℚ) (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5470_0_0v (by simp) n5470_0_0t3
private theorem n5470_0_0j5 : SpanFeatureComponent (atomOwner ⟨5470,by decide⟩) 128 (⟨456359401,707788800,by decide,by decide⟩ : ℚ) (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5470_0_0v (by simp) n5470_0_0t5
private theorem n5470_0_0j6 : SpanFeatureComponent (atomOwner ⟨5470,by decide⟩) 128 (⟨456359401,707788800,by decide,by decide⟩ : ℚ) (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5470_0_0v (fun _ => activeSpan128) n5470_0_0t6
private theorem n5470_0_0j7 : SpanFeatureComponent (atomOwner ⟨5470,by decide⟩) 128 (⟨456359401,707788800,by decide,by decide⟩ : ℚ) (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5470_0_0v (by simp) n5470_0_0t7
private theorem n5470_0_0j8 : SpanFeatureComponent (atomOwner ⟨5470,by decide⟩) 128 (⟨456359401,707788800,by decide,by decide⟩ : ℚ) (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5470_0_0v (by simp) n5470_0_0t8
private theorem n5470_0_0j9 : SpanFeatureComponent (atomOwner ⟨5470,by decide⟩) 128 (⟨456359401,707788800,by decide,by decide⟩ : ℚ) (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5470_0_0v (by simp) n5470_0_0t9
private theorem n5470_0_0j4 : SpanFeatureComponent (atomOwner ⟨5470,by decide⟩) 128 (⟨456359401,707788800,by decide,by decide⟩ : ℚ) (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5470_valid endpointValue5471_valid endpointPass5470_4
private theorem n5470_0_0j10 : SpanFeatureComponent (atomOwner ⟨5470,by decide⟩) 128 (⟨456359401,707788800,by decide,by decide⟩ : ℚ) (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5470_valid endpointValue5471_valid endpointPass5470_10
theorem atomReplay5470 : Numerics.SpanFeatureBounds (atomOwner ⟨5470,by decide⟩) (atomSpan ⟨5470,by decide⟩) (atomLeft ⟨5470,by decide⟩) (atomRight ⟨5470,by decide⟩) := by
  have hs : atomSpan ⟨5470,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5470,by decide⟩ = (⟨456359401,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5470,by decide⟩ = (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5470_0_0j0
  · exact n5470_0_0j1
  · exact n5470_0_0j2
  · exact n5470_0_0j3
  · exact n5470_0_0j4
  · exact n5470_0_0j5
  · exact n5470_0_0j6
  · exact n5470_0_0j7
  · exact n5470_0_0j8
  · exact n5470_0_0j9
  · exact n5470_0_0j10
private theorem n5471_0_0j0 : SpanFeatureComponent (atomOwner ⟨5471,by decide⟩) 128 (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) (⟨33013,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5471_0_0v (by simp) n5471_0_0t0
private theorem n5471_0_0j1 : SpanFeatureComponent (atomOwner ⟨5471,by decide⟩) 128 (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) (⟨33013,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5471_0_0v (by simp) n5471_0_0t1
private theorem n5471_0_0j2 : SpanFeatureComponent (atomOwner ⟨5471,by decide⟩) 128 (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) (⟨33013,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5471_0_0v (by simp) n5471_0_0t2
private theorem n5471_0_0j3 : SpanFeatureComponent (atomOwner ⟨5471,by decide⟩) 128 (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) (⟨33013,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5471_0_0v (by simp) n5471_0_0t3
private theorem n5471_0_0j5 : SpanFeatureComponent (atomOwner ⟨5471,by decide⟩) 128 (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) (⟨33013,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5471_0_0v (by simp) n5471_0_0t5
private theorem n5471_0_0j6 : SpanFeatureComponent (atomOwner ⟨5471,by decide⟩) 128 (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) (⟨33013,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5471_0_0v (fun _ => activeSpan128) n5471_0_0t6
private theorem n5471_0_0j7 : SpanFeatureComponent (atomOwner ⟨5471,by decide⟩) 128 (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) (⟨33013,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5471_0_0v (by simp) n5471_0_0t7
private theorem n5471_0_0j8 : SpanFeatureComponent (atomOwner ⟨5471,by decide⟩) 128 (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) (⟨33013,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5471_0_0v (by simp) n5471_0_0t8
private theorem n5471_0_0j9 : SpanFeatureComponent (atomOwner ⟨5471,by decide⟩) 128 (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) (⟨33013,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5471_0_0v (by simp) n5471_0_0t9
private theorem n5471_0_0j4 : SpanFeatureComponent (atomOwner ⟨5471,by decide⟩) 128 (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) (⟨33013,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5471_valid endpointValue5472_valid endpointPass5471_4
private theorem n5471_0_0j10 : SpanFeatureComponent (atomOwner ⟨5471,by decide⟩) 128 (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) (⟨33013,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5471_valid endpointValue5472_valid endpointPass5471_10
theorem atomReplay5471 : Numerics.SpanFeatureBounds (atomOwner ⟨5471,by decide⟩) (atomSpan ⟨5471,by decide⟩) (atomLeft ⟨5471,by decide⟩) (atomRight ⟨5471,by decide⟩) := by
  have hs : atomSpan ⟨5471,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5471,by decide⟩ = (⟨3650924881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5471,by decide⟩ = (⟨33013,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5471_0_0j0
  · exact n5471_0_0j1
  · exact n5471_0_0j2
  · exact n5471_0_0j3
  · exact n5471_0_0j4
  · exact n5471_0_0j5
  · exact n5471_0_0j6
  · exact n5471_0_0j7
  · exact n5471_0_0j8
  · exact n5471_0_0j9
  · exact n5471_0_0j10

theorem replayPart170 : CoversIndices AtomReplayed 5440 5472 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5440 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5440
  · intro h
    exact atomReplay5441
  · intro h
    exact atomReplay5442
  · intro h
    exact atomReplay5443
  · intro h
    exact atomReplay5444
  · intro h
    exact atomReplay5445
  · intro h
    exact atomReplay5446
  · intro h
    exact atomReplay5447
  · intro h
    exact atomReplay5448
  · intro h
    exact atomReplay5449
  · intro h
    exact atomReplay5450
  · intro h
    exact atomReplay5451
  · intro h
    exact atomReplay5452
  · intro h
    exact atomReplay5453
  · intro h
    exact atomReplay5454
  · intro h
    exact atomReplay5455
  · intro h
    exact atomReplay5456
  · intro h
    exact atomReplay5457
  · intro h
    exact atomReplay5458
  · intro h
    exact atomReplay5459
  · intro h
    exact atomReplay5460
  · intro h
    exact atomReplay5461
  · intro h
    exact atomReplay5462
  · intro h
    exact atomReplay5463
  · intro h
    exact atomReplay5464
  · intro h
    exact atomReplay5465
  · intro h
    exact atomReplay5466
  · intro h
    exact atomReplay5467
  · intro h
    exact atomReplay5468
  · intro h
    exact atomReplay5469
  · intro h
    exact atomReplay5470
  · intro h
    exact atomReplay5471
end Frankl.CertificateFeature
