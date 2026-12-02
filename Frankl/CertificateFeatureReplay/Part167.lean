import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part167
import Frankl.CertificateFeatureReplay.Part165
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5344_0_0j0 : SpanFeatureComponent (atomOwner ⟨5344,by decide⟩) 128 (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5344_0_0v (by simp) n5344_0_0t0
private theorem n5344_0_0j1 : SpanFeatureComponent (atomOwner ⟨5344,by decide⟩) 128 (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5344_0_0v (by simp) n5344_0_0t1
private theorem n5344_0_0j2 : SpanFeatureComponent (atomOwner ⟨5344,by decide⟩) 128 (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5344_0_0v (by simp) n5344_0_0t2
private theorem n5344_0_0j3 : SpanFeatureComponent (atomOwner ⟨5344,by decide⟩) 128 (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5344_0_0v (by simp) n5344_0_0t3
private theorem n5344_0_0j5 : SpanFeatureComponent (atomOwner ⟨5344,by decide⟩) 128 (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5344_0_0v (by simp) n5344_0_0t5
private theorem n5344_0_0j6 : SpanFeatureComponent (atomOwner ⟨5344,by decide⟩) 128 (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5344_0_0v (fun _ => activeSpan128) n5344_0_0t6
private theorem n5344_0_0j7 : SpanFeatureComponent (atomOwner ⟨5344,by decide⟩) 128 (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5344_0_0v (by simp) n5344_0_0t7
private theorem n5344_0_0j8 : SpanFeatureComponent (atomOwner ⟨5344,by decide⟩) 128 (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5344_0_0v (by simp) n5344_0_0t8
private theorem n5344_0_0j9 : SpanFeatureComponent (atomOwner ⟨5344,by decide⟩) 128 (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5344_0_0v (by simp) n5344_0_0t9
private theorem n5344_0_0j4 : SpanFeatureComponent (atomOwner ⟨5344,by decide⟩) 128 (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5344_valid endpointValue5345_valid endpointPass5344_4
private theorem n5344_0_0j10 : SpanFeatureComponent (atomOwner ⟨5344,by decide⟩) 128 (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5344_valid endpointValue5345_valid endpointPass5344_10
theorem atomReplay5344 : Numerics.SpanFeatureBounds (atomOwner ⟨5344,by decide⟩) (atomSpan ⟨5344,by decide⟩) (atomLeft ⟨5344,by decide⟩) (atomRight ⟨5344,by decide⟩) := by
  have hs : atomSpan ⟨5344,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5344,by decide⟩ = (⟨1080310229,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5344,by decide⟩ = (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5344_0_0j0
  · exact n5344_0_0j1
  · exact n5344_0_0j2
  · exact n5344_0_0j3
  · exact n5344_0_0j4
  · exact n5344_0_0j5
  · exact n5344_0_0j6
  · exact n5344_0_0j7
  · exact n5344_0_0j8
  · exact n5344_0_0j9
  · exact n5344_0_0j10
private theorem n5345_0_0j0 : SpanFeatureComponent (atomOwner ⟨5345,by decide⟩) 128 (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5345_0_0v (by simp) n5345_0_0t0
private theorem n5345_0_0j1 : SpanFeatureComponent (atomOwner ⟨5345,by decide⟩) 128 (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5345_0_0v (by simp) n5345_0_0t1
private theorem n5345_0_0j2 : SpanFeatureComponent (atomOwner ⟨5345,by decide⟩) 128 (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5345_0_0v (by simp) n5345_0_0t2
private theorem n5345_0_0j3 : SpanFeatureComponent (atomOwner ⟨5345,by decide⟩) 128 (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5345_0_0v (by simp) n5345_0_0t3
private theorem n5345_0_0j5 : SpanFeatureComponent (atomOwner ⟨5345,by decide⟩) 128 (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5345_0_0v (by simp) n5345_0_0t5
private theorem n5345_0_0j6 : SpanFeatureComponent (atomOwner ⟨5345,by decide⟩) 128 (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5345_0_0v (fun _ => activeSpan128) n5345_0_0t6
private theorem n5345_0_0j7 : SpanFeatureComponent (atomOwner ⟨5345,by decide⟩) 128 (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5345_0_0v (by simp) n5345_0_0t7
private theorem n5345_0_0j8 : SpanFeatureComponent (atomOwner ⟨5345,by decide⟩) 128 (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5345_0_0v (by simp) n5345_0_0t8
private theorem n5345_0_0j9 : SpanFeatureComponent (atomOwner ⟨5345,by decide⟩) 128 (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5345_0_0v (by simp) n5345_0_0t9
private theorem n5345_0_0j4 : SpanFeatureComponent (atomOwner ⟨5345,by decide⟩) 128 (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5345_valid endpointValue5346_valid endpointPass5345_4
private theorem n5345_0_0j10 : SpanFeatureComponent (atomOwner ⟨5345,by decide⟩) 128 (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5345_valid endpointValue5346_valid endpointPass5345_10
theorem atomReplay5345 : Numerics.SpanFeatureBounds (atomOwner ⟨5345,by decide⟩) (atomSpan ⟨5345,by decide⟩) (atomLeft ⟨5345,by decide⟩) (atomRight ⟨5345,by decide⟩) := by
  have hs : atomSpan ⟨5345,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5345,by decide⟩ = (⟨3646093483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5345,by decide⟩ = (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5345_0_0j0
  · exact n5345_0_0j1
  · exact n5345_0_0j2
  · exact n5345_0_0j3
  · exact n5345_0_0j4
  · exact n5345_0_0j5
  · exact n5345_0_0j6
  · exact n5345_0_0j7
  · exact n5345_0_0j8
  · exact n5345_0_0j9
  · exact n5345_0_0j10
private theorem n5346_0_0j0 : SpanFeatureComponent (atomOwner ⟨5346,by decide⟩) 128 (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) (⟨16880491,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5346_0_0v (by simp) n5346_0_0t0
private theorem n5346_0_0j1 : SpanFeatureComponent (atomOwner ⟨5346,by decide⟩) 128 (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) (⟨16880491,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5346_0_0v (by simp) n5346_0_0t1
private theorem n5346_0_0j2 : SpanFeatureComponent (atomOwner ⟨5346,by decide⟩) 128 (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) (⟨16880491,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5346_0_0v (by simp) n5346_0_0t2
private theorem n5346_0_0j3 : SpanFeatureComponent (atomOwner ⟨5346,by decide⟩) 128 (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) (⟨16880491,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5346_0_0v (by simp) n5346_0_0t3
private theorem n5346_0_0j5 : SpanFeatureComponent (atomOwner ⟨5346,by decide⟩) 128 (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) (⟨16880491,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5346_0_0v (by simp) n5346_0_0t5
private theorem n5346_0_0j6 : SpanFeatureComponent (atomOwner ⟨5346,by decide⟩) 128 (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) (⟨16880491,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5346_0_0v (fun _ => activeSpan128) n5346_0_0t6
private theorem n5346_0_0j7 : SpanFeatureComponent (atomOwner ⟨5346,by decide⟩) 128 (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) (⟨16880491,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5346_0_0v (by simp) n5346_0_0t7
private theorem n5346_0_0j8 : SpanFeatureComponent (atomOwner ⟨5346,by decide⟩) 128 (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) (⟨16880491,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5346_0_0v (by simp) n5346_0_0t8
private theorem n5346_0_0j9 : SpanFeatureComponent (atomOwner ⟨5346,by decide⟩) 128 (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) (⟨16880491,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5346_0_0v (by simp) n5346_0_0t9
private theorem n5346_0_0j4 : SpanFeatureComponent (atomOwner ⟨5346,by decide⟩) 128 (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) (⟨16880491,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5346_valid endpointValue5347_valid endpointPass5346_4
private theorem n5346_0_0j10 : SpanFeatureComponent (atomOwner ⟨5346,by decide⟩) 128 (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) (⟨16880491,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5346_valid endpointValue5347_valid endpointPass5346_10
theorem atomReplay5346 : Numerics.SpanFeatureBounds (atomOwner ⟨5346,by decide⟩) (atomSpan ⟨5346,by decide⟩) (atomLeft ⟨5346,by decide⟩) (atomRight ⟨5346,by decide⟩) := by
  have hs : atomSpan ⟨5346,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5346,by decide⟩ = (⟨29169118621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5346,by decide⟩ = (⟨16880491,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5346_0_0j0
  · exact n5346_0_0j1
  · exact n5346_0_0j2
  · exact n5346_0_0j3
  · exact n5346_0_0j4
  · exact n5346_0_0j5
  · exact n5346_0_0j6
  · exact n5346_0_0j7
  · exact n5346_0_0j8
  · exact n5346_0_0j9
  · exact n5346_0_0j10
private theorem n5347_0_0j0 : SpanFeatureComponent (atomOwner ⟨5347,by decide⟩) 128 (⟨16880491,26214400,by decide,by decide⟩ : ℚ) (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5347_0_0v (by simp) n5347_0_0t0
private theorem n5347_0_0j1 : SpanFeatureComponent (atomOwner ⟨5347,by decide⟩) 128 (⟨16880491,26214400,by decide,by decide⟩ : ℚ) (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5347_0_0v (by simp) n5347_0_0t1
private theorem n5347_0_0j2 : SpanFeatureComponent (atomOwner ⟨5347,by decide⟩) 128 (⟨16880491,26214400,by decide,by decide⟩ : ℚ) (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5347_0_0v (by simp) n5347_0_0t2
private theorem n5347_0_0j3 : SpanFeatureComponent (atomOwner ⟨5347,by decide⟩) 128 (⟨16880491,26214400,by decide,by decide⟩ : ℚ) (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5347_0_0v (by simp) n5347_0_0t3
private theorem n5347_0_0j5 : SpanFeatureComponent (atomOwner ⟨5347,by decide⟩) 128 (⟨16880491,26214400,by decide,by decide⟩ : ℚ) (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5347_0_0v (by simp) n5347_0_0t5
private theorem n5347_0_0j6 : SpanFeatureComponent (atomOwner ⟨5347,by decide⟩) 128 (⟨16880491,26214400,by decide,by decide⟩ : ℚ) (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5347_0_0v (fun _ => activeSpan128) n5347_0_0t6
private theorem n5347_0_0j7 : SpanFeatureComponent (atomOwner ⟨5347,by decide⟩) 128 (⟨16880491,26214400,by decide,by decide⟩ : ℚ) (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5347_0_0v (by simp) n5347_0_0t7
private theorem n5347_0_0j8 : SpanFeatureComponent (atomOwner ⟨5347,by decide⟩) 128 (⟨16880491,26214400,by decide,by decide⟩ : ℚ) (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5347_0_0v (by simp) n5347_0_0t8
private theorem n5347_0_0j9 : SpanFeatureComponent (atomOwner ⟨5347,by decide⟩) 128 (⟨16880491,26214400,by decide,by decide⟩ : ℚ) (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5347_0_0v (by simp) n5347_0_0t9
private theorem n5347_0_0j4 : SpanFeatureComponent (atomOwner ⟨5347,by decide⟩) 128 (⟨16880491,26214400,by decide,by decide⟩ : ℚ) (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5347_valid endpointValue5348_valid endpointPass5347_4
private theorem n5347_0_0j10 : SpanFeatureComponent (atomOwner ⟨5347,by decide⟩) 128 (⟨16880491,26214400,by decide,by decide⟩ : ℚ) (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5347_valid endpointValue5348_valid endpointPass5347_10
theorem atomReplay5347 : Numerics.SpanFeatureBounds (atomOwner ⟨5347,by decide⟩) (atomSpan ⟨5347,by decide⟩) (atomLeft ⟨5347,by decide⟩) (atomRight ⟨5347,by decide⟩) := by
  have hs : atomSpan ⟨5347,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5347,by decide⟩ = (⟨16880491,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5347,by decide⟩ = (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5347_0_0j0
  · exact n5347_0_0j1
  · exact n5347_0_0j2
  · exact n5347_0_0j3
  · exact n5347_0_0j4
  · exact n5347_0_0j5
  · exact n5347_0_0j6
  · exact n5347_0_0j7
  · exact n5347_0_0j8
  · exact n5347_0_0j9
  · exact n5347_0_0j10
private theorem n5348_0_0j0 : SpanFeatureComponent (atomOwner ⟨5348,by decide⟩) 128 (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5348_0_0v (by simp) n5348_0_0t0
private theorem n5348_0_0j1 : SpanFeatureComponent (atomOwner ⟨5348,by decide⟩) 128 (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5348_0_0v (by simp) n5348_0_0t1
private theorem n5348_0_0j2 : SpanFeatureComponent (atomOwner ⟨5348,by decide⟩) 128 (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5348_0_0v (by simp) n5348_0_0t2
private theorem n5348_0_0j3 : SpanFeatureComponent (atomOwner ⟨5348,by decide⟩) 128 (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5348_0_0v (by simp) n5348_0_0t3
private theorem n5348_0_0j5 : SpanFeatureComponent (atomOwner ⟨5348,by decide⟩) 128 (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5348_0_0v (by simp) n5348_0_0t5
private theorem n5348_0_0j6 : SpanFeatureComponent (atomOwner ⟨5348,by decide⟩) 128 (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5348_0_0v (fun _ => activeSpan128) n5348_0_0t6
private theorem n5348_0_0j7 : SpanFeatureComponent (atomOwner ⟨5348,by decide⟩) 128 (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5348_0_0v (by simp) n5348_0_0t7
private theorem n5348_0_0j8 : SpanFeatureComponent (atomOwner ⟨5348,by decide⟩) 128 (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5348_0_0v (by simp) n5348_0_0t8
private theorem n5348_0_0j9 : SpanFeatureComponent (atomOwner ⟨5348,by decide⟩) 128 (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5348_0_0v (by simp) n5348_0_0t9
private theorem n5348_0_0j4 : SpanFeatureComponent (atomOwner ⟨5348,by decide⟩) 128 (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5348_valid endpointValue5349_valid endpointPass5348_4
private theorem n5348_0_0j10 : SpanFeatureComponent (atomOwner ⟨5348,by decide⟩) 128 (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5348_valid endpointValue5349_valid endpointPass5348_10
theorem atomReplay5348 : Numerics.SpanFeatureBounds (atomOwner ⟨5348,by decide⟩) (atomSpan ⟨5348,by decide⟩) (atomLeft ⟨5348,by decide⟩) (atomRight ⟨5348,by decide⟩) := by
  have hs : atomSpan ⟨5348,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5348,by decide⟩ = (⟨29169857339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5348,by decide⟩ = (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5348_0_0j0
  · exact n5348_0_0j1
  · exact n5348_0_0j2
  · exact n5348_0_0j3
  · exact n5348_0_0j4
  · exact n5348_0_0j5
  · exact n5348_0_0j6
  · exact n5348_0_0j7
  · exact n5348_0_0j8
  · exact n5348_0_0j9
  · exact n5348_0_0j10
private theorem n5349_0_0j0 : SpanFeatureComponent (atomOwner ⟨5349,by decide⟩) 128 (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5349_0_0v (by simp) n5349_0_0t0
private theorem n5349_0_0j1 : SpanFeatureComponent (atomOwner ⟨5349,by decide⟩) 128 (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5349_0_0v (by simp) n5349_0_0t1
private theorem n5349_0_0j2 : SpanFeatureComponent (atomOwner ⟨5349,by decide⟩) 128 (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5349_0_0v (by simp) n5349_0_0t2
private theorem n5349_0_0j3 : SpanFeatureComponent (atomOwner ⟨5349,by decide⟩) 128 (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5349_0_0v (by simp) n5349_0_0t3
private theorem n5349_0_0j5 : SpanFeatureComponent (atomOwner ⟨5349,by decide⟩) 128 (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5349_0_0v (by simp) n5349_0_0t5
private theorem n5349_0_0j6 : SpanFeatureComponent (atomOwner ⟨5349,by decide⟩) 128 (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5349_0_0v (fun _ => activeSpan128) n5349_0_0t6
private theorem n5349_0_0j7 : SpanFeatureComponent (atomOwner ⟨5349,by decide⟩) 128 (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5349_0_0v (by simp) n5349_0_0t7
private theorem n5349_0_0j8 : SpanFeatureComponent (atomOwner ⟨5349,by decide⟩) 128 (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5349_0_0v (by simp) n5349_0_0t8
private theorem n5349_0_0j9 : SpanFeatureComponent (atomOwner ⟨5349,by decide⟩) 128 (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5349_0_0v (by simp) n5349_0_0t9
private theorem n5349_0_0j4 : SpanFeatureComponent (atomOwner ⟨5349,by decide⟩) 128 (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5349_valid endpointValue5350_valid endpointPass5349_4
private theorem n5349_0_0j10 : SpanFeatureComponent (atomOwner ⟨5349,by decide⟩) 128 (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5349_valid endpointValue5350_valid endpointPass5349_10
theorem atomReplay5349 : Numerics.SpanFeatureBounds (atomOwner ⟨5349,by decide⟩) (atomSpan ⟨5349,by decide⟩) (atomLeft ⟨5349,by decide⟩) (atomRight ⟨5349,by decide⟩) := by
  have hs : atomSpan ⟨5349,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5349,by decide⟩ = (⟨3646278161,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5349,by decide⟩ = (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5349_0_0j0
  · exact n5349_0_0j1
  · exact n5349_0_0j2
  · exact n5349_0_0j3
  · exact n5349_0_0j4
  · exact n5349_0_0j5
  · exact n5349_0_0j6
  · exact n5349_0_0j7
  · exact n5349_0_0j8
  · exact n5349_0_0j9
  · exact n5349_0_0j10
private theorem n5350_0_0j0 : SpanFeatureComponent (atomOwner ⟨5350,by decide⟩) 128 (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) (⟨890227,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5350_0_0v (by simp) n5350_0_0t0
private theorem n5350_0_0j1 : SpanFeatureComponent (atomOwner ⟨5350,by decide⟩) 128 (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) (⟨890227,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5350_0_0v (by simp) n5350_0_0t1
private theorem n5350_0_0j2 : SpanFeatureComponent (atomOwner ⟨5350,by decide⟩) 128 (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) (⟨890227,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5350_0_0v (by simp) n5350_0_0t2
private theorem n5350_0_0j3 : SpanFeatureComponent (atomOwner ⟨5350,by decide⟩) 128 (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) (⟨890227,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5350_0_0v (by simp) n5350_0_0t3
private theorem n5350_0_0j5 : SpanFeatureComponent (atomOwner ⟨5350,by decide⟩) 128 (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) (⟨890227,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5350_0_0v (by simp) n5350_0_0t5
private theorem n5350_0_0j6 : SpanFeatureComponent (atomOwner ⟨5350,by decide⟩) 128 (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) (⟨890227,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5350_0_0v (fun _ => activeSpan128) n5350_0_0t6
private theorem n5350_0_0j7 : SpanFeatureComponent (atomOwner ⟨5350,by decide⟩) 128 (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) (⟨890227,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5350_0_0v (by simp) n5350_0_0t7
private theorem n5350_0_0j8 : SpanFeatureComponent (atomOwner ⟨5350,by decide⟩) 128 (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) (⟨890227,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5350_0_0v (by simp) n5350_0_0t8
private theorem n5350_0_0j9 : SpanFeatureComponent (atomOwner ⟨5350,by decide⟩) 128 (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) (⟨890227,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5350_0_0v (by simp) n5350_0_0t9
private theorem n5350_0_0j4 : SpanFeatureComponent (atomOwner ⟨5350,by decide⟩) 128 (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) (⟨890227,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5350_valid endpointValue5351_valid endpointPass5350_4
private theorem n5350_0_0j10 : SpanFeatureComponent (atomOwner ⟨5350,by decide⟩) 128 (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) (⟨890227,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5350_valid endpointValue5351_valid endpointPass5350_10
theorem atomReplay5350 : Numerics.SpanFeatureBounds (atomOwner ⟨5350,by decide⟩) (atomSpan ⟨5350,by decide⟩) (atomLeft ⟨5350,by decide⟩) (atomRight ⟨5350,by decide⟩) := by
  have hs : atomSpan ⟨5350,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5350,by decide⟩ = (⟨1080392307,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5350,by decide⟩ = (⟨890227,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5350_0_0j0
  · exact n5350_0_0j1
  · exact n5350_0_0j2
  · exact n5350_0_0j3
  · exact n5350_0_0j4
  · exact n5350_0_0j5
  · exact n5350_0_0j6
  · exact n5350_0_0j7
  · exact n5350_0_0j8
  · exact n5350_0_0j9
  · exact n5350_0_0j10
private theorem n5351_0_0j0 : SpanFeatureComponent (atomOwner ⟨5351,by decide⟩) 128 (⟨890227,1382400,by decide,by decide⟩ : ℚ) (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5351_0_0v (by simp) n5351_0_0t0
private theorem n5351_0_0j1 : SpanFeatureComponent (atomOwner ⟨5351,by decide⟩) 128 (⟨890227,1382400,by decide,by decide⟩ : ℚ) (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5351_0_0v (by simp) n5351_0_0t1
private theorem n5351_0_0j2 : SpanFeatureComponent (atomOwner ⟨5351,by decide⟩) 128 (⟨890227,1382400,by decide,by decide⟩ : ℚ) (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5351_0_0v (by simp) n5351_0_0t2
private theorem n5351_0_0j3 : SpanFeatureComponent (atomOwner ⟨5351,by decide⟩) 128 (⟨890227,1382400,by decide,by decide⟩ : ℚ) (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5351_0_0v (by simp) n5351_0_0t3
private theorem n5351_0_0j5 : SpanFeatureComponent (atomOwner ⟨5351,by decide⟩) 128 (⟨890227,1382400,by decide,by decide⟩ : ℚ) (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5351_0_0v (by simp) n5351_0_0t5
private theorem n5351_0_0j6 : SpanFeatureComponent (atomOwner ⟨5351,by decide⟩) 128 (⟨890227,1382400,by decide,by decide⟩ : ℚ) (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5351_0_0v (fun _ => activeSpan128) n5351_0_0t6
private theorem n5351_0_0j7 : SpanFeatureComponent (atomOwner ⟨5351,by decide⟩) 128 (⟨890227,1382400,by decide,by decide⟩ : ℚ) (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5351_0_0v (by simp) n5351_0_0t7
private theorem n5351_0_0j8 : SpanFeatureComponent (atomOwner ⟨5351,by decide⟩) 128 (⟨890227,1382400,by decide,by decide⟩ : ℚ) (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5351_0_0v (by simp) n5351_0_0t8
private theorem n5351_0_0j9 : SpanFeatureComponent (atomOwner ⟨5351,by decide⟩) 128 (⟨890227,1382400,by decide,by decide⟩ : ℚ) (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5351_0_0v (by simp) n5351_0_0t9
private theorem n5351_0_0j4 : SpanFeatureComponent (atomOwner ⟨5351,by decide⟩) 128 (⟨890227,1382400,by decide,by decide⟩ : ℚ) (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5351_valid endpointValue5352_valid endpointPass5351_4
private theorem n5351_0_0j10 : SpanFeatureComponent (atomOwner ⟨5351,by decide⟩) 128 (⟨890227,1382400,by decide,by decide⟩ : ℚ) (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5351_valid endpointValue5352_valid endpointPass5351_10
theorem atomReplay5351 : Numerics.SpanFeatureBounds (atomOwner ⟨5351,by decide⟩) (atomSpan ⟨5351,by decide⟩) (atomLeft ⟨5351,by decide⟩) (atomRight ⟨5351,by decide⟩) := by
  have hs : atomSpan ⟨5351,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5351,by decide⟩ = (⟨890227,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5351,by decide⟩ = (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5351_0_0j0
  · exact n5351_0_0j1
  · exact n5351_0_0j2
  · exact n5351_0_0j3
  · exact n5351_0_0j4
  · exact n5351_0_0j5
  · exact n5351_0_0j6
  · exact n5351_0_0j7
  · exact n5351_0_0j8
  · exact n5351_0_0j9
  · exact n5351_0_0j10
private theorem n5352_0_0j0 : SpanFeatureComponent (atomOwner ⟨5352,by decide⟩) 128 (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) (⟨135054109,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5352_0_0v (by simp) n5352_0_0t0
private theorem n5352_0_0j1 : SpanFeatureComponent (atomOwner ⟨5352,by decide⟩) 128 (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) (⟨135054109,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5352_0_0v (by simp) n5352_0_0t1
private theorem n5352_0_0j2 : SpanFeatureComponent (atomOwner ⟨5352,by decide⟩) 128 (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) (⟨135054109,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5352_0_0v (by simp) n5352_0_0t2
private theorem n5352_0_0j3 : SpanFeatureComponent (atomOwner ⟨5352,by decide⟩) 128 (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) (⟨135054109,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5352_0_0v (by simp) n5352_0_0t3
private theorem n5352_0_0j5 : SpanFeatureComponent (atomOwner ⟨5352,by decide⟩) 128 (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) (⟨135054109,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5352_0_0v (by simp) n5352_0_0t5
private theorem n5352_0_0j6 : SpanFeatureComponent (atomOwner ⟨5352,by decide⟩) 128 (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) (⟨135054109,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5352_0_0v (fun _ => activeSpan128) n5352_0_0t6
private theorem n5352_0_0j7 : SpanFeatureComponent (atomOwner ⟨5352,by decide⟩) 128 (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) (⟨135054109,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5352_0_0v (by simp) n5352_0_0t7
private theorem n5352_0_0j8 : SpanFeatureComponent (atomOwner ⟨5352,by decide⟩) 128 (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) (⟨135054109,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5352_0_0v (by simp) n5352_0_0t8
private theorem n5352_0_0j9 : SpanFeatureComponent (atomOwner ⟨5352,by decide⟩) 128 (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) (⟨135054109,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5352_0_0v (by simp) n5352_0_0t9
private theorem n5352_0_0j4 : SpanFeatureComponent (atomOwner ⟨5352,by decide⟩) 128 (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) (⟨135054109,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5352_valid endpointValue5353_valid endpointPass5352_4
private theorem n5352_0_0j10 : SpanFeatureComponent (atomOwner ⟨5352,by decide⟩) 128 (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) (⟨135054109,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5352_valid endpointValue5353_valid endpointPass5352_10
theorem atomReplay5352 : Numerics.SpanFeatureBounds (atomOwner ⟨5352,by decide⟩) (atomSpan ⟨5352,by decide⟩) (atomLeft ⟨5352,by decide⟩) (atomRight ⟨5352,by decide⟩) := by
  have hs : atomSpan ⟨5352,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5352,by decide⟩ = (⟨29171323423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5352,by decide⟩ = (⟨135054109,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5352_0_0j0
  · exact n5352_0_0j1
  · exact n5352_0_0j2
  · exact n5352_0_0j3
  · exact n5352_0_0j4
  · exact n5352_0_0j5
  · exact n5352_0_0j6
  · exact n5352_0_0j7
  · exact n5352_0_0j8
  · exact n5352_0_0j9
  · exact n5352_0_0j10
private theorem n5353_0_0j0 : SpanFeatureComponent (atomOwner ⟨5353,by decide⟩) 128 (⟨135054109,209715200,by decide,by decide⟩ : ℚ) (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5353_0_0v (by simp) n5353_0_0t0
private theorem n5353_0_0j1 : SpanFeatureComponent (atomOwner ⟨5353,by decide⟩) 128 (⟨135054109,209715200,by decide,by decide⟩ : ℚ) (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5353_0_0v (by simp) n5353_0_0t1
private theorem n5353_0_0j2 : SpanFeatureComponent (atomOwner ⟨5353,by decide⟩) 128 (⟨135054109,209715200,by decide,by decide⟩ : ℚ) (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5353_0_0v (by simp) n5353_0_0t2
private theorem n5353_0_0j3 : SpanFeatureComponent (atomOwner ⟨5353,by decide⟩) 128 (⟨135054109,209715200,by decide,by decide⟩ : ℚ) (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5353_0_0v (by simp) n5353_0_0t3
private theorem n5353_0_0j5 : SpanFeatureComponent (atomOwner ⟨5353,by decide⟩) 128 (⟨135054109,209715200,by decide,by decide⟩ : ℚ) (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5353_0_0v (by simp) n5353_0_0t5
private theorem n5353_0_0j6 : SpanFeatureComponent (atomOwner ⟨5353,by decide⟩) 128 (⟨135054109,209715200,by decide,by decide⟩ : ℚ) (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5353_0_0v (fun _ => activeSpan128) n5353_0_0t6
private theorem n5353_0_0j7 : SpanFeatureComponent (atomOwner ⟨5353,by decide⟩) 128 (⟨135054109,209715200,by decide,by decide⟩ : ℚ) (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5353_0_0v (by simp) n5353_0_0t7
private theorem n5353_0_0j8 : SpanFeatureComponent (atomOwner ⟨5353,by decide⟩) 128 (⟨135054109,209715200,by decide,by decide⟩ : ℚ) (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5353_0_0v (by simp) n5353_0_0t8
private theorem n5353_0_0j9 : SpanFeatureComponent (atomOwner ⟨5353,by decide⟩) 128 (⟨135054109,209715200,by decide,by decide⟩ : ℚ) (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5353_0_0v (by simp) n5353_0_0t9
private theorem n5353_0_0j4 : SpanFeatureComponent (atomOwner ⟨5353,by decide⟩) 128 (⟨135054109,209715200,by decide,by decide⟩ : ℚ) (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5353_valid endpointValue5354_valid endpointPass5353_4
private theorem n5353_0_0j10 : SpanFeatureComponent (atomOwner ⟨5353,by decide⟩) 128 (⟨135054109,209715200,by decide,by decide⟩ : ℚ) (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5353_valid endpointValue5354_valid endpointPass5353_10
theorem atomReplay5353 : Numerics.SpanFeatureBounds (atomOwner ⟨5353,by decide⟩) (atomSpan ⟨5353,by decide⟩) (atomLeft ⟨5353,by decide⟩) (atomRight ⟨5353,by decide⟩) := by
  have hs : atomSpan ⟨5353,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5353,by decide⟩ = (⟨135054109,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5353,by decide⟩ = (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5353_0_0j0
  · exact n5353_0_0j1
  · exact n5353_0_0j2
  · exact n5353_0_0j3
  · exact n5353_0_0j4
  · exact n5353_0_0j5
  · exact n5353_0_0j6
  · exact n5353_0_0j7
  · exact n5353_0_0j8
  · exact n5353_0_0j9
  · exact n5353_0_0j10
private theorem n5354_0_0j0 : SpanFeatureComponent (atomOwner ⟨5354,by decide⟩) 128 (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) (⟨455818951,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5354_0_0v (by simp) n5354_0_0t0
private theorem n5354_0_0j1 : SpanFeatureComponent (atomOwner ⟨5354,by decide⟩) 128 (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) (⟨455818951,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5354_0_0v (by simp) n5354_0_0t1
private theorem n5354_0_0j2 : SpanFeatureComponent (atomOwner ⟨5354,by decide⟩) 128 (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) (⟨455818951,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5354_0_0v (by simp) n5354_0_0t2
private theorem n5354_0_0j3 : SpanFeatureComponent (atomOwner ⟨5354,by decide⟩) 128 (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) (⟨455818951,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5354_0_0v (by simp) n5354_0_0t3
private theorem n5354_0_0j5 : SpanFeatureComponent (atomOwner ⟨5354,by decide⟩) 128 (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) (⟨455818951,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5354_0_0v (by simp) n5354_0_0t5
private theorem n5354_0_0j6 : SpanFeatureComponent (atomOwner ⟨5354,by decide⟩) 128 (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) (⟨455818951,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5354_0_0v (fun _ => activeSpan128) n5354_0_0t6
private theorem n5354_0_0j7 : SpanFeatureComponent (atomOwner ⟨5354,by decide⟩) 128 (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) (⟨455818951,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5354_0_0v (by simp) n5354_0_0t7
private theorem n5354_0_0j8 : SpanFeatureComponent (atomOwner ⟨5354,by decide⟩) 128 (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) (⟨455818951,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5354_0_0v (by simp) n5354_0_0t8
private theorem n5354_0_0j9 : SpanFeatureComponent (atomOwner ⟨5354,by decide⟩) 128 (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) (⟨455818951,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5354_0_0v (by simp) n5354_0_0t9
private theorem n5354_0_0j4 : SpanFeatureComponent (atomOwner ⟨5354,by decide⟩) 128 (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) (⟨455818951,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5354_valid endpointValue5355_valid endpointPass5354_4
private theorem n5354_0_0j10 : SpanFeatureComponent (atomOwner ⟨5354,by decide⟩) 128 (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) (⟨455818951,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5354_valid endpointValue5355_valid endpointPass5354_10
theorem atomReplay5354 : Numerics.SpanFeatureBounds (atomOwner ⟨5354,by decide⟩) (atomSpan ⟨5354,by decide⟩) (atomLeft ⟨5354,by decide⟩) (atomRight ⟨5354,by decide⟩) := by
  have hs : atomSpan ⟨5354,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5354,by decide⟩ = (⟨29172050693,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5354,by decide⟩ = (⟨455818951,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5354_0_0j0
  · exact n5354_0_0j1
  · exact n5354_0_0j2
  · exact n5354_0_0j3
  · exact n5354_0_0j4
  · exact n5354_0_0j5
  · exact n5354_0_0j6
  · exact n5354_0_0j7
  · exact n5354_0_0j8
  · exact n5354_0_0j9
  · exact n5354_0_0j10
private theorem n5355_0_0j0 : SpanFeatureComponent (atomOwner ⟨5355,by decide⟩) 128 (⟨455818951,707788800,by decide,by decide⟩ : ℚ) (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5355_0_0v (by simp) n5355_0_0t0
private theorem n5355_0_0j1 : SpanFeatureComponent (atomOwner ⟨5355,by decide⟩) 128 (⟨455818951,707788800,by decide,by decide⟩ : ℚ) (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5355_0_0v (by simp) n5355_0_0t1
private theorem n5355_0_0j2 : SpanFeatureComponent (atomOwner ⟨5355,by decide⟩) 128 (⟨455818951,707788800,by decide,by decide⟩ : ℚ) (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5355_0_0v (by simp) n5355_0_0t2
private theorem n5355_0_0j3 : SpanFeatureComponent (atomOwner ⟨5355,by decide⟩) 128 (⟨455818951,707788800,by decide,by decide⟩ : ℚ) (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5355_0_0v (by simp) n5355_0_0t3
private theorem n5355_0_0j5 : SpanFeatureComponent (atomOwner ⟨5355,by decide⟩) 128 (⟨455818951,707788800,by decide,by decide⟩ : ℚ) (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5355_0_0v (by simp) n5355_0_0t5
private theorem n5355_0_0j6 : SpanFeatureComponent (atomOwner ⟨5355,by decide⟩) 128 (⟨455818951,707788800,by decide,by decide⟩ : ℚ) (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5355_0_0v (fun _ => activeSpan128) n5355_0_0t6
private theorem n5355_0_0j7 : SpanFeatureComponent (atomOwner ⟨5355,by decide⟩) 128 (⟨455818951,707788800,by decide,by decide⟩ : ℚ) (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5355_0_0v (by simp) n5355_0_0t7
private theorem n5355_0_0j8 : SpanFeatureComponent (atomOwner ⟨5355,by decide⟩) 128 (⟨455818951,707788800,by decide,by decide⟩ : ℚ) (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5355_0_0v (by simp) n5355_0_0t8
private theorem n5355_0_0j9 : SpanFeatureComponent (atomOwner ⟨5355,by decide⟩) 128 (⟨455818951,707788800,by decide,by decide⟩ : ℚ) (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5355_0_0v (by simp) n5355_0_0t9
private theorem n5355_0_0j4 : SpanFeatureComponent (atomOwner ⟨5355,by decide⟩) 128 (⟨455818951,707788800,by decide,by decide⟩ : ℚ) (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5355_valid endpointValue5356_valid endpointPass5355_4
private theorem n5355_0_0j10 : SpanFeatureComponent (atomOwner ⟨5355,by decide⟩) 128 (⟨455818951,707788800,by decide,by decide⟩ : ℚ) (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5355_valid endpointValue5356_valid endpointPass5355_10
theorem atomReplay5355 : Numerics.SpanFeatureBounds (atomOwner ⟨5355,by decide⟩) (atomSpan ⟨5355,by decide⟩) (atomLeft ⟨5355,by decide⟩) (atomRight ⟨5355,by decide⟩) := by
  have hs : atomSpan ⟨5355,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5355,by decide⟩ = (⟨455818951,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5355,by decide⟩ = (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5355_0_0j0
  · exact n5355_0_0j1
  · exact n5355_0_0j2
  · exact n5355_0_0j3
  · exact n5355_0_0j4
  · exact n5355_0_0j5
  · exact n5355_0_0j6
  · exact n5355_0_0j7
  · exact n5355_0_0j8
  · exact n5355_0_0j9
  · exact n5355_0_0j10
private theorem n5356_0_0j0 : SpanFeatureComponent (atomOwner ⟨5356,by decide⟩) 128 (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5356_0_0v (by simp) n5356_0_0t0
private theorem n5356_0_0j1 : SpanFeatureComponent (atomOwner ⟨5356,by decide⟩) 128 (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5356_0_0v (by simp) n5356_0_0t1
private theorem n5356_0_0j2 : SpanFeatureComponent (atomOwner ⟨5356,by decide⟩) 128 (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5356_0_0v (by simp) n5356_0_0t2
private theorem n5356_0_0j3 : SpanFeatureComponent (atomOwner ⟨5356,by decide⟩) 128 (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5356_0_0v (by simp) n5356_0_0t3
private theorem n5356_0_0j5 : SpanFeatureComponent (atomOwner ⟨5356,by decide⟩) 128 (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5356_0_0v (by simp) n5356_0_0t5
private theorem n5356_0_0j6 : SpanFeatureComponent (atomOwner ⟨5356,by decide⟩) 128 (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5356_0_0v (fun _ => activeSpan128) n5356_0_0t6
private theorem n5356_0_0j7 : SpanFeatureComponent (atomOwner ⟨5356,by decide⟩) 128 (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5356_0_0v (by simp) n5356_0_0t7
private theorem n5356_0_0j8 : SpanFeatureComponent (atomOwner ⟨5356,by decide⟩) 128 (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5356_0_0v (by simp) n5356_0_0t8
private theorem n5356_0_0j9 : SpanFeatureComponent (atomOwner ⟨5356,by decide⟩) 128 (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5356_0_0v (by simp) n5356_0_0t9
private theorem n5356_0_0j4 : SpanFeatureComponent (atomOwner ⟨5356,by decide⟩) 128 (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5356_valid endpointValue5357_valid endpointPass5356_4
private theorem n5356_0_0j10 : SpanFeatureComponent (atomOwner ⟨5356,by decide⟩) 128 (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5356_valid endpointValue5357_valid endpointPass5356_10
theorem atomReplay5356 : Numerics.SpanFeatureBounds (atomOwner ⟨5356,by decide⟩) (atomSpan ⟨5356,by decide⟩) (atomLeft ⟨5356,by decide⟩) (atomRight ⟨5356,by decide⟩) := by
  have hs : atomSpan ⟨5356,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5356,by decide⟩ = (⟨1080473113,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5356,by decide⟩ = (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5356_0_0j0
  · exact n5356_0_0j1
  · exact n5356_0_0j2
  · exact n5356_0_0j3
  · exact n5356_0_0j4
  · exact n5356_0_0j5
  · exact n5356_0_0j6
  · exact n5356_0_0j7
  · exact n5356_0_0j8
  · exact n5356_0_0j9
  · exact n5356_0_0j10
private theorem n5357_0_0j0 : SpanFeatureComponent (atomOwner ⟨5357,by decide⟩) 128 (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5357_0_0v (by simp) n5357_0_0t0
private theorem n5357_0_0j1 : SpanFeatureComponent (atomOwner ⟨5357,by decide⟩) 128 (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5357_0_0v (by simp) n5357_0_0t1
private theorem n5357_0_0j2 : SpanFeatureComponent (atomOwner ⟨5357,by decide⟩) 128 (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5357_0_0v (by simp) n5357_0_0t2
private theorem n5357_0_0j3 : SpanFeatureComponent (atomOwner ⟨5357,by decide⟩) 128 (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5357_0_0v (by simp) n5357_0_0t3
private theorem n5357_0_0j5 : SpanFeatureComponent (atomOwner ⟨5357,by decide⟩) 128 (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5357_0_0v (by simp) n5357_0_0t5
private theorem n5357_0_0j6 : SpanFeatureComponent (atomOwner ⟨5357,by decide⟩) 128 (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5357_0_0v (fun _ => activeSpan128) n5357_0_0t6
private theorem n5357_0_0j7 : SpanFeatureComponent (atomOwner ⟨5357,by decide⟩) 128 (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5357_0_0v (by simp) n5357_0_0t7
private theorem n5357_0_0j8 : SpanFeatureComponent (atomOwner ⟨5357,by decide⟩) 128 (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5357_0_0v (by simp) n5357_0_0t8
private theorem n5357_0_0j9 : SpanFeatureComponent (atomOwner ⟨5357,by decide⟩) 128 (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5357_0_0v (by simp) n5357_0_0t9
private theorem n5357_0_0j4 : SpanFeatureComponent (atomOwner ⟨5357,by decide⟩) 128 (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5357_valid endpointValue5358_valid endpointPass5357_4
private theorem n5357_0_0j10 : SpanFeatureComponent (atomOwner ⟨5357,by decide⟩) 128 (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5357_valid endpointValue5358_valid endpointPass5357_10
theorem atomReplay5357 : Numerics.SpanFeatureBounds (atomOwner ⟨5357,by decide⟩) (atomSpan ⟨5357,by decide⟩) (atomLeft ⟨5357,by decide⟩) (atomRight ⟨5357,by decide⟩) := by
  have hs : atomSpan ⟨5357,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5357,by decide⟩ = (⟨3646641781,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5357,by decide⟩ = (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5357_0_0j0
  · exact n5357_0_0j1
  · exact n5357_0_0j2
  · exact n5357_0_0j3
  · exact n5357_0_0j4
  · exact n5357_0_0j5
  · exact n5357_0_0j6
  · exact n5357_0_0j7
  · exact n5357_0_0j8
  · exact n5357_0_0j9
  · exact n5357_0_0j10
private theorem n5358_0_0j0 : SpanFeatureComponent (atomOwner ⟨5358,by decide⟩) 128 (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) (⟨2110377,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5358_0_0v (by simp) n5358_0_0t0
private theorem n5358_0_0j1 : SpanFeatureComponent (atomOwner ⟨5358,by decide⟩) 128 (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) (⟨2110377,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5358_0_0v (by simp) n5358_0_0t1
private theorem n5358_0_0j2 : SpanFeatureComponent (atomOwner ⟨5358,by decide⟩) 128 (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) (⟨2110377,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5358_0_0v (by simp) n5358_0_0t2
private theorem n5358_0_0j3 : SpanFeatureComponent (atomOwner ⟨5358,by decide⟩) 128 (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) (⟨2110377,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5358_0_0v (by simp) n5358_0_0t3
private theorem n5358_0_0j5 : SpanFeatureComponent (atomOwner ⟨5358,by decide⟩) 128 (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) (⟨2110377,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5358_0_0v (by simp) n5358_0_0t5
private theorem n5358_0_0j6 : SpanFeatureComponent (atomOwner ⟨5358,by decide⟩) 128 (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) (⟨2110377,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5358_0_0v (fun _ => activeSpan128) n5358_0_0t6
private theorem n5358_0_0j7 : SpanFeatureComponent (atomOwner ⟨5358,by decide⟩) 128 (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) (⟨2110377,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5358_0_0v (by simp) n5358_0_0t7
private theorem n5358_0_0j8 : SpanFeatureComponent (atomOwner ⟨5358,by decide⟩) 128 (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) (⟨2110377,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5358_0_0v (by simp) n5358_0_0t8
private theorem n5358_0_0j9 : SpanFeatureComponent (atomOwner ⟨5358,by decide⟩) 128 (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) (⟨2110377,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5358_0_0v (by simp) n5358_0_0t9
private theorem n5358_0_0j4 : SpanFeatureComponent (atomOwner ⟨5358,by decide⟩) 128 (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) (⟨2110377,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5358_valid endpointValue5359_valid endpointPass5358_4
private theorem n5358_0_0j10 : SpanFeatureComponent (atomOwner ⟨5358,by decide⟩) 128 (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) (⟨2110377,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5358_valid endpointValue5359_valid endpointPass5358_10
theorem atomReplay5358 : Numerics.SpanFeatureBounds (atomOwner ⟨5358,by decide⟩) (atomSpan ⟨5358,by decide⟩) (atomLeft ⟨5358,by decide⟩) (atomRight ⟨5358,by decide⟩) := by
  have hs : atomSpan ⟨5358,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5358,by decide⟩ = (⟨29173493449,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5358,by decide⟩ = (⟨2110377,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5358_0_0j0
  · exact n5358_0_0j1
  · exact n5358_0_0j2
  · exact n5358_0_0j3
  · exact n5358_0_0j4
  · exact n5358_0_0j5
  · exact n5358_0_0j6
  · exact n5358_0_0j7
  · exact n5358_0_0j8
  · exact n5358_0_0j9
  · exact n5358_0_0j10
private theorem n5359_0_0j0 : SpanFeatureComponent (atomOwner ⟨5359,by decide⟩) 128 (⟨2110377,3276800,by decide,by decide⟩ : ℚ) (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5359_0_0v (by simp) n5359_0_0t0
private theorem n5359_0_0j1 : SpanFeatureComponent (atomOwner ⟨5359,by decide⟩) 128 (⟨2110377,3276800,by decide,by decide⟩ : ℚ) (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5359_0_0v (by simp) n5359_0_0t1
private theorem n5359_0_0j2 : SpanFeatureComponent (atomOwner ⟨5359,by decide⟩) 128 (⟨2110377,3276800,by decide,by decide⟩ : ℚ) (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5359_0_0v (by simp) n5359_0_0t2
private theorem n5359_0_0j3 : SpanFeatureComponent (atomOwner ⟨5359,by decide⟩) 128 (⟨2110377,3276800,by decide,by decide⟩ : ℚ) (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5359_0_0v (by simp) n5359_0_0t3
private theorem n5359_0_0j5 : SpanFeatureComponent (atomOwner ⟨5359,by decide⟩) 128 (⟨2110377,3276800,by decide,by decide⟩ : ℚ) (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5359_0_0v (by simp) n5359_0_0t5
private theorem n5359_0_0j6 : SpanFeatureComponent (atomOwner ⟨5359,by decide⟩) 128 (⟨2110377,3276800,by decide,by decide⟩ : ℚ) (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5359_0_0v (fun _ => activeSpan128) n5359_0_0t6
private theorem n5359_0_0j7 : SpanFeatureComponent (atomOwner ⟨5359,by decide⟩) 128 (⟨2110377,3276800,by decide,by decide⟩ : ℚ) (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5359_0_0v (by simp) n5359_0_0t7
private theorem n5359_0_0j8 : SpanFeatureComponent (atomOwner ⟨5359,by decide⟩) 128 (⟨2110377,3276800,by decide,by decide⟩ : ℚ) (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5359_0_0v (by simp) n5359_0_0t8
private theorem n5359_0_0j9 : SpanFeatureComponent (atomOwner ⟨5359,by decide⟩) 128 (⟨2110377,3276800,by decide,by decide⟩ : ℚ) (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5359_0_0v (by simp) n5359_0_0t9
private theorem n5359_0_0j4 : SpanFeatureComponent (atomOwner ⟨5359,by decide⟩) 128 (⟨2110377,3276800,by decide,by decide⟩ : ℚ) (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5359_valid endpointValue5360_valid endpointPass5359_4
private theorem n5359_0_0j10 : SpanFeatureComponent (atomOwner ⟨5359,by decide⟩) 128 (⟨2110377,3276800,by decide,by decide⟩ : ℚ) (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5359_valid endpointValue5360_valid endpointPass5359_10
theorem atomReplay5359 : Numerics.SpanFeatureBounds (atomOwner ⟨5359,by decide⟩) (atomSpan ⟨5359,by decide⟩) (atomLeft ⟨5359,by decide⟩) (atomRight ⟨5359,by decide⟩) := by
  have hs : atomSpan ⟨5359,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5359,by decide⟩ = (⟨2110377,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5359,by decide⟩ = (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5359_0_0j0
  · exact n5359_0_0j1
  · exact n5359_0_0j2
  · exact n5359_0_0j3
  · exact n5359_0_0j4
  · exact n5359_0_0j5
  · exact n5359_0_0j6
  · exact n5359_0_0j7
  · exact n5359_0_0j8
  · exact n5359_0_0j9
  · exact n5359_0_0j10
private theorem n5360_0_0j0 : SpanFeatureComponent (atomOwner ⟨5360,by decide⟩) 128 (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5360_0_0v (by simp) n5360_0_0t0
private theorem n5360_0_0j1 : SpanFeatureComponent (atomOwner ⟨5360,by decide⟩) 128 (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5360_0_0v (by simp) n5360_0_0t1
private theorem n5360_0_0j2 : SpanFeatureComponent (atomOwner ⟨5360,by decide⟩) 128 (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5360_0_0v (by simp) n5360_0_0t2
private theorem n5360_0_0j3 : SpanFeatureComponent (atomOwner ⟨5360,by decide⟩) 128 (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5360_0_0v (by simp) n5360_0_0t3
private theorem n5360_0_0j5 : SpanFeatureComponent (atomOwner ⟨5360,by decide⟩) 128 (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5360_0_0v (by simp) n5360_0_0t5
private theorem n5360_0_0j6 : SpanFeatureComponent (atomOwner ⟨5360,by decide⟩) 128 (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5360_0_0v (fun _ => activeSpan128) n5360_0_0t6
private theorem n5360_0_0j7 : SpanFeatureComponent (atomOwner ⟨5360,by decide⟩) 128 (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5360_0_0v (by simp) n5360_0_0t7
private theorem n5360_0_0j8 : SpanFeatureComponent (atomOwner ⟨5360,by decide⟩) 128 (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5360_0_0v (by simp) n5360_0_0t8
private theorem n5360_0_0j9 : SpanFeatureComponent (atomOwner ⟨5360,by decide⟩) 128 (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5360_0_0v (by simp) n5360_0_0t9
private theorem n5360_0_0j4 : SpanFeatureComponent (atomOwner ⟨5360,by decide⟩) 128 (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5360_valid endpointValue5361_valid endpointPass5360_4
private theorem n5360_0_0j10 : SpanFeatureComponent (atomOwner ⟨5360,by decide⟩) 128 (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5360_valid endpointValue5361_valid endpointPass5360_10
theorem atomReplay5360 : Numerics.SpanFeatureBounds (atomOwner ⟨5360,by decide⟩) (atomSpan ⟨5360,by decide⟩) (atomLeft ⟨5360,by decide⟩) (atomRight ⟨5360,by decide⟩) := by
  have hs : atomSpan ⟨5360,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5360,by decide⟩ = (⟨29174208839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5360,by decide⟩ = (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5360_0_0j0
  · exact n5360_0_0j1
  · exact n5360_0_0j2
  · exact n5360_0_0j3
  · exact n5360_0_0j4
  · exact n5360_0_0j5
  · exact n5360_0_0j6
  · exact n5360_0_0j7
  · exact n5360_0_0j8
  · exact n5360_0_0j9
  · exact n5360_0_0j10
private theorem n5361_0_0j0 : SpanFeatureComponent (atomOwner ⟨5361,by decide⟩) 128 (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5361_0_0v (by simp) n5361_0_0t0
private theorem n5361_0_0j1 : SpanFeatureComponent (atomOwner ⟨5361,by decide⟩) 128 (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5361_0_0v (by simp) n5361_0_0t1
private theorem n5361_0_0j2 : SpanFeatureComponent (atomOwner ⟨5361,by decide⟩) 128 (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5361_0_0v (by simp) n5361_0_0t2
private theorem n5361_0_0j3 : SpanFeatureComponent (atomOwner ⟨5361,by decide⟩) 128 (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5361_0_0v (by simp) n5361_0_0t3
private theorem n5361_0_0j5 : SpanFeatureComponent (atomOwner ⟨5361,by decide⟩) 128 (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5361_0_0v (by simp) n5361_0_0t5
private theorem n5361_0_0j6 : SpanFeatureComponent (atomOwner ⟨5361,by decide⟩) 128 (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5361_0_0v (fun _ => activeSpan128) n5361_0_0t6
private theorem n5361_0_0j7 : SpanFeatureComponent (atomOwner ⟨5361,by decide⟩) 128 (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5361_0_0v (by simp) n5361_0_0t7
private theorem n5361_0_0j8 : SpanFeatureComponent (atomOwner ⟨5361,by decide⟩) 128 (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5361_0_0v (by simp) n5361_0_0t8
private theorem n5361_0_0j9 : SpanFeatureComponent (atomOwner ⟨5361,by decide⟩) 128 (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5361_0_0v (by simp) n5361_0_0t9
private theorem n5361_0_0j4 : SpanFeatureComponent (atomOwner ⟨5361,by decide⟩) 128 (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5361_valid endpointValue5362_valid endpointPass5361_4
private theorem n5361_0_0j10 : SpanFeatureComponent (atomOwner ⟨5361,by decide⟩) 128 (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5361_valid endpointValue5362_valid endpointPass5361_10
theorem atomReplay5361 : Numerics.SpanFeatureBounds (atomOwner ⟨5361,by decide⟩) (atomSpan ⟨5361,by decide⟩) (atomLeft ⟨5361,by decide⟩) (atomRight ⟨5361,by decide⟩) := by
  have hs : atomSpan ⟨5361,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5361,by decide⟩ = (⟨3646820627,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5361,by decide⟩ = (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5361_0_0j0
  · exact n5361_0_0j1
  · exact n5361_0_0j2
  · exact n5361_0_0j3
  · exact n5361_0_0j4
  · exact n5361_0_0j5
  · exact n5361_0_0j6
  · exact n5361_0_0j7
  · exact n5361_0_0j8
  · exact n5361_0_0j9
  · exact n5361_0_0j10
private theorem n5362_0_0j0 : SpanFeatureComponent (atomOwner ⟨5362,by decide⟩) 128 (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) (⟨455863661,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5362_0_0v (by simp) n5362_0_0t0
private theorem n5362_0_0j1 : SpanFeatureComponent (atomOwner ⟨5362,by decide⟩) 128 (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) (⟨455863661,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5362_0_0v (by simp) n5362_0_0t1
private theorem n5362_0_0j2 : SpanFeatureComponent (atomOwner ⟨5362,by decide⟩) 128 (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) (⟨455863661,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5362_0_0v (by simp) n5362_0_0t2
private theorem n5362_0_0j3 : SpanFeatureComponent (atomOwner ⟨5362,by decide⟩) 128 (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) (⟨455863661,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5362_0_0v (by simp) n5362_0_0t3
private theorem n5362_0_0j5 : SpanFeatureComponent (atomOwner ⟨5362,by decide⟩) 128 (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) (⟨455863661,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5362_0_0v (by simp) n5362_0_0t5
private theorem n5362_0_0j6 : SpanFeatureComponent (atomOwner ⟨5362,by decide⟩) 128 (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) (⟨455863661,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5362_0_0v (fun _ => activeSpan128) n5362_0_0t6
private theorem n5362_0_0j7 : SpanFeatureComponent (atomOwner ⟨5362,by decide⟩) 128 (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) (⟨455863661,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5362_0_0v (by simp) n5362_0_0t7
private theorem n5362_0_0j8 : SpanFeatureComponent (atomOwner ⟨5362,by decide⟩) 128 (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) (⟨455863661,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5362_0_0v (by simp) n5362_0_0t8
private theorem n5362_0_0j9 : SpanFeatureComponent (atomOwner ⟨5362,by decide⟩) 128 (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) (⟨455863661,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5362_0_0v (by simp) n5362_0_0t9
private theorem n5362_0_0j4 : SpanFeatureComponent (atomOwner ⟨5362,by decide⟩) 128 (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) (⟨455863661,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5362_valid endpointValue5363_valid endpointPass5362_4
private theorem n5362_0_0j10 : SpanFeatureComponent (atomOwner ⟨5362,by decide⟩) 128 (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) (⟨455863661,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5362_valid endpointValue5363_valid endpointPass5362_10
theorem atomReplay5362 : Numerics.SpanFeatureBounds (atomOwner ⟨5362,by decide⟩) (atomSpan ⟨5362,by decide⟩) (atomLeft ⟨5362,by decide⟩) (atomRight ⟨5362,by decide⟩) := by
  have hs : atomSpan ⟨5362,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5362,by decide⟩ = (⟨1080552599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5362,by decide⟩ = (⟨455863661,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5362_0_0j0
  · exact n5362_0_0j1
  · exact n5362_0_0j2
  · exact n5362_0_0j3
  · exact n5362_0_0j4
  · exact n5362_0_0j5
  · exact n5362_0_0j6
  · exact n5362_0_0j7
  · exact n5362_0_0j8
  · exact n5362_0_0j9
  · exact n5362_0_0j10
private theorem n5363_0_0j0 : SpanFeatureComponent (atomOwner ⟨5363,by decide⟩) 128 (⟨455863661,707788800,by decide,by decide⟩ : ℚ) (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5363_0_0v (by simp) n5363_0_0t0
private theorem n5363_0_0j1 : SpanFeatureComponent (atomOwner ⟨5363,by decide⟩) 128 (⟨455863661,707788800,by decide,by decide⟩ : ℚ) (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5363_0_0v (by simp) n5363_0_0t1
private theorem n5363_0_0j2 : SpanFeatureComponent (atomOwner ⟨5363,by decide⟩) 128 (⟨455863661,707788800,by decide,by decide⟩ : ℚ) (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5363_0_0v (by simp) n5363_0_0t2
private theorem n5363_0_0j3 : SpanFeatureComponent (atomOwner ⟨5363,by decide⟩) 128 (⟨455863661,707788800,by decide,by decide⟩ : ℚ) (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5363_0_0v (by simp) n5363_0_0t3
private theorem n5363_0_0j5 : SpanFeatureComponent (atomOwner ⟨5363,by decide⟩) 128 (⟨455863661,707788800,by decide,by decide⟩ : ℚ) (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5363_0_0v (by simp) n5363_0_0t5
private theorem n5363_0_0j6 : SpanFeatureComponent (atomOwner ⟨5363,by decide⟩) 128 (⟨455863661,707788800,by decide,by decide⟩ : ℚ) (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5363_0_0v (fun _ => activeSpan128) n5363_0_0t6
private theorem n5363_0_0j7 : SpanFeatureComponent (atomOwner ⟨5363,by decide⟩) 128 (⟨455863661,707788800,by decide,by decide⟩ : ℚ) (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5363_0_0v (by simp) n5363_0_0t7
private theorem n5363_0_0j8 : SpanFeatureComponent (atomOwner ⟨5363,by decide⟩) 128 (⟨455863661,707788800,by decide,by decide⟩ : ℚ) (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5363_0_0v (by simp) n5363_0_0t8
private theorem n5363_0_0j9 : SpanFeatureComponent (atomOwner ⟨5363,by decide⟩) 128 (⟨455863661,707788800,by decide,by decide⟩ : ℚ) (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5363_0_0v (by simp) n5363_0_0t9
private theorem n5363_0_0j4 : SpanFeatureComponent (atomOwner ⟨5363,by decide⟩) 128 (⟨455863661,707788800,by decide,by decide⟩ : ℚ) (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5363_valid endpointValue5364_valid endpointPass5363_4
private theorem n5363_0_0j10 : SpanFeatureComponent (atomOwner ⟨5363,by decide⟩) 128 (⟨455863661,707788800,by decide,by decide⟩ : ℚ) (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5363_valid endpointValue5364_valid endpointPass5363_10
theorem atomReplay5363 : Numerics.SpanFeatureBounds (atomOwner ⟨5363,by decide⟩) (atomSpan ⟨5363,by decide⟩) (atomLeft ⟨5363,by decide⟩) (atomRight ⟨5363,by decide⟩) := by
  have hs : atomSpan ⟨5363,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5363,by decide⟩ = (⟨455863661,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5363,by decide⟩ = (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5363_0_0j0
  · exact n5363_0_0j1
  · exact n5363_0_0j2
  · exact n5363_0_0j3
  · exact n5363_0_0j4
  · exact n5363_0_0j5
  · exact n5363_0_0j6
  · exact n5363_0_0j7
  · exact n5363_0_0j8
  · exact n5363_0_0j9
  · exact n5363_0_0j10
private theorem n5364_0_0j0 : SpanFeatureComponent (atomOwner ⟨5364,by decide⟩) 128 (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) (⟨135073979,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5364_0_0v (by simp) n5364_0_0t0
private theorem n5364_0_0j1 : SpanFeatureComponent (atomOwner ⟨5364,by decide⟩) 128 (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) (⟨135073979,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5364_0_0v (by simp) n5364_0_0t1
private theorem n5364_0_0j2 : SpanFeatureComponent (atomOwner ⟨5364,by decide⟩) 128 (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) (⟨135073979,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5364_0_0v (by simp) n5364_0_0t2
private theorem n5364_0_0j3 : SpanFeatureComponent (atomOwner ⟨5364,by decide⟩) 128 (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) (⟨135073979,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5364_0_0v (by simp) n5364_0_0t3
private theorem n5364_0_0j5 : SpanFeatureComponent (atomOwner ⟨5364,by decide⟩) 128 (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) (⟨135073979,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5364_0_0v (by simp) n5364_0_0t5
private theorem n5364_0_0j6 : SpanFeatureComponent (atomOwner ⟨5364,by decide⟩) 128 (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) (⟨135073979,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5364_0_0v (fun _ => activeSpan128) n5364_0_0t6
private theorem n5364_0_0j7 : SpanFeatureComponent (atomOwner ⟨5364,by decide⟩) 128 (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) (⟨135073979,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5364_0_0v (by simp) n5364_0_0t7
private theorem n5364_0_0j8 : SpanFeatureComponent (atomOwner ⟨5364,by decide⟩) 128 (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) (⟨135073979,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5364_0_0v (by simp) n5364_0_0t8
private theorem n5364_0_0j9 : SpanFeatureComponent (atomOwner ⟨5364,by decide⟩) 128 (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) (⟨135073979,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5364_0_0v (by simp) n5364_0_0t9
private theorem n5364_0_0j4 : SpanFeatureComponent (atomOwner ⟨5364,by decide⟩) 128 (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) (⟨135073979,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5364_valid endpointValue5365_valid endpointPass5364_4
private theorem n5364_0_0j10 : SpanFeatureComponent (atomOwner ⟨5364,by decide⟩) 128 (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) (⟨135073979,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5364_valid endpointValue5365_valid endpointPass5364_10
theorem atomReplay5364 : Numerics.SpanFeatureBounds (atomOwner ⟨5364,by decide⟩) (atomSpan ⟨5364,by decide⟩) (atomLeft ⟨5364,by decide⟩) (atomRight ⟨5364,by decide⟩) := by
  have hs : atomSpan ⟨5364,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5364,by decide⟩ = (⟨29175627403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5364,by decide⟩ = (⟨135073979,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5364_0_0j0
  · exact n5364_0_0j1
  · exact n5364_0_0j2
  · exact n5364_0_0j3
  · exact n5364_0_0j4
  · exact n5364_0_0j5
  · exact n5364_0_0j6
  · exact n5364_0_0j7
  · exact n5364_0_0j8
  · exact n5364_0_0j9
  · exact n5364_0_0j10
private theorem n5365_0_0j0 : SpanFeatureComponent (atomOwner ⟨5365,by decide⟩) 128 (⟨135073979,209715200,by decide,by decide⟩ : ℚ) (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5365_0_0v (by simp) n5365_0_0t0
private theorem n5365_0_0j1 : SpanFeatureComponent (atomOwner ⟨5365,by decide⟩) 128 (⟨135073979,209715200,by decide,by decide⟩ : ℚ) (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5365_0_0v (by simp) n5365_0_0t1
private theorem n5365_0_0j2 : SpanFeatureComponent (atomOwner ⟨5365,by decide⟩) 128 (⟨135073979,209715200,by decide,by decide⟩ : ℚ) (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5365_0_0v (by simp) n5365_0_0t2
private theorem n5365_0_0j3 : SpanFeatureComponent (atomOwner ⟨5365,by decide⟩) 128 (⟨135073979,209715200,by decide,by decide⟩ : ℚ) (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5365_0_0v (by simp) n5365_0_0t3
private theorem n5365_0_0j5 : SpanFeatureComponent (atomOwner ⟨5365,by decide⟩) 128 (⟨135073979,209715200,by decide,by decide⟩ : ℚ) (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5365_0_0v (by simp) n5365_0_0t5
private theorem n5365_0_0j6 : SpanFeatureComponent (atomOwner ⟨5365,by decide⟩) 128 (⟨135073979,209715200,by decide,by decide⟩ : ℚ) (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5365_0_0v (fun _ => activeSpan128) n5365_0_0t6
private theorem n5365_0_0j7 : SpanFeatureComponent (atomOwner ⟨5365,by decide⟩) 128 (⟨135073979,209715200,by decide,by decide⟩ : ℚ) (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5365_0_0v (by simp) n5365_0_0t7
private theorem n5365_0_0j8 : SpanFeatureComponent (atomOwner ⟨5365,by decide⟩) 128 (⟨135073979,209715200,by decide,by decide⟩ : ℚ) (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5365_0_0v (by simp) n5365_0_0t8
private theorem n5365_0_0j9 : SpanFeatureComponent (atomOwner ⟨5365,by decide⟩) 128 (⟨135073979,209715200,by decide,by decide⟩ : ℚ) (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5365_0_0v (by simp) n5365_0_0t9
private theorem n5365_0_0j4 : SpanFeatureComponent (atomOwner ⟨5365,by decide⟩) 128 (⟨135073979,209715200,by decide,by decide⟩ : ℚ) (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5365_valid endpointValue5366_valid endpointPass5365_4
private theorem n5365_0_0j10 : SpanFeatureComponent (atomOwner ⟨5365,by decide⟩) 128 (⟨135073979,209715200,by decide,by decide⟩ : ℚ) (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5365_valid endpointValue5366_valid endpointPass5365_10
theorem atomReplay5365 : Numerics.SpanFeatureBounds (atomOwner ⟨5365,by decide⟩) (atomSpan ⟨5365,by decide⟩) (atomLeft ⟨5365,by decide⟩) (atomRight ⟨5365,by decide⟩) := by
  have hs : atomSpan ⟨5365,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5365,by decide⟩ = (⟨135073979,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5365,by decide⟩ = (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5365_0_0j0
  · exact n5365_0_0j1
  · exact n5365_0_0j2
  · exact n5365_0_0j3
  · exact n5365_0_0j4
  · exact n5365_0_0j5
  · exact n5365_0_0j6
  · exact n5365_0_0j7
  · exact n5365_0_0j8
  · exact n5365_0_0j9
  · exact n5365_0_0j10
private theorem n5366_0_0j0 : SpanFeatureComponent (atomOwner ⟨5366,by decide⟩) 128 (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) (⟨7123213,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5366_0_0v (by simp) n5366_0_0t0
private theorem n5366_0_0j1 : SpanFeatureComponent (atomOwner ⟨5366,by decide⟩) 128 (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) (⟨7123213,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5366_0_0v (by simp) n5366_0_0t1
private theorem n5366_0_0j2 : SpanFeatureComponent (atomOwner ⟨5366,by decide⟩) 128 (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) (⟨7123213,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5366_0_0v (by simp) n5366_0_0t2
private theorem n5366_0_0j3 : SpanFeatureComponent (atomOwner ⟨5366,by decide⟩) 128 (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) (⟨7123213,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5366_0_0v (by simp) n5366_0_0t3
private theorem n5366_0_0j5 : SpanFeatureComponent (atomOwner ⟨5366,by decide⟩) 128 (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) (⟨7123213,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5366_0_0v (by simp) n5366_0_0t5
private theorem n5366_0_0j6 : SpanFeatureComponent (atomOwner ⟨5366,by decide⟩) 128 (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) (⟨7123213,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5366_0_0v (fun _ => activeSpan128) n5366_0_0t6
private theorem n5366_0_0j7 : SpanFeatureComponent (atomOwner ⟨5366,by decide⟩) 128 (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) (⟨7123213,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5366_0_0v (by simp) n5366_0_0t7
private theorem n5366_0_0j8 : SpanFeatureComponent (atomOwner ⟨5366,by decide⟩) 128 (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) (⟨7123213,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5366_0_0v (by simp) n5366_0_0t8
private theorem n5366_0_0j9 : SpanFeatureComponent (atomOwner ⟨5366,by decide⟩) 128 (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) (⟨7123213,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5366_0_0v (by simp) n5366_0_0t9
private theorem n5366_0_0j4 : SpanFeatureComponent (atomOwner ⟨5366,by decide⟩) 128 (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) (⟨7123213,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5366_valid endpointValue5367_valid endpointPass5366_4
private theorem n5366_0_0j10 : SpanFeatureComponent (atomOwner ⟨5366,by decide⟩) 128 (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) (⟨7123213,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5366_valid endpointValue5367_valid endpointPass5366_10
theorem atomReplay5366 : Numerics.SpanFeatureBounds (atomOwner ⟨5366,by decide⟩) (atomSpan ⟨5366,by decide⟩) (atomLeft ⟨5366,by decide⟩) (atomRight ⟨5366,by decide⟩) := by
  have hs : atomSpan ⟨5366,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5366,by decide⟩ = (⟨29176330481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5366,by decide⟩ = (⟨7123213,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5366_0_0j0
  · exact n5366_0_0j1
  · exact n5366_0_0j2
  · exact n5366_0_0j3
  · exact n5366_0_0j4
  · exact n5366_0_0j5
  · exact n5366_0_0j6
  · exact n5366_0_0j7
  · exact n5366_0_0j8
  · exact n5366_0_0j9
  · exact n5366_0_0j10
private theorem n5367_0_0j0 : SpanFeatureComponent (atomOwner ⟨5367,by decide⟩) 128 (⟨7123213,11059200,by decide,by decide⟩ : ℚ) (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5367_0_0v (by simp) n5367_0_0t0
private theorem n5367_0_0j1 : SpanFeatureComponent (atomOwner ⟨5367,by decide⟩) 128 (⟨7123213,11059200,by decide,by decide⟩ : ℚ) (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5367_0_0v (by simp) n5367_0_0t1
private theorem n5367_0_0j2 : SpanFeatureComponent (atomOwner ⟨5367,by decide⟩) 128 (⟨7123213,11059200,by decide,by decide⟩ : ℚ) (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5367_0_0v (by simp) n5367_0_0t2
private theorem n5367_0_0j3 : SpanFeatureComponent (atomOwner ⟨5367,by decide⟩) 128 (⟨7123213,11059200,by decide,by decide⟩ : ℚ) (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5367_0_0v (by simp) n5367_0_0t3
private theorem n5367_0_0j5 : SpanFeatureComponent (atomOwner ⟨5367,by decide⟩) 128 (⟨7123213,11059200,by decide,by decide⟩ : ℚ) (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5367_0_0v (by simp) n5367_0_0t5
private theorem n5367_0_0j6 : SpanFeatureComponent (atomOwner ⟨5367,by decide⟩) 128 (⟨7123213,11059200,by decide,by decide⟩ : ℚ) (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5367_0_0v (fun _ => activeSpan128) n5367_0_0t6
private theorem n5367_0_0j7 : SpanFeatureComponent (atomOwner ⟨5367,by decide⟩) 128 (⟨7123213,11059200,by decide,by decide⟩ : ℚ) (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5367_0_0v (by simp) n5367_0_0t7
private theorem n5367_0_0j8 : SpanFeatureComponent (atomOwner ⟨5367,by decide⟩) 128 (⟨7123213,11059200,by decide,by decide⟩ : ℚ) (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5367_0_0v (by simp) n5367_0_0t8
private theorem n5367_0_0j9 : SpanFeatureComponent (atomOwner ⟨5367,by decide⟩) 128 (⟨7123213,11059200,by decide,by decide⟩ : ℚ) (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5367_0_0v (by simp) n5367_0_0t9
private theorem n5367_0_0j4 : SpanFeatureComponent (atomOwner ⟨5367,by decide⟩) 128 (⟨7123213,11059200,by decide,by decide⟩ : ℚ) (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5367_valid endpointValue5368_valid endpointPass5367_4
private theorem n5367_0_0j10 : SpanFeatureComponent (atomOwner ⟨5367,by decide⟩) 128 (⟨7123213,11059200,by decide,by decide⟩ : ℚ) (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5367_valid endpointValue5368_valid endpointPass5367_10
theorem atomReplay5367 : Numerics.SpanFeatureBounds (atomOwner ⟨5367,by decide⟩) (atomSpan ⟨5367,by decide⟩) (atomLeft ⟨5367,by decide⟩) (atomRight ⟨5367,by decide⟩) := by
  have hs : atomSpan ⟨5367,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5367,by decide⟩ = (⟨7123213,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5367,by decide⟩ = (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5367_0_0j0
  · exact n5367_0_0j1
  · exact n5367_0_0j2
  · exact n5367_0_0j3
  · exact n5367_0_0j4
  · exact n5367_0_0j5
  · exact n5367_0_0j6
  · exact n5367_0_0j7
  · exact n5367_0_0j8
  · exact n5367_0_0j9
  · exact n5367_0_0j10
private theorem n5368_0_0j0 : SpanFeatureComponent (atomOwner ⟨5368,by decide⟩) 128 (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5368_0_0v (by simp) n5368_0_0t0
private theorem n5368_0_0j1 : SpanFeatureComponent (atomOwner ⟨5368,by decide⟩) 128 (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5368_0_0v (by simp) n5368_0_0t1
private theorem n5368_0_0j2 : SpanFeatureComponent (atomOwner ⟨5368,by decide⟩) 128 (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5368_0_0v (by simp) n5368_0_0t2
private theorem n5368_0_0j3 : SpanFeatureComponent (atomOwner ⟨5368,by decide⟩) 128 (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5368_0_0v (by simp) n5368_0_0t3
private theorem n5368_0_0j5 : SpanFeatureComponent (atomOwner ⟨5368,by decide⟩) 128 (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5368_0_0v (by simp) n5368_0_0t5
private theorem n5368_0_0j6 : SpanFeatureComponent (atomOwner ⟨5368,by decide⟩) 128 (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5368_0_0v (fun _ => activeSpan128) n5368_0_0t6
private theorem n5368_0_0j7 : SpanFeatureComponent (atomOwner ⟨5368,by decide⟩) 128 (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5368_0_0v (by simp) n5368_0_0t7
private theorem n5368_0_0j8 : SpanFeatureComponent (atomOwner ⟨5368,by decide⟩) 128 (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5368_0_0v (by simp) n5368_0_0t8
private theorem n5368_0_0j9 : SpanFeatureComponent (atomOwner ⟨5368,by decide⟩) 128 (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5368_0_0v (by simp) n5368_0_0t9
private theorem n5368_0_0j4 : SpanFeatureComponent (atomOwner ⟨5368,by decide⟩) 128 (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5368_valid endpointValue5369_valid endpointPass5368_4
private theorem n5368_0_0j10 : SpanFeatureComponent (atomOwner ⟨5368,by decide⟩) 128 (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5368_valid endpointValue5369_valid endpointPass5368_10
theorem atomReplay5368 : Numerics.SpanFeatureBounds (atomOwner ⟨5368,by decide⟩) (atomSpan ⟨5368,by decide⟩) (atomLeft ⟨5368,by decide⟩) (atomRight ⟨5368,by decide⟩) := by
  have hs : atomSpan ⟨5368,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5368,by decide⟩ = (⟨1080630717,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5368,by decide⟩ = (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5368_0_0j0
  · exact n5368_0_0j1
  · exact n5368_0_0j2
  · exact n5368_0_0j3
  · exact n5368_0_0j4
  · exact n5368_0_0j5
  · exact n5368_0_0j6
  · exact n5368_0_0j7
  · exact n5368_0_0j8
  · exact n5368_0_0j9
  · exact n5368_0_0j10
private theorem n5369_0_0j0 : SpanFeatureComponent (atomOwner ⟨5369,by decide⟩) 128 (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5369_0_0v (by simp) n5369_0_0t0
private theorem n5369_0_0j1 : SpanFeatureComponent (atomOwner ⟨5369,by decide⟩) 128 (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5369_0_0v (by simp) n5369_0_0t1
private theorem n5369_0_0j2 : SpanFeatureComponent (atomOwner ⟨5369,by decide⟩) 128 (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5369_0_0v (by simp) n5369_0_0t2
private theorem n5369_0_0j3 : SpanFeatureComponent (atomOwner ⟨5369,by decide⟩) 128 (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5369_0_0v (by simp) n5369_0_0t3
private theorem n5369_0_0j5 : SpanFeatureComponent (atomOwner ⟨5369,by decide⟩) 128 (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5369_0_0v (by simp) n5369_0_0t5
private theorem n5369_0_0j6 : SpanFeatureComponent (atomOwner ⟨5369,by decide⟩) 128 (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5369_0_0v (fun _ => activeSpan128) n5369_0_0t6
private theorem n5369_0_0j7 : SpanFeatureComponent (atomOwner ⟨5369,by decide⟩) 128 (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5369_0_0v (by simp) n5369_0_0t7
private theorem n5369_0_0j8 : SpanFeatureComponent (atomOwner ⟨5369,by decide⟩) 128 (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5369_0_0v (by simp) n5369_0_0t8
private theorem n5369_0_0j9 : SpanFeatureComponent (atomOwner ⟨5369,by decide⟩) 128 (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5369_0_0v (by simp) n5369_0_0t9
private theorem n5369_0_0j4 : SpanFeatureComponent (atomOwner ⟨5369,by decide⟩) 128 (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5369_valid endpointValue5370_valid endpointPass5369_4
private theorem n5369_0_0j10 : SpanFeatureComponent (atomOwner ⟨5369,by decide⟩) 128 (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5369_valid endpointValue5370_valid endpointPass5369_10
theorem atomReplay5369 : Numerics.SpanFeatureBounds (atomOwner ⟨5369,by decide⟩) (atomSpan ⟨5369,by decide⟩) (atomLeft ⟨5369,by decide⟩) (atomRight ⟨5369,by decide⟩) := by
  have hs : atomSpan ⟨5369,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5369,by decide⟩ = (⟨3647172151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5369,by decide⟩ = (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5369_0_0j0
  · exact n5369_0_0j1
  · exact n5369_0_0j2
  · exact n5369_0_0j3
  · exact n5369_0_0j4
  · exact n5369_0_0j5
  · exact n5369_0_0j6
  · exact n5369_0_0j7
  · exact n5369_0_0j8
  · exact n5369_0_0j9
  · exact n5369_0_0j10
private theorem n5370_0_0j0 : SpanFeatureComponent (atomOwner ⟨5370,by decide⟩) 128 (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) (⟨16885457,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5370_0_0v (by simp) n5370_0_0t0
private theorem n5370_0_0j1 : SpanFeatureComponent (atomOwner ⟨5370,by decide⟩) 128 (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) (⟨16885457,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5370_0_0v (by simp) n5370_0_0t1
private theorem n5370_0_0j2 : SpanFeatureComponent (atomOwner ⟨5370,by decide⟩) 128 (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) (⟨16885457,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5370_0_0v (by simp) n5370_0_0t2
private theorem n5370_0_0j3 : SpanFeatureComponent (atomOwner ⟨5370,by decide⟩) 128 (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) (⟨16885457,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5370_0_0v (by simp) n5370_0_0t3
private theorem n5370_0_0j5 : SpanFeatureComponent (atomOwner ⟨5370,by decide⟩) 128 (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) (⟨16885457,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5370_0_0v (by simp) n5370_0_0t5
private theorem n5370_0_0j6 : SpanFeatureComponent (atomOwner ⟨5370,by decide⟩) 128 (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) (⟨16885457,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5370_0_0v (fun _ => activeSpan128) n5370_0_0t6
private theorem n5370_0_0j7 : SpanFeatureComponent (atomOwner ⟨5370,by decide⟩) 128 (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) (⟨16885457,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5370_0_0v (by simp) n5370_0_0t7
private theorem n5370_0_0j8 : SpanFeatureComponent (atomOwner ⟨5370,by decide⟩) 128 (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) (⟨16885457,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5370_0_0v (by simp) n5370_0_0t8
private theorem n5370_0_0j9 : SpanFeatureComponent (atomOwner ⟨5370,by decide⟩) 128 (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) (⟨16885457,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5370_0_0v (by simp) n5370_0_0t9
private theorem n5370_0_0j4 : SpanFeatureComponent (atomOwner ⟨5370,by decide⟩) 128 (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) (⟨16885457,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5370_valid endpointValue5371_valid endpointPass5370_4
private theorem n5370_0_0j10 : SpanFeatureComponent (atomOwner ⟨5370,by decide⟩) 128 (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) (⟨16885457,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5370_valid endpointValue5371_valid endpointPass5370_10
theorem atomReplay5370 : Numerics.SpanFeatureBounds (atomOwner ⟨5370,by decide⟩) (atomSpan ⟨5370,by decide⟩) (atomLeft ⟨5370,by decide⟩) (atomRight ⟨5370,by decide⟩) := by
  have hs : atomSpan ⟨5370,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5370,by decide⟩ = (⟨29177723989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5370,by decide⟩ = (⟨16885457,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5370_0_0j0
  · exact n5370_0_0j1
  · exact n5370_0_0j2
  · exact n5370_0_0j3
  · exact n5370_0_0j4
  · exact n5370_0_0j5
  · exact n5370_0_0j6
  · exact n5370_0_0j7
  · exact n5370_0_0j8
  · exact n5370_0_0j9
  · exact n5370_0_0j10
private theorem n5371_0_0j0 : SpanFeatureComponent (atomOwner ⟨5371,by decide⟩) 128 (⟨16885457,26214400,by decide,by decide⟩ : ℚ) (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5371_0_0v (by simp) n5371_0_0t0
private theorem n5371_0_0j1 : SpanFeatureComponent (atomOwner ⟨5371,by decide⟩) 128 (⟨16885457,26214400,by decide,by decide⟩ : ℚ) (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5371_0_0v (by simp) n5371_0_0t1
private theorem n5371_0_0j2 : SpanFeatureComponent (atomOwner ⟨5371,by decide⟩) 128 (⟨16885457,26214400,by decide,by decide⟩ : ℚ) (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5371_0_0v (by simp) n5371_0_0t2
private theorem n5371_0_0j3 : SpanFeatureComponent (atomOwner ⟨5371,by decide⟩) 128 (⟨16885457,26214400,by decide,by decide⟩ : ℚ) (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5371_0_0v (by simp) n5371_0_0t3
private theorem n5371_0_0j5 : SpanFeatureComponent (atomOwner ⟨5371,by decide⟩) 128 (⟨16885457,26214400,by decide,by decide⟩ : ℚ) (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5371_0_0v (by simp) n5371_0_0t5
private theorem n5371_0_0j6 : SpanFeatureComponent (atomOwner ⟨5371,by decide⟩) 128 (⟨16885457,26214400,by decide,by decide⟩ : ℚ) (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5371_0_0v (fun _ => activeSpan128) n5371_0_0t6
private theorem n5371_0_0j7 : SpanFeatureComponent (atomOwner ⟨5371,by decide⟩) 128 (⟨16885457,26214400,by decide,by decide⟩ : ℚ) (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5371_0_0v (by simp) n5371_0_0t7
private theorem n5371_0_0j8 : SpanFeatureComponent (atomOwner ⟨5371,by decide⟩) 128 (⟨16885457,26214400,by decide,by decide⟩ : ℚ) (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5371_0_0v (by simp) n5371_0_0t8
private theorem n5371_0_0j9 : SpanFeatureComponent (atomOwner ⟨5371,by decide⟩) 128 (⟨16885457,26214400,by decide,by decide⟩ : ℚ) (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5371_0_0v (by simp) n5371_0_0t9
private theorem n5371_0_0j4 : SpanFeatureComponent (atomOwner ⟨5371,by decide⟩) 128 (⟨16885457,26214400,by decide,by decide⟩ : ℚ) (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5371_valid endpointValue5372_valid endpointPass5371_4
private theorem n5371_0_0j10 : SpanFeatureComponent (atomOwner ⟨5371,by decide⟩) 128 (⟨16885457,26214400,by decide,by decide⟩ : ℚ) (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5371_valid endpointValue5372_valid endpointPass5371_10
theorem atomReplay5371 : Numerics.SpanFeatureBounds (atomOwner ⟨5371,by decide⟩) (atomSpan ⟨5371,by decide⟩) (atomLeft ⟨5371,by decide⟩) (atomRight ⟨5371,by decide⟩) := by
  have hs : atomSpan ⟨5371,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5371,by decide⟩ = (⟨16885457,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5371,by decide⟩ = (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5371_0_0j0
  · exact n5371_0_0j1
  · exact n5371_0_0j2
  · exact n5371_0_0j3
  · exact n5371_0_0j4
  · exact n5371_0_0j5
  · exact n5371_0_0j6
  · exact n5371_0_0j7
  · exact n5371_0_0j8
  · exact n5371_0_0j9
  · exact n5371_0_0j10
private theorem n5372_0_0j0 : SpanFeatureComponent (atomOwner ⟨5372,by decide⟩) 128 (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5372_0_0v (by simp) n5372_0_0t0
private theorem n5372_0_0j1 : SpanFeatureComponent (atomOwner ⟨5372,by decide⟩) 128 (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5372_0_0v (by simp) n5372_0_0t1
private theorem n5372_0_0j2 : SpanFeatureComponent (atomOwner ⟨5372,by decide⟩) 128 (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5372_0_0v (by simp) n5372_0_0t2
private theorem n5372_0_0j3 : SpanFeatureComponent (atomOwner ⟨5372,by decide⟩) 128 (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5372_0_0v (by simp) n5372_0_0t3
private theorem n5372_0_0j5 : SpanFeatureComponent (atomOwner ⟨5372,by decide⟩) 128 (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5372_0_0v (by simp) n5372_0_0t5
private theorem n5372_0_0j6 : SpanFeatureComponent (atomOwner ⟨5372,by decide⟩) 128 (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5372_0_0v (fun _ => activeSpan128) n5372_0_0t6
private theorem n5372_0_0j7 : SpanFeatureComponent (atomOwner ⟨5372,by decide⟩) 128 (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5372_0_0v (by simp) n5372_0_0t7
private theorem n5372_0_0j8 : SpanFeatureComponent (atomOwner ⟨5372,by decide⟩) 128 (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5372_0_0v (by simp) n5372_0_0t8
private theorem n5372_0_0j9 : SpanFeatureComponent (atomOwner ⟨5372,by decide⟩) 128 (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5372_0_0v (by simp) n5372_0_0t9
private theorem n5372_0_0j4 : SpanFeatureComponent (atomOwner ⟨5372,by decide⟩) 128 (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5372_valid endpointValue5373_valid endpointPass5372_4
private theorem n5372_0_0j10 : SpanFeatureComponent (atomOwner ⟨5372,by decide⟩) 128 (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5372_valid endpointValue5373_valid endpointPass5372_10
theorem atomReplay5372 : Numerics.SpanFeatureBounds (atomOwner ⟨5372,by decide⟩) (atomSpan ⟨5372,by decide⟩) (atomLeft ⟨5372,by decide⟩) (atomRight ⟨5372,by decide⟩) := by
  have hs : atomSpan ⟨5372,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5372,by decide⟩ = (⟨29178414323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5372,by decide⟩ = (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5372_0_0j0
  · exact n5372_0_0j1
  · exact n5372_0_0j2
  · exact n5372_0_0j3
  · exact n5372_0_0j4
  · exact n5372_0_0j5
  · exact n5372_0_0j6
  · exact n5372_0_0j7
  · exact n5372_0_0j8
  · exact n5372_0_0j9
  · exact n5372_0_0j10
private theorem n5373_0_0j0 : SpanFeatureComponent (atomOwner ⟨5373,by decide⟩) 128 (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5373_0_0v (by simp) n5373_0_0t0
private theorem n5373_0_0j1 : SpanFeatureComponent (atomOwner ⟨5373,by decide⟩) 128 (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5373_0_0v (by simp) n5373_0_0t1
private theorem n5373_0_0j2 : SpanFeatureComponent (atomOwner ⟨5373,by decide⟩) 128 (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5373_0_0v (by simp) n5373_0_0t2
private theorem n5373_0_0j3 : SpanFeatureComponent (atomOwner ⟨5373,by decide⟩) 128 (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5373_0_0v (by simp) n5373_0_0t3
private theorem n5373_0_0j5 : SpanFeatureComponent (atomOwner ⟨5373,by decide⟩) 128 (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5373_0_0v (by simp) n5373_0_0t5
private theorem n5373_0_0j6 : SpanFeatureComponent (atomOwner ⟨5373,by decide⟩) 128 (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5373_0_0v (fun _ => activeSpan128) n5373_0_0t6
private theorem n5373_0_0j7 : SpanFeatureComponent (atomOwner ⟨5373,by decide⟩) 128 (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5373_0_0v (by simp) n5373_0_0t7
private theorem n5373_0_0j8 : SpanFeatureComponent (atomOwner ⟨5373,by decide⟩) 128 (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5373_0_0v (by simp) n5373_0_0t8
private theorem n5373_0_0j9 : SpanFeatureComponent (atomOwner ⟨5373,by decide⟩) 128 (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5373_0_0v (by simp) n5373_0_0t9
private theorem n5373_0_0j4 : SpanFeatureComponent (atomOwner ⟨5373,by decide⟩) 128 (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5373_valid endpointValue5374_valid endpointPass5373_4
private theorem n5373_0_0j10 : SpanFeatureComponent (atomOwner ⟨5373,by decide⟩) 128 (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5373_valid endpointValue5374_valid endpointPass5373_10
theorem atomReplay5373 : Numerics.SpanFeatureBounds (atomOwner ⟨5373,by decide⟩) (atomSpan ⟨5373,by decide⟩) (atomLeft ⟨5373,by decide⟩) (atomRight ⟨5373,by decide⟩) := by
  have hs : atomSpan ⟨5373,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5373,by decide⟩ = (⟨3647344733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5373,by decide⟩ = (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5373_0_0j0
  · exact n5373_0_0j1
  · exact n5373_0_0j2
  · exact n5373_0_0j3
  · exact n5373_0_0j4
  · exact n5373_0_0j5
  · exact n5373_0_0j6
  · exact n5373_0_0j7
  · exact n5373_0_0j8
  · exact n5373_0_0j9
  · exact n5373_0_0j10
private theorem n5374_0_0j0 : SpanFeatureComponent (atomOwner ⟨5374,by decide⟩) 128 (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) (⟨56991097,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5374_0_0v (by simp) n5374_0_0t0
private theorem n5374_0_0j1 : SpanFeatureComponent (atomOwner ⟨5374,by decide⟩) 128 (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) (⟨56991097,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5374_0_0v (by simp) n5374_0_0t1
private theorem n5374_0_0j2 : SpanFeatureComponent (atomOwner ⟨5374,by decide⟩) 128 (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) (⟨56991097,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5374_0_0v (by simp) n5374_0_0t2
private theorem n5374_0_0j3 : SpanFeatureComponent (atomOwner ⟨5374,by decide⟩) 128 (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) (⟨56991097,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5374_0_0v (by simp) n5374_0_0t3
private theorem n5374_0_0j5 : SpanFeatureComponent (atomOwner ⟨5374,by decide⟩) 128 (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) (⟨56991097,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5374_0_0v (by simp) n5374_0_0t5
private theorem n5374_0_0j6 : SpanFeatureComponent (atomOwner ⟨5374,by decide⟩) 128 (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) (⟨56991097,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5374_0_0v (fun _ => activeSpan128) n5374_0_0t6
private theorem n5374_0_0j7 : SpanFeatureComponent (atomOwner ⟨5374,by decide⟩) 128 (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) (⟨56991097,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5374_0_0v (by simp) n5374_0_0t7
private theorem n5374_0_0j8 : SpanFeatureComponent (atomOwner ⟨5374,by decide⟩) 128 (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) (⟨56991097,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5374_0_0v (by simp) n5374_0_0t8
private theorem n5374_0_0j9 : SpanFeatureComponent (atomOwner ⟨5374,by decide⟩) 128 (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) (⟨56991097,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5374_0_0v (by simp) n5374_0_0t9
private theorem n5374_0_0j4 : SpanFeatureComponent (atomOwner ⟨5374,by decide⟩) 128 (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) (⟨56991097,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5374_valid endpointValue5375_valid endpointPass5374_4
private theorem n5374_0_0j10 : SpanFeatureComponent (atomOwner ⟨5374,by decide⟩) 128 (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) (⟨56991097,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5374_valid endpointValue5375_valid endpointPass5374_10
theorem atomReplay5374 : Numerics.SpanFeatureBounds (atomOwner ⟨5374,by decide⟩) (atomSpan ⟨5374,by decide⟩) (atomLeft ⟨5374,by decide⟩) (atomRight ⟨5374,by decide⟩) := by
  have hs : atomSpan ⟨5374,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5374,by decide⟩ = (⟨1080707419,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5374,by decide⟩ = (⟨56991097,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5374_0_0j0
  · exact n5374_0_0j1
  · exact n5374_0_0j2
  · exact n5374_0_0j3
  · exact n5374_0_0j4
  · exact n5374_0_0j5
  · exact n5374_0_0j6
  · exact n5374_0_0j7
  · exact n5374_0_0j8
  · exact n5374_0_0j9
  · exact n5374_0_0j10
private theorem n5375_0_0j0 : SpanFeatureComponent (atomOwner ⟨5375,by decide⟩) 128 (⟨56991097,88473600,by decide,by decide⟩ : ℚ) (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5375_0_0v (by simp) n5375_0_0t0
private theorem n5375_0_0j1 : SpanFeatureComponent (atomOwner ⟨5375,by decide⟩) 128 (⟨56991097,88473600,by decide,by decide⟩ : ℚ) (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5375_0_0v (by simp) n5375_0_0t1
private theorem n5375_0_0j2 : SpanFeatureComponent (atomOwner ⟨5375,by decide⟩) 128 (⟨56991097,88473600,by decide,by decide⟩ : ℚ) (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5375_0_0v (by simp) n5375_0_0t2
private theorem n5375_0_0j3 : SpanFeatureComponent (atomOwner ⟨5375,by decide⟩) 128 (⟨56991097,88473600,by decide,by decide⟩ : ℚ) (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5375_0_0v (by simp) n5375_0_0t3
private theorem n5375_0_0j5 : SpanFeatureComponent (atomOwner ⟨5375,by decide⟩) 128 (⟨56991097,88473600,by decide,by decide⟩ : ℚ) (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5375_0_0v (by simp) n5375_0_0t5
private theorem n5375_0_0j6 : SpanFeatureComponent (atomOwner ⟨5375,by decide⟩) 128 (⟨56991097,88473600,by decide,by decide⟩ : ℚ) (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5375_0_0v (fun _ => activeSpan128) n5375_0_0t6
private theorem n5375_0_0j7 : SpanFeatureComponent (atomOwner ⟨5375,by decide⟩) 128 (⟨56991097,88473600,by decide,by decide⟩ : ℚ) (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5375_0_0v (by simp) n5375_0_0t7
private theorem n5375_0_0j8 : SpanFeatureComponent (atomOwner ⟨5375,by decide⟩) 128 (⟨56991097,88473600,by decide,by decide⟩ : ℚ) (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5375_0_0v (by simp) n5375_0_0t8
private theorem n5375_0_0j9 : SpanFeatureComponent (atomOwner ⟨5375,by decide⟩) 128 (⟨56991097,88473600,by decide,by decide⟩ : ℚ) (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5375_0_0v (by simp) n5375_0_0t9
private theorem n5375_0_0j4 : SpanFeatureComponent (atomOwner ⟨5375,by decide⟩) 128 (⟨56991097,88473600,by decide,by decide⟩ : ℚ) (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5375_valid endpointValue5376_valid endpointPass5375_4
private theorem n5375_0_0j10 : SpanFeatureComponent (atomOwner ⟨5375,by decide⟩) 128 (⟨56991097,88473600,by decide,by decide⟩ : ℚ) (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5375_valid endpointValue5376_valid endpointPass5375_10
theorem atomReplay5375 : Numerics.SpanFeatureBounds (atomOwner ⟨5375,by decide⟩) (atomSpan ⟨5375,by decide⟩) (atomLeft ⟨5375,by decide⟩) (atomRight ⟨5375,by decide⟩) := by
  have hs : atomSpan ⟨5375,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5375,by decide⟩ = (⟨56991097,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5375,by decide⟩ = (⟨29179781911,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5375_0_0j0
  · exact n5375_0_0j1
  · exact n5375_0_0j2
  · exact n5375_0_0j3
  · exact n5375_0_0j4
  · exact n5375_0_0j5
  · exact n5375_0_0j6
  · exact n5375_0_0j7
  · exact n5375_0_0j8
  · exact n5375_0_0j9
  · exact n5375_0_0j10

theorem replayPart167 : CoversIndices AtomReplayed 5344 5376 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5344 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5344
  · intro h
    exact atomReplay5345
  · intro h
    exact atomReplay5346
  · intro h
    exact atomReplay5347
  · intro h
    exact atomReplay5348
  · intro h
    exact atomReplay5349
  · intro h
    exact atomReplay5350
  · intro h
    exact atomReplay5351
  · intro h
    exact atomReplay5352
  · intro h
    exact atomReplay5353
  · intro h
    exact atomReplay5354
  · intro h
    exact atomReplay5355
  · intro h
    exact atomReplay5356
  · intro h
    exact atomReplay5357
  · intro h
    exact atomReplay5358
  · intro h
    exact atomReplay5359
  · intro h
    exact atomReplay5360
  · intro h
    exact atomReplay5361
  · intro h
    exact atomReplay5362
  · intro h
    exact atomReplay5363
  · intro h
    exact atomReplay5364
  · intro h
    exact atomReplay5365
  · intro h
    exact atomReplay5366
  · intro h
    exact atomReplay5367
  · intro h
    exact atomReplay5368
  · intro h
    exact atomReplay5369
  · intro h
    exact atomReplay5370
  · intro h
    exact atomReplay5371
  · intro h
    exact atomReplay5372
  · intro h
    exact atomReplay5373
  · intro h
    exact atomReplay5374
  · intro h
    exact atomReplay5375
end Frankl.CertificateFeature
