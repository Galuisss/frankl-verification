import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part315
import Frankl.CertificateFeatureReplay.Part313
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10080_0_0j0 : SpanFeatureComponent (atomOwner ⟨10080,by decide⟩) 136 (⟨17918247,26214400,by decide,by decide⟩ : ℚ) (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10080_0_0v (by simp) n10080_0_0t0
private theorem n10080_0_0j1 : SpanFeatureComponent (atomOwner ⟨10080,by decide⟩) 136 (⟨17918247,26214400,by decide,by decide⟩ : ℚ) (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10080_0_0v (by simp) n10080_0_0t1
private theorem n10080_0_0j2 : SpanFeatureComponent (atomOwner ⟨10080,by decide⟩) 136 (⟨17918247,26214400,by decide,by decide⟩ : ℚ) (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10080_0_0v (by simp) n10080_0_0t2
private theorem n10080_0_0j3 : SpanFeatureComponent (atomOwner ⟨10080,by decide⟩) 136 (⟨17918247,26214400,by decide,by decide⟩ : ℚ) (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10080_0_0v (by simp) n10080_0_0t3
private theorem n10080_0_0j5 : SpanFeatureComponent (atomOwner ⟨10080,by decide⟩) 136 (⟨17918247,26214400,by decide,by decide⟩ : ℚ) (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10080_0_0v (by simp) n10080_0_0t5
private theorem n10080_0_0j6 : SpanFeatureComponent (atomOwner ⟨10080,by decide⟩) 136 (⟨17918247,26214400,by decide,by decide⟩ : ℚ) (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10080_0_0v (fun _ => activeSpan136) n10080_0_0t6
private theorem n10080_0_0j7 : SpanFeatureComponent (atomOwner ⟨10080,by decide⟩) 136 (⟨17918247,26214400,by decide,by decide⟩ : ℚ) (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10080_0_0v (by simp) n10080_0_0t7
private theorem n10080_0_0j8 : SpanFeatureComponent (atomOwner ⟨10080,by decide⟩) 136 (⟨17918247,26214400,by decide,by decide⟩ : ℚ) (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10080_0_0v (by simp) n10080_0_0t8
private theorem n10080_0_0j9 : SpanFeatureComponent (atomOwner ⟨10080,by decide⟩) 136 (⟨17918247,26214400,by decide,by decide⟩ : ℚ) (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10080_0_0v (by simp) n10080_0_0t9
private theorem n10080_0_0j4 : SpanFeatureComponent (atomOwner ⟨10080,by decide⟩) 136 (⟨17918247,26214400,by decide,by decide⟩ : ℚ) (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10080_valid endpointValue10081_valid endpointPass10080_4
private theorem n10080_0_0j10 : SpanFeatureComponent (atomOwner ⟨10080,by decide⟩) 136 (⟨17918247,26214400,by decide,by decide⟩ : ℚ) (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10080_valid endpointValue10081_valid endpointPass10080_10
theorem atomReplay10080 : Numerics.SpanFeatureBounds (atomOwner ⟨10080,by decide⟩) (atomSpan ⟨10080,by decide⟩) (atomLeft ⟨10080,by decide⟩) (atomRight ⟨10080,by decide⟩) := by
  have hs : atomSpan ⟨10080,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10080,by decide⟩ = (⟨17918247,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10080,by decide⟩ = (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10080_0_0j0
  · exact n10080_0_0j1
  · exact n10080_0_0j2
  · exact n10080_0_0j3
  · exact n10080_0_0j4
  · exact n10080_0_0j5
  · exact n10080_0_0j6
  · exact n10080_0_0j7
  · exact n10080_0_0j8
  · exact n10080_0_0j9
  · exact n10080_0_0j10
private theorem n10081_0_0j0 : SpanFeatureComponent (atomOwner ⟨10081,by decide⟩) 136 (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10081_0_0v (by simp) n10081_0_0t0
private theorem n10081_0_0j1 : SpanFeatureComponent (atomOwner ⟨10081,by decide⟩) 136 (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10081_0_0v (by simp) n10081_0_0t1
private theorem n10081_0_0j2 : SpanFeatureComponent (atomOwner ⟨10081,by decide⟩) 136 (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10081_0_0v (by simp) n10081_0_0t2
private theorem n10081_0_0j3 : SpanFeatureComponent (atomOwner ⟨10081,by decide⟩) 136 (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10081_0_0v (by simp) n10081_0_0t3
private theorem n10081_0_0j5 : SpanFeatureComponent (atomOwner ⟨10081,by decide⟩) 136 (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10081_0_0v (by simp) n10081_0_0t5
private theorem n10081_0_0j6 : SpanFeatureComponent (atomOwner ⟨10081,by decide⟩) 136 (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10081_0_0v (fun _ => activeSpan136) n10081_0_0t6
private theorem n10081_0_0j7 : SpanFeatureComponent (atomOwner ⟨10081,by decide⟩) 136 (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10081_0_0v (by simp) n10081_0_0t7
private theorem n10081_0_0j8 : SpanFeatureComponent (atomOwner ⟨10081,by decide⟩) 136 (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10081_0_0v (by simp) n10081_0_0t8
private theorem n10081_0_0j9 : SpanFeatureComponent (atomOwner ⟨10081,by decide⟩) 136 (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10081_0_0v (by simp) n10081_0_0t9
private theorem n10081_0_0j4 : SpanFeatureComponent (atomOwner ⟨10081,by decide⟩) 136 (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10081_valid endpointValue10082_valid endpointPass10081_4
private theorem n10081_0_0j10 : SpanFeatureComponent (atomOwner ⟨10081,by decide⟩) 136 (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10081_valid endpointValue10082_valid endpointPass10081_10
theorem atomReplay10081 : Numerics.SpanFeatureBounds (atomOwner ⟨10081,by decide⟩) (atomSpan ⟨10081,by decide⟩) (atomLeft ⟨10081,by decide⟩) (atomRight ⟨10081,by decide⟩) := by
  have hs : atomSpan ⟨10081,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10081,by decide⟩ = (⟨30963137867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10081,by decide⟩ = (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10081_0_0j0
  · exact n10081_0_0j1
  · exact n10081_0_0j2
  · exact n10081_0_0j3
  · exact n10081_0_0j4
  · exact n10081_0_0j5
  · exact n10081_0_0j6
  · exact n10081_0_0j7
  · exact n10081_0_0j8
  · exact n10081_0_0j9
  · exact n10081_0_0j10
private theorem n10082_0_0j0 : SpanFeatureComponent (atomOwner ⟨10082,by decide⟩) 136 (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10082_0_0v (by simp) n10082_0_0t0
private theorem n10082_0_0j1 : SpanFeatureComponent (atomOwner ⟨10082,by decide⟩) 136 (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10082_0_0v (by simp) n10082_0_0t1
private theorem n10082_0_0j2 : SpanFeatureComponent (atomOwner ⟨10082,by decide⟩) 136 (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10082_0_0v (by simp) n10082_0_0t2
private theorem n10082_0_0j3 : SpanFeatureComponent (atomOwner ⟨10082,by decide⟩) 136 (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10082_0_0v (by simp) n10082_0_0t3
private theorem n10082_0_0j5 : SpanFeatureComponent (atomOwner ⟨10082,by decide⟩) 136 (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10082_0_0v (by simp) n10082_0_0t5
private theorem n10082_0_0j6 : SpanFeatureComponent (atomOwner ⟨10082,by decide⟩) 136 (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10082_0_0v (fun _ => activeSpan136) n10082_0_0t6
private theorem n10082_0_0j7 : SpanFeatureComponent (atomOwner ⟨10082,by decide⟩) 136 (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10082_0_0v (by simp) n10082_0_0t7
private theorem n10082_0_0j8 : SpanFeatureComponent (atomOwner ⟨10082,by decide⟩) 136 (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10082_0_0v (by simp) n10082_0_0t8
private theorem n10082_0_0j9 : SpanFeatureComponent (atomOwner ⟨10082,by decide⟩) 136 (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10082_0_0v (by simp) n10082_0_0t9
private theorem n10082_0_0j4 : SpanFeatureComponent (atomOwner ⟨10082,by decide⟩) 136 (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10082_valid endpointValue10083_valid endpointPass10082_4
private theorem n10082_0_0j10 : SpanFeatureComponent (atomOwner ⟨10082,by decide⟩) 136 (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10082_valid endpointValue10083_valid endpointPass10082_10
theorem atomReplay10082 : Numerics.SpanFeatureBounds (atomOwner ⟨10082,by decide⟩) (atomSpan ⟨10082,by decide⟩) (atomLeft ⟨10082,by decide⟩) (atomRight ⟨10082,by decide⟩) := by
  have hs : atomSpan ⟨10082,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10082,by decide⟩ = (⟨3870443033,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10082,by decide⟩ = (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10082_0_0j0
  · exact n10082_0_0j1
  · exact n10082_0_0j2
  · exact n10082_0_0j3
  · exact n10082_0_0j4
  · exact n10082_0_0j5
  · exact n10082_0_0j6
  · exact n10082_0_0j7
  · exact n10082_0_0j8
  · exact n10082_0_0j9
  · exact n10082_0_0j10
private theorem n10083_0_0j0 : SpanFeatureComponent (atomOwner ⟨10083,by decide⟩) 136 (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) (⟨7559657,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10083_0_0v (by simp) n10083_0_0t0
private theorem n10083_0_0j1 : SpanFeatureComponent (atomOwner ⟨10083,by decide⟩) 136 (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) (⟨7559657,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10083_0_0v (by simp) n10083_0_0t1
private theorem n10083_0_0j2 : SpanFeatureComponent (atomOwner ⟨10083,by decide⟩) 136 (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) (⟨7559657,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10083_0_0v (by simp) n10083_0_0t2
private theorem n10083_0_0j3 : SpanFeatureComponent (atomOwner ⟨10083,by decide⟩) 136 (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) (⟨7559657,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10083_0_0v (by simp) n10083_0_0t3
private theorem n10083_0_0j5 : SpanFeatureComponent (atomOwner ⟨10083,by decide⟩) 136 (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) (⟨7559657,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10083_0_0v (by simp) n10083_0_0t5
private theorem n10083_0_0j6 : SpanFeatureComponent (atomOwner ⟨10083,by decide⟩) 136 (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) (⟨7559657,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10083_0_0v (fun _ => activeSpan136) n10083_0_0t6
private theorem n10083_0_0j7 : SpanFeatureComponent (atomOwner ⟨10083,by decide⟩) 136 (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) (⟨7559657,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10083_0_0v (by simp) n10083_0_0t7
private theorem n10083_0_0j8 : SpanFeatureComponent (atomOwner ⟨10083,by decide⟩) 136 (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) (⟨7559657,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10083_0_0v (by simp) n10083_0_0t8
private theorem n10083_0_0j9 : SpanFeatureComponent (atomOwner ⟨10083,by decide⟩) 136 (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) (⟨7559657,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10083_0_0v (by simp) n10083_0_0t9
private theorem n10083_0_0j4 : SpanFeatureComponent (atomOwner ⟨10083,by decide⟩) 136 (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) (⟨7559657,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10083_valid endpointValue10084_valid endpointPass10083_4
private theorem n10083_0_0j10 : SpanFeatureComponent (atomOwner ⟨10083,by decide⟩) 136 (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) (⟨7559657,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10083_valid endpointValue10084_valid endpointPass10083_10
theorem atomReplay10083 : Numerics.SpanFeatureBounds (atomOwner ⟨10083,by decide⟩) (atomSpan ⟨10083,by decide⟩) (atomLeft ⟨10083,by decide⟩) (atomRight ⟨10083,by decide⟩) := by
  have hs : atomSpan ⟨10083,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10083,by decide⟩ = (⟨1146812963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10083,by decide⟩ = (⟨7559657,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10083_0_0j0
  · exact n10083_0_0j1
  · exact n10083_0_0j2
  · exact n10083_0_0j3
  · exact n10083_0_0j4
  · exact n10083_0_0j5
  · exact n10083_0_0j6
  · exact n10083_0_0j7
  · exact n10083_0_0j8
  · exact n10083_0_0j9
  · exact n10083_0_0j10
private theorem n10084_0_0j0 : SpanFeatureComponent (atomOwner ⟨10084,by decide⟩) 136 (⟨7559657,11059200,by decide,by decide⟩ : ℚ) (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10084_0_0v (by simp) n10084_0_0t0
private theorem n10084_0_0j1 : SpanFeatureComponent (atomOwner ⟨10084,by decide⟩) 136 (⟨7559657,11059200,by decide,by decide⟩ : ℚ) (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10084_0_0v (by simp) n10084_0_0t1
private theorem n10084_0_0j2 : SpanFeatureComponent (atomOwner ⟨10084,by decide⟩) 136 (⟨7559657,11059200,by decide,by decide⟩ : ℚ) (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10084_0_0v (by simp) n10084_0_0t2
private theorem n10084_0_0j3 : SpanFeatureComponent (atomOwner ⟨10084,by decide⟩) 136 (⟨7559657,11059200,by decide,by decide⟩ : ℚ) (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10084_0_0v (by simp) n10084_0_0t3
private theorem n10084_0_0j5 : SpanFeatureComponent (atomOwner ⟨10084,by decide⟩) 136 (⟨7559657,11059200,by decide,by decide⟩ : ℚ) (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10084_0_0v (by simp) n10084_0_0t5
private theorem n10084_0_0j6 : SpanFeatureComponent (atomOwner ⟨10084,by decide⟩) 136 (⟨7559657,11059200,by decide,by decide⟩ : ℚ) (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10084_0_0v (fun _ => activeSpan136) n10084_0_0t6
private theorem n10084_0_0j7 : SpanFeatureComponent (atomOwner ⟨10084,by decide⟩) 136 (⟨7559657,11059200,by decide,by decide⟩ : ℚ) (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10084_0_0v (by simp) n10084_0_0t7
private theorem n10084_0_0j8 : SpanFeatureComponent (atomOwner ⟨10084,by decide⟩) 136 (⟨7559657,11059200,by decide,by decide⟩ : ℚ) (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10084_0_0v (by simp) n10084_0_0t8
private theorem n10084_0_0j9 : SpanFeatureComponent (atomOwner ⟨10084,by decide⟩) 136 (⟨7559657,11059200,by decide,by decide⟩ : ℚ) (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10084_0_0v (by simp) n10084_0_0t9
private theorem n10084_0_0j4 : SpanFeatureComponent (atomOwner ⟨10084,by decide⟩) 136 (⟨7559657,11059200,by decide,by decide⟩ : ℚ) (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10084_valid endpointValue10085_valid endpointPass10084_4
private theorem n10084_0_0j10 : SpanFeatureComponent (atomOwner ⟨10084,by decide⟩) 136 (⟨7559657,11059200,by decide,by decide⟩ : ℚ) (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10084_valid endpointValue10085_valid endpointPass10084_10
theorem atomReplay10084 : Numerics.SpanFeatureBounds (atomOwner ⟨10084,by decide⟩) (atomSpan ⟨10084,by decide⟩) (atomLeft ⟨10084,by decide⟩) (atomRight ⟨10084,by decide⟩) := by
  have hs : atomSpan ⟨10084,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10084,by decide⟩ = (⟨7559657,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10084,by decide⟩ = (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10084_0_0j0
  · exact n10084_0_0j1
  · exact n10084_0_0j2
  · exact n10084_0_0j3
  · exact n10084_0_0j4
  · exact n10084_0_0j5
  · exact n10084_0_0j6
  · exact n10084_0_0j7
  · exact n10084_0_0j8
  · exact n10084_0_0j9
  · exact n10084_0_0j10
private theorem n10085_0_0j0 : SpanFeatureComponent (atomOwner ⟨10085,by decide⟩) 136 (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) (⟨143357237,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10085_0_0v (by simp) n10085_0_0t0
private theorem n10085_0_0j1 : SpanFeatureComponent (atomOwner ⟨10085,by decide⟩) 136 (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) (⟨143357237,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10085_0_0v (by simp) n10085_0_0t1
private theorem n10085_0_0j2 : SpanFeatureComponent (atomOwner ⟨10085,by decide⟩) 136 (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) (⟨143357237,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10085_0_0v (by simp) n10085_0_0t2
private theorem n10085_0_0j3 : SpanFeatureComponent (atomOwner ⟨10085,by decide⟩) 136 (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) (⟨143357237,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10085_0_0v (by simp) n10085_0_0t3
private theorem n10085_0_0j5 : SpanFeatureComponent (atomOwner ⟨10085,by decide⟩) 136 (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) (⟨143357237,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10085_0_0v (by simp) n10085_0_0t5
private theorem n10085_0_0j6 : SpanFeatureComponent (atomOwner ⟨10085,by decide⟩) 136 (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) (⟨143357237,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10085_0_0v (fun _ => activeSpan136) n10085_0_0t6
private theorem n10085_0_0j7 : SpanFeatureComponent (atomOwner ⟨10085,by decide⟩) 136 (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) (⟨143357237,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10085_0_0v (by simp) n10085_0_0t7
private theorem n10085_0_0j8 : SpanFeatureComponent (atomOwner ⟨10085,by decide⟩) 136 (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) (⟨143357237,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10085_0_0v (by simp) n10085_0_0t8
private theorem n10085_0_0j9 : SpanFeatureComponent (atomOwner ⟨10085,by decide⟩) 136 (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) (⟨143357237,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10085_0_0v (by simp) n10085_0_0t9
private theorem n10085_0_0j4 : SpanFeatureComponent (atomOwner ⟨10085,by decide⟩) 136 (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) (⟨143357237,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10085_valid endpointValue10086_valid endpointPass10085_4
private theorem n10085_0_0j10 : SpanFeatureComponent (atomOwner ⟨10085,by decide⟩) 136 (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) (⟨143357237,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10085_valid endpointValue10086_valid endpointPass10085_10
theorem atomReplay10085 : Numerics.SpanFeatureBounds (atomOwner ⟨10085,by decide⟩) (atomSpan ⟨10085,by decide⟩) (atomLeft ⟨10085,by decide⟩) (atomRight ⟨10085,by decide⟩) := by
  have hs : atomSpan ⟨10085,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10085,by decide⟩ = (⟨30964759471,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10085,by decide⟩ = (⟨143357237,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10085_0_0j0
  · exact n10085_0_0j1
  · exact n10085_0_0j2
  · exact n10085_0_0j3
  · exact n10085_0_0j4
  · exact n10085_0_0j5
  · exact n10085_0_0j6
  · exact n10085_0_0j7
  · exact n10085_0_0j8
  · exact n10085_0_0j9
  · exact n10085_0_0j10
private theorem n10086_0_0j0 : SpanFeatureComponent (atomOwner ⟨10086,by decide⟩) 136 (⟨143357237,209715200,by decide,by decide⟩ : ℚ) (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10086_0_0v (by simp) n10086_0_0t0
private theorem n10086_0_0j1 : SpanFeatureComponent (atomOwner ⟨10086,by decide⟩) 136 (⟨143357237,209715200,by decide,by decide⟩ : ℚ) (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10086_0_0v (by simp) n10086_0_0t1
private theorem n10086_0_0j2 : SpanFeatureComponent (atomOwner ⟨10086,by decide⟩) 136 (⟨143357237,209715200,by decide,by decide⟩ : ℚ) (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10086_0_0v (by simp) n10086_0_0t2
private theorem n10086_0_0j3 : SpanFeatureComponent (atomOwner ⟨10086,by decide⟩) 136 (⟨143357237,209715200,by decide,by decide⟩ : ℚ) (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10086_0_0v (by simp) n10086_0_0t3
private theorem n10086_0_0j5 : SpanFeatureComponent (atomOwner ⟨10086,by decide⟩) 136 (⟨143357237,209715200,by decide,by decide⟩ : ℚ) (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10086_0_0v (by simp) n10086_0_0t5
private theorem n10086_0_0j6 : SpanFeatureComponent (atomOwner ⟨10086,by decide⟩) 136 (⟨143357237,209715200,by decide,by decide⟩ : ℚ) (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10086_0_0v (fun _ => activeSpan136) n10086_0_0t6
private theorem n10086_0_0j7 : SpanFeatureComponent (atomOwner ⟨10086,by decide⟩) 136 (⟨143357237,209715200,by decide,by decide⟩ : ℚ) (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10086_0_0v (by simp) n10086_0_0t7
private theorem n10086_0_0j8 : SpanFeatureComponent (atomOwner ⟨10086,by decide⟩) 136 (⟨143357237,209715200,by decide,by decide⟩ : ℚ) (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10086_0_0v (by simp) n10086_0_0t8
private theorem n10086_0_0j9 : SpanFeatureComponent (atomOwner ⟨10086,by decide⟩) 136 (⟨143357237,209715200,by decide,by decide⟩ : ℚ) (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10086_0_0v (by simp) n10086_0_0t9
private theorem n10086_0_0j4 : SpanFeatureComponent (atomOwner ⟨10086,by decide⟩) 136 (⟨143357237,209715200,by decide,by decide⟩ : ℚ) (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10086_valid endpointValue10087_valid endpointPass10086_4
private theorem n10086_0_0j10 : SpanFeatureComponent (atomOwner ⟨10086,by decide⟩) 136 (⟨143357237,209715200,by decide,by decide⟩ : ℚ) (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10086_valid endpointValue10087_valid endpointPass10086_10
theorem atomReplay10086 : Numerics.SpanFeatureBounds (atomOwner ⟨10086,by decide⟩) (atomSpan ⟨10086,by decide⟩) (atomLeft ⟨10086,by decide⟩) (atomRight ⟨10086,by decide⟩) := by
  have hs : atomSpan ⟨10086,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10086,by decide⟩ = (⟨143357237,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10086,by decide⟩ = (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10086_0_0j0
  · exact n10086_0_0j1
  · exact n10086_0_0j2
  · exact n10086_0_0j3
  · exact n10086_0_0j4
  · exact n10086_0_0j5
  · exact n10086_0_0j6
  · exact n10086_0_0j7
  · exact n10086_0_0j8
  · exact n10086_0_0j9
  · exact n10086_0_0j10
private theorem n10087_0_0j0 : SpanFeatureComponent (atomOwner ⟨10087,by decide⟩) 136 (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) (⟨483843259,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10087_0_0v (by simp) n10087_0_0t0
private theorem n10087_0_0j1 : SpanFeatureComponent (atomOwner ⟨10087,by decide⟩) 136 (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) (⟨483843259,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10087_0_0v (by simp) n10087_0_0t1
private theorem n10087_0_0j2 : SpanFeatureComponent (atomOwner ⟨10087,by decide⟩) 136 (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) (⟨483843259,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10087_0_0v (by simp) n10087_0_0t2
private theorem n10087_0_0j3 : SpanFeatureComponent (atomOwner ⟨10087,by decide⟩) 136 (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) (⟨483843259,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10087_0_0v (by simp) n10087_0_0t3
private theorem n10087_0_0j5 : SpanFeatureComponent (atomOwner ⟨10087,by decide⟩) 136 (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) (⟨483843259,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10087_0_0v (by simp) n10087_0_0t5
private theorem n10087_0_0j6 : SpanFeatureComponent (atomOwner ⟨10087,by decide⟩) 136 (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) (⟨483843259,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10087_0_0v (fun _ => activeSpan136) n10087_0_0t6
private theorem n10087_0_0j7 : SpanFeatureComponent (atomOwner ⟨10087,by decide⟩) 136 (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) (⟨483843259,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10087_0_0v (by simp) n10087_0_0t7
private theorem n10087_0_0j8 : SpanFeatureComponent (atomOwner ⟨10087,by decide⟩) 136 (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) (⟨483843259,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10087_0_0v (by simp) n10087_0_0t8
private theorem n10087_0_0j9 : SpanFeatureComponent (atomOwner ⟨10087,by decide⟩) 136 (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) (⟨483843259,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10087_0_0v (by simp) n10087_0_0t9
private theorem n10087_0_0j4 : SpanFeatureComponent (atomOwner ⟨10087,by decide⟩) 136 (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) (⟨483843259,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10087_valid endpointValue10088_valid endpointPass10087_4
private theorem n10087_0_0j10 : SpanFeatureComponent (atomOwner ⟨10087,by decide⟩) 136 (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) (⟨483843259,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10087_valid endpointValue10088_valid endpointPass10087_10
theorem atomReplay10087 : Numerics.SpanFeatureBounds (atomOwner ⟨10087,by decide⟩) (atomSpan ⟨10087,by decide⟩) (atomLeft ⟨10087,by decide⟩) (atomRight ⟨10087,by decide⟩) := by
  have hs : atomSpan ⟨10087,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10087,by decide⟩ = (⟨30965566229,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10087,by decide⟩ = (⟨483843259,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10087_0_0j0
  · exact n10087_0_0j1
  · exact n10087_0_0j2
  · exact n10087_0_0j3
  · exact n10087_0_0j4
  · exact n10087_0_0j5
  · exact n10087_0_0j6
  · exact n10087_0_0j7
  · exact n10087_0_0j8
  · exact n10087_0_0j9
  · exact n10087_0_0j10
private theorem n10088_0_0j0 : SpanFeatureComponent (atomOwner ⟨10088,by decide⟩) 136 (⟨483843259,707788800,by decide,by decide⟩ : ℚ) (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10088_0_0v (by simp) n10088_0_0t0
private theorem n10088_0_0j1 : SpanFeatureComponent (atomOwner ⟨10088,by decide⟩) 136 (⟨483843259,707788800,by decide,by decide⟩ : ℚ) (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10088_0_0v (by simp) n10088_0_0t1
private theorem n10088_0_0j2 : SpanFeatureComponent (atomOwner ⟨10088,by decide⟩) 136 (⟨483843259,707788800,by decide,by decide⟩ : ℚ) (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10088_0_0v (by simp) n10088_0_0t2
private theorem n10088_0_0j3 : SpanFeatureComponent (atomOwner ⟨10088,by decide⟩) 136 (⟨483843259,707788800,by decide,by decide⟩ : ℚ) (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10088_0_0v (by simp) n10088_0_0t3
private theorem n10088_0_0j5 : SpanFeatureComponent (atomOwner ⟨10088,by decide⟩) 136 (⟨483843259,707788800,by decide,by decide⟩ : ℚ) (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10088_0_0v (by simp) n10088_0_0t5
private theorem n10088_0_0j6 : SpanFeatureComponent (atomOwner ⟨10088,by decide⟩) 136 (⟨483843259,707788800,by decide,by decide⟩ : ℚ) (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10088_0_0v (fun _ => activeSpan136) n10088_0_0t6
private theorem n10088_0_0j7 : SpanFeatureComponent (atomOwner ⟨10088,by decide⟩) 136 (⟨483843259,707788800,by decide,by decide⟩ : ℚ) (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10088_0_0v (by simp) n10088_0_0t7
private theorem n10088_0_0j8 : SpanFeatureComponent (atomOwner ⟨10088,by decide⟩) 136 (⟨483843259,707788800,by decide,by decide⟩ : ℚ) (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10088_0_0v (by simp) n10088_0_0t8
private theorem n10088_0_0j9 : SpanFeatureComponent (atomOwner ⟨10088,by decide⟩) 136 (⟨483843259,707788800,by decide,by decide⟩ : ℚ) (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10088_0_0v (by simp) n10088_0_0t9
private theorem n10088_0_0j4 : SpanFeatureComponent (atomOwner ⟨10088,by decide⟩) 136 (⟨483843259,707788800,by decide,by decide⟩ : ℚ) (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10088_valid endpointValue10089_valid endpointPass10088_4
private theorem n10088_0_0j10 : SpanFeatureComponent (atomOwner ⟨10088,by decide⟩) 136 (⟨483843259,707788800,by decide,by decide⟩ : ℚ) (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10088_valid endpointValue10089_valid endpointPass10088_10
theorem atomReplay10088 : Numerics.SpanFeatureBounds (atomOwner ⟨10088,by decide⟩) (atomSpan ⟨10088,by decide⟩) (atomLeft ⟨10088,by decide⟩) (atomRight ⟨10088,by decide⟩) := by
  have hs : atomSpan ⟨10088,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10088,by decide⟩ = (⟨483843259,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10088,by decide⟩ = (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10088_0_0j0
  · exact n10088_0_0j1
  · exact n10088_0_0j2
  · exact n10088_0_0j3
  · exact n10088_0_0j4
  · exact n10088_0_0j5
  · exact n10088_0_0j6
  · exact n10088_0_0j7
  · exact n10088_0_0j8
  · exact n10088_0_0j9
  · exact n10088_0_0j10
private theorem n10089_0_0j0 : SpanFeatureComponent (atomOwner ⟨10089,by decide⟩) 136 (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10089_0_0v (by simp) n10089_0_0t0
private theorem n10089_0_0j1 : SpanFeatureComponent (atomOwner ⟨10089,by decide⟩) 136 (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10089_0_0v (by simp) n10089_0_0t1
private theorem n10089_0_0j2 : SpanFeatureComponent (atomOwner ⟨10089,by decide⟩) 136 (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10089_0_0v (by simp) n10089_0_0t2
private theorem n10089_0_0j3 : SpanFeatureComponent (atomOwner ⟨10089,by decide⟩) 136 (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10089_0_0v (by simp) n10089_0_0t3
private theorem n10089_0_0j5 : SpanFeatureComponent (atomOwner ⟨10089,by decide⟩) 136 (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10089_0_0v (by simp) n10089_0_0t5
private theorem n10089_0_0j6 : SpanFeatureComponent (atomOwner ⟨10089,by decide⟩) 136 (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10089_0_0v (fun _ => activeSpan136) n10089_0_0t6
private theorem n10089_0_0j7 : SpanFeatureComponent (atomOwner ⟨10089,by decide⟩) 136 (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10089_0_0v (by simp) n10089_0_0t7
private theorem n10089_0_0j8 : SpanFeatureComponent (atomOwner ⟨10089,by decide⟩) 136 (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10089_0_0v (by simp) n10089_0_0t8
private theorem n10089_0_0j9 : SpanFeatureComponent (atomOwner ⟨10089,by decide⟩) 136 (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10089_0_0v (by simp) n10089_0_0t9
private theorem n10089_0_0j4 : SpanFeatureComponent (atomOwner ⟨10089,by decide⟩) 136 (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10089_valid endpointValue10090_valid endpointPass10089_4
private theorem n10089_0_0j10 : SpanFeatureComponent (atomOwner ⟨10089,by decide⟩) 136 (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10089_valid endpointValue10090_valid endpointPass10089_10
theorem atomReplay10089 : Numerics.SpanFeatureBounds (atomOwner ⟨10089,by decide⟩) (atomSpan ⟨10089,by decide⟩) (atomLeft ⟨10089,by decide⟩) (atomRight ⟨10089,by decide⟩) := by
  have hs : atomSpan ⟨10089,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10089,by decide⟩ = (⟨1146902601,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10089,by decide⟩ = (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10089_0_0j0
  · exact n10089_0_0j1
  · exact n10089_0_0j2
  · exact n10089_0_0j3
  · exact n10089_0_0j4
  · exact n10089_0_0j5
  · exact n10089_0_0j6
  · exact n10089_0_0j7
  · exact n10089_0_0j8
  · exact n10089_0_0j9
  · exact n10089_0_0j10
private theorem n10090_0_0j0 : SpanFeatureComponent (atomOwner ⟨10090,by decide⟩) 136 (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10090_0_0v (by simp) n10090_0_0t0
private theorem n10090_0_0j1 : SpanFeatureComponent (atomOwner ⟨10090,by decide⟩) 136 (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10090_0_0v (by simp) n10090_0_0t1
private theorem n10090_0_0j2 : SpanFeatureComponent (atomOwner ⟨10090,by decide⟩) 136 (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10090_0_0v (by simp) n10090_0_0t2
private theorem n10090_0_0j3 : SpanFeatureComponent (atomOwner ⟨10090,by decide⟩) 136 (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10090_0_0v (by simp) n10090_0_0t3
private theorem n10090_0_0j5 : SpanFeatureComponent (atomOwner ⟨10090,by decide⟩) 136 (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10090_0_0v (by simp) n10090_0_0t5
private theorem n10090_0_0j6 : SpanFeatureComponent (atomOwner ⟨10090,by decide⟩) 136 (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10090_0_0v (fun _ => activeSpan136) n10090_0_0t6
private theorem n10090_0_0j7 : SpanFeatureComponent (atomOwner ⟨10090,by decide⟩) 136 (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10090_0_0v (by simp) n10090_0_0t7
private theorem n10090_0_0j8 : SpanFeatureComponent (atomOwner ⟨10090,by decide⟩) 136 (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10090_0_0v (by simp) n10090_0_0t8
private theorem n10090_0_0j9 : SpanFeatureComponent (atomOwner ⟨10090,by decide⟩) 136 (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10090_0_0v (by simp) n10090_0_0t9
private theorem n10090_0_0j4 : SpanFeatureComponent (atomOwner ⟨10090,by decide⟩) 136 (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10090_valid endpointValue10091_valid endpointPass10090_4
private theorem n10090_0_0j10 : SpanFeatureComponent (atomOwner ⟨10090,by decide⟩) 136 (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10090_valid endpointValue10091_valid endpointPass10090_10
theorem atomReplay10090 : Numerics.SpanFeatureBounds (atomOwner ⟨10090,by decide⟩) (atomSpan ⟨10090,by decide⟩) (atomLeft ⟨10090,by decide⟩) (atomRight ⟨10090,by decide⟩) := by
  have hs : atomSpan ⟨10090,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10090,by decide⟩ = (⟨3870846397,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10090,by decide⟩ = (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10090_0_0j0
  · exact n10090_0_0j1
  · exact n10090_0_0j2
  · exact n10090_0_0j3
  · exact n10090_0_0j4
  · exact n10090_0_0j5
  · exact n10090_0_0j6
  · exact n10090_0_0j7
  · exact n10090_0_0j8
  · exact n10090_0_0j9
  · exact n10090_0_0j10
private theorem n10091_0_0j0 : SpanFeatureComponent (atomOwner ⟨10091,by decide⟩) 136 (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) (⟨2240131,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10091_0_0v (by simp) n10091_0_0t0
private theorem n10091_0_0j1 : SpanFeatureComponent (atomOwner ⟨10091,by decide⟩) 136 (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) (⟨2240131,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10091_0_0v (by simp) n10091_0_0t1
private theorem n10091_0_0j2 : SpanFeatureComponent (atomOwner ⟨10091,by decide⟩) 136 (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) (⟨2240131,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10091_0_0v (by simp) n10091_0_0t2
private theorem n10091_0_0j3 : SpanFeatureComponent (atomOwner ⟨10091,by decide⟩) 136 (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) (⟨2240131,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10091_0_0v (by simp) n10091_0_0t3
private theorem n10091_0_0j5 : SpanFeatureComponent (atomOwner ⟨10091,by decide⟩) 136 (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) (⟨2240131,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10091_0_0v (by simp) n10091_0_0t5
private theorem n10091_0_0j6 : SpanFeatureComponent (atomOwner ⟨10091,by decide⟩) 136 (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) (⟨2240131,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10091_0_0v (fun _ => activeSpan136) n10091_0_0t6
private theorem n10091_0_0j7 : SpanFeatureComponent (atomOwner ⟨10091,by decide⟩) 136 (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) (⟨2240131,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10091_0_0v (by simp) n10091_0_0t7
private theorem n10091_0_0j8 : SpanFeatureComponent (atomOwner ⟨10091,by decide⟩) 136 (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) (⟨2240131,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10091_0_0v (by simp) n10091_0_0t8
private theorem n10091_0_0j9 : SpanFeatureComponent (atomOwner ⟨10091,by decide⟩) 136 (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) (⟨2240131,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10091_0_0v (by simp) n10091_0_0t9
private theorem n10091_0_0j4 : SpanFeatureComponent (atomOwner ⟨10091,by decide⟩) 136 (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) (⟨2240131,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10091_valid endpointValue10092_valid endpointPass10091_4
private theorem n10091_0_0j10 : SpanFeatureComponent (atomOwner ⟨10091,by decide⟩) 136 (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) (⟨2240131,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10091_valid endpointValue10092_valid endpointPass10091_10
theorem atomReplay10091 : Numerics.SpanFeatureBounds (atomOwner ⟨10091,by decide⟩) (atomSpan ⟨10091,by decide⟩) (atomLeft ⟨10091,by decide⟩) (atomRight ⟨10091,by decide⟩) := by
  have hs : atomSpan ⟨10091,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10091,by decide⟩ = (⟨30967171417,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10091,by decide⟩ = (⟨2240131,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10091_0_0j0
  · exact n10091_0_0j1
  · exact n10091_0_0j2
  · exact n10091_0_0j3
  · exact n10091_0_0j4
  · exact n10091_0_0j5
  · exact n10091_0_0j6
  · exact n10091_0_0j7
  · exact n10091_0_0j8
  · exact n10091_0_0j9
  · exact n10091_0_0j10
private theorem n10092_0_0j0 : SpanFeatureComponent (atomOwner ⟨10092,by decide⟩) 136 (⟨2240131,3276800,by decide,by decide⟩ : ℚ) (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10092_0_0v (by simp) n10092_0_0t0
private theorem n10092_0_0j1 : SpanFeatureComponent (atomOwner ⟨10092,by decide⟩) 136 (⟨2240131,3276800,by decide,by decide⟩ : ℚ) (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10092_0_0v (by simp) n10092_0_0t1
private theorem n10092_0_0j2 : SpanFeatureComponent (atomOwner ⟨10092,by decide⟩) 136 (⟨2240131,3276800,by decide,by decide⟩ : ℚ) (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10092_0_0v (by simp) n10092_0_0t2
private theorem n10092_0_0j3 : SpanFeatureComponent (atomOwner ⟨10092,by decide⟩) 136 (⟨2240131,3276800,by decide,by decide⟩ : ℚ) (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10092_0_0v (by simp) n10092_0_0t3
private theorem n10092_0_0j5 : SpanFeatureComponent (atomOwner ⟨10092,by decide⟩) 136 (⟨2240131,3276800,by decide,by decide⟩ : ℚ) (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10092_0_0v (by simp) n10092_0_0t5
private theorem n10092_0_0j6 : SpanFeatureComponent (atomOwner ⟨10092,by decide⟩) 136 (⟨2240131,3276800,by decide,by decide⟩ : ℚ) (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10092_0_0v (fun _ => activeSpan136) n10092_0_0t6
private theorem n10092_0_0j7 : SpanFeatureComponent (atomOwner ⟨10092,by decide⟩) 136 (⟨2240131,3276800,by decide,by decide⟩ : ℚ) (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10092_0_0v (by simp) n10092_0_0t7
private theorem n10092_0_0j8 : SpanFeatureComponent (atomOwner ⟨10092,by decide⟩) 136 (⟨2240131,3276800,by decide,by decide⟩ : ℚ) (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10092_0_0v (by simp) n10092_0_0t8
private theorem n10092_0_0j9 : SpanFeatureComponent (atomOwner ⟨10092,by decide⟩) 136 (⟨2240131,3276800,by decide,by decide⟩ : ℚ) (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10092_0_0v (by simp) n10092_0_0t9
private theorem n10092_0_0j4 : SpanFeatureComponent (atomOwner ⟨10092,by decide⟩) 136 (⟨2240131,3276800,by decide,by decide⟩ : ℚ) (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10092_valid endpointValue10093_valid endpointPass10092_4
private theorem n10092_0_0j10 : SpanFeatureComponent (atomOwner ⟨10092,by decide⟩) 136 (⟨2240131,3276800,by decide,by decide⟩ : ℚ) (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10092_valid endpointValue10093_valid endpointPass10092_10
theorem atomReplay10092 : Numerics.SpanFeatureBounds (atomOwner ⟨10092,by decide⟩) (atomSpan ⟨10092,by decide⟩) (atomLeft ⟨10092,by decide⟩) (atomRight ⟨10092,by decide⟩) := by
  have hs : atomSpan ⟨10092,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10092,by decide⟩ = (⟨2240131,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10092,by decide⟩ = (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10092_0_0j0
  · exact n10092_0_0j1
  · exact n10092_0_0j2
  · exact n10092_0_0j3
  · exact n10092_0_0j4
  · exact n10092_0_0j5
  · exact n10092_0_0j6
  · exact n10092_0_0j7
  · exact n10092_0_0j8
  · exact n10092_0_0j9
  · exact n10092_0_0j10
private theorem n10093_0_0j0 : SpanFeatureComponent (atomOwner ⟨10093,by decide⟩) 136 (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10093_0_0v (by simp) n10093_0_0t0
private theorem n10093_0_0j1 : SpanFeatureComponent (atomOwner ⟨10093,by decide⟩) 136 (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10093_0_0v (by simp) n10093_0_0t1
private theorem n10093_0_0j2 : SpanFeatureComponent (atomOwner ⟨10093,by decide⟩) 136 (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10093_0_0v (by simp) n10093_0_0t2
private theorem n10093_0_0j3 : SpanFeatureComponent (atomOwner ⟨10093,by decide⟩) 136 (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10093_0_0v (by simp) n10093_0_0t3
private theorem n10093_0_0j5 : SpanFeatureComponent (atomOwner ⟨10093,by decide⟩) 136 (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10093_0_0v (by simp) n10093_0_0t5
private theorem n10093_0_0j6 : SpanFeatureComponent (atomOwner ⟨10093,by decide⟩) 136 (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10093_0_0v (fun _ => activeSpan136) n10093_0_0t6
private theorem n10093_0_0j7 : SpanFeatureComponent (atomOwner ⟨10093,by decide⟩) 136 (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10093_0_0v (by simp) n10093_0_0t7
private theorem n10093_0_0j8 : SpanFeatureComponent (atomOwner ⟨10093,by decide⟩) 136 (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10093_0_0v (by simp) n10093_0_0t8
private theorem n10093_0_0j9 : SpanFeatureComponent (atomOwner ⟨10093,by decide⟩) 136 (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10093_0_0v (by simp) n10093_0_0t9
private theorem n10093_0_0j4 : SpanFeatureComponent (atomOwner ⟨10093,by decide⟩) 136 (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10093_valid endpointValue10094_valid endpointPass10093_4
private theorem n10093_0_0j10 : SpanFeatureComponent (atomOwner ⟨10093,by decide⟩) 136 (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10093_valid endpointValue10094_valid endpointPass10093_10
theorem atomReplay10093 : Numerics.SpanFeatureBounds (atomOwner ⟨10093,by decide⟩) (atomSpan ⟨10093,by decide⟩) (atomLeft ⟨10093,by decide⟩) (atomRight ⟨10093,by decide⟩) := by
  have hs : atomSpan ⟨10093,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10093,by decide⟩ = (⟨30967969751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10093,by decide⟩ = (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10093_0_0j0
  · exact n10093_0_0j1
  · exact n10093_0_0j2
  · exact n10093_0_0j3
  · exact n10093_0_0j4
  · exact n10093_0_0j5
  · exact n10093_0_0j6
  · exact n10093_0_0j7
  · exact n10093_0_0j8
  · exact n10093_0_0j9
  · exact n10093_0_0j10
private theorem n10094_0_0j0 : SpanFeatureComponent (atomOwner ⟨10094,by decide⟩) 136 (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10094_0_0v (by simp) n10094_0_0t0
private theorem n10094_0_0j1 : SpanFeatureComponent (atomOwner ⟨10094,by decide⟩) 136 (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10094_0_0v (by simp) n10094_0_0t1
private theorem n10094_0_0j2 : SpanFeatureComponent (atomOwner ⟨10094,by decide⟩) 136 (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10094_0_0v (by simp) n10094_0_0t2
private theorem n10094_0_0j3 : SpanFeatureComponent (atomOwner ⟨10094,by decide⟩) 136 (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10094_0_0v (by simp) n10094_0_0t3
private theorem n10094_0_0j5 : SpanFeatureComponent (atomOwner ⟨10094,by decide⟩) 136 (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10094_0_0v (by simp) n10094_0_0t5
private theorem n10094_0_0j6 : SpanFeatureComponent (atomOwner ⟨10094,by decide⟩) 136 (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10094_0_0v (fun _ => activeSpan136) n10094_0_0t6
private theorem n10094_0_0j7 : SpanFeatureComponent (atomOwner ⟨10094,by decide⟩) 136 (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10094_0_0v (by simp) n10094_0_0t7
private theorem n10094_0_0j8 : SpanFeatureComponent (atomOwner ⟨10094,by decide⟩) 136 (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10094_0_0v (by simp) n10094_0_0t8
private theorem n10094_0_0j9 : SpanFeatureComponent (atomOwner ⟨10094,by decide⟩) 136 (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10094_0_0v (by simp) n10094_0_0t9
private theorem n10094_0_0j4 : SpanFeatureComponent (atomOwner ⟨10094,by decide⟩) 136 (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10094_valid endpointValue10095_valid endpointPass10094_4
private theorem n10094_0_0j10 : SpanFeatureComponent (atomOwner ⟨10094,by decide⟩) 136 (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10094_valid endpointValue10095_valid endpointPass10094_10
theorem atomReplay10094 : Numerics.SpanFeatureBounds (atomOwner ⟨10094,by decide⟩) (atomSpan ⟨10094,by decide⟩) (atomLeft ⟨10094,by decide⟩) (atomRight ⟨10094,by decide⟩) := by
  have hs : atomSpan ⟨10094,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10094,by decide⟩ = (⟨3871045979,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10094,by decide⟩ = (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10094_0_0j0
  · exact n10094_0_0j1
  · exact n10094_0_0j2
  · exact n10094_0_0j3
  · exact n10094_0_0j4
  · exact n10094_0_0j5
  · exact n10094_0_0j6
  · exact n10094_0_0j7
  · exact n10094_0_0j8
  · exact n10094_0_0j9
  · exact n10094_0_0j10
private theorem n10095_0_0j0 : SpanFeatureComponent (atomOwner ⟨10095,by decide⟩) 136 (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) (⟨483893153,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10095_0_0v (by simp) n10095_0_0t0
private theorem n10095_0_0j1 : SpanFeatureComponent (atomOwner ⟨10095,by decide⟩) 136 (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) (⟨483893153,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10095_0_0v (by simp) n10095_0_0t1
private theorem n10095_0_0j2 : SpanFeatureComponent (atomOwner ⟨10095,by decide⟩) 136 (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) (⟨483893153,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10095_0_0v (by simp) n10095_0_0t2
private theorem n10095_0_0j3 : SpanFeatureComponent (atomOwner ⟨10095,by decide⟩) 136 (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) (⟨483893153,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10095_0_0v (by simp) n10095_0_0t3
private theorem n10095_0_0j5 : SpanFeatureComponent (atomOwner ⟨10095,by decide⟩) 136 (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) (⟨483893153,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10095_0_0v (by simp) n10095_0_0t5
private theorem n10095_0_0j6 : SpanFeatureComponent (atomOwner ⟨10095,by decide⟩) 136 (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) (⟨483893153,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10095_0_0v (fun _ => activeSpan136) n10095_0_0t6
private theorem n10095_0_0j7 : SpanFeatureComponent (atomOwner ⟨10095,by decide⟩) 136 (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) (⟨483893153,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10095_0_0v (by simp) n10095_0_0t7
private theorem n10095_0_0j8 : SpanFeatureComponent (atomOwner ⟨10095,by decide⟩) 136 (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) (⟨483893153,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10095_0_0v (by simp) n10095_0_0t8
private theorem n10095_0_0j9 : SpanFeatureComponent (atomOwner ⟨10095,by decide⟩) 136 (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) (⟨483893153,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10095_0_0v (by simp) n10095_0_0t9
private theorem n10095_0_0j4 : SpanFeatureComponent (atomOwner ⟨10095,by decide⟩) 136 (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) (⟨483893153,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10095_valid endpointValue10096_valid endpointPass10095_4
private theorem n10095_0_0j10 : SpanFeatureComponent (atomOwner ⟨10095,by decide⟩) 136 (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) (⟨483893153,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10095_valid endpointValue10096_valid endpointPass10095_10
theorem atomReplay10095 : Numerics.SpanFeatureBounds (atomOwner ⟨10095,by decide⟩) (atomSpan ⟨10095,by decide⟩) (atomLeft ⟨10095,by decide⟩) (atomRight ⟨10095,by decide⟩) := by
  have hs : atomSpan ⟨10095,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10095,by decide⟩ = (⟨1146991303,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10095,by decide⟩ = (⟨483893153,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10095_0_0j0
  · exact n10095_0_0j1
  · exact n10095_0_0j2
  · exact n10095_0_0j3
  · exact n10095_0_0j4
  · exact n10095_0_0j5
  · exact n10095_0_0j6
  · exact n10095_0_0j7
  · exact n10095_0_0j8
  · exact n10095_0_0j9
  · exact n10095_0_0j10
private theorem n10096_0_0j0 : SpanFeatureComponent (atomOwner ⟨10096,by decide⟩) 136 (⟨483893153,707788800,by decide,by decide⟩ : ℚ) (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10096_0_0v (by simp) n10096_0_0t0
private theorem n10096_0_0j1 : SpanFeatureComponent (atomOwner ⟨10096,by decide⟩) 136 (⟨483893153,707788800,by decide,by decide⟩ : ℚ) (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10096_0_0v (by simp) n10096_0_0t1
private theorem n10096_0_0j2 : SpanFeatureComponent (atomOwner ⟨10096,by decide⟩) 136 (⟨483893153,707788800,by decide,by decide⟩ : ℚ) (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10096_0_0v (by simp) n10096_0_0t2
private theorem n10096_0_0j3 : SpanFeatureComponent (atomOwner ⟨10096,by decide⟩) 136 (⟨483893153,707788800,by decide,by decide⟩ : ℚ) (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10096_0_0v (by simp) n10096_0_0t3
private theorem n10096_0_0j5 : SpanFeatureComponent (atomOwner ⟨10096,by decide⟩) 136 (⟨483893153,707788800,by decide,by decide⟩ : ℚ) (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10096_0_0v (by simp) n10096_0_0t5
private theorem n10096_0_0j6 : SpanFeatureComponent (atomOwner ⟨10096,by decide⟩) 136 (⟨483893153,707788800,by decide,by decide⟩ : ℚ) (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10096_0_0v (fun _ => activeSpan136) n10096_0_0t6
private theorem n10096_0_0j7 : SpanFeatureComponent (atomOwner ⟨10096,by decide⟩) 136 (⟨483893153,707788800,by decide,by decide⟩ : ℚ) (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10096_0_0v (by simp) n10096_0_0t7
private theorem n10096_0_0j8 : SpanFeatureComponent (atomOwner ⟨10096,by decide⟩) 136 (⟨483893153,707788800,by decide,by decide⟩ : ℚ) (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10096_0_0v (by simp) n10096_0_0t8
private theorem n10096_0_0j9 : SpanFeatureComponent (atomOwner ⟨10096,by decide⟩) 136 (⟨483893153,707788800,by decide,by decide⟩ : ℚ) (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10096_0_0v (by simp) n10096_0_0t9
private theorem n10096_0_0j4 : SpanFeatureComponent (atomOwner ⟨10096,by decide⟩) 136 (⟨483893153,707788800,by decide,by decide⟩ : ℚ) (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10096_valid endpointValue10097_valid endpointPass10096_4
private theorem n10096_0_0j10 : SpanFeatureComponent (atomOwner ⟨10096,by decide⟩) 136 (⟨483893153,707788800,by decide,by decide⟩ : ℚ) (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10096_valid endpointValue10097_valid endpointPass10096_10
theorem atomReplay10096 : Numerics.SpanFeatureBounds (atomOwner ⟨10096,by decide⟩) (atomSpan ⟨10096,by decide⟩) (atomLeft ⟨10096,by decide⟩) (atomRight ⟨10096,by decide⟩) := by
  have hs : atomSpan ⟨10096,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10096,by decide⟩ = (⟨483893153,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10096,by decide⟩ = (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10096_0_0j0
  · exact n10096_0_0j1
  · exact n10096_0_0j2
  · exact n10096_0_0j3
  · exact n10096_0_0j4
  · exact n10096_0_0j5
  · exact n10096_0_0j6
  · exact n10096_0_0j7
  · exact n10096_0_0j8
  · exact n10096_0_0j9
  · exact n10096_0_0j10
private theorem n10097_0_0j0 : SpanFeatureComponent (atomOwner ⟨10097,by decide⟩) 136 (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) (⟨143379411,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10097_0_0v (by simp) n10097_0_0t0
private theorem n10097_0_0j1 : SpanFeatureComponent (atomOwner ⟨10097,by decide⟩) 136 (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) (⟨143379411,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10097_0_0v (by simp) n10097_0_0t1
private theorem n10097_0_0j2 : SpanFeatureComponent (atomOwner ⟨10097,by decide⟩) 136 (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) (⟨143379411,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10097_0_0v (by simp) n10097_0_0t2
private theorem n10097_0_0j3 : SpanFeatureComponent (atomOwner ⟨10097,by decide⟩) 136 (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) (⟨143379411,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10097_0_0v (by simp) n10097_0_0t3
private theorem n10097_0_0j5 : SpanFeatureComponent (atomOwner ⟨10097,by decide⟩) 136 (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) (⟨143379411,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10097_0_0v (by simp) n10097_0_0t5
private theorem n10097_0_0j6 : SpanFeatureComponent (atomOwner ⟨10097,by decide⟩) 136 (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) (⟨143379411,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10097_0_0v (fun _ => activeSpan136) n10097_0_0t6
private theorem n10097_0_0j7 : SpanFeatureComponent (atomOwner ⟨10097,by decide⟩) 136 (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) (⟨143379411,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10097_0_0v (by simp) n10097_0_0t7
private theorem n10097_0_0j8 : SpanFeatureComponent (atomOwner ⟨10097,by decide⟩) 136 (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) (⟨143379411,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10097_0_0v (by simp) n10097_0_0t8
private theorem n10097_0_0j9 : SpanFeatureComponent (atomOwner ⟨10097,by decide⟩) 136 (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) (⟨143379411,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10097_0_0v (by simp) n10097_0_0t9
private theorem n10097_0_0j4 : SpanFeatureComponent (atomOwner ⟨10097,by decide⟩) 136 (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) (⟨143379411,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10097_valid endpointValue10098_valid endpointPass10097_4
private theorem n10097_0_0j10 : SpanFeatureComponent (atomOwner ⟨10097,by decide⟩) 136 (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) (⟨143379411,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10097_valid endpointValue10098_valid endpointPass10097_10
theorem atomReplay10097 : Numerics.SpanFeatureBounds (atomOwner ⟨10097,by decide⟩) (atomSpan ⟨10097,by decide⟩) (atomLeft ⟨10097,by decide⟩) (atomRight ⟨10097,by decide⟩) := by
  have hs : atomSpan ⟨10097,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10097,by decide⟩ = (⟨30969557659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10097,by decide⟩ = (⟨143379411,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10097_0_0j0
  · exact n10097_0_0j1
  · exact n10097_0_0j2
  · exact n10097_0_0j3
  · exact n10097_0_0j4
  · exact n10097_0_0j5
  · exact n10097_0_0j6
  · exact n10097_0_0j7
  · exact n10097_0_0j8
  · exact n10097_0_0j9
  · exact n10097_0_0j10
private theorem n10098_0_0j0 : SpanFeatureComponent (atomOwner ⟨10098,by decide⟩) 136 (⟨143379411,209715200,by decide,by decide⟩ : ℚ) (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10098_0_0v (by simp) n10098_0_0t0
private theorem n10098_0_0j1 : SpanFeatureComponent (atomOwner ⟨10098,by decide⟩) 136 (⟨143379411,209715200,by decide,by decide⟩ : ℚ) (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10098_0_0v (by simp) n10098_0_0t1
private theorem n10098_0_0j2 : SpanFeatureComponent (atomOwner ⟨10098,by decide⟩) 136 (⟨143379411,209715200,by decide,by decide⟩ : ℚ) (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10098_0_0v (by simp) n10098_0_0t2
private theorem n10098_0_0j3 : SpanFeatureComponent (atomOwner ⟨10098,by decide⟩) 136 (⟨143379411,209715200,by decide,by decide⟩ : ℚ) (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10098_0_0v (by simp) n10098_0_0t3
private theorem n10098_0_0j5 : SpanFeatureComponent (atomOwner ⟨10098,by decide⟩) 136 (⟨143379411,209715200,by decide,by decide⟩ : ℚ) (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10098_0_0v (by simp) n10098_0_0t5
private theorem n10098_0_0j6 : SpanFeatureComponent (atomOwner ⟨10098,by decide⟩) 136 (⟨143379411,209715200,by decide,by decide⟩ : ℚ) (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10098_0_0v (fun _ => activeSpan136) n10098_0_0t6
private theorem n10098_0_0j7 : SpanFeatureComponent (atomOwner ⟨10098,by decide⟩) 136 (⟨143379411,209715200,by decide,by decide⟩ : ℚ) (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10098_0_0v (by simp) n10098_0_0t7
private theorem n10098_0_0j8 : SpanFeatureComponent (atomOwner ⟨10098,by decide⟩) 136 (⟨143379411,209715200,by decide,by decide⟩ : ℚ) (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10098_0_0v (by simp) n10098_0_0t8
private theorem n10098_0_0j9 : SpanFeatureComponent (atomOwner ⟨10098,by decide⟩) 136 (⟨143379411,209715200,by decide,by decide⟩ : ℚ) (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10098_0_0v (by simp) n10098_0_0t9
private theorem n10098_0_0j4 : SpanFeatureComponent (atomOwner ⟨10098,by decide⟩) 136 (⟨143379411,209715200,by decide,by decide⟩ : ℚ) (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10098_valid endpointValue10099_valid endpointPass10098_4
private theorem n10098_0_0j10 : SpanFeatureComponent (atomOwner ⟨10098,by decide⟩) 136 (⟨143379411,209715200,by decide,by decide⟩ : ℚ) (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10098_valid endpointValue10099_valid endpointPass10098_10
theorem atomReplay10098 : Numerics.SpanFeatureBounds (atomOwner ⟨10098,by decide⟩) (atomSpan ⟨10098,by decide⟩) (atomLeft ⟨10098,by decide⟩) (atomRight ⟨10098,by decide⟩) := by
  have hs : atomSpan ⟨10098,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10098,by decide⟩ = (⟨143379411,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10098,by decide⟩ = (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10098_0_0j0
  · exact n10098_0_0j1
  · exact n10098_0_0j2
  · exact n10098_0_0j3
  · exact n10098_0_0j4
  · exact n10098_0_0j5
  · exact n10098_0_0j6
  · exact n10098_0_0j7
  · exact n10098_0_0j8
  · exact n10098_0_0j9
  · exact n10098_0_0j10
private theorem n10099_0_0j0 : SpanFeatureComponent (atomOwner ⟨10099,by decide⟩) 136 (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) (⟨923,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10099_0_0v (by simp) n10099_0_0t0
private theorem n10099_0_0j1 : SpanFeatureComponent (atomOwner ⟨10099,by decide⟩) 136 (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) (⟨923,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10099_0_0v (by simp) n10099_0_0t1
private theorem n10099_0_0j2 : SpanFeatureComponent (atomOwner ⟨10099,by decide⟩) 136 (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) (⟨923,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10099_0_0v (by simp) n10099_0_0t2
private theorem n10099_0_0j3 : SpanFeatureComponent (atomOwner ⟨10099,by decide⟩) 136 (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) (⟨923,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10099_0_0v (by simp) n10099_0_0t3
private theorem n10099_0_0j5 : SpanFeatureComponent (atomOwner ⟨10099,by decide⟩) 136 (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) (⟨923,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10099_0_0v (by simp) n10099_0_0t5
private theorem n10099_0_0j6 : SpanFeatureComponent (atomOwner ⟨10099,by decide⟩) 136 (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) (⟨923,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10099_0_0v (fun _ => activeSpan136) n10099_0_0t6
private theorem n10099_0_0j7 : SpanFeatureComponent (atomOwner ⟨10099,by decide⟩) 136 (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) (⟨923,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10099_0_0v (by simp) n10099_0_0t7
private theorem n10099_0_0j8 : SpanFeatureComponent (atomOwner ⟨10099,by decide⟩) 136 (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) (⟨923,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10099_0_0v (by simp) n10099_0_0t8
private theorem n10099_0_0j9 : SpanFeatureComponent (atomOwner ⟨10099,by decide⟩) 136 (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) (⟨923,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10099_0_0v (by simp) n10099_0_0t9
private theorem n10099_0_0j4 : SpanFeatureComponent (atomOwner ⟨10099,by decide⟩) 136 (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) (⟨923,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10099_valid endpointValue10100_valid endpointPass10099_4
private theorem n10099_0_0j10 : SpanFeatureComponent (atomOwner ⟨10099,by decide⟩) 136 (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) (⟨923,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10099_valid endpointValue10100_valid endpointPass10099_10
theorem atomReplay10099 : Numerics.SpanFeatureBounds (atomOwner ⟨10099,by decide⟩) (atomSpan ⟨10099,by decide⟩) (atomLeft ⟨10099,by decide⟩) (atomRight ⟨10099,by decide⟩) := by
  have hs : atomSpan ⟨10099,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10099,by decide⟩ = (⟨30970347137,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10099,by decide⟩ = (⟨923,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10099_0_0j0
  · exact n10099_0_0j1
  · exact n10099_0_0j2
  · exact n10099_0_0j3
  · exact n10099_0_0j4
  · exact n10099_0_0j5
  · exact n10099_0_0j6
  · exact n10099_0_0j7
  · exact n10099_0_0j8
  · exact n10099_0_0j9
  · exact n10099_0_0j10
private theorem n10100_0_0j0 : SpanFeatureComponent (atomOwner ⟨10100,by decide⟩) 136 (⟨923,1350,by decide,by decide⟩ : ℚ) (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10100_0_0v (by simp) n10100_0_0t0
private theorem n10100_0_0j1 : SpanFeatureComponent (atomOwner ⟨10100,by decide⟩) 136 (⟨923,1350,by decide,by decide⟩ : ℚ) (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10100_0_0v (by simp) n10100_0_0t1
private theorem n10100_0_0j2 : SpanFeatureComponent (atomOwner ⟨10100,by decide⟩) 136 (⟨923,1350,by decide,by decide⟩ : ℚ) (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10100_0_0v (by simp) n10100_0_0t2
private theorem n10100_0_0j3 : SpanFeatureComponent (atomOwner ⟨10100,by decide⟩) 136 (⟨923,1350,by decide,by decide⟩ : ℚ) (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10100_0_0v (by simp) n10100_0_0t3
private theorem n10100_0_0j5 : SpanFeatureComponent (atomOwner ⟨10100,by decide⟩) 136 (⟨923,1350,by decide,by decide⟩ : ℚ) (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10100_0_0v (by simp) n10100_0_0t5
private theorem n10100_0_0j6 : SpanFeatureComponent (atomOwner ⟨10100,by decide⟩) 136 (⟨923,1350,by decide,by decide⟩ : ℚ) (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10100_0_0v (fun _ => activeSpan136) n10100_0_0t6
private theorem n10100_0_0j7 : SpanFeatureComponent (atomOwner ⟨10100,by decide⟩) 136 (⟨923,1350,by decide,by decide⟩ : ℚ) (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10100_0_0v (by simp) n10100_0_0t7
private theorem n10100_0_0j8 : SpanFeatureComponent (atomOwner ⟨10100,by decide⟩) 136 (⟨923,1350,by decide,by decide⟩ : ℚ) (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10100_0_0v (by simp) n10100_0_0t8
private theorem n10100_0_0j9 : SpanFeatureComponent (atomOwner ⟨10100,by decide⟩) 136 (⟨923,1350,by decide,by decide⟩ : ℚ) (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10100_0_0v (by simp) n10100_0_0t9
private theorem n10100_0_0j4 : SpanFeatureComponent (atomOwner ⟨10100,by decide⟩) 136 (⟨923,1350,by decide,by decide⟩ : ℚ) (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10100_valid endpointValue10101_valid endpointPass10100_4
private theorem n10100_0_0j10 : SpanFeatureComponent (atomOwner ⟨10100,by decide⟩) 136 (⟨923,1350,by decide,by decide⟩ : ℚ) (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10100_valid endpointValue10101_valid endpointPass10100_10
theorem atomReplay10100 : Numerics.SpanFeatureBounds (atomOwner ⟨10100,by decide⟩) (atomSpan ⟨10100,by decide⟩) (atomLeft ⟨10100,by decide⟩) (atomRight ⟨10100,by decide⟩) := by
  have hs : atomSpan ⟨10100,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10100,by decide⟩ = (⟨923,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10100,by decide⟩ = (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10100_0_0j0
  · exact n10100_0_0j1
  · exact n10100_0_0j2
  · exact n10100_0_0j3
  · exact n10100_0_0j4
  · exact n10100_0_0j5
  · exact n10100_0_0j6
  · exact n10100_0_0j7
  · exact n10100_0_0j8
  · exact n10100_0_0j9
  · exact n10100_0_0j10
private theorem n10101_0_0j0 : SpanFeatureComponent (atomOwner ⟨10101,by decide⟩) 136 (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10101_0_0v (by simp) n10101_0_0t0
private theorem n10101_0_0j1 : SpanFeatureComponent (atomOwner ⟨10101,by decide⟩) 136 (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10101_0_0v (by simp) n10101_0_0t1
private theorem n10101_0_0j2 : SpanFeatureComponent (atomOwner ⟨10101,by decide⟩) 136 (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10101_0_0v (by simp) n10101_0_0t2
private theorem n10101_0_0j3 : SpanFeatureComponent (atomOwner ⟨10101,by decide⟩) 136 (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10101_0_0v (by simp) n10101_0_0t3
private theorem n10101_0_0j5 : SpanFeatureComponent (atomOwner ⟨10101,by decide⟩) 136 (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10101_0_0v (by simp) n10101_0_0t5
private theorem n10101_0_0j6 : SpanFeatureComponent (atomOwner ⟨10101,by decide⟩) 136 (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10101_0_0v (fun _ => activeSpan136) n10101_0_0t6
private theorem n10101_0_0j7 : SpanFeatureComponent (atomOwner ⟨10101,by decide⟩) 136 (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10101_0_0v (by simp) n10101_0_0t7
private theorem n10101_0_0j8 : SpanFeatureComponent (atomOwner ⟨10101,by decide⟩) 136 (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10101_0_0v (by simp) n10101_0_0t8
private theorem n10101_0_0j9 : SpanFeatureComponent (atomOwner ⟨10101,by decide⟩) 136 (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10101_0_0v (by simp) n10101_0_0t9
private theorem n10101_0_0j4 : SpanFeatureComponent (atomOwner ⟨10101,by decide⟩) 136 (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10101_valid endpointValue10102_valid endpointPass10101_4
private theorem n10101_0_0j10 : SpanFeatureComponent (atomOwner ⟨10101,by decide⟩) 136 (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10101_valid endpointValue10102_valid endpointPass10101_10
theorem atomReplay10101 : Numerics.SpanFeatureBounds (atomOwner ⟨10101,by decide⟩) (atomSpan ⟨10101,by decide⟩) (atomLeft ⟨10101,by decide⟩) (atomRight ⟨10101,by decide⟩) := by
  have hs : atomSpan ⟨10101,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10101,by decide⟩ = (⟨1147079021,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10101,by decide⟩ = (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10101_0_0j0
  · exact n10101_0_0j1
  · exact n10101_0_0j2
  · exact n10101_0_0j3
  · exact n10101_0_0j4
  · exact n10101_0_0j5
  · exact n10101_0_0j6
  · exact n10101_0_0j7
  · exact n10101_0_0j8
  · exact n10101_0_0j9
  · exact n10101_0_0j10
private theorem n10102_0_0j0 : SpanFeatureComponent (atomOwner ⟨10102,by decide⟩) 136 (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10102_0_0v (by simp) n10102_0_0t0
private theorem n10102_0_0j1 : SpanFeatureComponent (atomOwner ⟨10102,by decide⟩) 136 (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10102_0_0v (by simp) n10102_0_0t1
private theorem n10102_0_0j2 : SpanFeatureComponent (atomOwner ⟨10102,by decide⟩) 136 (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10102_0_0v (by simp) n10102_0_0t2
private theorem n10102_0_0j3 : SpanFeatureComponent (atomOwner ⟨10102,by decide⟩) 136 (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10102_0_0v (by simp) n10102_0_0t3
private theorem n10102_0_0j5 : SpanFeatureComponent (atomOwner ⟨10102,by decide⟩) 136 (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10102_0_0v (by simp) n10102_0_0t5
private theorem n10102_0_0j6 : SpanFeatureComponent (atomOwner ⟨10102,by decide⟩) 136 (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10102_0_0v (fun _ => activeSpan136) n10102_0_0t6
private theorem n10102_0_0j7 : SpanFeatureComponent (atomOwner ⟨10102,by decide⟩) 136 (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10102_0_0v (by simp) n10102_0_0t7
private theorem n10102_0_0j8 : SpanFeatureComponent (atomOwner ⟨10102,by decide⟩) 136 (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10102_0_0v (by simp) n10102_0_0t8
private theorem n10102_0_0j9 : SpanFeatureComponent (atomOwner ⟨10102,by decide⟩) 136 (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10102_0_0v (by simp) n10102_0_0t9
private theorem n10102_0_0j4 : SpanFeatureComponent (atomOwner ⟨10102,by decide⟩) 136 (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10102_valid endpointValue10103_valid endpointPass10102_4
private theorem n10102_0_0j10 : SpanFeatureComponent (atomOwner ⟨10102,by decide⟩) 136 (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10102_valid endpointValue10103_valid endpointPass10102_10
theorem atomReplay10102 : Numerics.SpanFeatureBounds (atomOwner ⟨10102,by decide⟩) (atomSpan ⟨10102,by decide⟩) (atomLeft ⟨10102,by decide⟩) (atomRight ⟨10102,by decide⟩) := by
  have hs : atomSpan ⟨10102,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10102,by decide⟩ = (⟨3871440703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10102,by decide⟩ = (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10102_0_0j0
  · exact n10102_0_0j1
  · exact n10102_0_0j2
  · exact n10102_0_0j3
  · exact n10102_0_0j4
  · exact n10102_0_0j5
  · exact n10102_0_0j6
  · exact n10102_0_0j7
  · exact n10102_0_0j8
  · exact n10102_0_0j9
  · exact n10102_0_0j10
private theorem n10103_0_0j0 : SpanFeatureComponent (atomOwner ⟨10103,by decide⟩) 136 (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) (⟨17923789,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10103_0_0v (by simp) n10103_0_0t0
private theorem n10103_0_0j1 : SpanFeatureComponent (atomOwner ⟨10103,by decide⟩) 136 (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) (⟨17923789,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10103_0_0v (by simp) n10103_0_0t1
private theorem n10103_0_0j2 : SpanFeatureComponent (atomOwner ⟨10103,by decide⟩) 136 (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) (⟨17923789,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10103_0_0v (by simp) n10103_0_0t2
private theorem n10103_0_0j3 : SpanFeatureComponent (atomOwner ⟨10103,by decide⟩) 136 (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) (⟨17923789,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10103_0_0v (by simp) n10103_0_0t3
private theorem n10103_0_0j5 : SpanFeatureComponent (atomOwner ⟨10103,by decide⟩) 136 (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) (⟨17923789,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10103_0_0v (by simp) n10103_0_0t5
private theorem n10103_0_0j6 : SpanFeatureComponent (atomOwner ⟨10103,by decide⟩) 136 (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) (⟨17923789,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10103_0_0v (fun _ => activeSpan136) n10103_0_0t6
private theorem n10103_0_0j7 : SpanFeatureComponent (atomOwner ⟨10103,by decide⟩) 136 (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) (⟨17923789,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10103_0_0v (by simp) n10103_0_0t7
private theorem n10103_0_0j8 : SpanFeatureComponent (atomOwner ⟨10103,by decide⟩) 136 (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) (⟨17923789,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10103_0_0v (by simp) n10103_0_0t8
private theorem n10103_0_0j9 : SpanFeatureComponent (atomOwner ⟨10103,by decide⟩) 136 (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) (⟨17923789,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10103_0_0v (by simp) n10103_0_0t9
private theorem n10103_0_0j4 : SpanFeatureComponent (atomOwner ⟨10103,by decide⟩) 136 (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) (⟨17923789,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10103_valid endpointValue10104_valid endpointPass10103_4
private theorem n10103_0_0j10 : SpanFeatureComponent (atomOwner ⟨10103,by decide⟩) 136 (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) (⟨17923789,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10103_valid endpointValue10104_valid endpointPass10103_10
theorem atomReplay10103 : Numerics.SpanFeatureBounds (atomOwner ⟨10103,by decide⟩) (atomSpan ⟨10103,by decide⟩) (atomLeft ⟨10103,by decide⟩) (atomRight ⟨10103,by decide⟩) := by
  have hs : atomSpan ⟨10103,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10103,by decide⟩ = (⟨30971916901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10103,by decide⟩ = (⟨17923789,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10103_0_0j0
  · exact n10103_0_0j1
  · exact n10103_0_0j2
  · exact n10103_0_0j3
  · exact n10103_0_0j4
  · exact n10103_0_0j5
  · exact n10103_0_0j6
  · exact n10103_0_0j7
  · exact n10103_0_0j8
  · exact n10103_0_0j9
  · exact n10103_0_0j10
private theorem n10104_0_0j0 : SpanFeatureComponent (atomOwner ⟨10104,by decide⟩) 136 (⟨17923789,26214400,by decide,by decide⟩ : ℚ) (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10104_0_0v (by simp) n10104_0_0t0
private theorem n10104_0_0j1 : SpanFeatureComponent (atomOwner ⟨10104,by decide⟩) 136 (⟨17923789,26214400,by decide,by decide⟩ : ℚ) (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10104_0_0v (by simp) n10104_0_0t1
private theorem n10104_0_0j2 : SpanFeatureComponent (atomOwner ⟨10104,by decide⟩) 136 (⟨17923789,26214400,by decide,by decide⟩ : ℚ) (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10104_0_0v (by simp) n10104_0_0t2
private theorem n10104_0_0j3 : SpanFeatureComponent (atomOwner ⟨10104,by decide⟩) 136 (⟨17923789,26214400,by decide,by decide⟩ : ℚ) (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10104_0_0v (by simp) n10104_0_0t3
private theorem n10104_0_0j5 : SpanFeatureComponent (atomOwner ⟨10104,by decide⟩) 136 (⟨17923789,26214400,by decide,by decide⟩ : ℚ) (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10104_0_0v (by simp) n10104_0_0t5
private theorem n10104_0_0j6 : SpanFeatureComponent (atomOwner ⟨10104,by decide⟩) 136 (⟨17923789,26214400,by decide,by decide⟩ : ℚ) (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10104_0_0v (fun _ => activeSpan136) n10104_0_0t6
private theorem n10104_0_0j7 : SpanFeatureComponent (atomOwner ⟨10104,by decide⟩) 136 (⟨17923789,26214400,by decide,by decide⟩ : ℚ) (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10104_0_0v (by simp) n10104_0_0t7
private theorem n10104_0_0j8 : SpanFeatureComponent (atomOwner ⟨10104,by decide⟩) 136 (⟨17923789,26214400,by decide,by decide⟩ : ℚ) (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10104_0_0v (by simp) n10104_0_0t8
private theorem n10104_0_0j9 : SpanFeatureComponent (atomOwner ⟨10104,by decide⟩) 136 (⟨17923789,26214400,by decide,by decide⟩ : ℚ) (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10104_0_0v (by simp) n10104_0_0t9
private theorem n10104_0_0j4 : SpanFeatureComponent (atomOwner ⟨10104,by decide⟩) 136 (⟨17923789,26214400,by decide,by decide⟩ : ℚ) (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10104_valid endpointValue10105_valid endpointPass10104_4
private theorem n10104_0_0j10 : SpanFeatureComponent (atomOwner ⟨10104,by decide⟩) 136 (⟨17923789,26214400,by decide,by decide⟩ : ℚ) (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10104_valid endpointValue10105_valid endpointPass10104_10
theorem atomReplay10104 : Numerics.SpanFeatureBounds (atomOwner ⟨10104,by decide⟩) (atomSpan ⟨10104,by decide⟩) (atomLeft ⟨10104,by decide⟩) (atomRight ⟨10104,by decide⟩) := by
  have hs : atomSpan ⟨10104,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10104,by decide⟩ = (⟨17923789,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10104,by decide⟩ = (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10104_0_0j0
  · exact n10104_0_0j1
  · exact n10104_0_0j2
  · exact n10104_0_0j3
  · exact n10104_0_0j4
  · exact n10104_0_0j5
  · exact n10104_0_0j6
  · exact n10104_0_0j7
  · exact n10104_0_0j8
  · exact n10104_0_0j9
  · exact n10104_0_0j10
private theorem n10105_0_0j0 : SpanFeatureComponent (atomOwner ⟨10105,by decide⟩) 136 (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10105_0_0v (by simp) n10105_0_0t0
private theorem n10105_0_0j1 : SpanFeatureComponent (atomOwner ⟨10105,by decide⟩) 136 (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10105_0_0v (by simp) n10105_0_0t1
private theorem n10105_0_0j2 : SpanFeatureComponent (atomOwner ⟨10105,by decide⟩) 136 (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10105_0_0v (by simp) n10105_0_0t2
private theorem n10105_0_0j3 : SpanFeatureComponent (atomOwner ⟨10105,by decide⟩) 136 (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10105_0_0v (by simp) n10105_0_0t3
private theorem n10105_0_0j5 : SpanFeatureComponent (atomOwner ⟨10105,by decide⟩) 136 (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10105_0_0v (by simp) n10105_0_0t5
private theorem n10105_0_0j6 : SpanFeatureComponent (atomOwner ⟨10105,by decide⟩) 136 (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10105_0_0v (fun _ => activeSpan136) n10105_0_0t6
private theorem n10105_0_0j7 : SpanFeatureComponent (atomOwner ⟨10105,by decide⟩) 136 (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10105_0_0v (by simp) n10105_0_0t7
private theorem n10105_0_0j8 : SpanFeatureComponent (atomOwner ⟨10105,by decide⟩) 136 (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10105_0_0v (by simp) n10105_0_0t8
private theorem n10105_0_0j9 : SpanFeatureComponent (atomOwner ⟨10105,by decide⟩) 136 (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10105_0_0v (by simp) n10105_0_0t9
private theorem n10105_0_0j4 : SpanFeatureComponent (atomOwner ⟨10105,by decide⟩) 136 (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10105_valid endpointValue10106_valid endpointPass10105_4
private theorem n10105_0_0j10 : SpanFeatureComponent (atomOwner ⟨10105,by decide⟩) 136 (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10105_valid endpointValue10106_valid endpointPass10105_10
theorem atomReplay10105 : Numerics.SpanFeatureBounds (atomOwner ⟨10105,by decide⟩) (atomSpan ⟨10105,by decide⟩) (atomLeft ⟨10105,by decide⟩) (atomRight ⟨10105,by decide⟩) := by
  have hs : atomSpan ⟨10105,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10105,by decide⟩ = (⟨30972697091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10105,by decide⟩ = (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10105_0_0j0
  · exact n10105_0_0j1
  · exact n10105_0_0j2
  · exact n10105_0_0j3
  · exact n10105_0_0j4
  · exact n10105_0_0j5
  · exact n10105_0_0j6
  · exact n10105_0_0j7
  · exact n10105_0_0j8
  · exact n10105_0_0j9
  · exact n10105_0_0j10
private theorem n10106_0_0j0 : SpanFeatureComponent (atomOwner ⟨10106,by decide⟩) 136 (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10106_0_0v (by simp) n10106_0_0t0
private theorem n10106_0_0j1 : SpanFeatureComponent (atomOwner ⟨10106,by decide⟩) 136 (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10106_0_0v (by simp) n10106_0_0t1
private theorem n10106_0_0j2 : SpanFeatureComponent (atomOwner ⟨10106,by decide⟩) 136 (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10106_0_0v (by simp) n10106_0_0t2
private theorem n10106_0_0j3 : SpanFeatureComponent (atomOwner ⟨10106,by decide⟩) 136 (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10106_0_0v (by simp) n10106_0_0t3
private theorem n10106_0_0j5 : SpanFeatureComponent (atomOwner ⟨10106,by decide⟩) 136 (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10106_0_0v (by simp) n10106_0_0t5
private theorem n10106_0_0j6 : SpanFeatureComponent (atomOwner ⟨10106,by decide⟩) 136 (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10106_0_0v (fun _ => activeSpan136) n10106_0_0t6
private theorem n10106_0_0j7 : SpanFeatureComponent (atomOwner ⟨10106,by decide⟩) 136 (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10106_0_0v (by simp) n10106_0_0t7
private theorem n10106_0_0j8 : SpanFeatureComponent (atomOwner ⟨10106,by decide⟩) 136 (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10106_0_0v (by simp) n10106_0_0t8
private theorem n10106_0_0j9 : SpanFeatureComponent (atomOwner ⟨10106,by decide⟩) 136 (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10106_0_0v (by simp) n10106_0_0t9
private theorem n10106_0_0j4 : SpanFeatureComponent (atomOwner ⟨10106,by decide⟩) 136 (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10106_valid endpointValue10107_valid endpointPass10106_4
private theorem n10106_0_0j10 : SpanFeatureComponent (atomOwner ⟨10106,by decide⟩) 136 (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10106_valid endpointValue10107_valid endpointPass10106_10
theorem atomReplay10106 : Numerics.SpanFeatureBounds (atomOwner ⟨10106,by decide⟩) (atomSpan ⟨10106,by decide⟩) (atomLeft ⟨10106,by decide⟩) (atomRight ⟨10106,by decide⟩) := by
  have hs : atomSpan ⟨10106,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10106,by decide⟩ = (⟨3871635749,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10106,by decide⟩ = (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10106_0_0j0
  · exact n10106_0_0j1
  · exact n10106_0_0j2
  · exact n10106_0_0j3
  · exact n10106_0_0j4
  · exact n10106_0_0j5
  · exact n10106_0_0j6
  · exact n10106_0_0j7
  · exact n10106_0_0j8
  · exact n10106_0_0j9
  · exact n10106_0_0j10
private theorem n10107_0_0j0 : SpanFeatureComponent (atomOwner ⟨10107,by decide⟩) 136 (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) (⟨60495823,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10107_0_0v (by simp) n10107_0_0t0
private theorem n10107_0_0j1 : SpanFeatureComponent (atomOwner ⟨10107,by decide⟩) 136 (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) (⟨60495823,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10107_0_0v (by simp) n10107_0_0t1
private theorem n10107_0_0j2 : SpanFeatureComponent (atomOwner ⟨10107,by decide⟩) 136 (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) (⟨60495823,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10107_0_0v (by simp) n10107_0_0t2
private theorem n10107_0_0j3 : SpanFeatureComponent (atomOwner ⟨10107,by decide⟩) 136 (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) (⟨60495823,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10107_0_0v (by simp) n10107_0_0t3
private theorem n10107_0_0j5 : SpanFeatureComponent (atomOwner ⟨10107,by decide⟩) 136 (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) (⟨60495823,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10107_0_0v (by simp) n10107_0_0t5
private theorem n10107_0_0j6 : SpanFeatureComponent (atomOwner ⟨10107,by decide⟩) 136 (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) (⟨60495823,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10107_0_0v (fun _ => activeSpan136) n10107_0_0t6
private theorem n10107_0_0j7 : SpanFeatureComponent (atomOwner ⟨10107,by decide⟩) 136 (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) (⟨60495823,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10107_0_0v (by simp) n10107_0_0t7
private theorem n10107_0_0j8 : SpanFeatureComponent (atomOwner ⟨10107,by decide⟩) 136 (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) (⟨60495823,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10107_0_0v (by simp) n10107_0_0t8
private theorem n10107_0_0j9 : SpanFeatureComponent (atomOwner ⟨10107,by decide⟩) 136 (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) (⟨60495823,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10107_0_0v (by simp) n10107_0_0t9
private theorem n10107_0_0j4 : SpanFeatureComponent (atomOwner ⟨10107,by decide⟩) 136 (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) (⟨60495823,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10107_valid endpointValue10108_valid endpointPass10107_4
private theorem n10107_0_0j10 : SpanFeatureComponent (atomOwner ⟨10107,by decide⟩) 136 (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) (⟨60495823,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10107_valid endpointValue10108_valid endpointPass10107_10
theorem atomReplay10107 : Numerics.SpanFeatureBounds (atomOwner ⟨10107,by decide⟩) (atomSpan ⟨10107,by decide⟩) (atomLeft ⟨10107,by decide⟩) (atomRight ⟨10107,by decide⟩) := by
  have hs : atomSpan ⟨10107,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10107,by decide⟩ = (⟨1147165707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10107,by decide⟩ = (⟨60495823,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10107_0_0j0
  · exact n10107_0_0j1
  · exact n10107_0_0j2
  · exact n10107_0_0j3
  · exact n10107_0_0j4
  · exact n10107_0_0j5
  · exact n10107_0_0j6
  · exact n10107_0_0j7
  · exact n10107_0_0j8
  · exact n10107_0_0j9
  · exact n10107_0_0j10
private theorem n10108_0_0j0 : SpanFeatureComponent (atomOwner ⟨10108,by decide⟩) 136 (⟨60495823,88473600,by decide,by decide⟩ : ℚ) (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10108_0_0v (by simp) n10108_0_0t0
private theorem n10108_0_0j1 : SpanFeatureComponent (atomOwner ⟨10108,by decide⟩) 136 (⟨60495823,88473600,by decide,by decide⟩ : ℚ) (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10108_0_0v (by simp) n10108_0_0t1
private theorem n10108_0_0j2 : SpanFeatureComponent (atomOwner ⟨10108,by decide⟩) 136 (⟨60495823,88473600,by decide,by decide⟩ : ℚ) (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10108_0_0v (by simp) n10108_0_0t2
private theorem n10108_0_0j3 : SpanFeatureComponent (atomOwner ⟨10108,by decide⟩) 136 (⟨60495823,88473600,by decide,by decide⟩ : ℚ) (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10108_0_0v (by simp) n10108_0_0t3
private theorem n10108_0_0j5 : SpanFeatureComponent (atomOwner ⟨10108,by decide⟩) 136 (⟨60495823,88473600,by decide,by decide⟩ : ℚ) (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10108_0_0v (by simp) n10108_0_0t5
private theorem n10108_0_0j6 : SpanFeatureComponent (atomOwner ⟨10108,by decide⟩) 136 (⟨60495823,88473600,by decide,by decide⟩ : ℚ) (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10108_0_0v (fun _ => activeSpan136) n10108_0_0t6
private theorem n10108_0_0j7 : SpanFeatureComponent (atomOwner ⟨10108,by decide⟩) 136 (⟨60495823,88473600,by decide,by decide⟩ : ℚ) (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10108_0_0v (by simp) n10108_0_0t7
private theorem n10108_0_0j8 : SpanFeatureComponent (atomOwner ⟨10108,by decide⟩) 136 (⟨60495823,88473600,by decide,by decide⟩ : ℚ) (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10108_0_0v (by simp) n10108_0_0t8
private theorem n10108_0_0j9 : SpanFeatureComponent (atomOwner ⟨10108,by decide⟩) 136 (⟨60495823,88473600,by decide,by decide⟩ : ℚ) (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10108_0_0v (by simp) n10108_0_0t9
private theorem n10108_0_0j4 : SpanFeatureComponent (atomOwner ⟨10108,by decide⟩) 136 (⟨60495823,88473600,by decide,by decide⟩ : ℚ) (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10108_valid endpointValue10109_valid endpointPass10108_4
private theorem n10108_0_0j10 : SpanFeatureComponent (atomOwner ⟨10108,by decide⟩) 136 (⟨60495823,88473600,by decide,by decide⟩ : ℚ) (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10108_valid endpointValue10109_valid endpointPass10108_10
theorem atomReplay10108 : Numerics.SpanFeatureBounds (atomOwner ⟨10108,by decide⟩) (atomSpan ⟨10108,by decide⟩) (atomLeft ⟨10108,by decide⟩) (atomRight ⟨10108,by decide⟩) := by
  have hs : atomSpan ⟨10108,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10108,by decide⟩ = (⟨60495823,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10108,by decide⟩ = (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10108_0_0j0
  · exact n10108_0_0j1
  · exact n10108_0_0j2
  · exact n10108_0_0j3
  · exact n10108_0_0j4
  · exact n10108_0_0j5
  · exact n10108_0_0j6
  · exact n10108_0_0j7
  · exact n10108_0_0j8
  · exact n10108_0_0j9
  · exact n10108_0_0j10
private theorem n10109_0_0j0 : SpanFeatureComponent (atomOwner ⟨10109,by decide⟩) 136 (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) (⟨143401081,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10109_0_0v (by simp) n10109_0_0t0
private theorem n10109_0_0j1 : SpanFeatureComponent (atomOwner ⟨10109,by decide⟩) 136 (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) (⟨143401081,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10109_0_0v (by simp) n10109_0_0t1
private theorem n10109_0_0j2 : SpanFeatureComponent (atomOwner ⟨10109,by decide⟩) 136 (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) (⟨143401081,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10109_0_0v (by simp) n10109_0_0t2
private theorem n10109_0_0j3 : SpanFeatureComponent (atomOwner ⟨10109,by decide⟩) 136 (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) (⟨143401081,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10109_0_0v (by simp) n10109_0_0t3
private theorem n10109_0_0j5 : SpanFeatureComponent (atomOwner ⟨10109,by decide⟩) 136 (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) (⟨143401081,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10109_0_0v (by simp) n10109_0_0t5
private theorem n10109_0_0j6 : SpanFeatureComponent (atomOwner ⟨10109,by decide⟩) 136 (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) (⟨143401081,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10109_0_0v (fun _ => activeSpan136) n10109_0_0t6
private theorem n10109_0_0j7 : SpanFeatureComponent (atomOwner ⟨10109,by decide⟩) 136 (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) (⟨143401081,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10109_0_0v (by simp) n10109_0_0t7
private theorem n10109_0_0j8 : SpanFeatureComponent (atomOwner ⟨10109,by decide⟩) 136 (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) (⟨143401081,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10109_0_0v (by simp) n10109_0_0t8
private theorem n10109_0_0j9 : SpanFeatureComponent (atomOwner ⟨10109,by decide⟩) 136 (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) (⟨143401081,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10109_0_0v (by simp) n10109_0_0t9
private theorem n10109_0_0j4 : SpanFeatureComponent (atomOwner ⟨10109,by decide⟩) 136 (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) (⟨143401081,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10109_valid endpointValue10110_valid endpointPass10109_4
private theorem n10109_0_0j10 : SpanFeatureComponent (atomOwner ⟨10109,by decide⟩) 136 (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) (⟨143401081,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10109_valid endpointValue10110_valid endpointPass10109_10
theorem atomReplay10109 : Numerics.SpanFeatureBounds (atomOwner ⟨10109,by decide⟩) (atomSpan ⟨10109,by decide⟩) (atomLeft ⟨10109,by decide⟩) (atomRight ⟨10109,by decide⟩) := by
  have hs : atomSpan ⟨10109,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10109,by decide⟩ = (⟨30974247847,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10109,by decide⟩ = (⟨143401081,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10109_0_0j0
  · exact n10109_0_0j1
  · exact n10109_0_0j2
  · exact n10109_0_0j3
  · exact n10109_0_0j4
  · exact n10109_0_0j5
  · exact n10109_0_0j6
  · exact n10109_0_0j7
  · exact n10109_0_0j8
  · exact n10109_0_0j9
  · exact n10109_0_0j10
private theorem n10110_0_0j0 : SpanFeatureComponent (atomOwner ⟨10110,by decide⟩) 136 (⟨143401081,209715200,by decide,by decide⟩ : ℚ) (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10110_0_0v (by simp) n10110_0_0t0
private theorem n10110_0_0j1 : SpanFeatureComponent (atomOwner ⟨10110,by decide⟩) 136 (⟨143401081,209715200,by decide,by decide⟩ : ℚ) (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10110_0_0v (by simp) n10110_0_0t1
private theorem n10110_0_0j2 : SpanFeatureComponent (atomOwner ⟨10110,by decide⟩) 136 (⟨143401081,209715200,by decide,by decide⟩ : ℚ) (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10110_0_0v (by simp) n10110_0_0t2
private theorem n10110_0_0j3 : SpanFeatureComponent (atomOwner ⟨10110,by decide⟩) 136 (⟨143401081,209715200,by decide,by decide⟩ : ℚ) (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10110_0_0v (by simp) n10110_0_0t3
private theorem n10110_0_0j5 : SpanFeatureComponent (atomOwner ⟨10110,by decide⟩) 136 (⟨143401081,209715200,by decide,by decide⟩ : ℚ) (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10110_0_0v (by simp) n10110_0_0t5
private theorem n10110_0_0j6 : SpanFeatureComponent (atomOwner ⟨10110,by decide⟩) 136 (⟨143401081,209715200,by decide,by decide⟩ : ℚ) (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10110_0_0v (fun _ => activeSpan136) n10110_0_0t6
private theorem n10110_0_0j7 : SpanFeatureComponent (atomOwner ⟨10110,by decide⟩) 136 (⟨143401081,209715200,by decide,by decide⟩ : ℚ) (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10110_0_0v (by simp) n10110_0_0t7
private theorem n10110_0_0j8 : SpanFeatureComponent (atomOwner ⟨10110,by decide⟩) 136 (⟨143401081,209715200,by decide,by decide⟩ : ℚ) (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10110_0_0v (by simp) n10110_0_0t8
private theorem n10110_0_0j9 : SpanFeatureComponent (atomOwner ⟨10110,by decide⟩) 136 (⟨143401081,209715200,by decide,by decide⟩ : ℚ) (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10110_0_0v (by simp) n10110_0_0t9
private theorem n10110_0_0j4 : SpanFeatureComponent (atomOwner ⟨10110,by decide⟩) 136 (⟨143401081,209715200,by decide,by decide⟩ : ℚ) (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10110_valid endpointValue10111_valid endpointPass10110_4
private theorem n10110_0_0j10 : SpanFeatureComponent (atomOwner ⟨10110,by decide⟩) 136 (⟨143401081,209715200,by decide,by decide⟩ : ℚ) (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10110_valid endpointValue10111_valid endpointPass10110_10
theorem atomReplay10110 : Numerics.SpanFeatureBounds (atomOwner ⟨10110,by decide⟩) (atomSpan ⟨10110,by decide⟩) (atomLeft ⟨10110,by decide⟩) (atomRight ⟨10110,by decide⟩) := by
  have hs : atomSpan ⟨10110,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10110,by decide⟩ = (⟨143401081,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10110,by decide⟩ = (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10110_0_0j0
  · exact n10110_0_0j1
  · exact n10110_0_0j2
  · exact n10110_0_0j3
  · exact n10110_0_0j4
  · exact n10110_0_0j5
  · exact n10110_0_0j6
  · exact n10110_0_0j7
  · exact n10110_0_0j8
  · exact n10110_0_0j9
  · exact n10110_0_0j10
private theorem n10111_0_0j0 : SpanFeatureComponent (atomOwner ⟨10111,by decide⟩) 136 (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) (⟨483990661,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10111_0_0v (by simp) n10111_0_0t0
private theorem n10111_0_0j1 : SpanFeatureComponent (atomOwner ⟨10111,by decide⟩) 136 (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) (⟨483990661,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10111_0_0v (by simp) n10111_0_0t1
private theorem n10111_0_0j2 : SpanFeatureComponent (atomOwner ⟨10111,by decide⟩) 136 (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) (⟨483990661,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10111_0_0v (by simp) n10111_0_0t2
private theorem n10111_0_0j3 : SpanFeatureComponent (atomOwner ⟨10111,by decide⟩) 136 (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) (⟨483990661,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10111_0_0v (by simp) n10111_0_0t3
private theorem n10111_0_0j5 : SpanFeatureComponent (atomOwner ⟨10111,by decide⟩) 136 (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) (⟨483990661,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10111_0_0v (by simp) n10111_0_0t5
private theorem n10111_0_0j6 : SpanFeatureComponent (atomOwner ⟨10111,by decide⟩) 136 (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) (⟨483990661,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10111_0_0v (fun _ => activeSpan136) n10111_0_0t6
private theorem n10111_0_0j7 : SpanFeatureComponent (atomOwner ⟨10111,by decide⟩) 136 (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) (⟨483990661,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10111_0_0v (by simp) n10111_0_0t7
private theorem n10111_0_0j8 : SpanFeatureComponent (atomOwner ⟨10111,by decide⟩) 136 (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) (⟨483990661,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10111_0_0v (by simp) n10111_0_0t8
private theorem n10111_0_0j9 : SpanFeatureComponent (atomOwner ⟨10111,by decide⟩) 136 (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) (⟨483990661,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10111_0_0v (by simp) n10111_0_0t9
private theorem n10111_0_0j4 : SpanFeatureComponent (atomOwner ⟨10111,by decide⟩) 136 (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) (⟨483990661,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10111_valid endpointValue10112_valid endpointPass10111_4
private theorem n10111_0_0j10 : SpanFeatureComponent (atomOwner ⟨10111,by decide⟩) 136 (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) (⟨483990661,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10111_valid endpointValue10112_valid endpointPass10111_10
theorem atomReplay10111 : Numerics.SpanFeatureBounds (atomOwner ⟨10111,by decide⟩) (atomSpan ⟨10111,by decide⟩) (atomLeft ⟨10111,by decide⟩) (atomRight ⟨10111,by decide⟩) := by
  have hs : atomSpan ⟨10111,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10111,by decide⟩ = (⟨30975018317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10111,by decide⟩ = (⟨483990661,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10111_0_0j0
  · exact n10111_0_0j1
  · exact n10111_0_0j2
  · exact n10111_0_0j3
  · exact n10111_0_0j4
  · exact n10111_0_0j5
  · exact n10111_0_0j6
  · exact n10111_0_0j7
  · exact n10111_0_0j8
  · exact n10111_0_0j9
  · exact n10111_0_0j10

theorem replayPart315 : CoversIndices AtomReplayed 10080 10112 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10080 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10080
  · intro h
    exact atomReplay10081
  · intro h
    exact atomReplay10082
  · intro h
    exact atomReplay10083
  · intro h
    exact atomReplay10084
  · intro h
    exact atomReplay10085
  · intro h
    exact atomReplay10086
  · intro h
    exact atomReplay10087
  · intro h
    exact atomReplay10088
  · intro h
    exact atomReplay10089
  · intro h
    exact atomReplay10090
  · intro h
    exact atomReplay10091
  · intro h
    exact atomReplay10092
  · intro h
    exact atomReplay10093
  · intro h
    exact atomReplay10094
  · intro h
    exact atomReplay10095
  · intro h
    exact atomReplay10096
  · intro h
    exact atomReplay10097
  · intro h
    exact atomReplay10098
  · intro h
    exact atomReplay10099
  · intro h
    exact atomReplay10100
  · intro h
    exact atomReplay10101
  · intro h
    exact atomReplay10102
  · intro h
    exact atomReplay10103
  · intro h
    exact atomReplay10104
  · intro h
    exact atomReplay10105
  · intro h
    exact atomReplay10106
  · intro h
    exact atomReplay10107
  · intro h
    exact atomReplay10108
  · intro h
    exact atomReplay10109
  · intro h
    exact atomReplay10110
  · intro h
    exact atomReplay10111
end Frankl.CertificateFeature
