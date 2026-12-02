import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part202
import Frankl.CertificateFeatureReplay.Part200
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6464_0_0j0 : SpanFeatureComponent (atomOwner ⟨6464,by decide⟩) 130 (⟨17107967,26214400,by decide,by decide⟩ : ℚ) (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6464_0_0v (by simp) n6464_0_0t0
private theorem n6464_0_0j1 : SpanFeatureComponent (atomOwner ⟨6464,by decide⟩) 130 (⟨17107967,26214400,by decide,by decide⟩ : ℚ) (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6464_0_0v (by simp) n6464_0_0t1
private theorem n6464_0_0j2 : SpanFeatureComponent (atomOwner ⟨6464,by decide⟩) 130 (⟨17107967,26214400,by decide,by decide⟩ : ℚ) (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6464_0_0v (by simp) n6464_0_0t2
private theorem n6464_0_0j3 : SpanFeatureComponent (atomOwner ⟨6464,by decide⟩) 130 (⟨17107967,26214400,by decide,by decide⟩ : ℚ) (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6464_0_0v (by simp) n6464_0_0t3
private theorem n6464_0_0j5 : SpanFeatureComponent (atomOwner ⟨6464,by decide⟩) 130 (⟨17107967,26214400,by decide,by decide⟩ : ℚ) (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6464_0_0v (by simp) n6464_0_0t5
private theorem n6464_0_0j6 : SpanFeatureComponent (atomOwner ⟨6464,by decide⟩) 130 (⟨17107967,26214400,by decide,by decide⟩ : ℚ) (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6464_0_0v (fun _ => activeSpan130) n6464_0_0t6
private theorem n6464_0_0j7 : SpanFeatureComponent (atomOwner ⟨6464,by decide⟩) 130 (⟨17107967,26214400,by decide,by decide⟩ : ℚ) (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6464_0_0v (by simp) n6464_0_0t7
private theorem n6464_0_0j8 : SpanFeatureComponent (atomOwner ⟨6464,by decide⟩) 130 (⟨17107967,26214400,by decide,by decide⟩ : ℚ) (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6464_0_0v (by simp) n6464_0_0t8
private theorem n6464_0_0j9 : SpanFeatureComponent (atomOwner ⟨6464,by decide⟩) 130 (⟨17107967,26214400,by decide,by decide⟩ : ℚ) (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6464_0_0v (by simp) n6464_0_0t9
private theorem n6464_0_0j4 : SpanFeatureComponent (atomOwner ⟨6464,by decide⟩) 130 (⟨17107967,26214400,by decide,by decide⟩ : ℚ) (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6464_valid endpointValue6465_valid endpointPass6464_4
private theorem n6464_0_0j10 : SpanFeatureComponent (atomOwner ⟨6464,by decide⟩) 130 (⟨17107967,26214400,by decide,by decide⟩ : ℚ) (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6464_valid endpointValue6465_valid endpointPass6464_10
theorem atomReplay6464 : Numerics.SpanFeatureBounds (atomOwner ⟨6464,by decide⟩) (atomSpan ⟨6464,by decide⟩) (atomLeft ⟨6464,by decide⟩) (atomRight ⟨6464,by decide⟩) := by
  have hs : atomSpan ⟨6464,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6464,by decide⟩ = (⟨17107967,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6464,by decide⟩ = (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6464_0_0j0
  · exact n6464_0_0j1
  · exact n6464_0_0j2
  · exact n6464_0_0j3
  · exact n6464_0_0j4
  · exact n6464_0_0j5
  · exact n6464_0_0j6
  · exact n6464_0_0j7
  · exact n6464_0_0j8
  · exact n6464_0_0j9
  · exact n6464_0_0j10
private theorem n6465_0_0j0 : SpanFeatureComponent (atomOwner ⟨6465,by decide⟩) 130 (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6465_0_0v (by simp) n6465_0_0t0
private theorem n6465_0_0j1 : SpanFeatureComponent (atomOwner ⟨6465,by decide⟩) 130 (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6465_0_0v (by simp) n6465_0_0t1
private theorem n6465_0_0j2 : SpanFeatureComponent (atomOwner ⟨6465,by decide⟩) 130 (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6465_0_0v (by simp) n6465_0_0t2
private theorem n6465_0_0j3 : SpanFeatureComponent (atomOwner ⟨6465,by decide⟩) 130 (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6465_0_0v (by simp) n6465_0_0t3
private theorem n6465_0_0j5 : SpanFeatureComponent (atomOwner ⟨6465,by decide⟩) 130 (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6465_0_0v (by simp) n6465_0_0t5
private theorem n6465_0_0j6 : SpanFeatureComponent (atomOwner ⟨6465,by decide⟩) 130 (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6465_0_0v (fun _ => activeSpan130) n6465_0_0t6
private theorem n6465_0_0j7 : SpanFeatureComponent (atomOwner ⟨6465,by decide⟩) 130 (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6465_0_0v (by simp) n6465_0_0t7
private theorem n6465_0_0j8 : SpanFeatureComponent (atomOwner ⟨6465,by decide⟩) 130 (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6465_0_0v (by simp) n6465_0_0t8
private theorem n6465_0_0j9 : SpanFeatureComponent (atomOwner ⟨6465,by decide⟩) 130 (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6465_0_0v (by simp) n6465_0_0t9
private theorem n6465_0_0j4 : SpanFeatureComponent (atomOwner ⟨6465,by decide⟩) 130 (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6465_valid endpointValue6466_valid endpointPass6465_4
private theorem n6465_0_0j10 : SpanFeatureComponent (atomOwner ⟨6465,by decide⟩) 130 (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6465_valid endpointValue6466_valid endpointPass6465_10
theorem atomReplay6465 : Numerics.SpanFeatureBounds (atomOwner ⟨6465,by decide⟩) (atomSpan ⟨6465,by decide⟩) (atomLeft ⟨6465,by decide⟩) (atomRight ⟨6465,by decide⟩) := by
  have hs : atomSpan ⟨6465,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6465,by decide⟩ = (⟨1182520355,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6465,by decide⟩ = (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6465_0_0j0
  · exact n6465_0_0j1
  · exact n6465_0_0j2
  · exact n6465_0_0j3
  · exact n6465_0_0j4
  · exact n6465_0_0j5
  · exact n6465_0_0j6
  · exact n6465_0_0j7
  · exact n6465_0_0j8
  · exact n6465_0_0j9
  · exact n6465_0_0j10
private theorem n6466_0_0j0 : SpanFeatureComponent (atomOwner ⟨6466,by decide⟩) 130 (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6466_0_0v (by simp) n6466_0_0t0
private theorem n6466_0_0j1 : SpanFeatureComponent (atomOwner ⟨6466,by decide⟩) 130 (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6466_0_0v (by simp) n6466_0_0t1
private theorem n6466_0_0j2 : SpanFeatureComponent (atomOwner ⟨6466,by decide⟩) 130 (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6466_0_0v (by simp) n6466_0_0t2
private theorem n6466_0_0j3 : SpanFeatureComponent (atomOwner ⟨6466,by decide⟩) 130 (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6466_0_0v (by simp) n6466_0_0t3
private theorem n6466_0_0j5 : SpanFeatureComponent (atomOwner ⟨6466,by decide⟩) 130 (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6466_0_0v (by simp) n6466_0_0t5
private theorem n6466_0_0j6 : SpanFeatureComponent (atomOwner ⟨6466,by decide⟩) 130 (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6466_0_0v (fun _ => activeSpan130) n6466_0_0t6
private theorem n6466_0_0j7 : SpanFeatureComponent (atomOwner ⟨6466,by decide⟩) 130 (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6466_0_0v (by simp) n6466_0_0t7
private theorem n6466_0_0j8 : SpanFeatureComponent (atomOwner ⟨6466,by decide⟩) 130 (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6466_0_0v (by simp) n6466_0_0t8
private theorem n6466_0_0j9 : SpanFeatureComponent (atomOwner ⟨6466,by decide⟩) 130 (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6466_0_0v (by simp) n6466_0_0t9
private theorem n6466_0_0j4 : SpanFeatureComponent (atomOwner ⟨6466,by decide⟩) 130 (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6466_valid endpointValue6467_valid endpointPass6466_4
private theorem n6466_0_0j10 : SpanFeatureComponent (atomOwner ⟨6466,by decide⟩) 130 (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6466_valid endpointValue6467_valid endpointPass6466_10
theorem atomReplay6466 : Numerics.SpanFeatureBounds (atomOwner ⟨6466,by decide⟩) (atomSpan ⟨6466,by decide⟩) (atomLeft ⟨6466,by decide⟩) (atomRight ⟨6466,by decide⟩) := by
  have hs : atomSpan ⟨6466,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6466,by decide⟩ = (⟨3695431337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6466,by decide⟩ = (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6466_0_0j0
  · exact n6466_0_0j1
  · exact n6466_0_0j2
  · exact n6466_0_0j3
  · exact n6466_0_0j4
  · exact n6466_0_0j5
  · exact n6466_0_0j6
  · exact n6466_0_0j7
  · exact n6466_0_0j8
  · exact n6466_0_0j9
  · exact n6466_0_0j10
private theorem n6467_0_0j0 : SpanFeatureComponent (atomOwner ⟨6467,by decide⟩) 130 (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) (⟨1443571,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6467_0_0v (by simp) n6467_0_0t0
private theorem n6467_0_0j1 : SpanFeatureComponent (atomOwner ⟨6467,by decide⟩) 130 (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) (⟨1443571,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6467_0_0v (by simp) n6467_0_0t1
private theorem n6467_0_0j2 : SpanFeatureComponent (atomOwner ⟨6467,by decide⟩) 130 (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) (⟨1443571,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6467_0_0v (by simp) n6467_0_0t2
private theorem n6467_0_0j3 : SpanFeatureComponent (atomOwner ⟨6467,by decide⟩) 130 (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) (⟨1443571,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6467_0_0v (by simp) n6467_0_0t3
private theorem n6467_0_0j5 : SpanFeatureComponent (atomOwner ⟨6467,by decide⟩) 130 (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) (⟨1443571,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6467_0_0v (by simp) n6467_0_0t5
private theorem n6467_0_0j6 : SpanFeatureComponent (atomOwner ⟨6467,by decide⟩) 130 (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) (⟨1443571,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6467_0_0v (fun _ => activeSpan130) n6467_0_0t6
private theorem n6467_0_0j7 : SpanFeatureComponent (atomOwner ⟨6467,by decide⟩) 130 (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) (⟨1443571,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6467_0_0v (by simp) n6467_0_0t7
private theorem n6467_0_0j8 : SpanFeatureComponent (atomOwner ⟨6467,by decide⟩) 130 (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) (⟨1443571,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6467_0_0v (by simp) n6467_0_0t8
private theorem n6467_0_0j9 : SpanFeatureComponent (atomOwner ⟨6467,by decide⟩) 130 (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) (⟨1443571,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6467_0_0v (by simp) n6467_0_0t9
private theorem n6467_0_0j4 : SpanFeatureComponent (atomOwner ⟨6467,by decide⟩) 130 (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) (⟨1443571,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6467_valid endpointValue6468_valid endpointPass6467_4
private theorem n6467_0_0j10 : SpanFeatureComponent (atomOwner ⟨6467,by decide⟩) 130 (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) (⟨1443571,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6467_valid endpointValue6468_valid endpointPass6467_10
theorem atomReplay6467 : Numerics.SpanFeatureBounds (atomOwner ⟨6467,by decide⟩) (atomSpan ⟨6467,by decide⟩) (atomLeft ⟨6467,by decide⟩) (atomRight ⟨6467,by decide⟩) := by
  have hs : atomSpan ⟨6467,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6467,by decide⟩ = (⟨1094958979,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6467,by decide⟩ = (⟨1443571,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6467_0_0j0
  · exact n6467_0_0j1
  · exact n6467_0_0j2
  · exact n6467_0_0j3
  · exact n6467_0_0j4
  · exact n6467_0_0j5
  · exact n6467_0_0j6
  · exact n6467_0_0j7
  · exact n6467_0_0j8
  · exact n6467_0_0j9
  · exact n6467_0_0j10
private theorem n6468_0_0j0 : SpanFeatureComponent (atomOwner ⟨6468,by decide⟩) 130 (⟨1443571,2211840,by decide,by decide⟩ : ℚ) (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6468_0_0v (by simp) n6468_0_0t0
private theorem n6468_0_0j1 : SpanFeatureComponent (atomOwner ⟨6468,by decide⟩) 130 (⟨1443571,2211840,by decide,by decide⟩ : ℚ) (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6468_0_0v (by simp) n6468_0_0t1
private theorem n6468_0_0j2 : SpanFeatureComponent (atomOwner ⟨6468,by decide⟩) 130 (⟨1443571,2211840,by decide,by decide⟩ : ℚ) (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6468_0_0v (by simp) n6468_0_0t2
private theorem n6468_0_0j3 : SpanFeatureComponent (atomOwner ⟨6468,by decide⟩) 130 (⟨1443571,2211840,by decide,by decide⟩ : ℚ) (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6468_0_0v (by simp) n6468_0_0t3
private theorem n6468_0_0j5 : SpanFeatureComponent (atomOwner ⟨6468,by decide⟩) 130 (⟨1443571,2211840,by decide,by decide⟩ : ℚ) (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6468_0_0v (by simp) n6468_0_0t5
private theorem n6468_0_0j6 : SpanFeatureComponent (atomOwner ⟨6468,by decide⟩) 130 (⟨1443571,2211840,by decide,by decide⟩ : ℚ) (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6468_0_0v (fun _ => activeSpan130) n6468_0_0t6
private theorem n6468_0_0j7 : SpanFeatureComponent (atomOwner ⟨6468,by decide⟩) 130 (⟨1443571,2211840,by decide,by decide⟩ : ℚ) (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6468_0_0v (by simp) n6468_0_0t7
private theorem n6468_0_0j8 : SpanFeatureComponent (atomOwner ⟨6468,by decide⟩) 130 (⟨1443571,2211840,by decide,by decide⟩ : ℚ) (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6468_0_0v (by simp) n6468_0_0t8
private theorem n6468_0_0j9 : SpanFeatureComponent (atomOwner ⟨6468,by decide⟩) 130 (⟨1443571,2211840,by decide,by decide⟩ : ℚ) (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6468_0_0v (by simp) n6468_0_0t9
private theorem n6468_0_0j4 : SpanFeatureComponent (atomOwner ⟨6468,by decide⟩) 130 (⟨1443571,2211840,by decide,by decide⟩ : ℚ) (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6468_valid endpointValue6469_valid endpointPass6468_4
private theorem n6468_0_0j10 : SpanFeatureComponent (atomOwner ⟨6468,by decide⟩) 130 (⟨1443571,2211840,by decide,by decide⟩ : ℚ) (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6468_valid endpointValue6469_valid endpointPass6468_10
theorem atomReplay6468 : Numerics.SpanFeatureBounds (atomOwner ⟨6468,by decide⟩) (atomSpan ⟨6468,by decide⟩) (atomLeft ⟨6468,by decide⟩) (atomRight ⟨6468,by decide⟩) := by
  have hs : atomSpan ⟨6468,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6468,by decide⟩ = (⟨1443571,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6468,by decide⟩ = (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6468_0_0j0
  · exact n6468_0_0j1
  · exact n6468_0_0j2
  · exact n6468_0_0j3
  · exact n6468_0_0j4
  · exact n6468_0_0j5
  · exact n6468_0_0j6
  · exact n6468_0_0j7
  · exact n6468_0_0j8
  · exact n6468_0_0j9
  · exact n6468_0_0j10
private theorem n6469_0_0j0 : SpanFeatureComponent (atomOwner ⟨6469,by decide⟩) 130 (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) (⟨27375201,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6469_0_0v (by simp) n6469_0_0t0
private theorem n6469_0_0j1 : SpanFeatureComponent (atomOwner ⟨6469,by decide⟩) 130 (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) (⟨27375201,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6469_0_0v (by simp) n6469_0_0t1
private theorem n6469_0_0j2 : SpanFeatureComponent (atomOwner ⟨6469,by decide⟩) 130 (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) (⟨27375201,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6469_0_0v (by simp) n6469_0_0t2
private theorem n6469_0_0j3 : SpanFeatureComponent (atomOwner ⟨6469,by decide⟩) 130 (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) (⟨27375201,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6469_0_0v (by simp) n6469_0_0t3
private theorem n6469_0_0j5 : SpanFeatureComponent (atomOwner ⟨6469,by decide⟩) 130 (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) (⟨27375201,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6469_0_0v (by simp) n6469_0_0t5
private theorem n6469_0_0j6 : SpanFeatureComponent (atomOwner ⟨6469,by decide⟩) 130 (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) (⟨27375201,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6469_0_0v (fun _ => activeSpan130) n6469_0_0t6
private theorem n6469_0_0j7 : SpanFeatureComponent (atomOwner ⟨6469,by decide⟩) 130 (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) (⟨27375201,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6469_0_0v (by simp) n6469_0_0t7
private theorem n6469_0_0j8 : SpanFeatureComponent (atomOwner ⟨6469,by decide⟩) 130 (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) (⟨27375201,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6469_0_0v (by simp) n6469_0_0t8
private theorem n6469_0_0j9 : SpanFeatureComponent (atomOwner ⟨6469,by decide⟩) 130 (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) (⟨27375201,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6469_0_0v (by simp) n6469_0_0t9
private theorem n6469_0_0j4 : SpanFeatureComponent (atomOwner ⟨6469,by decide⟩) 130 (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) (⟨27375201,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6469_valid endpointValue6470_valid endpointPass6469_4
private theorem n6469_0_0j10 : SpanFeatureComponent (atomOwner ⟨6469,by decide⟩) 130 (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) (⟨27375201,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6469_valid endpointValue6470_valid endpointPass6469_10
theorem atomReplay6469 : Numerics.SpanFeatureBounds (atomOwner ⟨6469,by decide⟩) (atomSpan ⟨6469,by decide⟩) (atomLeft ⟨6469,by decide⟩) (atomRight ⟨6469,by decide⟩) := by
  have hs : atomSpan ⟨6469,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6469,by decide⟩ = (⟨29564775631,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6469,by decide⟩ = (⟨27375201,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6469_0_0j0
  · exact n6469_0_0j1
  · exact n6469_0_0j2
  · exact n6469_0_0j3
  · exact n6469_0_0j4
  · exact n6469_0_0j5
  · exact n6469_0_0j6
  · exact n6469_0_0j7
  · exact n6469_0_0j8
  · exact n6469_0_0j9
  · exact n6469_0_0j10
private theorem n6470_0_0j0 : SpanFeatureComponent (atomOwner ⟨6470,by decide⟩) 130 (⟨27375201,41943040,by decide,by decide⟩ : ℚ) (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6470_0_0v (by simp) n6470_0_0t0
private theorem n6470_0_0j1 : SpanFeatureComponent (atomOwner ⟨6470,by decide⟩) 130 (⟨27375201,41943040,by decide,by decide⟩ : ℚ) (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6470_0_0v (by simp) n6470_0_0t1
private theorem n6470_0_0j2 : SpanFeatureComponent (atomOwner ⟨6470,by decide⟩) 130 (⟨27375201,41943040,by decide,by decide⟩ : ℚ) (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6470_0_0v (by simp) n6470_0_0t2
private theorem n6470_0_0j3 : SpanFeatureComponent (atomOwner ⟨6470,by decide⟩) 130 (⟨27375201,41943040,by decide,by decide⟩ : ℚ) (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6470_0_0v (by simp) n6470_0_0t3
private theorem n6470_0_0j5 : SpanFeatureComponent (atomOwner ⟨6470,by decide⟩) 130 (⟨27375201,41943040,by decide,by decide⟩ : ℚ) (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6470_0_0v (by simp) n6470_0_0t5
private theorem n6470_0_0j6 : SpanFeatureComponent (atomOwner ⟨6470,by decide⟩) 130 (⟨27375201,41943040,by decide,by decide⟩ : ℚ) (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6470_0_0v (fun _ => activeSpan130) n6470_0_0t6
private theorem n6470_0_0j7 : SpanFeatureComponent (atomOwner ⟨6470,by decide⟩) 130 (⟨27375201,41943040,by decide,by decide⟩ : ℚ) (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6470_0_0v (by simp) n6470_0_0t7
private theorem n6470_0_0j8 : SpanFeatureComponent (atomOwner ⟨6470,by decide⟩) 130 (⟨27375201,41943040,by decide,by decide⟩ : ℚ) (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6470_0_0v (by simp) n6470_0_0t8
private theorem n6470_0_0j9 : SpanFeatureComponent (atomOwner ⟨6470,by decide⟩) 130 (⟨27375201,41943040,by decide,by decide⟩ : ℚ) (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6470_0_0v (by simp) n6470_0_0t9
private theorem n6470_0_0j4 : SpanFeatureComponent (atomOwner ⟨6470,by decide⟩) 130 (⟨27375201,41943040,by decide,by decide⟩ : ℚ) (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6470_valid endpointValue6471_valid endpointPass6470_4
private theorem n6470_0_0j10 : SpanFeatureComponent (atomOwner ⟨6470,by decide⟩) 130 (⟨27375201,41943040,by decide,by decide⟩ : ℚ) (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6470_valid endpointValue6471_valid endpointPass6470_10
theorem atomReplay6470 : Numerics.SpanFeatureBounds (atomOwner ⟨6470,by decide⟩) (atomSpan ⟨6470,by decide⟩) (atomLeft ⟨6470,by decide⟩) (atomRight ⟨6470,by decide⟩) := by
  have hs : atomSpan ⟨6470,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6470,by decide⟩ = (⟨27375201,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6470,by decide⟩ = (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6470_0_0j0
  · exact n6470_0_0j1
  · exact n6470_0_0j2
  · exact n6470_0_0j3
  · exact n6470_0_0j4
  · exact n6470_0_0j5
  · exact n6470_0_0j6
  · exact n6470_0_0j7
  · exact n6470_0_0j8
  · exact n6470_0_0j9
  · exact n6470_0_0j10
private theorem n6471_0_0j0 : SpanFeatureComponent (atomOwner ⟨6471,by decide⟩) 130 (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) (⟨461970307,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6471_0_0v (by simp) n6471_0_0t0
private theorem n6471_0_0j1 : SpanFeatureComponent (atomOwner ⟨6471,by decide⟩) 130 (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) (⟨461970307,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6471_0_0v (by simp) n6471_0_0t1
private theorem n6471_0_0j2 : SpanFeatureComponent (atomOwner ⟨6471,by decide⟩) 130 (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) (⟨461970307,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6471_0_0v (by simp) n6471_0_0t2
private theorem n6471_0_0j3 : SpanFeatureComponent (atomOwner ⟨6471,by decide⟩) 130 (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) (⟨461970307,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6471_0_0v (by simp) n6471_0_0t3
private theorem n6471_0_0j5 : SpanFeatureComponent (atomOwner ⟨6471,by decide⟩) 130 (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) (⟨461970307,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6471_0_0v (by simp) n6471_0_0t5
private theorem n6471_0_0j6 : SpanFeatureComponent (atomOwner ⟨6471,by decide⟩) 130 (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) (⟨461970307,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6471_0_0v (fun _ => activeSpan130) n6471_0_0t6
private theorem n6471_0_0j7 : SpanFeatureComponent (atomOwner ⟨6471,by decide⟩) 130 (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) (⟨461970307,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6471_0_0v (by simp) n6471_0_0t7
private theorem n6471_0_0j8 : SpanFeatureComponent (atomOwner ⟨6471,by decide⟩) 130 (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) (⟨461970307,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6471_0_0v (by simp) n6471_0_0t8
private theorem n6471_0_0j9 : SpanFeatureComponent (atomOwner ⟨6471,by decide⟩) 130 (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) (⟨461970307,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6471_0_0v (by simp) n6471_0_0t9
private theorem n6471_0_0j4 : SpanFeatureComponent (atomOwner ⟨6471,by decide⟩) 130 (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) (⟨461970307,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6471_valid endpointValue6472_valid endpointPass6471_4
private theorem n6471_0_0j10 : SpanFeatureComponent (atomOwner ⟨6471,by decide⟩) 130 (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) (⟨461970307,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6471_valid endpointValue6472_valid endpointPass6471_10
theorem atomReplay6471 : Numerics.SpanFeatureBounds (atomOwner ⟨6471,by decide⟩) (atomSpan ⟨6471,by decide⟩) (atomLeft ⟨6471,by decide⟩) (atomRight ⟨6471,by decide⟩) := by
  have hs : atomSpan ⟨6471,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6471,by decide⟩ = (⟨29565658421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6471,by decide⟩ = (⟨461970307,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6471_0_0j0
  · exact n6471_0_0j1
  · exact n6471_0_0j2
  · exact n6471_0_0j3
  · exact n6471_0_0j4
  · exact n6471_0_0j5
  · exact n6471_0_0j6
  · exact n6471_0_0j7
  · exact n6471_0_0j8
  · exact n6471_0_0j9
  · exact n6471_0_0j10
private theorem n6472_0_0j0 : SpanFeatureComponent (atomOwner ⟨6472,by decide⟩) 130 (⟨461970307,707788800,by decide,by decide⟩ : ℚ) (⟨219011413,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6472_0_0v (by simp) n6472_0_0t0
private theorem n6472_0_0j1 : SpanFeatureComponent (atomOwner ⟨6472,by decide⟩) 130 (⟨461970307,707788800,by decide,by decide⟩ : ℚ) (⟨219011413,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6472_0_0v (by simp) n6472_0_0t1
private theorem n6472_0_0j2 : SpanFeatureComponent (atomOwner ⟨6472,by decide⟩) 130 (⟨461970307,707788800,by decide,by decide⟩ : ℚ) (⟨219011413,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6472_0_0v (by simp) n6472_0_0t2
private theorem n6472_0_0j3 : SpanFeatureComponent (atomOwner ⟨6472,by decide⟩) 130 (⟨461970307,707788800,by decide,by decide⟩ : ℚ) (⟨219011413,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6472_0_0v (by simp) n6472_0_0t3
private theorem n6472_0_0j5 : SpanFeatureComponent (atomOwner ⟨6472,by decide⟩) 130 (⟨461970307,707788800,by decide,by decide⟩ : ℚ) (⟨219011413,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6472_0_0v (by simp) n6472_0_0t5
private theorem n6472_0_0j6 : SpanFeatureComponent (atomOwner ⟨6472,by decide⟩) 130 (⟨461970307,707788800,by decide,by decide⟩ : ℚ) (⟨219011413,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6472_0_0v (fun _ => activeSpan130) n6472_0_0t6
private theorem n6472_0_0j7 : SpanFeatureComponent (atomOwner ⟨6472,by decide⟩) 130 (⟨461970307,707788800,by decide,by decide⟩ : ℚ) (⟨219011413,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6472_0_0v (by simp) n6472_0_0t7
private theorem n6472_0_0j8 : SpanFeatureComponent (atomOwner ⟨6472,by decide⟩) 130 (⟨461970307,707788800,by decide,by decide⟩ : ℚ) (⟨219011413,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6472_0_0v (by simp) n6472_0_0t8
private theorem n6472_0_0j9 : SpanFeatureComponent (atomOwner ⟨6472,by decide⟩) 130 (⟨461970307,707788800,by decide,by decide⟩ : ℚ) (⟨219011413,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6472_0_0v (by simp) n6472_0_0t9
private theorem n6472_0_0j4 : SpanFeatureComponent (atomOwner ⟨6472,by decide⟩) 130 (⟨461970307,707788800,by decide,by decide⟩ : ℚ) (⟨219011413,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6472_valid endpointValue6473_valid endpointPass6472_4
private theorem n6472_0_0j10 : SpanFeatureComponent (atomOwner ⟨6472,by decide⟩) 130 (⟨461970307,707788800,by decide,by decide⟩ : ℚ) (⟨219011413,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6472_valid endpointValue6473_valid endpointPass6472_10
theorem atomReplay6472 : Numerics.SpanFeatureBounds (atomOwner ⟨6472,by decide⟩) (atomSpan ⟨6472,by decide⟩) (atomLeft ⟨6472,by decide⟩) (atomRight ⟨6472,by decide⟩) := by
  have hs : atomSpan ⟨6472,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6472,by decide⟩ = (⟨461970307,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6472,by decide⟩ = (⟨219011413,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6472_0_0j0
  · exact n6472_0_0j1
  · exact n6472_0_0j2
  · exact n6472_0_0j3
  · exact n6472_0_0j4
  · exact n6472_0_0j5
  · exact n6472_0_0j6
  · exact n6472_0_0j7
  · exact n6472_0_0j8
  · exact n6472_0_0j9
  · exact n6472_0_0j10
private theorem n6473_0_0j0 : SpanFeatureComponent (atomOwner ⟨6473,by decide⟩) 130 (⟨219011413,335544320,by decide,by decide⟩ : ℚ) (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6473_0_0v (by simp) n6473_0_0t0
private theorem n6473_0_0j1 : SpanFeatureComponent (atomOwner ⟨6473,by decide⟩) 130 (⟨219011413,335544320,by decide,by decide⟩ : ℚ) (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6473_0_0v (by simp) n6473_0_0t1
private theorem n6473_0_0j2 : SpanFeatureComponent (atomOwner ⟨6473,by decide⟩) 130 (⟨219011413,335544320,by decide,by decide⟩ : ℚ) (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6473_0_0v (by simp) n6473_0_0t2
private theorem n6473_0_0j3 : SpanFeatureComponent (atomOwner ⟨6473,by decide⟩) 130 (⟨219011413,335544320,by decide,by decide⟩ : ℚ) (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6473_0_0v (by simp) n6473_0_0t3
private theorem n6473_0_0j5 : SpanFeatureComponent (atomOwner ⟨6473,by decide⟩) 130 (⟨219011413,335544320,by decide,by decide⟩ : ℚ) (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6473_0_0v (by simp) n6473_0_0t5
private theorem n6473_0_0j6 : SpanFeatureComponent (atomOwner ⟨6473,by decide⟩) 130 (⟨219011413,335544320,by decide,by decide⟩ : ℚ) (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6473_0_0v (fun _ => activeSpan130) n6473_0_0t6
private theorem n6473_0_0j7 : SpanFeatureComponent (atomOwner ⟨6473,by decide⟩) 130 (⟨219011413,335544320,by decide,by decide⟩ : ℚ) (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6473_0_0v (by simp) n6473_0_0t7
private theorem n6473_0_0j8 : SpanFeatureComponent (atomOwner ⟨6473,by decide⟩) 130 (⟨219011413,335544320,by decide,by decide⟩ : ℚ) (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6473_0_0v (by simp) n6473_0_0t8
private theorem n6473_0_0j9 : SpanFeatureComponent (atomOwner ⟨6473,by decide⟩) 130 (⟨219011413,335544320,by decide,by decide⟩ : ℚ) (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6473_0_0v (by simp) n6473_0_0t9
private theorem n6473_0_0j4 : SpanFeatureComponent (atomOwner ⟨6473,by decide⟩) 130 (⟨219011413,335544320,by decide,by decide⟩ : ℚ) (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6473_valid endpointValue6474_valid endpointPass6473_4
private theorem n6473_0_0j10 : SpanFeatureComponent (atomOwner ⟨6473,by decide⟩) 130 (⟨219011413,335544320,by decide,by decide⟩ : ℚ) (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6473_valid endpointValue6474_valid endpointPass6473_10
theorem atomReplay6473 : Numerics.SpanFeatureBounds (atomOwner ⟨6473,by decide⟩) (atomSpan ⟨6473,by decide⟩) (atomLeft ⟨6473,by decide⟩) (atomRight ⟨6473,by decide⟩) := by
  have hs : atomSpan ⟨6473,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6473,by decide⟩ = (⟨219011413,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6473,by decide⟩ = (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6473_0_0j0
  · exact n6473_0_0j1
  · exact n6473_0_0j2
  · exact n6473_0_0j3
  · exact n6473_0_0j4
  · exact n6473_0_0j5
  · exact n6473_0_0j6
  · exact n6473_0_0j7
  · exact n6473_0_0j8
  · exact n6473_0_0j9
  · exact n6473_0_0j10
private theorem n6474_0_0j0 : SpanFeatureComponent (atomOwner ⟨6474,by decide⟩) 130 (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6474_0_0v (by simp) n6474_0_0t0
private theorem n6474_0_0j1 : SpanFeatureComponent (atomOwner ⟨6474,by decide⟩) 130 (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6474_0_0v (by simp) n6474_0_0t1
private theorem n6474_0_0j2 : SpanFeatureComponent (atomOwner ⟨6474,by decide⟩) 130 (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6474_0_0v (by simp) n6474_0_0t2
private theorem n6474_0_0j3 : SpanFeatureComponent (atomOwner ⟨6474,by decide⟩) 130 (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6474_0_0v (by simp) n6474_0_0t3
private theorem n6474_0_0j5 : SpanFeatureComponent (atomOwner ⟨6474,by decide⟩) 130 (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6474_0_0v (by simp) n6474_0_0t5
private theorem n6474_0_0j6 : SpanFeatureComponent (atomOwner ⟨6474,by decide⟩) 130 (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6474_0_0v (fun _ => activeSpan130) n6474_0_0t6
private theorem n6474_0_0j7 : SpanFeatureComponent (atomOwner ⟨6474,by decide⟩) 130 (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6474_0_0v (by simp) n6474_0_0t7
private theorem n6474_0_0j8 : SpanFeatureComponent (atomOwner ⟨6474,by decide⟩) 130 (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6474_0_0v (by simp) n6474_0_0t8
private theorem n6474_0_0j9 : SpanFeatureComponent (atomOwner ⟨6474,by decide⟩) 130 (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6474_0_0v (by simp) n6474_0_0t9
private theorem n6474_0_0j4 : SpanFeatureComponent (atomOwner ⟨6474,by decide⟩) 130 (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6474_valid endpointValue6475_valid endpointPass6474_4
private theorem n6474_0_0j10 : SpanFeatureComponent (atomOwner ⟨6474,by decide⟩) 130 (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6474_valid endpointValue6475_valid endpointPass6474_10
theorem atomReplay6474 : Numerics.SpanFeatureBounds (atomOwner ⟨6474,by decide⟩) (atomSpan ⟨6474,by decide⟩) (atomLeft ⟨6474,by decide⟩) (atomRight ⟨6474,by decide⟩) := by
  have hs : atomSpan ⟨6474,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6474,by decide⟩ = (⟨3695872717,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6474,by decide⟩ = (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6474_0_0j0
  · exact n6474_0_0j1
  · exact n6474_0_0j2
  · exact n6474_0_0j3
  · exact n6474_0_0j4
  · exact n6474_0_0j5
  · exact n6474_0_0j6
  · exact n6474_0_0j7
  · exact n6474_0_0j8
  · exact n6474_0_0j9
  · exact n6474_0_0j10
private theorem n6475_0_0j0 : SpanFeatureComponent (atomOwner ⟨6475,by decide⟩) 130 (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) (⟨2138879,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6475_0_0v (by simp) n6475_0_0t0
private theorem n6475_0_0j1 : SpanFeatureComponent (atomOwner ⟨6475,by decide⟩) 130 (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) (⟨2138879,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6475_0_0v (by simp) n6475_0_0t1
private theorem n6475_0_0j2 : SpanFeatureComponent (atomOwner ⟨6475,by decide⟩) 130 (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) (⟨2138879,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6475_0_0v (by simp) n6475_0_0t2
private theorem n6475_0_0j3 : SpanFeatureComponent (atomOwner ⟨6475,by decide⟩) 130 (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) (⟨2138879,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6475_0_0v (by simp) n6475_0_0t3
private theorem n6475_0_0j5 : SpanFeatureComponent (atomOwner ⟨6475,by decide⟩) 130 (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) (⟨2138879,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6475_0_0v (by simp) n6475_0_0t5
private theorem n6475_0_0j6 : SpanFeatureComponent (atomOwner ⟨6475,by decide⟩) 130 (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) (⟨2138879,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6475_0_0v (fun _ => activeSpan130) n6475_0_0t6
private theorem n6475_0_0j7 : SpanFeatureComponent (atomOwner ⟨6475,by decide⟩) 130 (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) (⟨2138879,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6475_0_0v (by simp) n6475_0_0t7
private theorem n6475_0_0j8 : SpanFeatureComponent (atomOwner ⟨6475,by decide⟩) 130 (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) (⟨2138879,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6475_0_0v (by simp) n6475_0_0t8
private theorem n6475_0_0j9 : SpanFeatureComponent (atomOwner ⟨6475,by decide⟩) 130 (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) (⟨2138879,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6475_0_0v (by simp) n6475_0_0t9
private theorem n6475_0_0j4 : SpanFeatureComponent (atomOwner ⟨6475,by decide⟩) 130 (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) (⟨2138879,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6475_valid endpointValue6476_valid endpointPass6475_4
private theorem n6475_0_0j10 : SpanFeatureComponent (atomOwner ⟨6475,by decide⟩) 130 (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) (⟨2138879,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6475_valid endpointValue6476_valid endpointPass6475_10
theorem atomReplay6475 : Numerics.SpanFeatureBounds (atomOwner ⟨6475,by decide⟩) (atomSpan ⟨6475,by decide⟩) (atomLeft ⟨6475,by decide⟩) (atomRight ⟨6475,by decide⟩) := by
  have hs : atomSpan ⟨6475,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6475,by decide⟩ = (⟨5913484517,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6475,by decide⟩ = (⟨2138879,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6475_0_0j0
  · exact n6475_0_0j1
  · exact n6475_0_0j2
  · exact n6475_0_0j3
  · exact n6475_0_0j4
  · exact n6475_0_0j5
  · exact n6475_0_0j6
  · exact n6475_0_0j7
  · exact n6475_0_0j8
  · exact n6475_0_0j9
  · exact n6475_0_0j10
private theorem n6476_0_0j0 : SpanFeatureComponent (atomOwner ⟨6476,by decide⟩) 130 (⟨2138879,3276800,by decide,by decide⟩ : ℚ) (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6476_0_0v (by simp) n6476_0_0t0
private theorem n6476_0_0j1 : SpanFeatureComponent (atomOwner ⟨6476,by decide⟩) 130 (⟨2138879,3276800,by decide,by decide⟩ : ℚ) (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6476_0_0v (by simp) n6476_0_0t1
private theorem n6476_0_0j2 : SpanFeatureComponent (atomOwner ⟨6476,by decide⟩) 130 (⟨2138879,3276800,by decide,by decide⟩ : ℚ) (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6476_0_0v (by simp) n6476_0_0t2
private theorem n6476_0_0j3 : SpanFeatureComponent (atomOwner ⟨6476,by decide⟩) 130 (⟨2138879,3276800,by decide,by decide⟩ : ℚ) (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6476_0_0v (by simp) n6476_0_0t3
private theorem n6476_0_0j5 : SpanFeatureComponent (atomOwner ⟨6476,by decide⟩) 130 (⟨2138879,3276800,by decide,by decide⟩ : ℚ) (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6476_0_0v (by simp) n6476_0_0t5
private theorem n6476_0_0j6 : SpanFeatureComponent (atomOwner ⟨6476,by decide⟩) 130 (⟨2138879,3276800,by decide,by decide⟩ : ℚ) (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6476_0_0v (fun _ => activeSpan130) n6476_0_0t6
private theorem n6476_0_0j7 : SpanFeatureComponent (atomOwner ⟨6476,by decide⟩) 130 (⟨2138879,3276800,by decide,by decide⟩ : ℚ) (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6476_0_0v (by simp) n6476_0_0t7
private theorem n6476_0_0j8 : SpanFeatureComponent (atomOwner ⟨6476,by decide⟩) 130 (⟨2138879,3276800,by decide,by decide⟩ : ℚ) (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6476_0_0v (by simp) n6476_0_0t8
private theorem n6476_0_0j9 : SpanFeatureComponent (atomOwner ⟨6476,by decide⟩) 130 (⟨2138879,3276800,by decide,by decide⟩ : ℚ) (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6476_0_0v (by simp) n6476_0_0t9
private theorem n6476_0_0j4 : SpanFeatureComponent (atomOwner ⟨6476,by decide⟩) 130 (⟨2138879,3276800,by decide,by decide⟩ : ℚ) (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6476_valid endpointValue6477_valid endpointPass6476_4
private theorem n6476_0_0j10 : SpanFeatureComponent (atomOwner ⟨6476,by decide⟩) 130 (⟨2138879,3276800,by decide,by decide⟩ : ℚ) (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6476_valid endpointValue6477_valid endpointPass6476_10
theorem atomReplay6476 : Numerics.SpanFeatureBounds (atomOwner ⟨6476,by decide⟩) (atomSpan ⟨6476,by decide⟩) (atomLeft ⟨6476,by decide⟩) (atomRight ⟨6476,by decide⟩) := by
  have hs : atomSpan ⟨6476,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6476,by decide⟩ = (⟨2138879,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6476,by decide⟩ = (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6476_0_0j0
  · exact n6476_0_0j1
  · exact n6476_0_0j2
  · exact n6476_0_0j3
  · exact n6476_0_0j4
  · exact n6476_0_0j5
  · exact n6476_0_0j6
  · exact n6476_0_0j7
  · exact n6476_0_0j8
  · exact n6476_0_0j9
  · exact n6476_0_0j10
private theorem n6477_0_0j0 : SpanFeatureComponent (atomOwner ⟨6477,by decide⟩) 130 (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6477_0_0v (by simp) n6477_0_0t0
private theorem n6477_0_0j1 : SpanFeatureComponent (atomOwner ⟨6477,by decide⟩) 130 (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6477_0_0v (by simp) n6477_0_0t1
private theorem n6477_0_0j2 : SpanFeatureComponent (atomOwner ⟨6477,by decide⟩) 130 (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6477_0_0v (by simp) n6477_0_0t2
private theorem n6477_0_0j3 : SpanFeatureComponent (atomOwner ⟨6477,by decide⟩) 130 (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6477_0_0v (by simp) n6477_0_0t3
private theorem n6477_0_0j5 : SpanFeatureComponent (atomOwner ⟨6477,by decide⟩) 130 (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6477_0_0v (by simp) n6477_0_0t5
private theorem n6477_0_0j6 : SpanFeatureComponent (atomOwner ⟨6477,by decide⟩) 130 (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6477_0_0v (fun _ => activeSpan130) n6477_0_0t6
private theorem n6477_0_0j7 : SpanFeatureComponent (atomOwner ⟨6477,by decide⟩) 130 (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6477_0_0v (by simp) n6477_0_0t7
private theorem n6477_0_0j8 : SpanFeatureComponent (atomOwner ⟨6477,by decide⟩) 130 (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6477_0_0v (by simp) n6477_0_0t8
private theorem n6477_0_0j9 : SpanFeatureComponent (atomOwner ⟨6477,by decide⟩) 130 (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6477_0_0v (by simp) n6477_0_0t9
private theorem n6477_0_0j4 : SpanFeatureComponent (atomOwner ⟨6477,by decide⟩) 130 (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6477_valid endpointValue6478_valid endpointPass6477_4
private theorem n6477_0_0j10 : SpanFeatureComponent (atomOwner ⟨6477,by decide⟩) 130 (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6477_valid endpointValue6478_valid endpointPass6477_10
theorem atomReplay6477 : Numerics.SpanFeatureBounds (atomOwner ⟨6477,by decide⟩) (atomSpan ⟨6477,by decide⟩) (atomLeft ⟨6477,by decide⟩) (atomRight ⟨6477,by decide⟩) := by
  have hs : atomSpan ⟨6477,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6477,by decide⟩ = (⟨29568303863,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6477,by decide⟩ = (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6477_0_0j0
  · exact n6477_0_0j1
  · exact n6477_0_0j2
  · exact n6477_0_0j3
  · exact n6477_0_0j4
  · exact n6477_0_0j5
  · exact n6477_0_0j6
  · exact n6477_0_0j7
  · exact n6477_0_0j8
  · exact n6477_0_0j9
  · exact n6477_0_0j10
private theorem n6478_0_0j0 : SpanFeatureComponent (atomOwner ⟨6478,by decide⟩) 130 (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6478_0_0v (by simp) n6478_0_0t0
private theorem n6478_0_0j1 : SpanFeatureComponent (atomOwner ⟨6478,by decide⟩) 130 (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6478_0_0v (by simp) n6478_0_0t1
private theorem n6478_0_0j2 : SpanFeatureComponent (atomOwner ⟨6478,by decide⟩) 130 (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6478_0_0v (by simp) n6478_0_0t2
private theorem n6478_0_0j3 : SpanFeatureComponent (atomOwner ⟨6478,by decide⟩) 130 (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6478_0_0v (by simp) n6478_0_0t3
private theorem n6478_0_0j5 : SpanFeatureComponent (atomOwner ⟨6478,by decide⟩) 130 (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6478_0_0v (by simp) n6478_0_0t5
private theorem n6478_0_0j6 : SpanFeatureComponent (atomOwner ⟨6478,by decide⟩) 130 (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6478_0_0v (fun _ => activeSpan130) n6478_0_0t6
private theorem n6478_0_0j7 : SpanFeatureComponent (atomOwner ⟨6478,by decide⟩) 130 (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6478_0_0v (by simp) n6478_0_0t7
private theorem n6478_0_0j8 : SpanFeatureComponent (atomOwner ⟨6478,by decide⟩) 130 (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6478_0_0v (by simp) n6478_0_0t8
private theorem n6478_0_0j9 : SpanFeatureComponent (atomOwner ⟨6478,by decide⟩) 130 (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6478_0_0v (by simp) n6478_0_0t9
private theorem n6478_0_0j4 : SpanFeatureComponent (atomOwner ⟨6478,by decide⟩) 130 (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6478_valid endpointValue6479_valid endpointPass6478_4
private theorem n6478_0_0j10 : SpanFeatureComponent (atomOwner ⟨6478,by decide⟩) 130 (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6478_valid endpointValue6479_valid endpointPass6478_10
theorem atomReplay6478 : Numerics.SpanFeatureBounds (atomOwner ⟨6478,by decide⟩) (atomSpan ⟨6478,by decide⟩) (atomLeft ⟨6478,by decide⟩) (atomRight ⟨6478,by decide⟩) := by
  have hs : atomSpan ⟨6478,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6478,by decide⟩ = (⟨739218607,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6478,by decide⟩ = (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6478_0_0j0
  · exact n6478_0_0j1
  · exact n6478_0_0j2
  · exact n6478_0_0j3
  · exact n6478_0_0j4
  · exact n6478_0_0j5
  · exact n6478_0_0j6
  · exact n6478_0_0j7
  · exact n6478_0_0j8
  · exact n6478_0_0j9
  · exact n6478_0_0j10
private theorem n6479_0_0j0 : SpanFeatureComponent (atomOwner ⟨6479,by decide⟩) 130 (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) (⟨92405077,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6479_0_0v (by simp) n6479_0_0t0
private theorem n6479_0_0j1 : SpanFeatureComponent (atomOwner ⟨6479,by decide⟩) 130 (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) (⟨92405077,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6479_0_0v (by simp) n6479_0_0t1
private theorem n6479_0_0j2 : SpanFeatureComponent (atomOwner ⟨6479,by decide⟩) 130 (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) (⟨92405077,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6479_0_0v (by simp) n6479_0_0t2
private theorem n6479_0_0j3 : SpanFeatureComponent (atomOwner ⟨6479,by decide⟩) 130 (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) (⟨92405077,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6479_0_0v (by simp) n6479_0_0t3
private theorem n6479_0_0j5 : SpanFeatureComponent (atomOwner ⟨6479,by decide⟩) 130 (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) (⟨92405077,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6479_0_0v (by simp) n6479_0_0t5
private theorem n6479_0_0j6 : SpanFeatureComponent (atomOwner ⟨6479,by decide⟩) 130 (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) (⟨92405077,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6479_0_0v (fun _ => activeSpan130) n6479_0_0t6
private theorem n6479_0_0j7 : SpanFeatureComponent (atomOwner ⟨6479,by decide⟩) 130 (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) (⟨92405077,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6479_0_0v (by simp) n6479_0_0t7
private theorem n6479_0_0j8 : SpanFeatureComponent (atomOwner ⟨6479,by decide⟩) 130 (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) (⟨92405077,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6479_0_0v (by simp) n6479_0_0t8
private theorem n6479_0_0j9 : SpanFeatureComponent (atomOwner ⟨6479,by decide⟩) 130 (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) (⟨92405077,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6479_0_0v (by simp) n6479_0_0t9
private theorem n6479_0_0j4 : SpanFeatureComponent (atomOwner ⟨6479,by decide⟩) 130 (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) (⟨92405077,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6479_valid endpointValue6480_valid endpointPass6479_4
private theorem n6479_0_0j10 : SpanFeatureComponent (atomOwner ⟨6479,by decide⟩) 130 (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) (⟨92405077,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6479_valid endpointValue6480_valid endpointPass6479_10
theorem atomReplay6479 : Numerics.SpanFeatureBounds (atomOwner ⟨6479,by decide⟩) (atomSpan ⟨6479,by decide⟩) (atomLeft ⟨6479,by decide⟩) (atomRight ⟨6479,by decide⟩) := by
  have hs : atomSpan ⟨6479,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6479,by decide⟩ = (⟨1095154983,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6479,by decide⟩ = (⟨92405077,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6479_0_0j0
  · exact n6479_0_0j1
  · exact n6479_0_0j2
  · exact n6479_0_0j3
  · exact n6479_0_0j4
  · exact n6479_0_0j5
  · exact n6479_0_0j6
  · exact n6479_0_0j7
  · exact n6479_0_0j8
  · exact n6479_0_0j9
  · exact n6479_0_0j10
private theorem n6480_0_0j0 : SpanFeatureComponent (atomOwner ⟨6480,by decide⟩) 130 (⟨92405077,141557760,by decide,by decide⟩ : ℚ) (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6480_0_0v (by simp) n6480_0_0t0
private theorem n6480_0_0j1 : SpanFeatureComponent (atomOwner ⟨6480,by decide⟩) 130 (⟨92405077,141557760,by decide,by decide⟩ : ℚ) (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6480_0_0v (by simp) n6480_0_0t1
private theorem n6480_0_0j2 : SpanFeatureComponent (atomOwner ⟨6480,by decide⟩) 130 (⟨92405077,141557760,by decide,by decide⟩ : ℚ) (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6480_0_0v (by simp) n6480_0_0t2
private theorem n6480_0_0j3 : SpanFeatureComponent (atomOwner ⟨6480,by decide⟩) 130 (⟨92405077,141557760,by decide,by decide⟩ : ℚ) (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6480_0_0v (by simp) n6480_0_0t3
private theorem n6480_0_0j5 : SpanFeatureComponent (atomOwner ⟨6480,by decide⟩) 130 (⟨92405077,141557760,by decide,by decide⟩ : ℚ) (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6480_0_0v (by simp) n6480_0_0t5
private theorem n6480_0_0j6 : SpanFeatureComponent (atomOwner ⟨6480,by decide⟩) 130 (⟨92405077,141557760,by decide,by decide⟩ : ℚ) (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6480_0_0v (fun _ => activeSpan130) n6480_0_0t6
private theorem n6480_0_0j7 : SpanFeatureComponent (atomOwner ⟨6480,by decide⟩) 130 (⟨92405077,141557760,by decide,by decide⟩ : ℚ) (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6480_0_0v (by simp) n6480_0_0t7
private theorem n6480_0_0j8 : SpanFeatureComponent (atomOwner ⟨6480,by decide⟩) 130 (⟨92405077,141557760,by decide,by decide⟩ : ℚ) (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6480_0_0v (by simp) n6480_0_0t8
private theorem n6480_0_0j9 : SpanFeatureComponent (atomOwner ⟨6480,by decide⟩) 130 (⟨92405077,141557760,by decide,by decide⟩ : ℚ) (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6480_0_0v (by simp) n6480_0_0t9
private theorem n6480_0_0j4 : SpanFeatureComponent (atomOwner ⟨6480,by decide⟩) 130 (⟨92405077,141557760,by decide,by decide⟩ : ℚ) (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6480_valid endpointValue6481_valid endpointPass6480_4
private theorem n6480_0_0j10 : SpanFeatureComponent (atomOwner ⟨6480,by decide⟩) 130 (⟨92405077,141557760,by decide,by decide⟩ : ℚ) (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6480_valid endpointValue6481_valid endpointPass6480_10
theorem atomReplay6480 : Numerics.SpanFeatureBounds (atomOwner ⟨6480,by decide⟩) (atomSpan ⟨6480,by decide⟩) (atomLeft ⟨6480,by decide⟩) (atomRight ⟨6480,by decide⟩) := by
  have hs : atomSpan ⟨6480,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6480,by decide⟩ = (⟨92405077,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6480,by decide⟩ = (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6480_0_0j0
  · exact n6480_0_0j1
  · exact n6480_0_0j2
  · exact n6480_0_0j3
  · exact n6480_0_0j4
  · exact n6480_0_0j5
  · exact n6480_0_0j6
  · exact n6480_0_0j7
  · exact n6480_0_0j8
  · exact n6480_0_0j9
  · exact n6480_0_0j10
private theorem n6481_0_0j0 : SpanFeatureComponent (atomOwner ⟨6481,by decide⟩) 130 (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) (⟨136900483,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6481_0_0v (by simp) n6481_0_0t0
private theorem n6481_0_0j1 : SpanFeatureComponent (atomOwner ⟨6481,by decide⟩) 130 (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) (⟨136900483,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6481_0_0v (by simp) n6481_0_0t1
private theorem n6481_0_0j2 : SpanFeatureComponent (atomOwner ⟨6481,by decide⟩) 130 (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) (⟨136900483,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6481_0_0v (by simp) n6481_0_0t2
private theorem n6481_0_0j3 : SpanFeatureComponent (atomOwner ⟨6481,by decide⟩) 130 (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) (⟨136900483,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6481_0_0v (by simp) n6481_0_0t3
private theorem n6481_0_0j5 : SpanFeatureComponent (atomOwner ⟨6481,by decide⟩) 130 (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) (⟨136900483,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6481_0_0v (by simp) n6481_0_0t5
private theorem n6481_0_0j6 : SpanFeatureComponent (atomOwner ⟨6481,by decide⟩) 130 (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) (⟨136900483,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6481_0_0v (fun _ => activeSpan130) n6481_0_0t6
private theorem n6481_0_0j7 : SpanFeatureComponent (atomOwner ⟨6481,by decide⟩) 130 (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) (⟨136900483,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6481_0_0v (by simp) n6481_0_0t7
private theorem n6481_0_0j8 : SpanFeatureComponent (atomOwner ⟨6481,by decide⟩) 130 (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) (⟨136900483,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6481_0_0v (by simp) n6481_0_0t8
private theorem n6481_0_0j9 : SpanFeatureComponent (atomOwner ⟨6481,by decide⟩) 130 (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) (⟨136900483,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6481_0_0v (by simp) n6481_0_0t9
private theorem n6481_0_0j4 : SpanFeatureComponent (atomOwner ⟨6481,by decide⟩) 130 (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) (⟨136900483,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6481_valid endpointValue6482_valid endpointPass6481_4
private theorem n6481_0_0j10 : SpanFeatureComponent (atomOwner ⟨6481,by decide⟩) 130 (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) (⟨136900483,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6481_valid endpointValue6482_valid endpointPass6481_10
theorem atomReplay6481 : Numerics.SpanFeatureBounds (atomOwner ⟨6481,by decide⟩) (atomSpan ⟨6481,by decide⟩) (atomLeft ⟨6481,by decide⟩) (atomRight ⟨6481,by decide⟩) := by
  have hs : atomSpan ⟨6481,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6481,by decide⟩ = (⟨29570064571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6481,by decide⟩ = (⟨136900483,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6481_0_0j0
  · exact n6481_0_0j1
  · exact n6481_0_0j2
  · exact n6481_0_0j3
  · exact n6481_0_0j4
  · exact n6481_0_0j5
  · exact n6481_0_0j6
  · exact n6481_0_0j7
  · exact n6481_0_0j8
  · exact n6481_0_0j9
  · exact n6481_0_0j10
private theorem n6482_0_0j0 : SpanFeatureComponent (atomOwner ⟨6482,by decide⟩) 130 (⟨136900483,209715200,by decide,by decide⟩ : ℚ) (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6482_0_0v (by simp) n6482_0_0t0
private theorem n6482_0_0j1 : SpanFeatureComponent (atomOwner ⟨6482,by decide⟩) 130 (⟨136900483,209715200,by decide,by decide⟩ : ℚ) (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6482_0_0v (by simp) n6482_0_0t1
private theorem n6482_0_0j2 : SpanFeatureComponent (atomOwner ⟨6482,by decide⟩) 130 (⟨136900483,209715200,by decide,by decide⟩ : ℚ) (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6482_0_0v (by simp) n6482_0_0t2
private theorem n6482_0_0j3 : SpanFeatureComponent (atomOwner ⟨6482,by decide⟩) 130 (⟨136900483,209715200,by decide,by decide⟩ : ℚ) (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6482_0_0v (by simp) n6482_0_0t3
private theorem n6482_0_0j5 : SpanFeatureComponent (atomOwner ⟨6482,by decide⟩) 130 (⟨136900483,209715200,by decide,by decide⟩ : ℚ) (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6482_0_0v (by simp) n6482_0_0t5
private theorem n6482_0_0j6 : SpanFeatureComponent (atomOwner ⟨6482,by decide⟩) 130 (⟨136900483,209715200,by decide,by decide⟩ : ℚ) (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6482_0_0v (fun _ => activeSpan130) n6482_0_0t6
private theorem n6482_0_0j7 : SpanFeatureComponent (atomOwner ⟨6482,by decide⟩) 130 (⟨136900483,209715200,by decide,by decide⟩ : ℚ) (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6482_0_0v (by simp) n6482_0_0t7
private theorem n6482_0_0j8 : SpanFeatureComponent (atomOwner ⟨6482,by decide⟩) 130 (⟨136900483,209715200,by decide,by decide⟩ : ℚ) (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6482_0_0v (by simp) n6482_0_0t8
private theorem n6482_0_0j9 : SpanFeatureComponent (atomOwner ⟨6482,by decide⟩) 130 (⟨136900483,209715200,by decide,by decide⟩ : ℚ) (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6482_0_0v (by simp) n6482_0_0t9
private theorem n6482_0_0j4 : SpanFeatureComponent (atomOwner ⟨6482,by decide⟩) 130 (⟨136900483,209715200,by decide,by decide⟩ : ℚ) (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6482_valid endpointValue6483_valid endpointPass6482_4
private theorem n6482_0_0j10 : SpanFeatureComponent (atomOwner ⟨6482,by decide⟩) 130 (⟨136900483,209715200,by decide,by decide⟩ : ℚ) (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6482_valid endpointValue6483_valid endpointPass6482_10
theorem atomReplay6482 : Numerics.SpanFeatureBounds (atomOwner ⟨6482,by decide⟩) (atomSpan ⟨6482,by decide⟩) (atomLeft ⟨6482,by decide⟩) (atomRight ⟨6482,by decide⟩) := by
  have hs : atomSpan ⟨6482,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6482,by decide⟩ = (⟨136900483,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6482,by decide⟩ = (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6482_0_0j0
  · exact n6482_0_0j1
  · exact n6482_0_0j2
  · exact n6482_0_0j3
  · exact n6482_0_0j4
  · exact n6482_0_0j5
  · exact n6482_0_0j6
  · exact n6482_0_0j7
  · exact n6482_0_0j8
  · exact n6482_0_0j9
  · exact n6482_0_0j10
private theorem n6483_0_0j0 : SpanFeatureComponent (atomOwner ⟨6483,by decide⟩) 130 (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) (⟨902447,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6483_0_0v (by simp) n6483_0_0t0
private theorem n6483_0_0j1 : SpanFeatureComponent (atomOwner ⟨6483,by decide⟩) 130 (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) (⟨902447,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6483_0_0v (by simp) n6483_0_0t1
private theorem n6483_0_0j2 : SpanFeatureComponent (atomOwner ⟨6483,by decide⟩) 130 (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) (⟨902447,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6483_0_0v (by simp) n6483_0_0t2
private theorem n6483_0_0j3 : SpanFeatureComponent (atomOwner ⟨6483,by decide⟩) 130 (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) (⟨902447,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6483_0_0v (by simp) n6483_0_0t3
private theorem n6483_0_0j5 : SpanFeatureComponent (atomOwner ⟨6483,by decide⟩) 130 (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) (⟨902447,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6483_0_0v (by simp) n6483_0_0t5
private theorem n6483_0_0j6 : SpanFeatureComponent (atomOwner ⟨6483,by decide⟩) 130 (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) (⟨902447,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6483_0_0v (fun _ => activeSpan130) n6483_0_0t6
private theorem n6483_0_0j7 : SpanFeatureComponent (atomOwner ⟨6483,by decide⟩) 130 (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) (⟨902447,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6483_0_0v (by simp) n6483_0_0t7
private theorem n6483_0_0j8 : SpanFeatureComponent (atomOwner ⟨6483,by decide⟩) 130 (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) (⟨902447,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6483_0_0v (by simp) n6483_0_0t8
private theorem n6483_0_0j9 : SpanFeatureComponent (atomOwner ⟨6483,by decide⟩) 130 (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) (⟨902447,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6483_0_0v (by simp) n6483_0_0t9
private theorem n6483_0_0j4 : SpanFeatureComponent (atomOwner ⟨6483,by decide⟩) 130 (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) (⟨902447,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6483_valid endpointValue6484_valid endpointPass6483_4
private theorem n6483_0_0j10 : SpanFeatureComponent (atomOwner ⟨6483,by decide⟩) 130 (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) (⟨902447,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6483_valid endpointValue6484_valid endpointPass6483_10
theorem atomReplay6483 : Numerics.SpanFeatureBounds (atomOwner ⟨6483,by decide⟩) (atomSpan ⟨6483,by decide⟩) (atomLeft ⟨6483,by decide⟩) (atomRight ⟨6483,by decide⟩) := by
  have hs : atomSpan ⟨6483,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6483,by decide⟩ = (⟨5914188781,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6483,by decide⟩ = (⟨902447,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6483_0_0j0
  · exact n6483_0_0j1
  · exact n6483_0_0j2
  · exact n6483_0_0j3
  · exact n6483_0_0j4
  · exact n6483_0_0j5
  · exact n6483_0_0j6
  · exact n6483_0_0j7
  · exact n6483_0_0j8
  · exact n6483_0_0j9
  · exact n6483_0_0j10
private theorem n6484_0_0j0 : SpanFeatureComponent (atomOwner ⟨6484,by decide⟩) 130 (⟨902447,1382400,by decide,by decide⟩ : ℚ) (⟨219050537,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6484_0_0v (by simp) n6484_0_0t0
private theorem n6484_0_0j1 : SpanFeatureComponent (atomOwner ⟨6484,by decide⟩) 130 (⟨902447,1382400,by decide,by decide⟩ : ℚ) (⟨219050537,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6484_0_0v (by simp) n6484_0_0t1
private theorem n6484_0_0j2 : SpanFeatureComponent (atomOwner ⟨6484,by decide⟩) 130 (⟨902447,1382400,by decide,by decide⟩ : ℚ) (⟨219050537,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6484_0_0v (by simp) n6484_0_0t2
private theorem n6484_0_0j3 : SpanFeatureComponent (atomOwner ⟨6484,by decide⟩) 130 (⟨902447,1382400,by decide,by decide⟩ : ℚ) (⟨219050537,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6484_0_0v (by simp) n6484_0_0t3
private theorem n6484_0_0j5 : SpanFeatureComponent (atomOwner ⟨6484,by decide⟩) 130 (⟨902447,1382400,by decide,by decide⟩ : ℚ) (⟨219050537,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6484_0_0v (by simp) n6484_0_0t5
private theorem n6484_0_0j6 : SpanFeatureComponent (atomOwner ⟨6484,by decide⟩) 130 (⟨902447,1382400,by decide,by decide⟩ : ℚ) (⟨219050537,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6484_0_0v (fun _ => activeSpan130) n6484_0_0t6
private theorem n6484_0_0j7 : SpanFeatureComponent (atomOwner ⟨6484,by decide⟩) 130 (⟨902447,1382400,by decide,by decide⟩ : ℚ) (⟨219050537,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6484_0_0v (by simp) n6484_0_0t7
private theorem n6484_0_0j8 : SpanFeatureComponent (atomOwner ⟨6484,by decide⟩) 130 (⟨902447,1382400,by decide,by decide⟩ : ℚ) (⟨219050537,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6484_0_0v (by simp) n6484_0_0t8
private theorem n6484_0_0j9 : SpanFeatureComponent (atomOwner ⟨6484,by decide⟩) 130 (⟨902447,1382400,by decide,by decide⟩ : ℚ) (⟨219050537,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6484_0_0v (by simp) n6484_0_0t9
private theorem n6484_0_0j4 : SpanFeatureComponent (atomOwner ⟨6484,by decide⟩) 130 (⟨902447,1382400,by decide,by decide⟩ : ℚ) (⟨219050537,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6484_valid endpointValue6485_valid endpointPass6484_4
private theorem n6484_0_0j10 : SpanFeatureComponent (atomOwner ⟨6484,by decide⟩) 130 (⟨902447,1382400,by decide,by decide⟩ : ℚ) (⟨219050537,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6484_valid endpointValue6485_valid endpointPass6484_10
theorem atomReplay6484 : Numerics.SpanFeatureBounds (atomOwner ⟨6484,by decide⟩) (atomSpan ⟨6484,by decide⟩) (atomLeft ⟨6484,by decide⟩) (atomRight ⟨6484,by decide⟩) := by
  have hs : atomSpan ⟨6484,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6484,by decide⟩ = (⟨902447,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6484,by decide⟩ = (⟨219050537,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6484_0_0j0
  · exact n6484_0_0j1
  · exact n6484_0_0j2
  · exact n6484_0_0j3
  · exact n6484_0_0j4
  · exact n6484_0_0j5
  · exact n6484_0_0j6
  · exact n6484_0_0j7
  · exact n6484_0_0j8
  · exact n6484_0_0j9
  · exact n6484_0_0j10
private theorem n6485_0_0j0 : SpanFeatureComponent (atomOwner ⟨6485,by decide⟩) 130 (⟨219050537,335544320,by decide,by decide⟩ : ℚ) (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6485_0_0v (by simp) n6485_0_0t0
private theorem n6485_0_0j1 : SpanFeatureComponent (atomOwner ⟨6485,by decide⟩) 130 (⟨219050537,335544320,by decide,by decide⟩ : ℚ) (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6485_0_0v (by simp) n6485_0_0t1
private theorem n6485_0_0j2 : SpanFeatureComponent (atomOwner ⟨6485,by decide⟩) 130 (⟨219050537,335544320,by decide,by decide⟩ : ℚ) (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6485_0_0v (by simp) n6485_0_0t2
private theorem n6485_0_0j3 : SpanFeatureComponent (atomOwner ⟨6485,by decide⟩) 130 (⟨219050537,335544320,by decide,by decide⟩ : ℚ) (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6485_0_0v (by simp) n6485_0_0t3
private theorem n6485_0_0j5 : SpanFeatureComponent (atomOwner ⟨6485,by decide⟩) 130 (⟨219050537,335544320,by decide,by decide⟩ : ℚ) (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6485_0_0v (by simp) n6485_0_0t5
private theorem n6485_0_0j6 : SpanFeatureComponent (atomOwner ⟨6485,by decide⟩) 130 (⟨219050537,335544320,by decide,by decide⟩ : ℚ) (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6485_0_0v (fun _ => activeSpan130) n6485_0_0t6
private theorem n6485_0_0j7 : SpanFeatureComponent (atomOwner ⟨6485,by decide⟩) 130 (⟨219050537,335544320,by decide,by decide⟩ : ℚ) (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6485_0_0v (by simp) n6485_0_0t7
private theorem n6485_0_0j8 : SpanFeatureComponent (atomOwner ⟨6485,by decide⟩) 130 (⟨219050537,335544320,by decide,by decide⟩ : ℚ) (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6485_0_0v (by simp) n6485_0_0t8
private theorem n6485_0_0j9 : SpanFeatureComponent (atomOwner ⟨6485,by decide⟩) 130 (⟨219050537,335544320,by decide,by decide⟩ : ℚ) (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6485_0_0v (by simp) n6485_0_0t9
private theorem n6485_0_0j4 : SpanFeatureComponent (atomOwner ⟨6485,by decide⟩) 130 (⟨219050537,335544320,by decide,by decide⟩ : ℚ) (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6485_valid endpointValue6486_valid endpointPass6485_4
private theorem n6485_0_0j10 : SpanFeatureComponent (atomOwner ⟨6485,by decide⟩) 130 (⟨219050537,335544320,by decide,by decide⟩ : ℚ) (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6485_valid endpointValue6486_valid endpointPass6485_10
theorem atomReplay6485 : Numerics.SpanFeatureBounds (atomOwner ⟨6485,by decide⟩) (atomSpan ⟨6485,by decide⟩) (atomLeft ⟨6485,by decide⟩) (atomRight ⟨6485,by decide⟩) := by
  have hs : atomSpan ⟨6485,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6485,by decide⟩ = (⟨219050537,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6485,by decide⟩ = (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6485_0_0j0
  · exact n6485_0_0j1
  · exact n6485_0_0j2
  · exact n6485_0_0j3
  · exact n6485_0_0j4
  · exact n6485_0_0j5
  · exact n6485_0_0j6
  · exact n6485_0_0j7
  · exact n6485_0_0j8
  · exact n6485_0_0j9
  · exact n6485_0_0j10
private theorem n6486_0_0j0 : SpanFeatureComponent (atomOwner ⟨6486,by decide⟩) 130 (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6486_0_0v (by simp) n6486_0_0t0
private theorem n6486_0_0j1 : SpanFeatureComponent (atomOwner ⟨6486,by decide⟩) 130 (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6486_0_0v (by simp) n6486_0_0t1
private theorem n6486_0_0j2 : SpanFeatureComponent (atomOwner ⟨6486,by decide⟩) 130 (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6486_0_0v (by simp) n6486_0_0t2
private theorem n6486_0_0j3 : SpanFeatureComponent (atomOwner ⟨6486,by decide⟩) 130 (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6486_0_0v (by simp) n6486_0_0t3
private theorem n6486_0_0j5 : SpanFeatureComponent (atomOwner ⟨6486,by decide⟩) 130 (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6486_0_0v (by simp) n6486_0_0t5
private theorem n6486_0_0j6 : SpanFeatureComponent (atomOwner ⟨6486,by decide⟩) 130 (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6486_0_0v (fun _ => activeSpan130) n6486_0_0t6
private theorem n6486_0_0j7 : SpanFeatureComponent (atomOwner ⟨6486,by decide⟩) 130 (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6486_0_0v (by simp) n6486_0_0t7
private theorem n6486_0_0j8 : SpanFeatureComponent (atomOwner ⟨6486,by decide⟩) 130 (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6486_0_0v (by simp) n6486_0_0t8
private theorem n6486_0_0j9 : SpanFeatureComponent (atomOwner ⟨6486,by decide⟩) 130 (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6486_0_0v (by simp) n6486_0_0t9
private theorem n6486_0_0j4 : SpanFeatureComponent (atomOwner ⟨6486,by decide⟩) 130 (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6486_valid endpointValue6487_valid endpointPass6486_4
private theorem n6486_0_0j10 : SpanFeatureComponent (atomOwner ⟨6486,by decide⟩) 130 (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6486_valid endpointValue6487_valid endpointPass6486_10
theorem atomReplay6486 : Numerics.SpanFeatureBounds (atomOwner ⟨6486,by decide⟩) (atomSpan ⟨6486,by decide⟩) (atomLeft ⟨6486,by decide⟩) (atomRight ⟨6486,by decide⟩) := by
  have hs : atomSpan ⟨6486,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6486,by decide⟩ = (⟨3696532687,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6486,by decide⟩ = (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6486_0_0j0
  · exact n6486_0_0j1
  · exact n6486_0_0j2
  · exact n6486_0_0j3
  · exact n6486_0_0j4
  · exact n6486_0_0j5
  · exact n6486_0_0j6
  · exact n6486_0_0j7
  · exact n6486_0_0j8
  · exact n6486_0_0j9
  · exact n6486_0_0j10
private theorem n6487_0_0j0 : SpanFeatureComponent (atomOwner ⟨6487,by decide⟩) 130 (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) (⟨3422817,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6487_0_0v (by simp) n6487_0_0t0
private theorem n6487_0_0j1 : SpanFeatureComponent (atomOwner ⟨6487,by decide⟩) 130 (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) (⟨3422817,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6487_0_0v (by simp) n6487_0_0t1
private theorem n6487_0_0j2 : SpanFeatureComponent (atomOwner ⟨6487,by decide⟩) 130 (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) (⟨3422817,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6487_0_0v (by simp) n6487_0_0t2
private theorem n6487_0_0j3 : SpanFeatureComponent (atomOwner ⟨6487,by decide⟩) 130 (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) (⟨3422817,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6487_0_0v (by simp) n6487_0_0t3
private theorem n6487_0_0j5 : SpanFeatureComponent (atomOwner ⟨6487,by decide⟩) 130 (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) (⟨3422817,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6487_0_0v (by simp) n6487_0_0t5
private theorem n6487_0_0j6 : SpanFeatureComponent (atomOwner ⟨6487,by decide⟩) 130 (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) (⟨3422817,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6487_0_0v (fun _ => activeSpan130) n6487_0_0t6
private theorem n6487_0_0j7 : SpanFeatureComponent (atomOwner ⟨6487,by decide⟩) 130 (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) (⟨3422817,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6487_0_0v (by simp) n6487_0_0t7
private theorem n6487_0_0j8 : SpanFeatureComponent (atomOwner ⟨6487,by decide⟩) 130 (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) (⟨3422817,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6487_0_0v (by simp) n6487_0_0t8
private theorem n6487_0_0j9 : SpanFeatureComponent (atomOwner ⟨6487,by decide⟩) 130 (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) (⟨3422817,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6487_0_0v (by simp) n6487_0_0t9
private theorem n6487_0_0j4 : SpanFeatureComponent (atomOwner ⟨6487,by decide⟩) 130 (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) (⟨3422817,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6487_valid endpointValue6488_valid endpointPass6487_4
private theorem n6487_0_0j10 : SpanFeatureComponent (atomOwner ⟨6487,by decide⟩) 130 (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) (⟨3422817,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6487_valid endpointValue6488_valid endpointPass6487_10
theorem atomReplay6487 : Numerics.SpanFeatureBounds (atomOwner ⟨6487,by decide⟩) (atomSpan ⟨6487,by decide⟩) (atomLeft ⟨6487,by decide⟩) (atomRight ⟨6487,by decide⟩) := by
  have hs : atomSpan ⟨6487,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6487,by decide⟩ = (⟨29572700293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6487,by decide⟩ = (⟨3422817,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6487_0_0j0
  · exact n6487_0_0j1
  · exact n6487_0_0j2
  · exact n6487_0_0j3
  · exact n6487_0_0j4
  · exact n6487_0_0j5
  · exact n6487_0_0j6
  · exact n6487_0_0j7
  · exact n6487_0_0j8
  · exact n6487_0_0j9
  · exact n6487_0_0j10
private theorem n6488_0_0j0 : SpanFeatureComponent (atomOwner ⟨6488,by decide⟩) 130 (⟨3422817,5242880,by decide,by decide⟩ : ℚ) (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6488_0_0v (by simp) n6488_0_0t0
private theorem n6488_0_0j1 : SpanFeatureComponent (atomOwner ⟨6488,by decide⟩) 130 (⟨3422817,5242880,by decide,by decide⟩ : ℚ) (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6488_0_0v (by simp) n6488_0_0t1
private theorem n6488_0_0j2 : SpanFeatureComponent (atomOwner ⟨6488,by decide⟩) 130 (⟨3422817,5242880,by decide,by decide⟩ : ℚ) (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6488_0_0v (by simp) n6488_0_0t2
private theorem n6488_0_0j3 : SpanFeatureComponent (atomOwner ⟨6488,by decide⟩) 130 (⟨3422817,5242880,by decide,by decide⟩ : ℚ) (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6488_0_0v (by simp) n6488_0_0t3
private theorem n6488_0_0j5 : SpanFeatureComponent (atomOwner ⟨6488,by decide⟩) 130 (⟨3422817,5242880,by decide,by decide⟩ : ℚ) (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6488_0_0v (by simp) n6488_0_0t5
private theorem n6488_0_0j6 : SpanFeatureComponent (atomOwner ⟨6488,by decide⟩) 130 (⟨3422817,5242880,by decide,by decide⟩ : ℚ) (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6488_0_0v (fun _ => activeSpan130) n6488_0_0t6
private theorem n6488_0_0j7 : SpanFeatureComponent (atomOwner ⟨6488,by decide⟩) 130 (⟨3422817,5242880,by decide,by decide⟩ : ℚ) (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6488_0_0v (by simp) n6488_0_0t7
private theorem n6488_0_0j8 : SpanFeatureComponent (atomOwner ⟨6488,by decide⟩) 130 (⟨3422817,5242880,by decide,by decide⟩ : ℚ) (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6488_0_0v (by simp) n6488_0_0t8
private theorem n6488_0_0j9 : SpanFeatureComponent (atomOwner ⟨6488,by decide⟩) 130 (⟨3422817,5242880,by decide,by decide⟩ : ℚ) (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6488_0_0v (by simp) n6488_0_0t9
private theorem n6488_0_0j4 : SpanFeatureComponent (atomOwner ⟨6488,by decide⟩) 130 (⟨3422817,5242880,by decide,by decide⟩ : ℚ) (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6488_valid endpointValue6489_valid endpointPass6488_4
private theorem n6488_0_0j10 : SpanFeatureComponent (atomOwner ⟨6488,by decide⟩) 130 (⟨3422817,5242880,by decide,by decide⟩ : ℚ) (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6488_valid endpointValue6489_valid endpointPass6488_10
theorem atomReplay6488 : Numerics.SpanFeatureBounds (atomOwner ⟨6488,by decide⟩) (atomSpan ⟨6488,by decide⟩) (atomLeft ⟨6488,by decide⟩) (atomRight ⟨6488,by decide⟩) := by
  have hs : atomSpan ⟨6488,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6488,by decide⟩ = (⟨3422817,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6488,by decide⟩ = (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6488_0_0j0
  · exact n6488_0_0j1
  · exact n6488_0_0j2
  · exact n6488_0_0j3
  · exact n6488_0_0j4
  · exact n6488_0_0j5
  · exact n6488_0_0j6
  · exact n6488_0_0j7
  · exact n6488_0_0j8
  · exact n6488_0_0j9
  · exact n6488_0_0j10
private theorem n6489_0_0j0 : SpanFeatureComponent (atomOwner ⟨6489,by decide⟩) 130 (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) (⟨147870077,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6489_0_0v (by simp) n6489_0_0t0
private theorem n6489_0_0j1 : SpanFeatureComponent (atomOwner ⟨6489,by decide⟩) 130 (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) (⟨147870077,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6489_0_0v (by simp) n6489_0_0t1
private theorem n6489_0_0j2 : SpanFeatureComponent (atomOwner ⟨6489,by decide⟩) 130 (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) (⟨147870077,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6489_0_0v (by simp) n6489_0_0t2
private theorem n6489_0_0j3 : SpanFeatureComponent (atomOwner ⟨6489,by decide⟩) 130 (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) (⟨147870077,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6489_0_0v (by simp) n6489_0_0t3
private theorem n6489_0_0j5 : SpanFeatureComponent (atomOwner ⟨6489,by decide⟩) 130 (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) (⟨147870077,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6489_0_0v (by simp) n6489_0_0t5
private theorem n6489_0_0j6 : SpanFeatureComponent (atomOwner ⟨6489,by decide⟩) 130 (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) (⟨147870077,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6489_0_0v (fun _ => activeSpan130) n6489_0_0t6
private theorem n6489_0_0j7 : SpanFeatureComponent (atomOwner ⟨6489,by decide⟩) 130 (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) (⟨147870077,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6489_0_0v (by simp) n6489_0_0t7
private theorem n6489_0_0j8 : SpanFeatureComponent (atomOwner ⟨6489,by decide⟩) 130 (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) (⟨147870077,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6489_0_0v (by simp) n6489_0_0t8
private theorem n6489_0_0j9 : SpanFeatureComponent (atomOwner ⟨6489,by decide⟩) 130 (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) (⟨147870077,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6489_0_0v (by simp) n6489_0_0t9
private theorem n6489_0_0j4 : SpanFeatureComponent (atomOwner ⟨6489,by decide⟩) 130 (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) (⟨147870077,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6489_valid endpointValue6490_valid endpointPass6489_4
private theorem n6489_0_0j10 : SpanFeatureComponent (atomOwner ⟨6489,by decide⟩) 130 (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) (⟨147870077,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6489_valid endpointValue6490_valid endpointPass6489_10
theorem atomReplay6489 : Numerics.SpanFeatureBounds (atomOwner ⟨6489,by decide⟩) (atomSpan ⟨6489,by decide⟩) (atomLeft ⟨6489,by decide⟩) (atomRight ⟨6489,by decide⟩) := by
  have hs : atomSpan ⟨6489,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6489,by decide⟩ = (⟨29573577251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6489,by decide⟩ = (⟨147870077,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6489_0_0j0
  · exact n6489_0_0j1
  · exact n6489_0_0j2
  · exact n6489_0_0j3
  · exact n6489_0_0j4
  · exact n6489_0_0j5
  · exact n6489_0_0j6
  · exact n6489_0_0j7
  · exact n6489_0_0j8
  · exact n6489_0_0j9
  · exact n6489_0_0j10
private theorem n6490_0_0j0 : SpanFeatureComponent (atomOwner ⟨6490,by decide⟩) 130 (⟨147870077,226492416,by decide,by decide⟩ : ℚ) (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6490_0_0v (by simp) n6490_0_0t0
private theorem n6490_0_0j1 : SpanFeatureComponent (atomOwner ⟨6490,by decide⟩) 130 (⟨147870077,226492416,by decide,by decide⟩ : ℚ) (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6490_0_0v (by simp) n6490_0_0t1
private theorem n6490_0_0j2 : SpanFeatureComponent (atomOwner ⟨6490,by decide⟩) 130 (⟨147870077,226492416,by decide,by decide⟩ : ℚ) (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6490_0_0v (by simp) n6490_0_0t2
private theorem n6490_0_0j3 : SpanFeatureComponent (atomOwner ⟨6490,by decide⟩) 130 (⟨147870077,226492416,by decide,by decide⟩ : ℚ) (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6490_0_0v (by simp) n6490_0_0t3
private theorem n6490_0_0j5 : SpanFeatureComponent (atomOwner ⟨6490,by decide⟩) 130 (⟨147870077,226492416,by decide,by decide⟩ : ℚ) (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6490_0_0v (by simp) n6490_0_0t5
private theorem n6490_0_0j6 : SpanFeatureComponent (atomOwner ⟨6490,by decide⟩) 130 (⟨147870077,226492416,by decide,by decide⟩ : ℚ) (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6490_0_0v (fun _ => activeSpan130) n6490_0_0t6
private theorem n6490_0_0j7 : SpanFeatureComponent (atomOwner ⟨6490,by decide⟩) 130 (⟨147870077,226492416,by decide,by decide⟩ : ℚ) (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6490_0_0v (by simp) n6490_0_0t7
private theorem n6490_0_0j8 : SpanFeatureComponent (atomOwner ⟨6490,by decide⟩) 130 (⟨147870077,226492416,by decide,by decide⟩ : ℚ) (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6490_0_0v (by simp) n6490_0_0t8
private theorem n6490_0_0j9 : SpanFeatureComponent (atomOwner ⟨6490,by decide⟩) 130 (⟨147870077,226492416,by decide,by decide⟩ : ℚ) (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6490_0_0v (by simp) n6490_0_0t9
private theorem n6490_0_0j4 : SpanFeatureComponent (atomOwner ⟨6490,by decide⟩) 130 (⟨147870077,226492416,by decide,by decide⟩ : ℚ) (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6490_valid endpointValue6491_valid endpointPass6490_4
private theorem n6490_0_0j10 : SpanFeatureComponent (atomOwner ⟨6490,by decide⟩) 130 (⟨147870077,226492416,by decide,by decide⟩ : ℚ) (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6490_valid endpointValue6491_valid endpointPass6490_10
theorem atomReplay6490 : Numerics.SpanFeatureBounds (atomOwner ⟨6490,by decide⟩) (atomSpan ⟨6490,by decide⟩) (atomLeft ⟨6490,by decide⟩) (atomRight ⟨6490,by decide⟩) := by
  have hs : atomSpan ⟨6490,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6490,by decide⟩ = (⟨147870077,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6490,by decide⟩ = (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6490_0_0j0
  · exact n6490_0_0j1
  · exact n6490_0_0j2
  · exact n6490_0_0j3
  · exact n6490_0_0j4
  · exact n6490_0_0j5
  · exact n6490_0_0j6
  · exact n6490_0_0j7
  · exact n6490_0_0j8
  · exact n6490_0_0j9
  · exact n6490_0_0j10
private theorem n6491_0_0j0 : SpanFeatureComponent (atomOwner ⟨6491,by decide⟩) 130 (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) (⟨57763459,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6491_0_0v (by simp) n6491_0_0t0
private theorem n6491_0_0j1 : SpanFeatureComponent (atomOwner ⟨6491,by decide⟩) 130 (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) (⟨57763459,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6491_0_0v (by simp) n6491_0_0t1
private theorem n6491_0_0j2 : SpanFeatureComponent (atomOwner ⟨6491,by decide⟩) 130 (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) (⟨57763459,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6491_0_0v (by simp) n6491_0_0t2
private theorem n6491_0_0j3 : SpanFeatureComponent (atomOwner ⟨6491,by decide⟩) 130 (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) (⟨57763459,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6491_0_0v (by simp) n6491_0_0t3
private theorem n6491_0_0j5 : SpanFeatureComponent (atomOwner ⟨6491,by decide⟩) 130 (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) (⟨57763459,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6491_0_0v (by simp) n6491_0_0t5
private theorem n6491_0_0j6 : SpanFeatureComponent (atomOwner ⟨6491,by decide⟩) 130 (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) (⟨57763459,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6491_0_0v (fun _ => activeSpan130) n6491_0_0t6
private theorem n6491_0_0j7 : SpanFeatureComponent (atomOwner ⟨6491,by decide⟩) 130 (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) (⟨57763459,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6491_0_0v (by simp) n6491_0_0t7
private theorem n6491_0_0j8 : SpanFeatureComponent (atomOwner ⟨6491,by decide⟩) 130 (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) (⟨57763459,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6491_0_0v (by simp) n6491_0_0t8
private theorem n6491_0_0j9 : SpanFeatureComponent (atomOwner ⟨6491,by decide⟩) 130 (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) (⟨57763459,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6491_0_0v (by simp) n6491_0_0t9
private theorem n6491_0_0j4 : SpanFeatureComponent (atomOwner ⟨6491,by decide⟩) 130 (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) (⟨57763459,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6491_valid endpointValue6492_valid endpointPass6491_4
private theorem n6491_0_0j10 : SpanFeatureComponent (atomOwner ⟨6491,by decide⟩) 130 (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) (⟨57763459,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6491_valid endpointValue6492_valid endpointPass6491_10
theorem atomReplay6491 : Numerics.SpanFeatureBounds (atomOwner ⟨6491,by decide⟩) (atomSpan ⟨6491,by decide⟩) (atomLeft ⟨6491,by decide⟩) (atomRight ⟨6491,by decide⟩) := by
  have hs : atomSpan ⟨6491,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6491,by decide⟩ = (⟨1095350123,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6491,by decide⟩ = (⟨57763459,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6491_0_0j0
  · exact n6491_0_0j1
  · exact n6491_0_0j2
  · exact n6491_0_0j3
  · exact n6491_0_0j4
  · exact n6491_0_0j5
  · exact n6491_0_0j6
  · exact n6491_0_0j7
  · exact n6491_0_0j8
  · exact n6491_0_0j9
  · exact n6491_0_0j10
private theorem n6492_0_0j0 : SpanFeatureComponent (atomOwner ⟨6492,by decide⟩) 130 (⟨57763459,88473600,by decide,by decide⟩ : ℚ) (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6492_0_0v (by simp) n6492_0_0t0
private theorem n6492_0_0j1 : SpanFeatureComponent (atomOwner ⟨6492,by decide⟩) 130 (⟨57763459,88473600,by decide,by decide⟩ : ℚ) (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6492_0_0v (by simp) n6492_0_0t1
private theorem n6492_0_0j2 : SpanFeatureComponent (atomOwner ⟨6492,by decide⟩) 130 (⟨57763459,88473600,by decide,by decide⟩ : ℚ) (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6492_0_0v (by simp) n6492_0_0t2
private theorem n6492_0_0j3 : SpanFeatureComponent (atomOwner ⟨6492,by decide⟩) 130 (⟨57763459,88473600,by decide,by decide⟩ : ℚ) (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6492_0_0v (by simp) n6492_0_0t3
private theorem n6492_0_0j5 : SpanFeatureComponent (atomOwner ⟨6492,by decide⟩) 130 (⟨57763459,88473600,by decide,by decide⟩ : ℚ) (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6492_0_0v (by simp) n6492_0_0t5
private theorem n6492_0_0j6 : SpanFeatureComponent (atomOwner ⟨6492,by decide⟩) 130 (⟨57763459,88473600,by decide,by decide⟩ : ℚ) (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6492_0_0v (fun _ => activeSpan130) n6492_0_0t6
private theorem n6492_0_0j7 : SpanFeatureComponent (atomOwner ⟨6492,by decide⟩) 130 (⟨57763459,88473600,by decide,by decide⟩ : ℚ) (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6492_0_0v (by simp) n6492_0_0t7
private theorem n6492_0_0j8 : SpanFeatureComponent (atomOwner ⟨6492,by decide⟩) 130 (⟨57763459,88473600,by decide,by decide⟩ : ℚ) (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6492_0_0v (by simp) n6492_0_0t8
private theorem n6492_0_0j9 : SpanFeatureComponent (atomOwner ⟨6492,by decide⟩) 130 (⟨57763459,88473600,by decide,by decide⟩ : ℚ) (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6492_0_0v (by simp) n6492_0_0t9
private theorem n6492_0_0j4 : SpanFeatureComponent (atomOwner ⟨6492,by decide⟩) 130 (⟨57763459,88473600,by decide,by decide⟩ : ℚ) (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6492_valid endpointValue6493_valid endpointPass6492_4
private theorem n6492_0_0j10 : SpanFeatureComponent (atomOwner ⟨6492,by decide⟩) 130 (⟨57763459,88473600,by decide,by decide⟩ : ℚ) (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6492_valid endpointValue6493_valid endpointPass6492_10
theorem atomReplay6492 : Numerics.SpanFeatureBounds (atomOwner ⟨6492,by decide⟩) (atomSpan ⟨6492,by decide⟩) (atomLeft ⟨6492,by decide⟩) (atomRight ⟨6492,by decide⟩) := by
  have hs : atomSpan ⟨6492,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6492,by decide⟩ = (⟨57763459,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6492,by decide⟩ = (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6492_0_0j0
  · exact n6492_0_0j1
  · exact n6492_0_0j2
  · exact n6492_0_0j3
  · exact n6492_0_0j4
  · exact n6492_0_0j5
  · exact n6492_0_0j6
  · exact n6492_0_0j7
  · exact n6492_0_0j8
  · exact n6492_0_0j9
  · exact n6492_0_0j10
private theorem n6493_0_0j0 : SpanFeatureComponent (atomOwner ⟨6493,by decide⟩) 130 (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) (⟨136924841,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6493_0_0v (by simp) n6493_0_0t0
private theorem n6493_0_0j1 : SpanFeatureComponent (atomOwner ⟨6493,by decide⟩) 130 (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) (⟨136924841,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6493_0_0v (by simp) n6493_0_0t1
private theorem n6493_0_0j2 : SpanFeatureComponent (atomOwner ⟨6493,by decide⟩) 130 (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) (⟨136924841,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6493_0_0v (by simp) n6493_0_0t2
private theorem n6493_0_0j3 : SpanFeatureComponent (atomOwner ⟨6493,by decide⟩) 130 (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) (⟨136924841,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6493_0_0v (by simp) n6493_0_0t3
private theorem n6493_0_0j5 : SpanFeatureComponent (atomOwner ⟨6493,by decide⟩) 130 (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) (⟨136924841,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6493_0_0v (by simp) n6493_0_0t5
private theorem n6493_0_0j6 : SpanFeatureComponent (atomOwner ⟨6493,by decide⟩) 130 (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) (⟨136924841,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6493_0_0v (fun _ => activeSpan130) n6493_0_0t6
private theorem n6493_0_0j7 : SpanFeatureComponent (atomOwner ⟨6493,by decide⟩) 130 (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) (⟨136924841,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6493_0_0v (by simp) n6493_0_0t7
private theorem n6493_0_0j8 : SpanFeatureComponent (atomOwner ⟨6493,by decide⟩) 130 (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) (⟨136924841,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6493_0_0v (by simp) n6493_0_0t8
private theorem n6493_0_0j9 : SpanFeatureComponent (atomOwner ⟨6493,by decide⟩) 130 (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) (⟨136924841,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6493_0_0v (by simp) n6493_0_0t9
private theorem n6493_0_0j4 : SpanFeatureComponent (atomOwner ⟨6493,by decide⟩) 130 (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) (⟨136924841,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6493_valid endpointValue6494_valid endpointPass6493_4
private theorem n6493_0_0j10 : SpanFeatureComponent (atomOwner ⟨6493,by decide⟩) 130 (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) (⟨136924841,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6493_valid endpointValue6494_valid endpointPass6493_10
theorem atomReplay6493 : Numerics.SpanFeatureBounds (atomOwner ⟨6493,by decide⟩) (atomSpan ⟨6493,by decide⟩) (atomLeft ⟨6493,by decide⟩) (atomRight ⟨6493,by decide⟩) := by
  have hs : atomSpan ⟨6493,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6493,by decide⟩ = (⟨5915065691,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6493,by decide⟩ = (⟨136924841,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6493_0_0j0
  · exact n6493_0_0j1
  · exact n6493_0_0j2
  · exact n6493_0_0j3
  · exact n6493_0_0j4
  · exact n6493_0_0j5
  · exact n6493_0_0j6
  · exact n6493_0_0j7
  · exact n6493_0_0j8
  · exact n6493_0_0j9
  · exact n6493_0_0j10
private theorem n6494_0_0j0 : SpanFeatureComponent (atomOwner ⟨6494,by decide⟩) 130 (⟨136924841,209715200,by decide,by decide⟩ : ℚ) (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6494_0_0v (by simp) n6494_0_0t0
private theorem n6494_0_0j1 : SpanFeatureComponent (atomOwner ⟨6494,by decide⟩) 130 (⟨136924841,209715200,by decide,by decide⟩ : ℚ) (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6494_0_0v (by simp) n6494_0_0t1
private theorem n6494_0_0j2 : SpanFeatureComponent (atomOwner ⟨6494,by decide⟩) 130 (⟨136924841,209715200,by decide,by decide⟩ : ℚ) (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6494_0_0v (by simp) n6494_0_0t2
private theorem n6494_0_0j3 : SpanFeatureComponent (atomOwner ⟨6494,by decide⟩) 130 (⟨136924841,209715200,by decide,by decide⟩ : ℚ) (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6494_0_0v (by simp) n6494_0_0t3
private theorem n6494_0_0j5 : SpanFeatureComponent (atomOwner ⟨6494,by decide⟩) 130 (⟨136924841,209715200,by decide,by decide⟩ : ℚ) (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6494_0_0v (by simp) n6494_0_0t5
private theorem n6494_0_0j6 : SpanFeatureComponent (atomOwner ⟨6494,by decide⟩) 130 (⟨136924841,209715200,by decide,by decide⟩ : ℚ) (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6494_0_0v (fun _ => activeSpan130) n6494_0_0t6
private theorem n6494_0_0j7 : SpanFeatureComponent (atomOwner ⟨6494,by decide⟩) 130 (⟨136924841,209715200,by decide,by decide⟩ : ℚ) (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6494_0_0v (by simp) n6494_0_0t7
private theorem n6494_0_0j8 : SpanFeatureComponent (atomOwner ⟨6494,by decide⟩) 130 (⟨136924841,209715200,by decide,by decide⟩ : ℚ) (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6494_0_0v (by simp) n6494_0_0t8
private theorem n6494_0_0j9 : SpanFeatureComponent (atomOwner ⟨6494,by decide⟩) 130 (⟨136924841,209715200,by decide,by decide⟩ : ℚ) (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6494_0_0v (by simp) n6494_0_0t9
private theorem n6494_0_0j4 : SpanFeatureComponent (atomOwner ⟨6494,by decide⟩) 130 (⟨136924841,209715200,by decide,by decide⟩ : ℚ) (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6494_valid endpointValue6495_valid endpointPass6494_4
private theorem n6494_0_0j10 : SpanFeatureComponent (atomOwner ⟨6494,by decide⟩) 130 (⟨136924841,209715200,by decide,by decide⟩ : ℚ) (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6494_valid endpointValue6495_valid endpointPass6494_10
theorem atomReplay6494 : Numerics.SpanFeatureBounds (atomOwner ⟨6494,by decide⟩) (atomSpan ⟨6494,by decide⟩) (atomLeft ⟨6494,by decide⟩) (atomRight ⟨6494,by decide⟩) := by
  have hs : atomSpan ⟨6494,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6494,by decide⟩ = (⟨136924841,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6494,by decide⟩ = (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6494_0_0j0
  · exact n6494_0_0j1
  · exact n6494_0_0j2
  · exact n6494_0_0j3
  · exact n6494_0_0j4
  · exact n6494_0_0j5
  · exact n6494_0_0j6
  · exact n6494_0_0j7
  · exact n6494_0_0j8
  · exact n6494_0_0j9
  · exact n6494_0_0j10
private theorem n6495_0_0j0 : SpanFeatureComponent (atomOwner ⟨6495,by decide⟩) 130 (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) (⟨462134989,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6495_0_0v (by simp) n6495_0_0t0
private theorem n6495_0_0j1 : SpanFeatureComponent (atomOwner ⟨6495,by decide⟩) 130 (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) (⟨462134989,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6495_0_0v (by simp) n6495_0_0t1
private theorem n6495_0_0j2 : SpanFeatureComponent (atomOwner ⟨6495,by decide⟩) 130 (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) (⟨462134989,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6495_0_0v (by simp) n6495_0_0t2
private theorem n6495_0_0j3 : SpanFeatureComponent (atomOwner ⟨6495,by decide⟩) 130 (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) (⟨462134989,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6495_0_0v (by simp) n6495_0_0t3
private theorem n6495_0_0j5 : SpanFeatureComponent (atomOwner ⟨6495,by decide⟩) 130 (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) (⟨462134989,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6495_0_0v (by simp) n6495_0_0t5
private theorem n6495_0_0j6 : SpanFeatureComponent (atomOwner ⟨6495,by decide⟩) 130 (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) (⟨462134989,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6495_0_0v (fun _ => activeSpan130) n6495_0_0t6
private theorem n6495_0_0j7 : SpanFeatureComponent (atomOwner ⟨6495,by decide⟩) 130 (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) (⟨462134989,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6495_0_0v (by simp) n6495_0_0t7
private theorem n6495_0_0j8 : SpanFeatureComponent (atomOwner ⟨6495,by decide⟩) 130 (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) (⟨462134989,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6495_0_0v (by simp) n6495_0_0t8
private theorem n6495_0_0j9 : SpanFeatureComponent (atomOwner ⟨6495,by decide⟩) 130 (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) (⟨462134989,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6495_0_0v (by simp) n6495_0_0t9
private theorem n6495_0_0j4 : SpanFeatureComponent (atomOwner ⟨6495,by decide⟩) 130 (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) (⟨462134989,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6495_valid endpointValue6496_valid endpointPass6495_4
private theorem n6495_0_0j10 : SpanFeatureComponent (atomOwner ⟨6495,by decide⟩) 130 (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) (⟨462134989,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6495_valid endpointValue6496_valid endpointPass6495_10
theorem atomReplay6495 : Numerics.SpanFeatureBounds (atomOwner ⟨6495,by decide⟩) (atomSpan ⟨6495,by decide⟩) (atomLeft ⟨6495,by decide⟩) (atomRight ⟨6495,by decide⟩) := by
  have hs : atomSpan ⟨6495,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6495,by decide⟩ = (⟨5915240521,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6495,by decide⟩ = (⟨462134989,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6495_0_0j0
  · exact n6495_0_0j1
  · exact n6495_0_0j2
  · exact n6495_0_0j3
  · exact n6495_0_0j4
  · exact n6495_0_0j5
  · exact n6495_0_0j6
  · exact n6495_0_0j7
  · exact n6495_0_0j8
  · exact n6495_0_0j9
  · exact n6495_0_0j10

theorem replayPart202 : CoversIndices AtomReplayed 6464 6496 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6464 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6464
  · intro h
    exact atomReplay6465
  · intro h
    exact atomReplay6466
  · intro h
    exact atomReplay6467
  · intro h
    exact atomReplay6468
  · intro h
    exact atomReplay6469
  · intro h
    exact atomReplay6470
  · intro h
    exact atomReplay6471
  · intro h
    exact atomReplay6472
  · intro h
    exact atomReplay6473
  · intro h
    exact atomReplay6474
  · intro h
    exact atomReplay6475
  · intro h
    exact atomReplay6476
  · intro h
    exact atomReplay6477
  · intro h
    exact atomReplay6478
  · intro h
    exact atomReplay6479
  · intro h
    exact atomReplay6480
  · intro h
    exact atomReplay6481
  · intro h
    exact atomReplay6482
  · intro h
    exact atomReplay6483
  · intro h
    exact atomReplay6484
  · intro h
    exact atomReplay6485
  · intro h
    exact atomReplay6486
  · intro h
    exact atomReplay6487
  · intro h
    exact atomReplay6488
  · intro h
    exact atomReplay6489
  · intro h
    exact atomReplay6490
  · intro h
    exact atomReplay6491
  · intro h
    exact atomReplay6492
  · intro h
    exact atomReplay6493
  · intro h
    exact atomReplay6494
  · intro h
    exact atomReplay6495
end Frankl.CertificateFeature
