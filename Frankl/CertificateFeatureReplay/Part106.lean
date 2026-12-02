import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part106
import Frankl.CertificateFeatureReplay.Part104
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3392_0_0j0 : SpanFeatureComponent (atomOwner ⟨3392,by decide⟩) 125 (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3392_0_0v (by simp) n3392_0_0t0
private theorem n3392_0_0j1 : SpanFeatureComponent (atomOwner ⟨3392,by decide⟩) 125 (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3392_0_0v (by simp) n3392_0_0t1
private theorem n3392_0_0j2 : SpanFeatureComponent (atomOwner ⟨3392,by decide⟩) 125 (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3392_0_0v (by simp) n3392_0_0t2
private theorem n3392_0_0j3 : SpanFeatureComponent (atomOwner ⟨3392,by decide⟩) 125 (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3392_0_0v (by simp) n3392_0_0t3
private theorem n3392_0_0j5 : SpanFeatureComponent (atomOwner ⟨3392,by decide⟩) 125 (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3392_0_0v (by simp) n3392_0_0t5
private theorem n3392_0_0j6 : SpanFeatureComponent (atomOwner ⟨3392,by decide⟩) 125 (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3392_0_0v (fun _ => activeSpan125) n3392_0_0t6
private theorem n3392_0_0j7 : SpanFeatureComponent (atomOwner ⟨3392,by decide⟩) 125 (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3392_0_0v (by simp) n3392_0_0t7
private theorem n3392_0_0j8 : SpanFeatureComponent (atomOwner ⟨3392,by decide⟩) 125 (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3392_0_0v (by simp) n3392_0_0t8
private theorem n3392_0_0j9 : SpanFeatureComponent (atomOwner ⟨3392,by decide⟩) 125 (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3392_0_0v (by simp) n3392_0_0t9
private theorem n3392_0_0j4 : SpanFeatureComponent (atomOwner ⟨3392,by decide⟩) 125 (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3392_valid endpointValue3393_valid endpointPass3392_4
private theorem n3392_0_0j10 : SpanFeatureComponent (atomOwner ⟨3392,by decide⟩) 125 (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3392_valid endpointValue3393_valid endpointPass3392_10
theorem atomReplay3392 : Numerics.SpanFeatureBounds (atomOwner ⟨3392,by decide⟩) (atomSpan ⟨3392,by decide⟩) (atomLeft ⟨3392,by decide⟩) (atomRight ⟨3392,by decide⟩) := by
  have hs : atomSpan ⟨3392,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3392,by decide⟩ = (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3392,by decide⟩ = (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3392_0_0j0
  · exact n3392_0_0j1
  · exact n3392_0_0j2
  · exact n3392_0_0j3
  · exact n3392_0_0j4
  · exact n3392_0_0j5
  · exact n3392_0_0j6
  · exact n3392_0_0j7
  · exact n3392_0_0j8
  · exact n3392_0_0j9
  · exact n3392_0_0j10
private theorem n3393_0_0j0 : SpanFeatureComponent (atomOwner ⟨3393,by decide⟩) 125 (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) (⟨210758647,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3393_0_0v (by simp) n3393_0_0t0
private theorem n3393_0_0j1 : SpanFeatureComponent (atomOwner ⟨3393,by decide⟩) 125 (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) (⟨210758647,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3393_0_0v (by simp) n3393_0_0t1
private theorem n3393_0_0j2 : SpanFeatureComponent (atomOwner ⟨3393,by decide⟩) 125 (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) (⟨210758647,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3393_0_0v (by simp) n3393_0_0t2
private theorem n3393_0_0j3 : SpanFeatureComponent (atomOwner ⟨3393,by decide⟩) 125 (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) (⟨210758647,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3393_0_0v (by simp) n3393_0_0t3
private theorem n3393_0_0j5 : SpanFeatureComponent (atomOwner ⟨3393,by decide⟩) 125 (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) (⟨210758647,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3393_0_0v (by simp) n3393_0_0t5
private theorem n3393_0_0j6 : SpanFeatureComponent (atomOwner ⟨3393,by decide⟩) 125 (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) (⟨210758647,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3393_0_0v (fun _ => activeSpan125) n3393_0_0t6
private theorem n3393_0_0j7 : SpanFeatureComponent (atomOwner ⟨3393,by decide⟩) 125 (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) (⟨210758647,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3393_0_0v (by simp) n3393_0_0t7
private theorem n3393_0_0j8 : SpanFeatureComponent (atomOwner ⟨3393,by decide⟩) 125 (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) (⟨210758647,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3393_0_0v (by simp) n3393_0_0t8
private theorem n3393_0_0j9 : SpanFeatureComponent (atomOwner ⟨3393,by decide⟩) 125 (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) (⟨210758647,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3393_0_0v (by simp) n3393_0_0t9
private theorem n3393_0_0j4 : SpanFeatureComponent (atomOwner ⟨3393,by decide⟩) 125 (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) (⟨210758647,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3393_valid endpointValue3394_valid endpointPass3393_4
private theorem n3393_0_0j10 : SpanFeatureComponent (atomOwner ⟨3393,by decide⟩) 125 (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) (⟨210758647,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3393_valid endpointValue3394_valid endpointPass3393_10
theorem atomReplay3393 : Numerics.SpanFeatureBounds (atomOwner ⟨3393,by decide⟩) (atomSpan ⟨3393,by decide⟩) (atomLeft ⟨3393,by decide⟩) (atomRight ⟨3393,by decide⟩) := by
  have hs : atomSpan ⟨3393,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3393,by decide⟩ = (⟨3556498337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3393,by decide⟩ = (⟨210758647,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3393_0_0j0
  · exact n3393_0_0j1
  · exact n3393_0_0j2
  · exact n3393_0_0j3
  · exact n3393_0_0j4
  · exact n3393_0_0j5
  · exact n3393_0_0j6
  · exact n3393_0_0j7
  · exact n3393_0_0j8
  · exact n3393_0_0j9
  · exact n3393_0_0j10
private theorem n3394_0_0j0 : SpanFeatureComponent (atomOwner ⟨3394,by decide⟩) 125 (⟨210758647,335544320,by decide,by decide⟩ : ℚ) (⟨108539,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3394_0_0v (by simp) n3394_0_0t0
private theorem n3394_0_0j1 : SpanFeatureComponent (atomOwner ⟨3394,by decide⟩) 125 (⟨210758647,335544320,by decide,by decide⟩ : ℚ) (⟨108539,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3394_0_0v (by simp) n3394_0_0t1
private theorem n3394_0_0j2 : SpanFeatureComponent (atomOwner ⟨3394,by decide⟩) 125 (⟨210758647,335544320,by decide,by decide⟩ : ℚ) (⟨108539,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3394_0_0v (by simp) n3394_0_0t2
private theorem n3394_0_0j3 : SpanFeatureComponent (atomOwner ⟨3394,by decide⟩) 125 (⟨210758647,335544320,by decide,by decide⟩ : ℚ) (⟨108539,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3394_0_0v (by simp) n3394_0_0t3
private theorem n3394_0_0j5 : SpanFeatureComponent (atomOwner ⟨3394,by decide⟩) 125 (⟨210758647,335544320,by decide,by decide⟩ : ℚ) (⟨108539,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3394_0_0v (by simp) n3394_0_0t5
private theorem n3394_0_0j6 : SpanFeatureComponent (atomOwner ⟨3394,by decide⟩) 125 (⟨210758647,335544320,by decide,by decide⟩ : ℚ) (⟨108539,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3394_0_0v (fun _ => activeSpan125) n3394_0_0t6
private theorem n3394_0_0j7 : SpanFeatureComponent (atomOwner ⟨3394,by decide⟩) 125 (⟨210758647,335544320,by decide,by decide⟩ : ℚ) (⟨108539,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3394_0_0v (by simp) n3394_0_0t7
private theorem n3394_0_0j8 : SpanFeatureComponent (atomOwner ⟨3394,by decide⟩) 125 (⟨210758647,335544320,by decide,by decide⟩ : ℚ) (⟨108539,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3394_0_0v (by simp) n3394_0_0t8
private theorem n3394_0_0j9 : SpanFeatureComponent (atomOwner ⟨3394,by decide⟩) 125 (⟨210758647,335544320,by decide,by decide⟩ : ℚ) (⟨108539,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3394_0_0v (by simp) n3394_0_0t9
private theorem n3394_0_0j4 : SpanFeatureComponent (atomOwner ⟨3394,by decide⟩) 125 (⟨210758647,335544320,by decide,by decide⟩ : ℚ) (⟨108539,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3394_valid endpointValue3395_valid endpointPass3394_4
private theorem n3394_0_0j10 : SpanFeatureComponent (atomOwner ⟨3394,by decide⟩) 125 (⟨210758647,335544320,by decide,by decide⟩ : ℚ) (⟨108539,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3394_valid endpointValue3395_valid endpointPass3394_10
theorem atomReplay3394 : Numerics.SpanFeatureBounds (atomOwner ⟨3394,by decide⟩) (atomSpan ⟨3394,by decide⟩) (atomLeft ⟨3394,by decide⟩) (atomRight ⟨3394,by decide⟩) := by
  have hs : atomSpan ⟨3394,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3394,by decide⟩ = (⟨210758647,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3394,by decide⟩ = (⟨108539,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3394_0_0j0
  · exact n3394_0_0j1
  · exact n3394_0_0j2
  · exact n3394_0_0j3
  · exact n3394_0_0j4
  · exact n3394_0_0j5
  · exact n3394_0_0j6
  · exact n3394_0_0j7
  · exact n3394_0_0j8
  · exact n3394_0_0j9
  · exact n3394_0_0j10
private theorem n3395_0_0j0 : SpanFeatureComponent (atomOwner ⟨3395,by decide⟩) 125 (⟨108539,172800,by decide,by decide⟩ : ℚ) (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3395_0_0v (by simp) n3395_0_0t0
private theorem n3395_0_0j1 : SpanFeatureComponent (atomOwner ⟨3395,by decide⟩) 125 (⟨108539,172800,by decide,by decide⟩ : ℚ) (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3395_0_0v (by simp) n3395_0_0t1
private theorem n3395_0_0j2 : SpanFeatureComponent (atomOwner ⟨3395,by decide⟩) 125 (⟨108539,172800,by decide,by decide⟩ : ℚ) (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3395_0_0v (by simp) n3395_0_0t2
private theorem n3395_0_0j3 : SpanFeatureComponent (atomOwner ⟨3395,by decide⟩) 125 (⟨108539,172800,by decide,by decide⟩ : ℚ) (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3395_0_0v (by simp) n3395_0_0t3
private theorem n3395_0_0j5 : SpanFeatureComponent (atomOwner ⟨3395,by decide⟩) 125 (⟨108539,172800,by decide,by decide⟩ : ℚ) (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3395_0_0v (by simp) n3395_0_0t5
private theorem n3395_0_0j6 : SpanFeatureComponent (atomOwner ⟨3395,by decide⟩) 125 (⟨108539,172800,by decide,by decide⟩ : ℚ) (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3395_0_0v (fun _ => activeSpan125) n3395_0_0t6
private theorem n3395_0_0j7 : SpanFeatureComponent (atomOwner ⟨3395,by decide⟩) 125 (⟨108539,172800,by decide,by decide⟩ : ℚ) (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3395_0_0v (by simp) n3395_0_0t7
private theorem n3395_0_0j8 : SpanFeatureComponent (atomOwner ⟨3395,by decide⟩) 125 (⟨108539,172800,by decide,by decide⟩ : ℚ) (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3395_0_0v (by simp) n3395_0_0t8
private theorem n3395_0_0j9 : SpanFeatureComponent (atomOwner ⟨3395,by decide⟩) 125 (⟨108539,172800,by decide,by decide⟩ : ℚ) (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3395_0_0v (by simp) n3395_0_0t9
private theorem n3395_0_0j4 : SpanFeatureComponent (atomOwner ⟨3395,by decide⟩) 125 (⟨108539,172800,by decide,by decide⟩ : ℚ) (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3395_valid endpointValue3396_valid endpointPass3395_4
private theorem n3395_0_0j10 : SpanFeatureComponent (atomOwner ⟨3395,by decide⟩) 125 (⟨108539,172800,by decide,by decide⟩ : ℚ) (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3395_valid endpointValue3396_valid endpointPass3395_10
theorem atomReplay3395 : Numerics.SpanFeatureBounds (atomOwner ⟨3395,by decide⟩) (atomSpan ⟨3395,by decide⟩) (atomLeft ⟨3395,by decide⟩) (atomRight ⟨3395,by decide⟩) := by
  have hs : atomSpan ⟨3395,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3395,by decide⟩ = (⟨108539,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3395,by decide⟩ = (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3395_0_0j0
  · exact n3395_0_0j1
  · exact n3395_0_0j2
  · exact n3395_0_0j3
  · exact n3395_0_0j4
  · exact n3395_0_0j5
  · exact n3395_0_0j6
  · exact n3395_0_0j7
  · exact n3395_0_0j8
  · exact n3395_0_0j9
  · exact n3395_0_0j10
private theorem n3396_0_0j0 : SpanFeatureComponent (atomOwner ⟨3396,by decide⟩) 125 (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) (⟨5269205,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3396_0_0v (by simp) n3396_0_0t0
private theorem n3396_0_0j1 : SpanFeatureComponent (atomOwner ⟨3396,by decide⟩) 125 (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) (⟨5269205,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3396_0_0v (by simp) n3396_0_0t1
private theorem n3396_0_0j2 : SpanFeatureComponent (atomOwner ⟨3396,by decide⟩) 125 (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) (⟨5269205,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3396_0_0v (by simp) n3396_0_0t2
private theorem n3396_0_0j3 : SpanFeatureComponent (atomOwner ⟨3396,by decide⟩) 125 (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) (⟨5269205,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3396_0_0v (by simp) n3396_0_0t3
private theorem n3396_0_0j5 : SpanFeatureComponent (atomOwner ⟨3396,by decide⟩) 125 (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) (⟨5269205,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3396_0_0v (by simp) n3396_0_0t5
private theorem n3396_0_0j6 : SpanFeatureComponent (atomOwner ⟨3396,by decide⟩) 125 (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) (⟨5269205,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3396_0_0v (fun _ => activeSpan125) n3396_0_0t6
private theorem n3396_0_0j7 : SpanFeatureComponent (atomOwner ⟨3396,by decide⟩) 125 (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) (⟨5269205,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3396_0_0v (by simp) n3396_0_0t7
private theorem n3396_0_0j8 : SpanFeatureComponent (atomOwner ⟨3396,by decide⟩) 125 (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) (⟨5269205,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3396_0_0v (by simp) n3396_0_0t8
private theorem n3396_0_0j9 : SpanFeatureComponent (atomOwner ⟨3396,by decide⟩) 125 (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) (⟨5269205,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3396_0_0v (by simp) n3396_0_0t9
private theorem n3396_0_0j4 : SpanFeatureComponent (atomOwner ⟨3396,by decide⟩) 125 (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) (⟨5269205,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3396_valid endpointValue3397_valid endpointPass3396_4
private theorem n3396_0_0j10 : SpanFeatureComponent (atomOwner ⟨3396,by decide⟩) 125 (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) (⟨5269205,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3396_valid endpointValue3397_valid endpointPass3396_10
theorem atomReplay3396 : Numerics.SpanFeatureBounds (atomOwner ⟨3396,by decide⟩) (atomSpan ⟨3396,by decide⟩) (atomLeft ⟨3396,by decide⟩) (atomRight ⟨3396,by decide⟩) := by
  have hs : atomSpan ⟨3396,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3396,by decide⟩ = (⟨28453277503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3396,by decide⟩ = (⟨5269205,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3396_0_0j0
  · exact n3396_0_0j1
  · exact n3396_0_0j2
  · exact n3396_0_0j3
  · exact n3396_0_0j4
  · exact n3396_0_0j5
  · exact n3396_0_0j6
  · exact n3396_0_0j7
  · exact n3396_0_0j8
  · exact n3396_0_0j9
  · exact n3396_0_0j10
private theorem n3397_0_0j0 : SpanFeatureComponent (atomOwner ⟨3397,by decide⟩) 125 (⟨5269205,8388608,by decide,by decide⟩ : ℚ) (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3397_0_0v (by simp) n3397_0_0t0
private theorem n3397_0_0j1 : SpanFeatureComponent (atomOwner ⟨3397,by decide⟩) 125 (⟨5269205,8388608,by decide,by decide⟩ : ℚ) (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3397_0_0v (by simp) n3397_0_0t1
private theorem n3397_0_0j2 : SpanFeatureComponent (atomOwner ⟨3397,by decide⟩) 125 (⟨5269205,8388608,by decide,by decide⟩ : ℚ) (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3397_0_0v (by simp) n3397_0_0t2
private theorem n3397_0_0j3 : SpanFeatureComponent (atomOwner ⟨3397,by decide⟩) 125 (⟨5269205,8388608,by decide,by decide⟩ : ℚ) (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3397_0_0v (by simp) n3397_0_0t3
private theorem n3397_0_0j5 : SpanFeatureComponent (atomOwner ⟨3397,by decide⟩) 125 (⟨5269205,8388608,by decide,by decide⟩ : ℚ) (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3397_0_0v (by simp) n3397_0_0t5
private theorem n3397_0_0j6 : SpanFeatureComponent (atomOwner ⟨3397,by decide⟩) 125 (⟨5269205,8388608,by decide,by decide⟩ : ℚ) (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3397_0_0v (fun _ => activeSpan125) n3397_0_0t6
private theorem n3397_0_0j7 : SpanFeatureComponent (atomOwner ⟨3397,by decide⟩) 125 (⟨5269205,8388608,by decide,by decide⟩ : ℚ) (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3397_0_0v (by simp) n3397_0_0t7
private theorem n3397_0_0j8 : SpanFeatureComponent (atomOwner ⟨3397,by decide⟩) 125 (⟨5269205,8388608,by decide,by decide⟩ : ℚ) (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3397_0_0v (by simp) n3397_0_0t8
private theorem n3397_0_0j9 : SpanFeatureComponent (atomOwner ⟨3397,by decide⟩) 125 (⟨5269205,8388608,by decide,by decide⟩ : ℚ) (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3397_0_0v (by simp) n3397_0_0t9
private theorem n3397_0_0j4 : SpanFeatureComponent (atomOwner ⟨3397,by decide⟩) 125 (⟨5269205,8388608,by decide,by decide⟩ : ℚ) (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3397_valid endpointValue3398_valid endpointPass3397_4
private theorem n3397_0_0j10 : SpanFeatureComponent (atomOwner ⟨3397,by decide⟩) 125 (⟨5269205,8388608,by decide,by decide⟩ : ℚ) (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3397_valid endpointValue3398_valid endpointPass3397_10
theorem atomReplay3397 : Numerics.SpanFeatureBounds (atomOwner ⟨3397,by decide⟩) (atomSpan ⟨3397,by decide⟩) (atomLeft ⟨3397,by decide⟩) (atomRight ⟨3397,by decide⟩) := by
  have hs : atomSpan ⟨3397,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3397,by decide⟩ = (⟨5269205,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3397,by decide⟩ = (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3397_0_0j0
  · exact n3397_0_0j1
  · exact n3397_0_0j2
  · exact n3397_0_0j3
  · exact n3397_0_0j4
  · exact n3397_0_0j5
  · exact n3397_0_0j6
  · exact n3397_0_0j7
  · exact n3397_0_0j8
  · exact n3397_0_0j9
  · exact n3397_0_0j10
private theorem n3398_0_0j0 : SpanFeatureComponent (atomOwner ⟨3398,by decide⟩) 125 (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) (⟨17784103,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3398_0_0v (by simp) n3398_0_0t0
private theorem n3398_0_0j1 : SpanFeatureComponent (atomOwner ⟨3398,by decide⟩) 125 (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) (⟨17784103,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3398_0_0v (by simp) n3398_0_0t1
private theorem n3398_0_0j2 : SpanFeatureComponent (atomOwner ⟨3398,by decide⟩) 125 (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) (⟨17784103,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3398_0_0v (by simp) n3398_0_0t2
private theorem n3398_0_0j3 : SpanFeatureComponent (atomOwner ⟨3398,by decide⟩) 125 (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) (⟨17784103,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3398_0_0v (by simp) n3398_0_0t3
private theorem n3398_0_0j5 : SpanFeatureComponent (atomOwner ⟨3398,by decide⟩) 125 (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) (⟨17784103,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3398_0_0v (by simp) n3398_0_0t5
private theorem n3398_0_0j6 : SpanFeatureComponent (atomOwner ⟨3398,by decide⟩) 125 (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) (⟨17784103,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3398_0_0v (fun _ => activeSpan125) n3398_0_0t6
private theorem n3398_0_0j7 : SpanFeatureComponent (atomOwner ⟨3398,by decide⟩) 125 (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) (⟨17784103,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3398_0_0v (by simp) n3398_0_0t7
private theorem n3398_0_0j8 : SpanFeatureComponent (atomOwner ⟨3398,by decide⟩) 125 (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) (⟨17784103,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3398_0_0v (by simp) n3398_0_0t8
private theorem n3398_0_0j9 : SpanFeatureComponent (atomOwner ⟨3398,by decide⟩) 125 (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) (⟨17784103,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3398_0_0v (by simp) n3398_0_0t9
private theorem n3398_0_0j4 : SpanFeatureComponent (atomOwner ⟨3398,by decide⟩) 125 (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) (⟨17784103,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3398_valid endpointValue3399_valid endpointPass3398_4
private theorem n3398_0_0j10 : SpanFeatureComponent (atomOwner ⟨3398,by decide⟩) 125 (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) (⟨17784103,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3398_valid endpointValue3399_valid endpointPass3398_10
theorem atomReplay3398 : Numerics.SpanFeatureBounds (atomOwner ⟨3398,by decide⟩) (atomSpan ⟨3398,by decide⟩) (atomLeft ⟨3398,by decide⟩) (atomRight ⟨3398,by decide⟩) := by
  have hs : atomSpan ⟨3398,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3398,by decide⟩ = (⟨28454136101,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3398,by decide⟩ = (⟨17784103,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3398_0_0j0
  · exact n3398_0_0j1
  · exact n3398_0_0j2
  · exact n3398_0_0j3
  · exact n3398_0_0j4
  · exact n3398_0_0j5
  · exact n3398_0_0j6
  · exact n3398_0_0j7
  · exact n3398_0_0j8
  · exact n3398_0_0j9
  · exact n3398_0_0j10
private theorem n3399_0_0j0 : SpanFeatureComponent (atomOwner ⟨3399,by decide⟩) 125 (⟨17784103,28311552,by decide,by decide⟩ : ℚ) (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3399_0_0v (by simp) n3399_0_0t0
private theorem n3399_0_0j1 : SpanFeatureComponent (atomOwner ⟨3399,by decide⟩) 125 (⟨17784103,28311552,by decide,by decide⟩ : ℚ) (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3399_0_0v (by simp) n3399_0_0t1
private theorem n3399_0_0j2 : SpanFeatureComponent (atomOwner ⟨3399,by decide⟩) 125 (⟨17784103,28311552,by decide,by decide⟩ : ℚ) (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3399_0_0v (by simp) n3399_0_0t2
private theorem n3399_0_0j3 : SpanFeatureComponent (atomOwner ⟨3399,by decide⟩) 125 (⟨17784103,28311552,by decide,by decide⟩ : ℚ) (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3399_0_0v (by simp) n3399_0_0t3
private theorem n3399_0_0j5 : SpanFeatureComponent (atomOwner ⟨3399,by decide⟩) 125 (⟨17784103,28311552,by decide,by decide⟩ : ℚ) (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3399_0_0v (by simp) n3399_0_0t5
private theorem n3399_0_0j6 : SpanFeatureComponent (atomOwner ⟨3399,by decide⟩) 125 (⟨17784103,28311552,by decide,by decide⟩ : ℚ) (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3399_0_0v (fun _ => activeSpan125) n3399_0_0t6
private theorem n3399_0_0j7 : SpanFeatureComponent (atomOwner ⟨3399,by decide⟩) 125 (⟨17784103,28311552,by decide,by decide⟩ : ℚ) (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3399_0_0v (by simp) n3399_0_0t7
private theorem n3399_0_0j8 : SpanFeatureComponent (atomOwner ⟨3399,by decide⟩) 125 (⟨17784103,28311552,by decide,by decide⟩ : ℚ) (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3399_0_0v (by simp) n3399_0_0t8
private theorem n3399_0_0j9 : SpanFeatureComponent (atomOwner ⟨3399,by decide⟩) 125 (⟨17784103,28311552,by decide,by decide⟩ : ℚ) (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3399_0_0v (by simp) n3399_0_0t9
private theorem n3399_0_0j4 : SpanFeatureComponent (atomOwner ⟨3399,by decide⟩) 125 (⟨17784103,28311552,by decide,by decide⟩ : ℚ) (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3399_valid endpointValue3400_valid endpointPass3399_4
private theorem n3399_0_0j10 : SpanFeatureComponent (atomOwner ⟨3399,by decide⟩) 125 (⟨17784103,28311552,by decide,by decide⟩ : ℚ) (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3399_valid endpointValue3400_valid endpointPass3399_10
theorem atomReplay3399 : Numerics.SpanFeatureBounds (atomOwner ⟨3399,by decide⟩) (atomSpan ⟨3399,by decide⟩) (atomLeft ⟨3399,by decide⟩) (atomRight ⟨3399,by decide⟩) := by
  have hs : atomSpan ⟨3399,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3399,by decide⟩ = (⟨17784103,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3399,by decide⟩ = (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3399_0_0j0
  · exact n3399_0_0j1
  · exact n3399_0_0j2
  · exact n3399_0_0j3
  · exact n3399_0_0j4
  · exact n3399_0_0j5
  · exact n3399_0_0j6
  · exact n3399_0_0j7
  · exact n3399_0_0j8
  · exact n3399_0_0j9
  · exact n3399_0_0j10
private theorem n3400_0_0j0 : SpanFeatureComponent (atomOwner ⟨3400,by decide⟩) 125 (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3400_0_0v (by simp) n3400_0_0t0
private theorem n3400_0_0j1 : SpanFeatureComponent (atomOwner ⟨3400,by decide⟩) 125 (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3400_0_0v (by simp) n3400_0_0t1
private theorem n3400_0_0j2 : SpanFeatureComponent (atomOwner ⟨3400,by decide⟩) 125 (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3400_0_0v (by simp) n3400_0_0t2
private theorem n3400_0_0j3 : SpanFeatureComponent (atomOwner ⟨3400,by decide⟩) 125 (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3400_0_0v (by simp) n3400_0_0t3
private theorem n3400_0_0j5 : SpanFeatureComponent (atomOwner ⟨3400,by decide⟩) 125 (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3400_0_0v (by simp) n3400_0_0t5
private theorem n3400_0_0j6 : SpanFeatureComponent (atomOwner ⟨3400,by decide⟩) 125 (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3400_0_0v (fun _ => activeSpan125) n3400_0_0t6
private theorem n3400_0_0j7 : SpanFeatureComponent (atomOwner ⟨3400,by decide⟩) 125 (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3400_0_0v (by simp) n3400_0_0t7
private theorem n3400_0_0j8 : SpanFeatureComponent (atomOwner ⟨3400,by decide⟩) 125 (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3400_0_0v (by simp) n3400_0_0t8
private theorem n3400_0_0j9 : SpanFeatureComponent (atomOwner ⟨3400,by decide⟩) 125 (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3400_0_0v (by simp) n3400_0_0t9
private theorem n3400_0_0j4 : SpanFeatureComponent (atomOwner ⟨3400,by decide⟩) 125 (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3400_valid endpointValue3401_valid endpointPass3400_4
private theorem n3400_0_0j10 : SpanFeatureComponent (atomOwner ⟨3400,by decide⟩) 125 (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3400_valid endpointValue3401_valid endpointPass3400_10
theorem atomReplay3400 : Numerics.SpanFeatureBounds (atomOwner ⟨3400,by decide⟩) (atomSpan ⟨3400,by decide⟩) (atomLeft ⟨3400,by decide⟩) (atomRight ⟨3400,by decide⟩) := by
  have hs : atomSpan ⟨3400,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3400,by decide⟩ = (⟨1053888633,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3400,by decide⟩ = (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3400_0_0j0
  · exact n3400_0_0j1
  · exact n3400_0_0j2
  · exact n3400_0_0j3
  · exact n3400_0_0j4
  · exact n3400_0_0j5
  · exact n3400_0_0j6
  · exact n3400_0_0j7
  · exact n3400_0_0j8
  · exact n3400_0_0j9
  · exact n3400_0_0j10
private theorem n3401_0_0j0 : SpanFeatureComponent (atomOwner ⟨3401,by decide⟩) 125 (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3401_0_0v (by simp) n3401_0_0t0
private theorem n3401_0_0j1 : SpanFeatureComponent (atomOwner ⟨3401,by decide⟩) 125 (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3401_0_0v (by simp) n3401_0_0t1
private theorem n3401_0_0j2 : SpanFeatureComponent (atomOwner ⟨3401,by decide⟩) 125 (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3401_0_0v (by simp) n3401_0_0t2
private theorem n3401_0_0j3 : SpanFeatureComponent (atomOwner ⟨3401,by decide⟩) 125 (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3401_0_0v (by simp) n3401_0_0t3
private theorem n3401_0_0j5 : SpanFeatureComponent (atomOwner ⟨3401,by decide⟩) 125 (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3401_0_0v (by simp) n3401_0_0t5
private theorem n3401_0_0j6 : SpanFeatureComponent (atomOwner ⟨3401,by decide⟩) 125 (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3401_0_0v (fun _ => activeSpan125) n3401_0_0t6
private theorem n3401_0_0j7 : SpanFeatureComponent (atomOwner ⟨3401,by decide⟩) 125 (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3401_0_0v (by simp) n3401_0_0t7
private theorem n3401_0_0j8 : SpanFeatureComponent (atomOwner ⟨3401,by decide⟩) 125 (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3401_0_0v (by simp) n3401_0_0t8
private theorem n3401_0_0j9 : SpanFeatureComponent (atomOwner ⟨3401,by decide⟩) 125 (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3401_0_0v (by simp) n3401_0_0t9
private theorem n3401_0_0j4 : SpanFeatureComponent (atomOwner ⟨3401,by decide⟩) 125 (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3401_valid endpointValue3402_valid endpointPass3401_4
private theorem n3401_0_0j10 : SpanFeatureComponent (atomOwner ⟨3401,by decide⟩) 125 (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3401_valid endpointValue3402_valid endpointPass3401_10
theorem atomReplay3401 : Numerics.SpanFeatureBounds (atomOwner ⟨3401,by decide⟩) (atomSpan ⟨3401,by decide⟩) (atomLeft ⟨3401,by decide⟩) (atomRight ⟨3401,by decide⟩) := by
  have hs : atomSpan ⟨3401,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3401,by decide⟩ = (⟨3556927621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3401,by decide⟩ = (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3401_0_0j0
  · exact n3401_0_0j1
  · exact n3401_0_0j2
  · exact n3401_0_0j3
  · exact n3401_0_0j4
  · exact n3401_0_0j5
  · exact n3401_0_0j6
  · exact n3401_0_0j7
  · exact n3401_0_0j8
  · exact n3401_0_0j9
  · exact n3401_0_0j10
private theorem n3402_0_0j0 : SpanFeatureComponent (atomOwner ⟨3402,by decide⟩) 125 (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) (⟨2058469,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3402_0_0v (by simp) n3402_0_0t0
private theorem n3402_0_0j1 : SpanFeatureComponent (atomOwner ⟨3402,by decide⟩) 125 (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) (⟨2058469,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3402_0_0v (by simp) n3402_0_0t1
private theorem n3402_0_0j2 : SpanFeatureComponent (atomOwner ⟨3402,by decide⟩) 125 (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) (⟨2058469,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3402_0_0v (by simp) n3402_0_0t2
private theorem n3402_0_0j3 : SpanFeatureComponent (atomOwner ⟨3402,by decide⟩) 125 (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) (⟨2058469,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3402_0_0v (by simp) n3402_0_0t3
private theorem n3402_0_0j5 : SpanFeatureComponent (atomOwner ⟨3402,by decide⟩) 125 (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) (⟨2058469,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3402_0_0v (by simp) n3402_0_0t5
private theorem n3402_0_0j6 : SpanFeatureComponent (atomOwner ⟨3402,by decide⟩) 125 (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) (⟨2058469,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3402_0_0v (fun _ => activeSpan125) n3402_0_0t6
private theorem n3402_0_0j7 : SpanFeatureComponent (atomOwner ⟨3402,by decide⟩) 125 (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) (⟨2058469,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3402_0_0v (by simp) n3402_0_0t7
private theorem n3402_0_0j8 : SpanFeatureComponent (atomOwner ⟨3402,by decide⟩) 125 (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) (⟨2058469,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3402_0_0v (by simp) n3402_0_0t8
private theorem n3402_0_0j9 : SpanFeatureComponent (atomOwner ⟨3402,by decide⟩) 125 (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) (⟨2058469,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3402_0_0v (by simp) n3402_0_0t9
private theorem n3402_0_0j4 : SpanFeatureComponent (atomOwner ⟨3402,by decide⟩) 125 (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) (⟨2058469,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3402_valid endpointValue3403_valid endpointPass3402_4
private theorem n3402_0_0j10 : SpanFeatureComponent (atomOwner ⟨3402,by decide⟩) 125 (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) (⟨2058469,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3402_valid endpointValue3403_valid endpointPass3402_10
theorem atomReplay3402 : Numerics.SpanFeatureBounds (atomOwner ⟨3402,by decide⟩) (atomSpan ⟨3402,by decide⟩) (atomLeft ⟨3402,by decide⟩) (atomRight ⟨3402,by decide⟩) := by
  have hs : atomSpan ⟨3402,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3402,by decide⟩ = (⟨1138233937,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3402,by decide⟩ = (⟨2058469,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3402_0_0j0
  · exact n3402_0_0j1
  · exact n3402_0_0j2
  · exact n3402_0_0j3
  · exact n3402_0_0j4
  · exact n3402_0_0j5
  · exact n3402_0_0j6
  · exact n3402_0_0j7
  · exact n3402_0_0j8
  · exact n3402_0_0j9
  · exact n3402_0_0j10
private theorem n3403_0_0j0 : SpanFeatureComponent (atomOwner ⟨3403,by decide⟩) 125 (⟨2058469,3276800,by decide,by decide⟩ : ℚ) (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3403_0_0v (by simp) n3403_0_0t0
private theorem n3403_0_0j1 : SpanFeatureComponent (atomOwner ⟨3403,by decide⟩) 125 (⟨2058469,3276800,by decide,by decide⟩ : ℚ) (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3403_0_0v (by simp) n3403_0_0t1
private theorem n3403_0_0j2 : SpanFeatureComponent (atomOwner ⟨3403,by decide⟩) 125 (⟨2058469,3276800,by decide,by decide⟩ : ℚ) (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3403_0_0v (by simp) n3403_0_0t2
private theorem n3403_0_0j3 : SpanFeatureComponent (atomOwner ⟨3403,by decide⟩) 125 (⟨2058469,3276800,by decide,by decide⟩ : ℚ) (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3403_0_0v (by simp) n3403_0_0t3
private theorem n3403_0_0j5 : SpanFeatureComponent (atomOwner ⟨3403,by decide⟩) 125 (⟨2058469,3276800,by decide,by decide⟩ : ℚ) (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3403_0_0v (by simp) n3403_0_0t5
private theorem n3403_0_0j6 : SpanFeatureComponent (atomOwner ⟨3403,by decide⟩) 125 (⟨2058469,3276800,by decide,by decide⟩ : ℚ) (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3403_0_0v (fun _ => activeSpan125) n3403_0_0t6
private theorem n3403_0_0j7 : SpanFeatureComponent (atomOwner ⟨3403,by decide⟩) 125 (⟨2058469,3276800,by decide,by decide⟩ : ℚ) (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3403_0_0v (by simp) n3403_0_0t7
private theorem n3403_0_0j8 : SpanFeatureComponent (atomOwner ⟨3403,by decide⟩) 125 (⟨2058469,3276800,by decide,by decide⟩ : ℚ) (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3403_0_0v (by simp) n3403_0_0t8
private theorem n3403_0_0j9 : SpanFeatureComponent (atomOwner ⟨3403,by decide⟩) 125 (⟨2058469,3276800,by decide,by decide⟩ : ℚ) (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3403_0_0v (by simp) n3403_0_0t9
private theorem n3403_0_0j4 : SpanFeatureComponent (atomOwner ⟨3403,by decide⟩) 125 (⟨2058469,3276800,by decide,by decide⟩ : ℚ) (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3403_valid endpointValue3404_valid endpointPass3403_4
private theorem n3403_0_0j10 : SpanFeatureComponent (atomOwner ⟨3403,by decide⟩) 125 (⟨2058469,3276800,by decide,by decide⟩ : ℚ) (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3403_valid endpointValue3404_valid endpointPass3403_10
theorem atomReplay3403 : Numerics.SpanFeatureBounds (atomOwner ⟨3403,by decide⟩) (atomSpan ⟨3403,by decide⟩) (atomLeft ⟨3403,by decide⟩) (atomRight ⟨3403,by decide⟩) := by
  have hs : atomSpan ⟨3403,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3403,by decide⟩ = (⟨2058469,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3403,by decide⟩ = (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3403_0_0j0
  · exact n3403_0_0j1
  · exact n3403_0_0j2
  · exact n3403_0_0j3
  · exact n3403_0_0j4
  · exact n3403_0_0j5
  · exact n3403_0_0j6
  · exact n3403_0_0j7
  · exact n3403_0_0j8
  · exact n3403_0_0j9
  · exact n3403_0_0j10
private theorem n3404_0_0j0 : SpanFeatureComponent (atomOwner ⟨3404,by decide⟩) 125 (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3404_0_0v (by simp) n3404_0_0t0
private theorem n3404_0_0j1 : SpanFeatureComponent (atomOwner ⟨3404,by decide⟩) 125 (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3404_0_0v (by simp) n3404_0_0t1
private theorem n3404_0_0j2 : SpanFeatureComponent (atomOwner ⟨3404,by decide⟩) 125 (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3404_0_0v (by simp) n3404_0_0t2
private theorem n3404_0_0j3 : SpanFeatureComponent (atomOwner ⟨3404,by decide⟩) 125 (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3404_0_0v (by simp) n3404_0_0t3
private theorem n3404_0_0j5 : SpanFeatureComponent (atomOwner ⟨3404,by decide⟩) 125 (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3404_0_0v (by simp) n3404_0_0t5
private theorem n3404_0_0j6 : SpanFeatureComponent (atomOwner ⟨3404,by decide⟩) 125 (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3404_0_0v (fun _ => activeSpan125) n3404_0_0t6
private theorem n3404_0_0j7 : SpanFeatureComponent (atomOwner ⟨3404,by decide⟩) 125 (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3404_0_0v (by simp) n3404_0_0t7
private theorem n3404_0_0j8 : SpanFeatureComponent (atomOwner ⟨3404,by decide⟩) 125 (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3404_0_0v (by simp) n3404_0_0t8
private theorem n3404_0_0j9 : SpanFeatureComponent (atomOwner ⟨3404,by decide⟩) 125 (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3404_0_0v (by simp) n3404_0_0t9
private theorem n3404_0_0j4 : SpanFeatureComponent (atomOwner ⟨3404,by decide⟩) 125 (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3404_valid endpointValue3405_valid endpointPass3404_4
private theorem n3404_0_0j10 : SpanFeatureComponent (atomOwner ⟨3404,by decide⟩) 125 (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3404_valid endpointValue3405_valid endpointPass3404_10
theorem atomReplay3404 : Numerics.SpanFeatureBounds (atomOwner ⟨3404,by decide⟩) (atomSpan ⟨3404,by decide⟩) (atomLeft ⟨3404,by decide⟩) (atomRight ⟨3404,by decide⟩) := by
  have hs : atomSpan ⟨3404,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3404,by decide⟩ = (⟨5691340411,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3404,by decide⟩ = (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3404_0_0j0
  · exact n3404_0_0j1
  · exact n3404_0_0j2
  · exact n3404_0_0j3
  · exact n3404_0_0j4
  · exact n3404_0_0j5
  · exact n3404_0_0j6
  · exact n3404_0_0j7
  · exact n3404_0_0j8
  · exact n3404_0_0j9
  · exact n3404_0_0j10
private theorem n3405_0_0j0 : SpanFeatureComponent (atomOwner ⟨3405,by decide⟩) 125 (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3405_0_0v (by simp) n3405_0_0t0
private theorem n3405_0_0j1 : SpanFeatureComponent (atomOwner ⟨3405,by decide⟩) 125 (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3405_0_0v (by simp) n3405_0_0t1
private theorem n3405_0_0j2 : SpanFeatureComponent (atomOwner ⟨3405,by decide⟩) 125 (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3405_0_0v (by simp) n3405_0_0t2
private theorem n3405_0_0j3 : SpanFeatureComponent (atomOwner ⟨3405,by decide⟩) 125 (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3405_0_0v (by simp) n3405_0_0t3
private theorem n3405_0_0j5 : SpanFeatureComponent (atomOwner ⟨3405,by decide⟩) 125 (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3405_0_0v (by simp) n3405_0_0t5
private theorem n3405_0_0j6 : SpanFeatureComponent (atomOwner ⟨3405,by decide⟩) 125 (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3405_0_0v (fun _ => activeSpan125) n3405_0_0t6
private theorem n3405_0_0j7 : SpanFeatureComponent (atomOwner ⟨3405,by decide⟩) 125 (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3405_0_0v (by simp) n3405_0_0t7
private theorem n3405_0_0j8 : SpanFeatureComponent (atomOwner ⟨3405,by decide⟩) 125 (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3405_0_0v (by simp) n3405_0_0t8
private theorem n3405_0_0j9 : SpanFeatureComponent (atomOwner ⟨3405,by decide⟩) 125 (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3405_0_0v (by simp) n3405_0_0t9
private theorem n3405_0_0j4 : SpanFeatureComponent (atomOwner ⟨3405,by decide⟩) 125 (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3405_valid endpointValue3406_valid endpointPass3405_4
private theorem n3405_0_0j10 : SpanFeatureComponent (atomOwner ⟨3405,by decide⟩) 125 (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3405_valid endpointValue3406_valid endpointPass3405_10
theorem atomReplay3405 : Numerics.SpanFeatureBounds (atomOwner ⟨3405,by decide⟩) (atomSpan ⟨3405,by decide⟩) (atomLeft ⟨3405,by decide⟩) (atomRight ⟨3405,by decide⟩) := by
  have hs : atomSpan ⟨3405,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3405,by decide⟩ = (⟨3557141027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3405,by decide⟩ = (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3405_0_0j0
  · exact n3405_0_0j1
  · exact n3405_0_0j2
  · exact n3405_0_0j3
  · exact n3405_0_0j4
  · exact n3405_0_0j5
  · exact n3405_0_0j6
  · exact n3405_0_0j7
  · exact n3405_0_0j8
  · exact n3405_0_0j9
  · exact n3405_0_0j10
private theorem n3406_0_0j0 : SpanFeatureComponent (atomOwner ⟨3406,by decide⟩) 125 (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) (⟨17786237,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3406_0_0v (by simp) n3406_0_0t0
private theorem n3406_0_0j1 : SpanFeatureComponent (atomOwner ⟨3406,by decide⟩) 125 (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) (⟨17786237,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3406_0_0v (by simp) n3406_0_0t1
private theorem n3406_0_0j2 : SpanFeatureComponent (atomOwner ⟨3406,by decide⟩) 125 (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) (⟨17786237,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3406_0_0v (by simp) n3406_0_0t2
private theorem n3406_0_0j3 : SpanFeatureComponent (atomOwner ⟨3406,by decide⟩) 125 (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) (⟨17786237,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3406_0_0v (by simp) n3406_0_0t3
private theorem n3406_0_0j5 : SpanFeatureComponent (atomOwner ⟨3406,by decide⟩) 125 (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) (⟨17786237,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3406_0_0v (by simp) n3406_0_0t5
private theorem n3406_0_0j6 : SpanFeatureComponent (atomOwner ⟨3406,by decide⟩) 125 (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) (⟨17786237,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3406_0_0v (fun _ => activeSpan125) n3406_0_0t6
private theorem n3406_0_0j7 : SpanFeatureComponent (atomOwner ⟨3406,by decide⟩) 125 (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) (⟨17786237,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3406_0_0v (by simp) n3406_0_0t7
private theorem n3406_0_0j8 : SpanFeatureComponent (atomOwner ⟨3406,by decide⟩) 125 (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) (⟨17786237,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3406_0_0v (by simp) n3406_0_0t8
private theorem n3406_0_0j9 : SpanFeatureComponent (atomOwner ⟨3406,by decide⟩) 125 (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) (⟨17786237,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3406_0_0v (by simp) n3406_0_0t9
private theorem n3406_0_0j4 : SpanFeatureComponent (atomOwner ⟨3406,by decide⟩) 125 (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) (⟨17786237,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3406_valid endpointValue3407_valid endpointPass3406_4
private theorem n3406_0_0j10 : SpanFeatureComponent (atomOwner ⟨3406,by decide⟩) 125 (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) (⟨17786237,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3406_valid endpointValue3407_valid endpointPass3406_10
theorem atomReplay3406 : Numerics.SpanFeatureBounds (atomOwner ⟨3406,by decide⟩) (atomSpan ⟨3406,by decide⟩) (atomLeft ⟨3406,by decide⟩) (atomRight ⟨3406,by decide⟩) := by
  have hs : atomSpan ⟨3406,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3406,by decide⟩ = (⟨1053983479,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3406,by decide⟩ = (⟨17786237,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3406_0_0j0
  · exact n3406_0_0j1
  · exact n3406_0_0j2
  · exact n3406_0_0j3
  · exact n3406_0_0j4
  · exact n3406_0_0j5
  · exact n3406_0_0j6
  · exact n3406_0_0j7
  · exact n3406_0_0j8
  · exact n3406_0_0j9
  · exact n3406_0_0j10
private theorem n3407_0_0j0 : SpanFeatureComponent (atomOwner ⟨3407,by decide⟩) 125 (⟨17786237,28311552,by decide,by decide⟩ : ℚ) (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3407_0_0v (by simp) n3407_0_0t0
private theorem n3407_0_0j1 : SpanFeatureComponent (atomOwner ⟨3407,by decide⟩) 125 (⟨17786237,28311552,by decide,by decide⟩ : ℚ) (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3407_0_0v (by simp) n3407_0_0t1
private theorem n3407_0_0j2 : SpanFeatureComponent (atomOwner ⟨3407,by decide⟩) 125 (⟨17786237,28311552,by decide,by decide⟩ : ℚ) (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3407_0_0v (by simp) n3407_0_0t2
private theorem n3407_0_0j3 : SpanFeatureComponent (atomOwner ⟨3407,by decide⟩) 125 (⟨17786237,28311552,by decide,by decide⟩ : ℚ) (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3407_0_0v (by simp) n3407_0_0t3
private theorem n3407_0_0j5 : SpanFeatureComponent (atomOwner ⟨3407,by decide⟩) 125 (⟨17786237,28311552,by decide,by decide⟩ : ℚ) (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3407_0_0v (by simp) n3407_0_0t5
private theorem n3407_0_0j6 : SpanFeatureComponent (atomOwner ⟨3407,by decide⟩) 125 (⟨17786237,28311552,by decide,by decide⟩ : ℚ) (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3407_0_0v (fun _ => activeSpan125) n3407_0_0t6
private theorem n3407_0_0j7 : SpanFeatureComponent (atomOwner ⟨3407,by decide⟩) 125 (⟨17786237,28311552,by decide,by decide⟩ : ℚ) (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3407_0_0v (by simp) n3407_0_0t7
private theorem n3407_0_0j8 : SpanFeatureComponent (atomOwner ⟨3407,by decide⟩) 125 (⟨17786237,28311552,by decide,by decide⟩ : ℚ) (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3407_0_0v (by simp) n3407_0_0t8
private theorem n3407_0_0j9 : SpanFeatureComponent (atomOwner ⟨3407,by decide⟩) 125 (⟨17786237,28311552,by decide,by decide⟩ : ℚ) (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3407_0_0v (by simp) n3407_0_0t9
private theorem n3407_0_0j4 : SpanFeatureComponent (atomOwner ⟨3407,by decide⟩) 125 (⟨17786237,28311552,by decide,by decide⟩ : ℚ) (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3407_valid endpointValue3408_valid endpointPass3407_4
private theorem n3407_0_0j10 : SpanFeatureComponent (atomOwner ⟨3407,by decide⟩) 125 (⟨17786237,28311552,by decide,by decide⟩ : ℚ) (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3407_valid endpointValue3408_valid endpointPass3407_10
theorem atomReplay3407 : Numerics.SpanFeatureBounds (atomOwner ⟨3407,by decide⟩) (atomSpan ⟨3407,by decide⟩) (atomLeft ⟨3407,by decide⟩) (atomRight ⟨3407,by decide⟩) := by
  have hs : atomSpan ⟨3407,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3407,by decide⟩ = (⟨17786237,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3407,by decide⟩ = (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3407_0_0j0
  · exact n3407_0_0j1
  · exact n3407_0_0j2
  · exact n3407_0_0j3
  · exact n3407_0_0j4
  · exact n3407_0_0j5
  · exact n3407_0_0j6
  · exact n3407_0_0j7
  · exact n3407_0_0j8
  · exact n3407_0_0j9
  · exact n3407_0_0j10
private theorem n3408_0_0j0 : SpanFeatureComponent (atomOwner ⟨3408,by decide⟩) 125 (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) (⟨26350767,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3408_0_0v (by simp) n3408_0_0t0
private theorem n3408_0_0j1 : SpanFeatureComponent (atomOwner ⟨3408,by decide⟩) 125 (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) (⟨26350767,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3408_0_0v (by simp) n3408_0_0t1
private theorem n3408_0_0j2 : SpanFeatureComponent (atomOwner ⟨3408,by decide⟩) 125 (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) (⟨26350767,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3408_0_0v (by simp) n3408_0_0t2
private theorem n3408_0_0j3 : SpanFeatureComponent (atomOwner ⟨3408,by decide⟩) 125 (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) (⟨26350767,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3408_0_0v (by simp) n3408_0_0t3
private theorem n3408_0_0j5 : SpanFeatureComponent (atomOwner ⟨3408,by decide⟩) 125 (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) (⟨26350767,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3408_0_0v (by simp) n3408_0_0t5
private theorem n3408_0_0j6 : SpanFeatureComponent (atomOwner ⟨3408,by decide⟩) 125 (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) (⟨26350767,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3408_0_0v (fun _ => activeSpan125) n3408_0_0t6
private theorem n3408_0_0j7 : SpanFeatureComponent (atomOwner ⟨3408,by decide⟩) 125 (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) (⟨26350767,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3408_0_0v (by simp) n3408_0_0t7
private theorem n3408_0_0j8 : SpanFeatureComponent (atomOwner ⟨3408,by decide⟩) 125 (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) (⟨26350767,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3408_0_0v (by simp) n3408_0_0t8
private theorem n3408_0_0j9 : SpanFeatureComponent (atomOwner ⟨3408,by decide⟩) 125 (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) (⟨26350767,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3408_0_0v (by simp) n3408_0_0t9
private theorem n3408_0_0j4 : SpanFeatureComponent (atomOwner ⟨3408,by decide⟩) 125 (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) (⟨26350767,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3408_valid endpointValue3409_valid endpointPass3408_4
private theorem n3408_0_0j10 : SpanFeatureComponent (atomOwner ⟨3408,by decide⟩) 125 (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) (⟨26350767,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3408_valid endpointValue3409_valid endpointPass3408_10
theorem atomReplay3408 : Numerics.SpanFeatureBounds (atomOwner ⟨3408,by decide⟩) (atomSpan ⟨3408,by decide⟩) (atomLeft ⟨3408,by decide⟩) (atomRight ⟨3408,by decide⟩) := by
  have hs : atomSpan ⟨3408,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3408,by decide⟩ = (⟨28458404011,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3408,by decide⟩ = (⟨26350767,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3408_0_0j0
  · exact n3408_0_0j1
  · exact n3408_0_0j2
  · exact n3408_0_0j3
  · exact n3408_0_0j4
  · exact n3408_0_0j5
  · exact n3408_0_0j6
  · exact n3408_0_0j7
  · exact n3408_0_0j8
  · exact n3408_0_0j9
  · exact n3408_0_0j10
private theorem n3409_0_0j0 : SpanFeatureComponent (atomOwner ⟨3409,by decide⟩) 125 (⟨26350767,41943040,by decide,by decide⟩ : ℚ) (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3409_0_0v (by simp) n3409_0_0t0
private theorem n3409_0_0j1 : SpanFeatureComponent (atomOwner ⟨3409,by decide⟩) 125 (⟨26350767,41943040,by decide,by decide⟩ : ℚ) (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3409_0_0v (by simp) n3409_0_0t1
private theorem n3409_0_0j2 : SpanFeatureComponent (atomOwner ⟨3409,by decide⟩) 125 (⟨26350767,41943040,by decide,by decide⟩ : ℚ) (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3409_0_0v (by simp) n3409_0_0t2
private theorem n3409_0_0j3 : SpanFeatureComponent (atomOwner ⟨3409,by decide⟩) 125 (⟨26350767,41943040,by decide,by decide⟩ : ℚ) (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3409_0_0v (by simp) n3409_0_0t3
private theorem n3409_0_0j5 : SpanFeatureComponent (atomOwner ⟨3409,by decide⟩) 125 (⟨26350767,41943040,by decide,by decide⟩ : ℚ) (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3409_0_0v (by simp) n3409_0_0t5
private theorem n3409_0_0j6 : SpanFeatureComponent (atomOwner ⟨3409,by decide⟩) 125 (⟨26350767,41943040,by decide,by decide⟩ : ℚ) (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3409_0_0v (fun _ => activeSpan125) n3409_0_0t6
private theorem n3409_0_0j7 : SpanFeatureComponent (atomOwner ⟨3409,by decide⟩) 125 (⟨26350767,41943040,by decide,by decide⟩ : ℚ) (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3409_0_0v (by simp) n3409_0_0t7
private theorem n3409_0_0j8 : SpanFeatureComponent (atomOwner ⟨3409,by decide⟩) 125 (⟨26350767,41943040,by decide,by decide⟩ : ℚ) (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3409_0_0v (by simp) n3409_0_0t8
private theorem n3409_0_0j9 : SpanFeatureComponent (atomOwner ⟨3409,by decide⟩) 125 (⟨26350767,41943040,by decide,by decide⟩ : ℚ) (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3409_0_0v (by simp) n3409_0_0t9
private theorem n3409_0_0j4 : SpanFeatureComponent (atomOwner ⟨3409,by decide⟩) 125 (⟨26350767,41943040,by decide,by decide⟩ : ℚ) (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3409_valid endpointValue3410_valid endpointPass3409_4
private theorem n3409_0_0j10 : SpanFeatureComponent (atomOwner ⟨3409,by decide⟩) 125 (⟨26350767,41943040,by decide,by decide⟩ : ℚ) (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3409_valid endpointValue3410_valid endpointPass3409_10
theorem atomReplay3409 : Numerics.SpanFeatureBounds (atomOwner ⟨3409,by decide⟩) (atomSpan ⟨3409,by decide⟩) (atomLeft ⟨3409,by decide⟩) (atomRight ⟨3409,by decide⟩) := by
  have hs : atomSpan ⟨3409,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3409,by decide⟩ = (⟨26350767,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3409,by decide⟩ = (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3409_0_0j0
  · exact n3409_0_0j1
  · exact n3409_0_0j2
  · exact n3409_0_0j3
  · exact n3409_0_0j4
  · exact n3409_0_0j5
  · exact n3409_0_0j6
  · exact n3409_0_0j7
  · exact n3409_0_0j8
  · exact n3409_0_0j9
  · exact n3409_0_0j10
private theorem n3410_0_0j0 : SpanFeatureComponent (atomOwner ⟨3410,by decide⟩) 125 (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) (⟨6948163,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3410_0_0v (by simp) n3410_0_0t0
private theorem n3410_0_0j1 : SpanFeatureComponent (atomOwner ⟨3410,by decide⟩) 125 (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) (⟨6948163,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3410_0_0v (by simp) n3410_0_0t1
private theorem n3410_0_0j2 : SpanFeatureComponent (atomOwner ⟨3410,by decide⟩) 125 (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) (⟨6948163,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3410_0_0v (by simp) n3410_0_0t2
private theorem n3410_0_0j3 : SpanFeatureComponent (atomOwner ⟨3410,by decide⟩) 125 (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) (⟨6948163,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3410_0_0v (by simp) n3410_0_0t3
private theorem n3410_0_0j5 : SpanFeatureComponent (atomOwner ⟨3410,by decide⟩) 125 (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) (⟨6948163,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3410_0_0v (by simp) n3410_0_0t5
private theorem n3410_0_0j6 : SpanFeatureComponent (atomOwner ⟨3410,by decide⟩) 125 (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) (⟨6948163,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3410_0_0v (fun _ => activeSpan125) n3410_0_0t6
private theorem n3410_0_0j7 : SpanFeatureComponent (atomOwner ⟨3410,by decide⟩) 125 (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) (⟨6948163,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3410_0_0v (by simp) n3410_0_0t7
private theorem n3410_0_0j8 : SpanFeatureComponent (atomOwner ⟨3410,by decide⟩) 125 (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) (⟨6948163,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3410_0_0v (by simp) n3410_0_0t8
private theorem n3410_0_0j9 : SpanFeatureComponent (atomOwner ⟨3410,by decide⟩) 125 (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) (⟨6948163,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3410_0_0v (by simp) n3410_0_0t9
private theorem n3410_0_0j4 : SpanFeatureComponent (atomOwner ⟨3410,by decide⟩) 125 (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) (⟨6948163,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3410_valid endpointValue3411_valid endpointPass3410_4
private theorem n3410_0_0j10 : SpanFeatureComponent (atomOwner ⟨3410,by decide⟩) 125 (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) (⟨6948163,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3410_valid endpointValue3411_valid endpointPass3410_10
theorem atomReplay3410 : Numerics.SpanFeatureBounds (atomOwner ⟨3410,by decide⟩) (atomSpan ⟨3410,by decide⟩) (atomLeft ⟨3410,by decide⟩) (atomRight ⟨3410,by decide⟩) := by
  have hs : atomSpan ⟨3410,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3410,by decide⟩ = (⟨28459252241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3410,by decide⟩ = (⟨6948163,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3410_0_0j0
  · exact n3410_0_0j1
  · exact n3410_0_0j2
  · exact n3410_0_0j3
  · exact n3410_0_0j4
  · exact n3410_0_0j5
  · exact n3410_0_0j6
  · exact n3410_0_0j7
  · exact n3410_0_0j8
  · exact n3410_0_0j9
  · exact n3410_0_0j10
private theorem n3411_0_0j0 : SpanFeatureComponent (atomOwner ⟨3411,by decide⟩) 125 (⟨6948163,11059200,by decide,by decide⟩ : ℚ) (⟨42163109,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3411_0_0v (by simp) n3411_0_0t0
private theorem n3411_0_0j1 : SpanFeatureComponent (atomOwner ⟨3411,by decide⟩) 125 (⟨6948163,11059200,by decide,by decide⟩ : ℚ) (⟨42163109,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3411_0_0v (by simp) n3411_0_0t1
private theorem n3411_0_0j2 : SpanFeatureComponent (atomOwner ⟨3411,by decide⟩) 125 (⟨6948163,11059200,by decide,by decide⟩ : ℚ) (⟨42163109,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3411_0_0v (by simp) n3411_0_0t2
private theorem n3411_0_0j3 : SpanFeatureComponent (atomOwner ⟨3411,by decide⟩) 125 (⟨6948163,11059200,by decide,by decide⟩ : ℚ) (⟨42163109,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3411_0_0v (by simp) n3411_0_0t3
private theorem n3411_0_0j5 : SpanFeatureComponent (atomOwner ⟨3411,by decide⟩) 125 (⟨6948163,11059200,by decide,by decide⟩ : ℚ) (⟨42163109,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3411_0_0v (by simp) n3411_0_0t5
private theorem n3411_0_0j6 : SpanFeatureComponent (atomOwner ⟨3411,by decide⟩) 125 (⟨6948163,11059200,by decide,by decide⟩ : ℚ) (⟨42163109,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3411_0_0v (fun _ => activeSpan125) n3411_0_0t6
private theorem n3411_0_0j7 : SpanFeatureComponent (atomOwner ⟨3411,by decide⟩) 125 (⟨6948163,11059200,by decide,by decide⟩ : ℚ) (⟨42163109,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3411_0_0v (by simp) n3411_0_0t7
private theorem n3411_0_0j8 : SpanFeatureComponent (atomOwner ⟨3411,by decide⟩) 125 (⟨6948163,11059200,by decide,by decide⟩ : ℚ) (⟨42163109,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3411_0_0v (by simp) n3411_0_0t8
private theorem n3411_0_0j9 : SpanFeatureComponent (atomOwner ⟨3411,by decide⟩) 125 (⟨6948163,11059200,by decide,by decide⟩ : ℚ) (⟨42163109,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3411_0_0v (by simp) n3411_0_0t9
private theorem n3411_0_0j4 : SpanFeatureComponent (atomOwner ⟨3411,by decide⟩) 125 (⟨6948163,11059200,by decide,by decide⟩ : ℚ) (⟨42163109,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3411_valid endpointValue3412_valid endpointPass3411_4
private theorem n3411_0_0j10 : SpanFeatureComponent (atomOwner ⟨3411,by decide⟩) 125 (⟨6948163,11059200,by decide,by decide⟩ : ℚ) (⟨42163109,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3411_valid endpointValue3412_valid endpointPass3411_10
theorem atomReplay3411 : Numerics.SpanFeatureBounds (atomOwner ⟨3411,by decide⟩) (atomSpan ⟨3411,by decide⟩) (atomLeft ⟨3411,by decide⟩) (atomRight ⟨3411,by decide⟩) := by
  have hs : atomSpan ⟨3411,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3411,by decide⟩ = (⟨6948163,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3411,by decide⟩ = (⟨42163109,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3411_0_0j0
  · exact n3411_0_0j1
  · exact n3411_0_0j2
  · exact n3411_0_0j3
  · exact n3411_0_0j4
  · exact n3411_0_0j5
  · exact n3411_0_0j6
  · exact n3411_0_0j7
  · exact n3411_0_0j8
  · exact n3411_0_0j9
  · exact n3411_0_0j10
private theorem n3412_0_0j0 : SpanFeatureComponent (atomOwner ⟨3412,by decide⟩) 125 (⟨42163109,67108864,by decide,by decide⟩ : ℚ) (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3412_0_0v (by simp) n3412_0_0t0
private theorem n3412_0_0j1 : SpanFeatureComponent (atomOwner ⟨3412,by decide⟩) 125 (⟨42163109,67108864,by decide,by decide⟩ : ℚ) (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3412_0_0v (by simp) n3412_0_0t1
private theorem n3412_0_0j2 : SpanFeatureComponent (atomOwner ⟨3412,by decide⟩) 125 (⟨42163109,67108864,by decide,by decide⟩ : ℚ) (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3412_0_0v (by simp) n3412_0_0t2
private theorem n3412_0_0j3 : SpanFeatureComponent (atomOwner ⟨3412,by decide⟩) 125 (⟨42163109,67108864,by decide,by decide⟩ : ℚ) (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3412_0_0v (by simp) n3412_0_0t3
private theorem n3412_0_0j5 : SpanFeatureComponent (atomOwner ⟨3412,by decide⟩) 125 (⟨42163109,67108864,by decide,by decide⟩ : ℚ) (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3412_0_0v (by simp) n3412_0_0t5
private theorem n3412_0_0j6 : SpanFeatureComponent (atomOwner ⟨3412,by decide⟩) 125 (⟨42163109,67108864,by decide,by decide⟩ : ℚ) (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3412_0_0v (fun _ => activeSpan125) n3412_0_0t6
private theorem n3412_0_0j7 : SpanFeatureComponent (atomOwner ⟨3412,by decide⟩) 125 (⟨42163109,67108864,by decide,by decide⟩ : ℚ) (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3412_0_0v (by simp) n3412_0_0t7
private theorem n3412_0_0j8 : SpanFeatureComponent (atomOwner ⟨3412,by decide⟩) 125 (⟨42163109,67108864,by decide,by decide⟩ : ℚ) (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3412_0_0v (by simp) n3412_0_0t8
private theorem n3412_0_0j9 : SpanFeatureComponent (atomOwner ⟨3412,by decide⟩) 125 (⟨42163109,67108864,by decide,by decide⟩ : ℚ) (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3412_0_0v (by simp) n3412_0_0t9
private theorem n3412_0_0j4 : SpanFeatureComponent (atomOwner ⟨3412,by decide⟩) 125 (⟨42163109,67108864,by decide,by decide⟩ : ℚ) (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3412_valid endpointValue3413_valid endpointPass3412_4
private theorem n3412_0_0j10 : SpanFeatureComponent (atomOwner ⟨3412,by decide⟩) 125 (⟨42163109,67108864,by decide,by decide⟩ : ℚ) (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3412_valid endpointValue3413_valid endpointPass3412_10
theorem atomReplay3412 : Numerics.SpanFeatureBounds (atomOwner ⟨3412,by decide⟩) (atomSpan ⟨3412,by decide⟩) (atomLeft ⟨3412,by decide⟩) (atomRight ⟨3412,by decide⟩) := by
  have hs : atomSpan ⟨3412,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3412,by decide⟩ = (⟨42163109,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3412,by decide⟩ = (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3412_0_0j0
  · exact n3412_0_0j1
  · exact n3412_0_0j2
  · exact n3412_0_0j3
  · exact n3412_0_0j4
  · exact n3412_0_0j5
  · exact n3412_0_0j6
  · exact n3412_0_0j7
  · exact n3412_0_0j8
  · exact n3412_0_0j9
  · exact n3412_0_0j10
private theorem n3413_0_0j0 : SpanFeatureComponent (atomOwner ⟨3413,by decide⟩) 125 (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3413_0_0v (by simp) n3413_0_0t0
private theorem n3413_0_0j1 : SpanFeatureComponent (atomOwner ⟨3413,by decide⟩) 125 (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3413_0_0v (by simp) n3413_0_0t1
private theorem n3413_0_0j2 : SpanFeatureComponent (atomOwner ⟨3413,by decide⟩) 125 (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3413_0_0v (by simp) n3413_0_0t2
private theorem n3413_0_0j3 : SpanFeatureComponent (atomOwner ⟨3413,by decide⟩) 125 (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3413_0_0v (by simp) n3413_0_0t3
private theorem n3413_0_0j5 : SpanFeatureComponent (atomOwner ⟨3413,by decide⟩) 125 (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3413_0_0v (by simp) n3413_0_0t5
private theorem n3413_0_0j6 : SpanFeatureComponent (atomOwner ⟨3413,by decide⟩) 125 (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3413_0_0v (fun _ => activeSpan125) n3413_0_0t6
private theorem n3413_0_0j7 : SpanFeatureComponent (atomOwner ⟨3413,by decide⟩) 125 (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3413_0_0v (by simp) n3413_0_0t7
private theorem n3413_0_0j8 : SpanFeatureComponent (atomOwner ⟨3413,by decide⟩) 125 (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3413_0_0v (by simp) n3413_0_0t8
private theorem n3413_0_0j9 : SpanFeatureComponent (atomOwner ⟨3413,by decide⟩) 125 (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3413_0_0v (by simp) n3413_0_0t9
private theorem n3413_0_0j4 : SpanFeatureComponent (atomOwner ⟨3413,by decide⟩) 125 (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3413_valid endpointValue3414_valid endpointPass3413_4
private theorem n3413_0_0j10 : SpanFeatureComponent (atomOwner ⟨3413,by decide⟩) 125 (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3413_valid endpointValue3414_valid endpointPass3413_10
theorem atomReplay3413 : Numerics.SpanFeatureBounds (atomOwner ⟨3413,by decide⟩) (atomSpan ⟨3413,by decide⟩) (atomLeft ⟨3413,by decide⟩) (atomRight ⟨3413,by decide⟩) := by
  have hs : atomSpan ⟨3413,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3413,by decide⟩ = (⟨3557565127,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3413,by decide⟩ = (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3413_0_0j0
  · exact n3413_0_0j1
  · exact n3413_0_0j2
  · exact n3413_0_0j3
  · exact n3413_0_0j4
  · exact n3413_0_0j5
  · exact n3413_0_0j6
  · exact n3413_0_0j7
  · exact n3413_0_0j8
  · exact n3413_0_0j9
  · exact n3413_0_0j10
private theorem n3414_0_0j0 : SpanFeatureComponent (atomOwner ⟨3414,by decide⟩) 125 (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) (⟨16470697,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3414_0_0v (by simp) n3414_0_0t0
private theorem n3414_0_0j1 : SpanFeatureComponent (atomOwner ⟨3414,by decide⟩) 125 (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) (⟨16470697,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3414_0_0v (by simp) n3414_0_0t1
private theorem n3414_0_0j2 : SpanFeatureComponent (atomOwner ⟨3414,by decide⟩) 125 (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) (⟨16470697,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3414_0_0v (by simp) n3414_0_0t2
private theorem n3414_0_0j3 : SpanFeatureComponent (atomOwner ⟨3414,by decide⟩) 125 (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) (⟨16470697,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3414_0_0v (by simp) n3414_0_0t3
private theorem n3414_0_0j5 : SpanFeatureComponent (atomOwner ⟨3414,by decide⟩) 125 (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) (⟨16470697,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3414_0_0v (by simp) n3414_0_0t5
private theorem n3414_0_0j6 : SpanFeatureComponent (atomOwner ⟨3414,by decide⟩) 125 (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) (⟨16470697,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3414_0_0v (fun _ => activeSpan125) n3414_0_0t6
private theorem n3414_0_0j7 : SpanFeatureComponent (atomOwner ⟨3414,by decide⟩) 125 (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) (⟨16470697,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3414_0_0v (by simp) n3414_0_0t7
private theorem n3414_0_0j8 : SpanFeatureComponent (atomOwner ⟨3414,by decide⟩) 125 (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) (⟨16470697,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3414_0_0v (by simp) n3414_0_0t8
private theorem n3414_0_0j9 : SpanFeatureComponent (atomOwner ⟨3414,by decide⟩) 125 (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) (⟨16470697,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3414_0_0v (by simp) n3414_0_0t9
private theorem n3414_0_0j4 : SpanFeatureComponent (atomOwner ⟨3414,by decide⟩) 125 (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) (⟨16470697,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3414_valid endpointValue3415_valid endpointPass3414_4
private theorem n3414_0_0j10 : SpanFeatureComponent (atomOwner ⟨3414,by decide⟩) 125 (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) (⟨16470697,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3414_valid endpointValue3415_valid endpointPass3414_10
theorem atomReplay3414 : Numerics.SpanFeatureBounds (atomOwner ⟨3414,by decide⟩) (atomSpan ⟨3414,by decide⟩) (atomLeft ⟨3414,by decide⟩) (atomRight ⟨3414,by decide⟩) := by
  have hs : atomSpan ⟨3414,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3414,by decide⟩ = (⟨5692188593,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3414,by decide⟩ = (⟨16470697,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3414_0_0j0
  · exact n3414_0_0j1
  · exact n3414_0_0j2
  · exact n3414_0_0j3
  · exact n3414_0_0j4
  · exact n3414_0_0j5
  · exact n3414_0_0j6
  · exact n3414_0_0j7
  · exact n3414_0_0j8
  · exact n3414_0_0j9
  · exact n3414_0_0j10
private theorem n3415_0_0j0 : SpanFeatureComponent (atomOwner ⟨3415,by decide⟩) 125 (⟨16470697,26214400,by decide,by decide⟩ : ℚ) (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3415_0_0v (by simp) n3415_0_0t0
private theorem n3415_0_0j1 : SpanFeatureComponent (atomOwner ⟨3415,by decide⟩) 125 (⟨16470697,26214400,by decide,by decide⟩ : ℚ) (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3415_0_0v (by simp) n3415_0_0t1
private theorem n3415_0_0j2 : SpanFeatureComponent (atomOwner ⟨3415,by decide⟩) 125 (⟨16470697,26214400,by decide,by decide⟩ : ℚ) (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3415_0_0v (by simp) n3415_0_0t2
private theorem n3415_0_0j3 : SpanFeatureComponent (atomOwner ⟨3415,by decide⟩) 125 (⟨16470697,26214400,by decide,by decide⟩ : ℚ) (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3415_0_0v (by simp) n3415_0_0t3
private theorem n3415_0_0j5 : SpanFeatureComponent (atomOwner ⟨3415,by decide⟩) 125 (⟨16470697,26214400,by decide,by decide⟩ : ℚ) (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3415_0_0v (by simp) n3415_0_0t5
private theorem n3415_0_0j6 : SpanFeatureComponent (atomOwner ⟨3415,by decide⟩) 125 (⟨16470697,26214400,by decide,by decide⟩ : ℚ) (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3415_0_0v (fun _ => activeSpan125) n3415_0_0t6
private theorem n3415_0_0j7 : SpanFeatureComponent (atomOwner ⟨3415,by decide⟩) 125 (⟨16470697,26214400,by decide,by decide⟩ : ℚ) (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3415_0_0v (by simp) n3415_0_0t7
private theorem n3415_0_0j8 : SpanFeatureComponent (atomOwner ⟨3415,by decide⟩) 125 (⟨16470697,26214400,by decide,by decide⟩ : ℚ) (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3415_0_0v (by simp) n3415_0_0t8
private theorem n3415_0_0j9 : SpanFeatureComponent (atomOwner ⟨3415,by decide⟩) 125 (⟨16470697,26214400,by decide,by decide⟩ : ℚ) (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3415_0_0v (by simp) n3415_0_0t9
private theorem n3415_0_0j4 : SpanFeatureComponent (atomOwner ⟨3415,by decide⟩) 125 (⟨16470697,26214400,by decide,by decide⟩ : ℚ) (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3415_valid endpointValue3416_valid endpointPass3415_4
private theorem n3415_0_0j10 : SpanFeatureComponent (atomOwner ⟨3415,by decide⟩) 125 (⟨16470697,26214400,by decide,by decide⟩ : ℚ) (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3415_valid endpointValue3416_valid endpointPass3415_10
theorem atomReplay3415 : Numerics.SpanFeatureBounds (atomOwner ⟨3415,by decide⟩) (atomSpan ⟨3415,by decide⟩) (atomLeft ⟨3415,by decide⟩) (atomRight ⟨3415,by decide⟩) := by
  have hs : atomSpan ⟨3415,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3415,by decide⟩ = (⟨16470697,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3415,by decide⟩ = (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3415_0_0j0
  · exact n3415_0_0j1
  · exact n3415_0_0j2
  · exact n3415_0_0j3
  · exact n3415_0_0j4
  · exact n3415_0_0j5
  · exact n3415_0_0j6
  · exact n3415_0_0j7
  · exact n3415_0_0j8
  · exact n3415_0_0j9
  · exact n3415_0_0j10
private theorem n3416_0_0j0 : SpanFeatureComponent (atomOwner ⟨3416,by decide⟩) 125 (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) (⟨142311029,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3416_0_0v (by simp) n3416_0_0t0
private theorem n3416_0_0j1 : SpanFeatureComponent (atomOwner ⟨3416,by decide⟩) 125 (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) (⟨142311029,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3416_0_0v (by simp) n3416_0_0t1
private theorem n3416_0_0j2 : SpanFeatureComponent (atomOwner ⟨3416,by decide⟩) 125 (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) (⟨142311029,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3416_0_0v (by simp) n3416_0_0t2
private theorem n3416_0_0j3 : SpanFeatureComponent (atomOwner ⟨3416,by decide⟩) 125 (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) (⟨142311029,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3416_0_0v (by simp) n3416_0_0t3
private theorem n3416_0_0j5 : SpanFeatureComponent (atomOwner ⟨3416,by decide⟩) 125 (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) (⟨142311029,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3416_0_0v (by simp) n3416_0_0t5
private theorem n3416_0_0j6 : SpanFeatureComponent (atomOwner ⟨3416,by decide⟩) 125 (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) (⟨142311029,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3416_0_0v (fun _ => activeSpan125) n3416_0_0t6
private theorem n3416_0_0j7 : SpanFeatureComponent (atomOwner ⟨3416,by decide⟩) 125 (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) (⟨142311029,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3416_0_0v (by simp) n3416_0_0t7
private theorem n3416_0_0j8 : SpanFeatureComponent (atomOwner ⟨3416,by decide⟩) 125 (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) (⟨142311029,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3416_0_0v (by simp) n3416_0_0t8
private theorem n3416_0_0j9 : SpanFeatureComponent (atomOwner ⟨3416,by decide⟩) 125 (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) (⟨142311029,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3416_0_0v (by simp) n3416_0_0t9
private theorem n3416_0_0j4 : SpanFeatureComponent (atomOwner ⟨3416,by decide⟩) 125 (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) (⟨142311029,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3416_valid endpointValue3417_valid endpointPass3416_4
private theorem n3416_0_0j10 : SpanFeatureComponent (atomOwner ⟨3416,by decide⟩) 125 (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) (⟨142311029,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3416_valid endpointValue3417_valid endpointPass3416_10
theorem atomReplay3416 : Numerics.SpanFeatureBounds (atomOwner ⟨3416,by decide⟩) (atomSpan ⟨3416,by decide⟩) (atomLeft ⟨3416,by decide⟩) (atomRight ⟨3416,by decide⟩) := by
  have hs : atomSpan ⟨3416,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3416,by decide⟩ = (⟨28461785363,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3416,by decide⟩ = (⟨142311029,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3416_0_0j0
  · exact n3416_0_0j1
  · exact n3416_0_0j2
  · exact n3416_0_0j3
  · exact n3416_0_0j4
  · exact n3416_0_0j5
  · exact n3416_0_0j6
  · exact n3416_0_0j7
  · exact n3416_0_0j8
  · exact n3416_0_0j9
  · exact n3416_0_0j10
private theorem n3417_0_0j0 : SpanFeatureComponent (atomOwner ⟨3417,by decide⟩) 125 (⟨142311029,226492416,by decide,by decide⟩ : ℚ) (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3417_0_0v (by simp) n3417_0_0t0
private theorem n3417_0_0j1 : SpanFeatureComponent (atomOwner ⟨3417,by decide⟩) 125 (⟨142311029,226492416,by decide,by decide⟩ : ℚ) (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3417_0_0v (by simp) n3417_0_0t1
private theorem n3417_0_0j2 : SpanFeatureComponent (atomOwner ⟨3417,by decide⟩) 125 (⟨142311029,226492416,by decide,by decide⟩ : ℚ) (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3417_0_0v (by simp) n3417_0_0t2
private theorem n3417_0_0j3 : SpanFeatureComponent (atomOwner ⟨3417,by decide⟩) 125 (⟨142311029,226492416,by decide,by decide⟩ : ℚ) (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3417_0_0v (by simp) n3417_0_0t3
private theorem n3417_0_0j5 : SpanFeatureComponent (atomOwner ⟨3417,by decide⟩) 125 (⟨142311029,226492416,by decide,by decide⟩ : ℚ) (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3417_0_0v (by simp) n3417_0_0t5
private theorem n3417_0_0j6 : SpanFeatureComponent (atomOwner ⟨3417,by decide⟩) 125 (⟨142311029,226492416,by decide,by decide⟩ : ℚ) (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3417_0_0v (fun _ => activeSpan125) n3417_0_0t6
private theorem n3417_0_0j7 : SpanFeatureComponent (atomOwner ⟨3417,by decide⟩) 125 (⟨142311029,226492416,by decide,by decide⟩ : ℚ) (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3417_0_0v (by simp) n3417_0_0t7
private theorem n3417_0_0j8 : SpanFeatureComponent (atomOwner ⟨3417,by decide⟩) 125 (⟨142311029,226492416,by decide,by decide⟩ : ℚ) (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3417_0_0v (by simp) n3417_0_0t8
private theorem n3417_0_0j9 : SpanFeatureComponent (atomOwner ⟨3417,by decide⟩) 125 (⟨142311029,226492416,by decide,by decide⟩ : ℚ) (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3417_0_0v (by simp) n3417_0_0t9
private theorem n3417_0_0j4 : SpanFeatureComponent (atomOwner ⟨3417,by decide⟩) 125 (⟨142311029,226492416,by decide,by decide⟩ : ℚ) (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3417_valid endpointValue3418_valid endpointPass3417_4
private theorem n3417_0_0j10 : SpanFeatureComponent (atomOwner ⟨3417,by decide⟩) 125 (⟨142311029,226492416,by decide,by decide⟩ : ℚ) (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3417_valid endpointValue3418_valid endpointPass3417_10
theorem atomReplay3417 : Numerics.SpanFeatureBounds (atomOwner ⟨3417,by decide⟩) (atomSpan ⟨3417,by decide⟩) (atomLeft ⟨3417,by decide⟩) (atomRight ⟨3417,by decide⟩) := by
  have hs : atomSpan ⟨3417,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3417,by decide⟩ = (⟨142311029,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3417,by decide⟩ = (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3417_0_0j0
  · exact n3417_0_0j1
  · exact n3417_0_0j2
  · exact n3417_0_0j3
  · exact n3417_0_0j4
  · exact n3417_0_0j5
  · exact n3417_0_0j6
  · exact n3417_0_0j7
  · exact n3417_0_0j8
  · exact n3417_0_0j9
  · exact n3417_0_0j10
private theorem n3418_0_0j0 : SpanFeatureComponent (atomOwner ⟨3418,by decide⟩) 125 (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) (⟨11118377,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3418_0_0v (by simp) n3418_0_0t0
private theorem n3418_0_0j1 : SpanFeatureComponent (atomOwner ⟨3418,by decide⟩) 125 (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) (⟨11118377,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3418_0_0v (by simp) n3418_0_0t1
private theorem n3418_0_0j2 : SpanFeatureComponent (atomOwner ⟨3418,by decide⟩) 125 (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) (⟨11118377,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3418_0_0v (by simp) n3418_0_0t2
private theorem n3418_0_0j3 : SpanFeatureComponent (atomOwner ⟨3418,by decide⟩) 125 (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) (⟨11118377,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3418_0_0v (by simp) n3418_0_0t3
private theorem n3418_0_0j5 : SpanFeatureComponent (atomOwner ⟨3418,by decide⟩) 125 (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) (⟨11118377,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3418_0_0v (by simp) n3418_0_0t5
private theorem n3418_0_0j6 : SpanFeatureComponent (atomOwner ⟨3418,by decide⟩) 125 (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) (⟨11118377,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3418_0_0v (fun _ => activeSpan125) n3418_0_0t6
private theorem n3418_0_0j7 : SpanFeatureComponent (atomOwner ⟨3418,by decide⟩) 125 (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) (⟨11118377,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3418_0_0v (by simp) n3418_0_0t7
private theorem n3418_0_0j8 : SpanFeatureComponent (atomOwner ⟨3418,by decide⟩) 125 (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) (⟨11118377,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3418_0_0v (by simp) n3418_0_0t8
private theorem n3418_0_0j9 : SpanFeatureComponent (atomOwner ⟨3418,by decide⟩) 125 (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) (⟨11118377,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3418_0_0v (by simp) n3418_0_0t9
private theorem n3418_0_0j4 : SpanFeatureComponent (atomOwner ⟨3418,by decide⟩) 125 (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) (⟨11118377,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3418_valid endpointValue3419_valid endpointPass3418_4
private theorem n3418_0_0j10 : SpanFeatureComponent (atomOwner ⟨3418,by decide⟩) 125 (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) (⟨11118377,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3418_valid endpointValue3419_valid endpointPass3418_10
theorem atomReplay3418 : Numerics.SpanFeatureBounds (atomOwner ⟨3418,by decide⟩) (atomSpan ⟨3418,by decide⟩) (atomLeft ⟨3418,by decide⟩) (atomRight ⟨3418,by decide⟩) := by
  have hs : atomSpan ⟨3418,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3418,by decide⟩ = (⟨1054171323,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3418,by decide⟩ = (⟨11118377,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3418_0_0j0
  · exact n3418_0_0j1
  · exact n3418_0_0j2
  · exact n3418_0_0j3
  · exact n3418_0_0j4
  · exact n3418_0_0j5
  · exact n3418_0_0j6
  · exact n3418_0_0j7
  · exact n3418_0_0j8
  · exact n3418_0_0j9
  · exact n3418_0_0j10
private theorem n3419_0_0j0 : SpanFeatureComponent (atomOwner ⟨3419,by decide⟩) 125 (⟨11118377,17694720,by decide,by decide⟩ : ℚ) (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3419_0_0v (by simp) n3419_0_0t0
private theorem n3419_0_0j1 : SpanFeatureComponent (atomOwner ⟨3419,by decide⟩) 125 (⟨11118377,17694720,by decide,by decide⟩ : ℚ) (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3419_0_0v (by simp) n3419_0_0t1
private theorem n3419_0_0j2 : SpanFeatureComponent (atomOwner ⟨3419,by decide⟩) 125 (⟨11118377,17694720,by decide,by decide⟩ : ℚ) (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3419_0_0v (by simp) n3419_0_0t2
private theorem n3419_0_0j3 : SpanFeatureComponent (atomOwner ⟨3419,by decide⟩) 125 (⟨11118377,17694720,by decide,by decide⟩ : ℚ) (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3419_0_0v (by simp) n3419_0_0t3
private theorem n3419_0_0j5 : SpanFeatureComponent (atomOwner ⟨3419,by decide⟩) 125 (⟨11118377,17694720,by decide,by decide⟩ : ℚ) (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3419_0_0v (by simp) n3419_0_0t5
private theorem n3419_0_0j6 : SpanFeatureComponent (atomOwner ⟨3419,by decide⟩) 125 (⟨11118377,17694720,by decide,by decide⟩ : ℚ) (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3419_0_0v (fun _ => activeSpan125) n3419_0_0t6
private theorem n3419_0_0j7 : SpanFeatureComponent (atomOwner ⟨3419,by decide⟩) 125 (⟨11118377,17694720,by decide,by decide⟩ : ℚ) (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3419_0_0v (by simp) n3419_0_0t7
private theorem n3419_0_0j8 : SpanFeatureComponent (atomOwner ⟨3419,by decide⟩) 125 (⟨11118377,17694720,by decide,by decide⟩ : ℚ) (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3419_0_0v (by simp) n3419_0_0t8
private theorem n3419_0_0j9 : SpanFeatureComponent (atomOwner ⟨3419,by decide⟩) 125 (⟨11118377,17694720,by decide,by decide⟩ : ℚ) (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3419_0_0v (by simp) n3419_0_0t9
private theorem n3419_0_0j4 : SpanFeatureComponent (atomOwner ⟨3419,by decide⟩) 125 (⟨11118377,17694720,by decide,by decide⟩ : ℚ) (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3419_valid endpointValue3420_valid endpointPass3419_4
private theorem n3419_0_0j10 : SpanFeatureComponent (atomOwner ⟨3419,by decide⟩) 125 (⟨11118377,17694720,by decide,by decide⟩ : ℚ) (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3419_valid endpointValue3420_valid endpointPass3419_10
theorem atomReplay3419 : Numerics.SpanFeatureBounds (atomOwner ⟨3419,by decide⟩) (atomSpan ⟨3419,by decide⟩) (atomLeft ⟨3419,by decide⟩) (atomRight ⟨3419,by decide⟩) := by
  have hs : atomSpan ⟨3419,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3419,by decide⟩ = (⟨11118377,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3419,by decide⟩ = (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3419_0_0j0
  · exact n3419_0_0j1
  · exact n3419_0_0j2
  · exact n3419_0_0j3
  · exact n3419_0_0j4
  · exact n3419_0_0j5
  · exact n3419_0_0j6
  · exact n3419_0_0j7
  · exact n3419_0_0j8
  · exact n3419_0_0j9
  · exact n3419_0_0j10
private theorem n3420_0_0j0 : SpanFeatureComponent (atomOwner ⟨3420,by decide⟩) 125 (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) (⟨131777233,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3420_0_0v (by simp) n3420_0_0t0
private theorem n3420_0_0j1 : SpanFeatureComponent (atomOwner ⟨3420,by decide⟩) 125 (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) (⟨131777233,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3420_0_0v (by simp) n3420_0_0t1
private theorem n3420_0_0j2 : SpanFeatureComponent (atomOwner ⟨3420,by decide⟩) 125 (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) (⟨131777233,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3420_0_0v (by simp) n3420_0_0t2
private theorem n3420_0_0j3 : SpanFeatureComponent (atomOwner ⟨3420,by decide⟩) 125 (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) (⟨131777233,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3420_0_0v (by simp) n3420_0_0t3
private theorem n3420_0_0j5 : SpanFeatureComponent (atomOwner ⟨3420,by decide⟩) 125 (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) (⟨131777233,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3420_0_0v (by simp) n3420_0_0t5
private theorem n3420_0_0j6 : SpanFeatureComponent (atomOwner ⟨3420,by decide⟩) 125 (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) (⟨131777233,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3420_0_0v (fun _ => activeSpan125) n3420_0_0t6
private theorem n3420_0_0j7 : SpanFeatureComponent (atomOwner ⟨3420,by decide⟩) 125 (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) (⟨131777233,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3420_0_0v (by simp) n3420_0_0t7
private theorem n3420_0_0j8 : SpanFeatureComponent (atomOwner ⟨3420,by decide⟩) 125 (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) (⟨131777233,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3420_0_0v (by simp) n3420_0_0t8
private theorem n3420_0_0j9 : SpanFeatureComponent (atomOwner ⟨3420,by decide⟩) 125 (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) (⟨131777233,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3420_0_0v (by simp) n3420_0_0t9
private theorem n3420_0_0j4 : SpanFeatureComponent (atomOwner ⟨3420,by decide⟩) 125 (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) (⟨131777233,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3420_valid endpointValue3421_valid endpointPass3420_4
private theorem n3420_0_0j10 : SpanFeatureComponent (atomOwner ⟨3420,by decide⟩) 125 (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) (⟨131777233,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3420_valid endpointValue3421_valid endpointPass3420_10
theorem atomReplay3420 : Numerics.SpanFeatureBounds (atomOwner ⟨3420,by decide⟩) (atomSpan ⟨3420,by decide⟩) (atomLeft ⟨3420,by decide⟩) (atomRight ⟨3420,by decide⟩) := by
  have hs : atomSpan ⟨3420,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3420,by decide⟩ = (⟨28463463991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3420,by decide⟩ = (⟨131777233,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3420_0_0j0
  · exact n3420_0_0j1
  · exact n3420_0_0j2
  · exact n3420_0_0j3
  · exact n3420_0_0j4
  · exact n3420_0_0j5
  · exact n3420_0_0j6
  · exact n3420_0_0j7
  · exact n3420_0_0j8
  · exact n3420_0_0j9
  · exact n3420_0_0j10
private theorem n3421_0_0j0 : SpanFeatureComponent (atomOwner ⟨3421,by decide⟩) 125 (⟨131777233,209715200,by decide,by decide⟩ : ℚ) (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3421_0_0v (by simp) n3421_0_0t0
private theorem n3421_0_0j1 : SpanFeatureComponent (atomOwner ⟨3421,by decide⟩) 125 (⟨131777233,209715200,by decide,by decide⟩ : ℚ) (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3421_0_0v (by simp) n3421_0_0t1
private theorem n3421_0_0j2 : SpanFeatureComponent (atomOwner ⟨3421,by decide⟩) 125 (⟨131777233,209715200,by decide,by decide⟩ : ℚ) (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3421_0_0v (by simp) n3421_0_0t2
private theorem n3421_0_0j3 : SpanFeatureComponent (atomOwner ⟨3421,by decide⟩) 125 (⟨131777233,209715200,by decide,by decide⟩ : ℚ) (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3421_0_0v (by simp) n3421_0_0t3
private theorem n3421_0_0j5 : SpanFeatureComponent (atomOwner ⟨3421,by decide⟩) 125 (⟨131777233,209715200,by decide,by decide⟩ : ℚ) (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3421_0_0v (by simp) n3421_0_0t5
private theorem n3421_0_0j6 : SpanFeatureComponent (atomOwner ⟨3421,by decide⟩) 125 (⟨131777233,209715200,by decide,by decide⟩ : ℚ) (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3421_0_0v (fun _ => activeSpan125) n3421_0_0t6
private theorem n3421_0_0j7 : SpanFeatureComponent (atomOwner ⟨3421,by decide⟩) 125 (⟨131777233,209715200,by decide,by decide⟩ : ℚ) (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3421_0_0v (by simp) n3421_0_0t7
private theorem n3421_0_0j8 : SpanFeatureComponent (atomOwner ⟨3421,by decide⟩) 125 (⟨131777233,209715200,by decide,by decide⟩ : ℚ) (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3421_0_0v (by simp) n3421_0_0t8
private theorem n3421_0_0j9 : SpanFeatureComponent (atomOwner ⟨3421,by decide⟩) 125 (⟨131777233,209715200,by decide,by decide⟩ : ℚ) (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3421_0_0v (by simp) n3421_0_0t9
private theorem n3421_0_0j4 : SpanFeatureComponent (atomOwner ⟨3421,by decide⟩) 125 (⟨131777233,209715200,by decide,by decide⟩ : ℚ) (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3421_valid endpointValue3422_valid endpointPass3421_4
private theorem n3421_0_0j10 : SpanFeatureComponent (atomOwner ⟨3421,by decide⟩) 125 (⟨131777233,209715200,by decide,by decide⟩ : ℚ) (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3421_valid endpointValue3422_valid endpointPass3421_10
theorem atomReplay3421 : Numerics.SpanFeatureBounds (atomOwner ⟨3421,by decide⟩) (atomSpan ⟨3421,by decide⟩) (atomLeft ⟨3421,by decide⟩) (atomRight ⟨3421,by decide⟩) := by
  have hs : atomSpan ⟨3421,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3421,by decide⟩ = (⟨131777233,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3421,by decide⟩ = (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3421_0_0j0
  · exact n3421_0_0j1
  · exact n3421_0_0j2
  · exact n3421_0_0j3
  · exact n3421_0_0j4
  · exact n3421_0_0j5
  · exact n3421_0_0j6
  · exact n3421_0_0j7
  · exact n3421_0_0j8
  · exact n3421_0_0j9
  · exact n3421_0_0j10
private theorem n3422_0_0j0 : SpanFeatureComponent (atomOwner ⟨3422,by decide⟩) 125 (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) (⟨444761209,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3422_0_0v (by simp) n3422_0_0t0
private theorem n3422_0_0j1 : SpanFeatureComponent (atomOwner ⟨3422,by decide⟩) 125 (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) (⟨444761209,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3422_0_0v (by simp) n3422_0_0t1
private theorem n3422_0_0j2 : SpanFeatureComponent (atomOwner ⟨3422,by decide⟩) 125 (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) (⟨444761209,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3422_0_0v (by simp) n3422_0_0t2
private theorem n3422_0_0j3 : SpanFeatureComponent (atomOwner ⟨3422,by decide⟩) 125 (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) (⟨444761209,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3422_0_0v (by simp) n3422_0_0t3
private theorem n3422_0_0j5 : SpanFeatureComponent (atomOwner ⟨3422,by decide⟩) 125 (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) (⟨444761209,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3422_0_0v (by simp) n3422_0_0t5
private theorem n3422_0_0j6 : SpanFeatureComponent (atomOwner ⟨3422,by decide⟩) 125 (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) (⟨444761209,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3422_0_0v (fun _ => activeSpan125) n3422_0_0t6
private theorem n3422_0_0j7 : SpanFeatureComponent (atomOwner ⟨3422,by decide⟩) 125 (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) (⟨444761209,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3422_0_0v (by simp) n3422_0_0t7
private theorem n3422_0_0j8 : SpanFeatureComponent (atomOwner ⟨3422,by decide⟩) 125 (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) (⟨444761209,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3422_0_0v (by simp) n3422_0_0t8
private theorem n3422_0_0j9 : SpanFeatureComponent (atomOwner ⟨3422,by decide⟩) 125 (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) (⟨444761209,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3422_0_0v (by simp) n3422_0_0t9
private theorem n3422_0_0j4 : SpanFeatureComponent (atomOwner ⟨3422,by decide⟩) 125 (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) (⟨444761209,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3422_valid endpointValue3423_valid endpointPass3422_4
private theorem n3422_0_0j10 : SpanFeatureComponent (atomOwner ⟨3422,by decide⟩) 125 (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) (⟨444761209,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3422_valid endpointValue3423_valid endpointPass3422_10
theorem atomReplay3422 : Numerics.SpanFeatureBounds (atomOwner ⟨3422,by decide⟩) (atomSpan ⟨3422,by decide⟩) (atomLeft ⟨3422,by decide⟩) (atomRight ⟨3422,by decide⟩) := by
  have hs : atomSpan ⟨3422,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3422,by decide⟩ = (⟨1138572005,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3422,by decide⟩ = (⟨444761209,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3422_0_0j0
  · exact n3422_0_0j1
  · exact n3422_0_0j2
  · exact n3422_0_0j3
  · exact n3422_0_0j4
  · exact n3422_0_0j5
  · exact n3422_0_0j6
  · exact n3422_0_0j7
  · exact n3422_0_0j8
  · exact n3422_0_0j9
  · exact n3422_0_0j10
private theorem n3423_0_0j0 : SpanFeatureComponent (atomOwner ⟨3423,by decide⟩) 125 (⟨444761209,707788800,by decide,by decide⟩ : ℚ) (⟨42170569,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3423_0_0v (by simp) n3423_0_0t0
private theorem n3423_0_0j1 : SpanFeatureComponent (atomOwner ⟨3423,by decide⟩) 125 (⟨444761209,707788800,by decide,by decide⟩ : ℚ) (⟨42170569,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3423_0_0v (by simp) n3423_0_0t1
private theorem n3423_0_0j2 : SpanFeatureComponent (atomOwner ⟨3423,by decide⟩) 125 (⟨444761209,707788800,by decide,by decide⟩ : ℚ) (⟨42170569,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3423_0_0v (by simp) n3423_0_0t2
private theorem n3423_0_0j3 : SpanFeatureComponent (atomOwner ⟨3423,by decide⟩) 125 (⟨444761209,707788800,by decide,by decide⟩ : ℚ) (⟨42170569,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3423_0_0v (by simp) n3423_0_0t3
private theorem n3423_0_0j5 : SpanFeatureComponent (atomOwner ⟨3423,by decide⟩) 125 (⟨444761209,707788800,by decide,by decide⟩ : ℚ) (⟨42170569,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3423_0_0v (by simp) n3423_0_0t5
private theorem n3423_0_0j6 : SpanFeatureComponent (atomOwner ⟨3423,by decide⟩) 125 (⟨444761209,707788800,by decide,by decide⟩ : ℚ) (⟨42170569,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3423_0_0v (fun _ => activeSpan125) n3423_0_0t6
private theorem n3423_0_0j7 : SpanFeatureComponent (atomOwner ⟨3423,by decide⟩) 125 (⟨444761209,707788800,by decide,by decide⟩ : ℚ) (⟨42170569,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3423_0_0v (by simp) n3423_0_0t7
private theorem n3423_0_0j8 : SpanFeatureComponent (atomOwner ⟨3423,by decide⟩) 125 (⟨444761209,707788800,by decide,by decide⟩ : ℚ) (⟨42170569,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3423_0_0v (by simp) n3423_0_0t8
private theorem n3423_0_0j9 : SpanFeatureComponent (atomOwner ⟨3423,by decide⟩) 125 (⟨444761209,707788800,by decide,by decide⟩ : ℚ) (⟨42170569,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3423_0_0v (by simp) n3423_0_0t9
private theorem n3423_0_0j4 : SpanFeatureComponent (atomOwner ⟨3423,by decide⟩) 125 (⟨444761209,707788800,by decide,by decide⟩ : ℚ) (⟨42170569,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3423_valid endpointValue3424_valid endpointPass3423_4
private theorem n3423_0_0j10 : SpanFeatureComponent (atomOwner ⟨3423,by decide⟩) 125 (⟨444761209,707788800,by decide,by decide⟩ : ℚ) (⟨42170569,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3423_valid endpointValue3424_valid endpointPass3423_10
theorem atomReplay3423 : Numerics.SpanFeatureBounds (atomOwner ⟨3423,by decide⟩) (atomSpan ⟨3423,by decide⟩) (atomLeft ⟨3423,by decide⟩) (atomRight ⟨3423,by decide⟩) := by
  have hs : atomSpan ⟨3423,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3423,by decide⟩ = (⟨444761209,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3423,by decide⟩ = (⟨42170569,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3423_0_0j0
  · exact n3423_0_0j1
  · exact n3423_0_0j2
  · exact n3423_0_0j3
  · exact n3423_0_0j4
  · exact n3423_0_0j5
  · exact n3423_0_0j6
  · exact n3423_0_0j7
  · exact n3423_0_0j8
  · exact n3423_0_0j9
  · exact n3423_0_0j10

theorem replayPart106 : CoversIndices AtomReplayed 3392 3424 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3392 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3392
  · intro h
    exact atomReplay3393
  · intro h
    exact atomReplay3394
  · intro h
    exact atomReplay3395
  · intro h
    exact atomReplay3396
  · intro h
    exact atomReplay3397
  · intro h
    exact atomReplay3398
  · intro h
    exact atomReplay3399
  · intro h
    exact atomReplay3400
  · intro h
    exact atomReplay3401
  · intro h
    exact atomReplay3402
  · intro h
    exact atomReplay3403
  · intro h
    exact atomReplay3404
  · intro h
    exact atomReplay3405
  · intro h
    exact atomReplay3406
  · intro h
    exact atomReplay3407
  · intro h
    exact atomReplay3408
  · intro h
    exact atomReplay3409
  · intro h
    exact atomReplay3410
  · intro h
    exact atomReplay3411
  · intro h
    exact atomReplay3412
  · intro h
    exact atomReplay3413
  · intro h
    exact atomReplay3414
  · intro h
    exact atomReplay3415
  · intro h
    exact atomReplay3416
  · intro h
    exact atomReplay3417
  · intro h
    exact atomReplay3418
  · intro h
    exact atomReplay3419
  · intro h
    exact atomReplay3420
  · intro h
    exact atomReplay3421
  · intro h
    exact atomReplay3422
  · intro h
    exact atomReplay3423
end Frankl.CertificateFeature
