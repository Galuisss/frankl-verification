import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part207
import Frankl.CertificateFeatureReplay.Part205
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6624_0_0j0 : SpanFeatureComponent (atomOwner ⟨6624,by decide⟩) 130 (⟨462941549,707788800,by decide,by decide⟩ : ℚ) (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6624_0_0v (by simp) n6624_0_0t0
private theorem n6624_0_0j1 : SpanFeatureComponent (atomOwner ⟨6624,by decide⟩) 130 (⟨462941549,707788800,by decide,by decide⟩ : ℚ) (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6624_0_0v (by simp) n6624_0_0t1
private theorem n6624_0_0j2 : SpanFeatureComponent (atomOwner ⟨6624,by decide⟩) 130 (⟨462941549,707788800,by decide,by decide⟩ : ℚ) (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6624_0_0v (by simp) n6624_0_0t2
private theorem n6624_0_0j3 : SpanFeatureComponent (atomOwner ⟨6624,by decide⟩) 130 (⟨462941549,707788800,by decide,by decide⟩ : ℚ) (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6624_0_0v (by simp) n6624_0_0t3
private theorem n6624_0_0j5 : SpanFeatureComponent (atomOwner ⟨6624,by decide⟩) 130 (⟨462941549,707788800,by decide,by decide⟩ : ℚ) (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6624_0_0v (by simp) n6624_0_0t5
private theorem n6624_0_0j6 : SpanFeatureComponent (atomOwner ⟨6624,by decide⟩) 130 (⟨462941549,707788800,by decide,by decide⟩ : ℚ) (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6624_0_0v (fun _ => activeSpan130) n6624_0_0t6
private theorem n6624_0_0j7 : SpanFeatureComponent (atomOwner ⟨6624,by decide⟩) 130 (⟨462941549,707788800,by decide,by decide⟩ : ℚ) (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6624_0_0v (by simp) n6624_0_0t7
private theorem n6624_0_0j8 : SpanFeatureComponent (atomOwner ⟨6624,by decide⟩) 130 (⟨462941549,707788800,by decide,by decide⟩ : ℚ) (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6624_0_0v (by simp) n6624_0_0t8
private theorem n6624_0_0j9 : SpanFeatureComponent (atomOwner ⟨6624,by decide⟩) 130 (⟨462941549,707788800,by decide,by decide⟩ : ℚ) (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6624_0_0v (by simp) n6624_0_0t9
private theorem n6624_0_0j4 : SpanFeatureComponent (atomOwner ⟨6624,by decide⟩) 130 (⟨462941549,707788800,by decide,by decide⟩ : ℚ) (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6624_valid endpointValue6625_valid endpointPass6624_4
private theorem n6624_0_0j10 : SpanFeatureComponent (atomOwner ⟨6624,by decide⟩) 130 (⟨462941549,707788800,by decide,by decide⟩ : ℚ) (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6624_valid endpointValue6625_valid endpointPass6624_10
theorem atomReplay6624 : Numerics.SpanFeatureBounds (atomOwner ⟨6624,by decide⟩) (atomSpan ⟨6624,by decide⟩) (atomLeft ⟨6624,by decide⟩) (atomRight ⟨6624,by decide⟩) := by
  have hs : atomSpan ⟨6624,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6624,by decide⟩ = (⟨462941549,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6624,by decide⟩ = (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6624_0_0j0
  · exact n6624_0_0j1
  · exact n6624_0_0j2
  · exact n6624_0_0j3
  · exact n6624_0_0j4
  · exact n6624_0_0j5
  · exact n6624_0_0j6
  · exact n6624_0_0j7
  · exact n6624_0_0j8
  · exact n6624_0_0j9
  · exact n6624_0_0j10
private theorem n6625_0_0j0 : SpanFeatureComponent (atomOwner ⟨6625,by decide⟩) 130 (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) (⟨137171131,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6625_0_0v (by simp) n6625_0_0t0
private theorem n6625_0_0j1 : SpanFeatureComponent (atomOwner ⟨6625,by decide⟩) 130 (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) (⟨137171131,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6625_0_0v (by simp) n6625_0_0t1
private theorem n6625_0_0j2 : SpanFeatureComponent (atomOwner ⟨6625,by decide⟩) 130 (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) (⟨137171131,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6625_0_0v (by simp) n6625_0_0t2
private theorem n6625_0_0j3 : SpanFeatureComponent (atomOwner ⟨6625,by decide⟩) 130 (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) (⟨137171131,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6625_0_0v (by simp) n6625_0_0t3
private theorem n6625_0_0j5 : SpanFeatureComponent (atomOwner ⟨6625,by decide⟩) 130 (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) (⟨137171131,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6625_0_0v (by simp) n6625_0_0t5
private theorem n6625_0_0j6 : SpanFeatureComponent (atomOwner ⟨6625,by decide⟩) 130 (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) (⟨137171131,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6625_0_0v (fun _ => activeSpan130) n6625_0_0t6
private theorem n6625_0_0j7 : SpanFeatureComponent (atomOwner ⟨6625,by decide⟩) 130 (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) (⟨137171131,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6625_0_0v (by simp) n6625_0_0t7
private theorem n6625_0_0j8 : SpanFeatureComponent (atomOwner ⟨6625,by decide⟩) 130 (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) (⟨137171131,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6625_0_0v (by simp) n6625_0_0t8
private theorem n6625_0_0j9 : SpanFeatureComponent (atomOwner ⟨6625,by decide⟩) 130 (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) (⟨137171131,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6625_0_0v (by simp) n6625_0_0t9
private theorem n6625_0_0j4 : SpanFeatureComponent (atomOwner ⟨6625,by decide⟩) 130 (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) (⟨137171131,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6625_valid endpointValue6626_valid endpointPass6625_4
private theorem n6625_0_0j10 : SpanFeatureComponent (atomOwner ⟨6625,by decide⟩) 130 (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) (⟨137171131,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6625_valid endpointValue6626_valid endpointPass6625_10
theorem atomReplay6625 : Numerics.SpanFeatureBounds (atomOwner ⟨6625,by decide⟩) (atomSpan ⟨6625,by decide⟩) (atomLeft ⟨6625,by decide⟩) (atomRight ⟨6625,by decide⟩) := by
  have hs : atomSpan ⟨6625,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6625,by decide⟩ = (⟨5925722447,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6625,by decide⟩ = (⟨137171131,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6625_0_0j0
  · exact n6625_0_0j1
  · exact n6625_0_0j2
  · exact n6625_0_0j3
  · exact n6625_0_0j4
  · exact n6625_0_0j5
  · exact n6625_0_0j6
  · exact n6625_0_0j7
  · exact n6625_0_0j8
  · exact n6625_0_0j9
  · exact n6625_0_0j10
private theorem n6626_0_0j0 : SpanFeatureComponent (atomOwner ⟨6626,by decide⟩) 130 (⟨137171131,209715200,by decide,by decide⟩ : ℚ) (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6626_0_0v (by simp) n6626_0_0t0
private theorem n6626_0_0j1 : SpanFeatureComponent (atomOwner ⟨6626,by decide⟩) 130 (⟨137171131,209715200,by decide,by decide⟩ : ℚ) (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6626_0_0v (by simp) n6626_0_0t1
private theorem n6626_0_0j2 : SpanFeatureComponent (atomOwner ⟨6626,by decide⟩) 130 (⟨137171131,209715200,by decide,by decide⟩ : ℚ) (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6626_0_0v (by simp) n6626_0_0t2
private theorem n6626_0_0j3 : SpanFeatureComponent (atomOwner ⟨6626,by decide⟩) 130 (⟨137171131,209715200,by decide,by decide⟩ : ℚ) (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6626_0_0v (by simp) n6626_0_0t3
private theorem n6626_0_0j5 : SpanFeatureComponent (atomOwner ⟨6626,by decide⟩) 130 (⟨137171131,209715200,by decide,by decide⟩ : ℚ) (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6626_0_0v (by simp) n6626_0_0t5
private theorem n6626_0_0j6 : SpanFeatureComponent (atomOwner ⟨6626,by decide⟩) 130 (⟨137171131,209715200,by decide,by decide⟩ : ℚ) (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6626_0_0v (fun _ => activeSpan130) n6626_0_0t6
private theorem n6626_0_0j7 : SpanFeatureComponent (atomOwner ⟨6626,by decide⟩) 130 (⟨137171131,209715200,by decide,by decide⟩ : ℚ) (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6626_0_0v (by simp) n6626_0_0t7
private theorem n6626_0_0j8 : SpanFeatureComponent (atomOwner ⟨6626,by decide⟩) 130 (⟨137171131,209715200,by decide,by decide⟩ : ℚ) (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6626_0_0v (by simp) n6626_0_0t8
private theorem n6626_0_0j9 : SpanFeatureComponent (atomOwner ⟨6626,by decide⟩) 130 (⟨137171131,209715200,by decide,by decide⟩ : ℚ) (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6626_0_0v (by simp) n6626_0_0t9
private theorem n6626_0_0j4 : SpanFeatureComponent (atomOwner ⟨6626,by decide⟩) 130 (⟨137171131,209715200,by decide,by decide⟩ : ℚ) (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6626_valid endpointValue6627_valid endpointPass6626_4
private theorem n6626_0_0j10 : SpanFeatureComponent (atomOwner ⟨6626,by decide⟩) 130 (⟨137171131,209715200,by decide,by decide⟩ : ℚ) (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6626_valid endpointValue6627_valid endpointPass6626_10
theorem atomReplay6626 : Numerics.SpanFeatureBounds (atomOwner ⟨6626,by decide⟩) (atomSpan ⟨6626,by decide⟩) (atomLeft ⟨6626,by decide⟩) (atomRight ⟨6626,by decide⟩) := by
  have hs : atomSpan ⟨6626,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6626,by decide⟩ = (⟨137171131,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6626,by decide⟩ = (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6626_0_0j0
  · exact n6626_0_0j1
  · exact n6626_0_0j2
  · exact n6626_0_0j3
  · exact n6626_0_0j4
  · exact n6626_0_0j5
  · exact n6626_0_0j6
  · exact n6626_0_0j7
  · exact n6626_0_0j8
  · exact n6626_0_0j9
  · exact n6626_0_0j10
private theorem n6627_0_0j0 : SpanFeatureComponent (atomOwner ⟨6627,by decide⟩) 130 (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) (⟨1446761,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6627_0_0v (by simp) n6627_0_0t0
private theorem n6627_0_0j1 : SpanFeatureComponent (atomOwner ⟨6627,by decide⟩) 130 (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) (⟨1446761,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6627_0_0v (by simp) n6627_0_0t1
private theorem n6627_0_0j2 : SpanFeatureComponent (atomOwner ⟨6627,by decide⟩) 130 (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) (⟨1446761,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6627_0_0v (by simp) n6627_0_0t2
private theorem n6627_0_0j3 : SpanFeatureComponent (atomOwner ⟨6627,by decide⟩) 130 (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) (⟨1446761,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6627_0_0v (by simp) n6627_0_0t3
private theorem n6627_0_0j5 : SpanFeatureComponent (atomOwner ⟨6627,by decide⟩) 130 (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) (⟨1446761,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6627_0_0v (by simp) n6627_0_0t5
private theorem n6627_0_0j6 : SpanFeatureComponent (atomOwner ⟨6627,by decide⟩) 130 (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) (⟨1446761,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6627_0_0v (fun _ => activeSpan130) n6627_0_0t6
private theorem n6627_0_0j7 : SpanFeatureComponent (atomOwner ⟨6627,by decide⟩) 130 (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) (⟨1446761,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6627_0_0v (by simp) n6627_0_0t7
private theorem n6627_0_0j8 : SpanFeatureComponent (atomOwner ⟨6627,by decide⟩) 130 (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) (⟨1446761,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6627_0_0v (by simp) n6627_0_0t8
private theorem n6627_0_0j9 : SpanFeatureComponent (atomOwner ⟨6627,by decide⟩) 130 (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) (⟨1446761,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6627_0_0v (by simp) n6627_0_0t9
private theorem n6627_0_0j4 : SpanFeatureComponent (atomOwner ⟨6627,by decide⟩) 130 (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) (⟨1446761,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6627_valid endpointValue6628_valid endpointPass6627_4
private theorem n6627_0_0j10 : SpanFeatureComponent (atomOwner ⟨6627,by decide⟩) 130 (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) (⟨1446761,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6627_valid endpointValue6628_valid endpointPass6627_10
theorem atomReplay6627 : Numerics.SpanFeatureBounds (atomOwner ⟨6627,by decide⟩) (atomSpan ⟨6627,by decide⟩) (atomLeft ⟨6627,by decide⟩) (atomRight ⟨6627,by decide⟩) := by
  have hs : atomSpan ⟨6627,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6627,by decide⟩ = (⟨29629315313,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6627,by decide⟩ = (⟨1446761,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6627_0_0j0
  · exact n6627_0_0j1
  · exact n6627_0_0j2
  · exact n6627_0_0j3
  · exact n6627_0_0j4
  · exact n6627_0_0j5
  · exact n6627_0_0j6
  · exact n6627_0_0j7
  · exact n6627_0_0j8
  · exact n6627_0_0j9
  · exact n6627_0_0j10
private theorem n6628_0_0j0 : SpanFeatureComponent (atomOwner ⟨6628,by decide⟩) 130 (⟨1446761,2211840,by decide,by decide⟩ : ℚ) (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6628_0_0v (by simp) n6628_0_0t0
private theorem n6628_0_0j1 : SpanFeatureComponent (atomOwner ⟨6628,by decide⟩) 130 (⟨1446761,2211840,by decide,by decide⟩ : ℚ) (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6628_0_0v (by simp) n6628_0_0t1
private theorem n6628_0_0j2 : SpanFeatureComponent (atomOwner ⟨6628,by decide⟩) 130 (⟨1446761,2211840,by decide,by decide⟩ : ℚ) (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6628_0_0v (by simp) n6628_0_0t2
private theorem n6628_0_0j3 : SpanFeatureComponent (atomOwner ⟨6628,by decide⟩) 130 (⟨1446761,2211840,by decide,by decide⟩ : ℚ) (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6628_0_0v (by simp) n6628_0_0t3
private theorem n6628_0_0j5 : SpanFeatureComponent (atomOwner ⟨6628,by decide⟩) 130 (⟨1446761,2211840,by decide,by decide⟩ : ℚ) (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6628_0_0v (by simp) n6628_0_0t5
private theorem n6628_0_0j6 : SpanFeatureComponent (atomOwner ⟨6628,by decide⟩) 130 (⟨1446761,2211840,by decide,by decide⟩ : ℚ) (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6628_0_0v (fun _ => activeSpan130) n6628_0_0t6
private theorem n6628_0_0j7 : SpanFeatureComponent (atomOwner ⟨6628,by decide⟩) 130 (⟨1446761,2211840,by decide,by decide⟩ : ℚ) (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6628_0_0v (by simp) n6628_0_0t7
private theorem n6628_0_0j8 : SpanFeatureComponent (atomOwner ⟨6628,by decide⟩) 130 (⟨1446761,2211840,by decide,by decide⟩ : ℚ) (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6628_0_0v (by simp) n6628_0_0t8
private theorem n6628_0_0j9 : SpanFeatureComponent (atomOwner ⟨6628,by decide⟩) 130 (⟨1446761,2211840,by decide,by decide⟩ : ℚ) (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6628_0_0v (by simp) n6628_0_0t9
private theorem n6628_0_0j4 : SpanFeatureComponent (atomOwner ⟨6628,by decide⟩) 130 (⟨1446761,2211840,by decide,by decide⟩ : ℚ) (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6628_valid endpointValue6629_valid endpointPass6628_4
private theorem n6628_0_0j10 : SpanFeatureComponent (atomOwner ⟨6628,by decide⟩) 130 (⟨1446761,2211840,by decide,by decide⟩ : ℚ) (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6628_valid endpointValue6629_valid endpointPass6628_10
theorem atomReplay6628 : Numerics.SpanFeatureBounds (atomOwner ⟨6628,by decide⟩) (atomSpan ⟨6628,by decide⟩) (atomLeft ⟨6628,by decide⟩) (atomRight ⟨6628,by decide⟩) := by
  have hs : atomSpan ⟨6628,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6628,by decide⟩ = (⟨1446761,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6628,by decide⟩ = (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6628_0_0j0
  · exact n6628_0_0j1
  · exact n6628_0_0j2
  · exact n6628_0_0j3
  · exact n6628_0_0j4
  · exact n6628_0_0j5
  · exact n6628_0_0j6
  · exact n6628_0_0j7
  · exact n6628_0_0j8
  · exact n6628_0_0j9
  · exact n6628_0_0j10
private theorem n6629_0_0j0 : SpanFeatureComponent (atomOwner ⟨6629,by decide⟩) 130 (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6629_0_0v (by simp) n6629_0_0t0
private theorem n6629_0_0j1 : SpanFeatureComponent (atomOwner ⟨6629,by decide⟩) 130 (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6629_0_0v (by simp) n6629_0_0t1
private theorem n6629_0_0j2 : SpanFeatureComponent (atomOwner ⟨6629,by decide⟩) 130 (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6629_0_0v (by simp) n6629_0_0t2
private theorem n6629_0_0j3 : SpanFeatureComponent (atomOwner ⟨6629,by decide⟩) 130 (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6629_0_0v (by simp) n6629_0_0t3
private theorem n6629_0_0j5 : SpanFeatureComponent (atomOwner ⟨6629,by decide⟩) 130 (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6629_0_0v (by simp) n6629_0_0t5
private theorem n6629_0_0j6 : SpanFeatureComponent (atomOwner ⟨6629,by decide⟩) 130 (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6629_0_0v (fun _ => activeSpan130) n6629_0_0t6
private theorem n6629_0_0j7 : SpanFeatureComponent (atomOwner ⟨6629,by decide⟩) 130 (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6629_0_0v (by simp) n6629_0_0t7
private theorem n6629_0_0j8 : SpanFeatureComponent (atomOwner ⟨6629,by decide⟩) 130 (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6629_0_0v (by simp) n6629_0_0t8
private theorem n6629_0_0j9 : SpanFeatureComponent (atomOwner ⟨6629,by decide⟩) 130 (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6629_0_0v (by simp) n6629_0_0t9
private theorem n6629_0_0j4 : SpanFeatureComponent (atomOwner ⟨6629,by decide⟩) 130 (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6629_valid endpointValue6630_valid endpointPass6629_4
private theorem n6629_0_0j10 : SpanFeatureComponent (atomOwner ⟨6629,by decide⟩) 130 (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6629_valid endpointValue6630_valid endpointPass6629_10
theorem atomReplay6629 : Numerics.SpanFeatureBounds (atomOwner ⟨6629,by decide⟩) (atomSpan ⟨6629,by decide⟩) (atomLeft ⟨6629,by decide⟩) (atomRight ⟨6629,by decide⟩) := by
  have hs : atomSpan ⟨6629,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6629,by decide⟩ = (⟨1097407933,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6629,by decide⟩ = (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6629_0_0j0
  · exact n6629_0_0j1
  · exact n6629_0_0j2
  · exact n6629_0_0j3
  · exact n6629_0_0j4
  · exact n6629_0_0j5
  · exact n6629_0_0j6
  · exact n6629_0_0j7
  · exact n6629_0_0j8
  · exact n6629_0_0j9
  · exact n6629_0_0j10
private theorem n6630_0_0j0 : SpanFeatureComponent (atomOwner ⟨6630,by decide⟩) 130 (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6630_0_0v (by simp) n6630_0_0t0
private theorem n6630_0_0j1 : SpanFeatureComponent (atomOwner ⟨6630,by decide⟩) 130 (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6630_0_0v (by simp) n6630_0_0t1
private theorem n6630_0_0j2 : SpanFeatureComponent (atomOwner ⟨6630,by decide⟩) 130 (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6630_0_0v (by simp) n6630_0_0t2
private theorem n6630_0_0j3 : SpanFeatureComponent (atomOwner ⟨6630,by decide⟩) 130 (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6630_0_0v (by simp) n6630_0_0t3
private theorem n6630_0_0j5 : SpanFeatureComponent (atomOwner ⟨6630,by decide⟩) 130 (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6630_0_0v (by simp) n6630_0_0t5
private theorem n6630_0_0j6 : SpanFeatureComponent (atomOwner ⟨6630,by decide⟩) 130 (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6630_0_0v (fun _ => activeSpan130) n6630_0_0t6
private theorem n6630_0_0j7 : SpanFeatureComponent (atomOwner ⟨6630,by decide⟩) 130 (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6630_0_0v (by simp) n6630_0_0t7
private theorem n6630_0_0j8 : SpanFeatureComponent (atomOwner ⟨6630,by decide⟩) 130 (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6630_0_0v (by simp) n6630_0_0t8
private theorem n6630_0_0j9 : SpanFeatureComponent (atomOwner ⟨6630,by decide⟩) 130 (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6630_0_0v (by simp) n6630_0_0t9
private theorem n6630_0_0j4 : SpanFeatureComponent (atomOwner ⟨6630,by decide⟩) 130 (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6630_valid endpointValue6631_valid endpointPass6630_4
private theorem n6630_0_0j10 : SpanFeatureComponent (atomOwner ⟨6630,by decide⟩) 130 (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6630_valid endpointValue6631_valid endpointPass6630_10
theorem atomReplay6630 : Numerics.SpanFeatureBounds (atomOwner ⟨6630,by decide⟩) (atomSpan ⟨6630,by decide⟩) (atomLeft ⟨6630,by decide⟩) (atomRight ⟨6630,by decide⟩) := by
  have hs : atomSpan ⟨6630,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6630,by decide⟩ = (⟨740759051,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6630,by decide⟩ = (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6630_0_0j0
  · exact n6630_0_0j1
  · exact n6630_0_0j2
  · exact n6630_0_0j3
  · exact n6630_0_0j4
  · exact n6630_0_0j5
  · exact n6630_0_0j6
  · exact n6630_0_0j7
  · exact n6630_0_0j8
  · exact n6630_0_0j9
  · exact n6630_0_0j10
private theorem n6631_0_0j0 : SpanFeatureComponent (atomOwner ⟨6631,by decide⟩) 130 (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) (⟨17147601,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6631_0_0v (by simp) n6631_0_0t0
private theorem n6631_0_0j1 : SpanFeatureComponent (atomOwner ⟨6631,by decide⟩) 130 (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) (⟨17147601,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6631_0_0v (by simp) n6631_0_0t1
private theorem n6631_0_0j2 : SpanFeatureComponent (atomOwner ⟨6631,by decide⟩) 130 (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) (⟨17147601,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6631_0_0v (by simp) n6631_0_0t2
private theorem n6631_0_0j3 : SpanFeatureComponent (atomOwner ⟨6631,by decide⟩) 130 (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) (⟨17147601,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6631_0_0v (by simp) n6631_0_0t3
private theorem n6631_0_0j5 : SpanFeatureComponent (atomOwner ⟨6631,by decide⟩) 130 (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) (⟨17147601,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6631_0_0v (by simp) n6631_0_0t5
private theorem n6631_0_0j6 : SpanFeatureComponent (atomOwner ⟨6631,by decide⟩) 130 (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) (⟨17147601,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6631_0_0v (fun _ => activeSpan130) n6631_0_0t6
private theorem n6631_0_0j7 : SpanFeatureComponent (atomOwner ⟨6631,by decide⟩) 130 (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) (⟨17147601,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6631_0_0v (by simp) n6631_0_0t7
private theorem n6631_0_0j8 : SpanFeatureComponent (atomOwner ⟨6631,by decide⟩) 130 (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) (⟨17147601,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6631_0_0v (by simp) n6631_0_0t8
private theorem n6631_0_0j9 : SpanFeatureComponent (atomOwner ⟨6631,by decide⟩) 130 (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) (⟨17147601,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6631_0_0v (by simp) n6631_0_0t9
private theorem n6631_0_0j4 : SpanFeatureComponent (atomOwner ⟨6631,by decide⟩) 130 (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) (⟨17147601,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6631_valid endpointValue6632_valid endpointPass6631_4
private theorem n6631_0_0j10 : SpanFeatureComponent (atomOwner ⟨6631,by decide⟩) 130 (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) (⟨17147601,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6631_valid endpointValue6632_valid endpointPass6631_10
theorem atomReplay6631 : Numerics.SpanFeatureBounds (atomOwner ⟨6631,by decide⟩) (atomSpan ⟨6631,by decide⟩) (atomLeft ⟨6631,by decide⟩) (atomRight ⟨6631,by decide⟩) := by
  have hs : atomSpan ⟨6631,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6631,by decide⟩ = (⟨29630708821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6631,by decide⟩ = (⟨17147601,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6631_0_0j0
  · exact n6631_0_0j1
  · exact n6631_0_0j2
  · exact n6631_0_0j3
  · exact n6631_0_0j4
  · exact n6631_0_0j5
  · exact n6631_0_0j6
  · exact n6631_0_0j7
  · exact n6631_0_0j8
  · exact n6631_0_0j9
  · exact n6631_0_0j10
private theorem n6632_0_0j0 : SpanFeatureComponent (atomOwner ⟨6632,by decide⟩) 130 (⟨17147601,26214400,by decide,by decide⟩ : ℚ) (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6632_0_0v (by simp) n6632_0_0t0
private theorem n6632_0_0j1 : SpanFeatureComponent (atomOwner ⟨6632,by decide⟩) 130 (⟨17147601,26214400,by decide,by decide⟩ : ℚ) (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6632_0_0v (by simp) n6632_0_0t1
private theorem n6632_0_0j2 : SpanFeatureComponent (atomOwner ⟨6632,by decide⟩) 130 (⟨17147601,26214400,by decide,by decide⟩ : ℚ) (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6632_0_0v (by simp) n6632_0_0t2
private theorem n6632_0_0j3 : SpanFeatureComponent (atomOwner ⟨6632,by decide⟩) 130 (⟨17147601,26214400,by decide,by decide⟩ : ℚ) (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6632_0_0v (by simp) n6632_0_0t3
private theorem n6632_0_0j5 : SpanFeatureComponent (atomOwner ⟨6632,by decide⟩) 130 (⟨17147601,26214400,by decide,by decide⟩ : ℚ) (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6632_0_0v (by simp) n6632_0_0t5
private theorem n6632_0_0j6 : SpanFeatureComponent (atomOwner ⟨6632,by decide⟩) 130 (⟨17147601,26214400,by decide,by decide⟩ : ℚ) (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6632_0_0v (fun _ => activeSpan130) n6632_0_0t6
private theorem n6632_0_0j7 : SpanFeatureComponent (atomOwner ⟨6632,by decide⟩) 130 (⟨17147601,26214400,by decide,by decide⟩ : ℚ) (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6632_0_0v (by simp) n6632_0_0t7
private theorem n6632_0_0j8 : SpanFeatureComponent (atomOwner ⟨6632,by decide⟩) 130 (⟨17147601,26214400,by decide,by decide⟩ : ℚ) (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6632_0_0v (by simp) n6632_0_0t8
private theorem n6632_0_0j9 : SpanFeatureComponent (atomOwner ⟨6632,by decide⟩) 130 (⟨17147601,26214400,by decide,by decide⟩ : ℚ) (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6632_0_0v (by simp) n6632_0_0t9
private theorem n6632_0_0j4 : SpanFeatureComponent (atomOwner ⟨6632,by decide⟩) 130 (⟨17147601,26214400,by decide,by decide⟩ : ℚ) (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6632_valid endpointValue6633_valid endpointPass6632_4
private theorem n6632_0_0j10 : SpanFeatureComponent (atomOwner ⟨6632,by decide⟩) 130 (⟨17147601,26214400,by decide,by decide⟩ : ℚ) (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6632_valid endpointValue6633_valid endpointPass6632_10
theorem atomReplay6632 : Numerics.SpanFeatureBounds (atomOwner ⟨6632,by decide⟩) (atomSpan ⟨6632,by decide⟩) (atomLeft ⟨6632,by decide⟩) (atomRight ⟨6632,by decide⟩) := by
  have hs : atomSpan ⟨6632,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6632,by decide⟩ = (⟨17147601,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6632,by decide⟩ = (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6632_0_0j0
  · exact n6632_0_0j1
  · exact n6632_0_0j2
  · exact n6632_0_0j3
  · exact n6632_0_0j4
  · exact n6632_0_0j5
  · exact n6632_0_0j6
  · exact n6632_0_0j7
  · exact n6632_0_0j8
  · exact n6632_0_0j9
  · exact n6632_0_0j10
private theorem n6633_0_0j0 : SpanFeatureComponent (atomOwner ⟨6633,by decide⟩) 130 (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6633_0_0v (by simp) n6633_0_0t0
private theorem n6633_0_0j1 : SpanFeatureComponent (atomOwner ⟨6633,by decide⟩) 130 (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6633_0_0v (by simp) n6633_0_0t1
private theorem n6633_0_0j2 : SpanFeatureComponent (atomOwner ⟨6633,by decide⟩) 130 (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6633_0_0v (by simp) n6633_0_0t2
private theorem n6633_0_0j3 : SpanFeatureComponent (atomOwner ⟨6633,by decide⟩) 130 (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6633_0_0v (by simp) n6633_0_0t3
private theorem n6633_0_0j5 : SpanFeatureComponent (atomOwner ⟨6633,by decide⟩) 130 (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6633_0_0v (by simp) n6633_0_0t5
private theorem n6633_0_0j6 : SpanFeatureComponent (atomOwner ⟨6633,by decide⟩) 130 (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6633_0_0v (fun _ => activeSpan130) n6633_0_0t6
private theorem n6633_0_0j7 : SpanFeatureComponent (atomOwner ⟨6633,by decide⟩) 130 (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6633_0_0v (by simp) n6633_0_0t7
private theorem n6633_0_0j8 : SpanFeatureComponent (atomOwner ⟨6633,by decide⟩) 130 (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6633_0_0v (by simp) n6633_0_0t8
private theorem n6633_0_0j9 : SpanFeatureComponent (atomOwner ⟨6633,by decide⟩) 130 (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6633_0_0v (by simp) n6633_0_0t9
private theorem n6633_0_0j4 : SpanFeatureComponent (atomOwner ⟨6633,by decide⟩) 130 (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6633_valid endpointValue6634_valid endpointPass6633_4
private theorem n6633_0_0j10 : SpanFeatureComponent (atomOwner ⟨6633,by decide⟩) 130 (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6633_valid endpointValue6634_valid endpointPass6633_10
theorem atomReplay6633 : Numerics.SpanFeatureBounds (atomOwner ⟨6633,by decide⟩) (atomSpan ⟨6633,by decide⟩) (atomLeft ⟨6633,by decide⟩) (atomRight ⟨6633,by decide⟩) := by
  have hs : atomSpan ⟨6633,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6633,by decide⟩ = (⟨5926279831,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6633,by decide⟩ = (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6633_0_0j0
  · exact n6633_0_0j1
  · exact n6633_0_0j2
  · exact n6633_0_0j3
  · exact n6633_0_0j4
  · exact n6633_0_0j5
  · exact n6633_0_0j6
  · exact n6633_0_0j7
  · exact n6633_0_0j8
  · exact n6633_0_0j9
  · exact n6633_0_0j10
private theorem n6634_0_0j0 : SpanFeatureComponent (atomOwner ⟨6634,by decide⟩) 130 (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) (⟨219496927,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6634_0_0v (by simp) n6634_0_0t0
private theorem n6634_0_0j1 : SpanFeatureComponent (atomOwner ⟨6634,by decide⟩) 130 (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) (⟨219496927,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6634_0_0v (by simp) n6634_0_0t1
private theorem n6634_0_0j2 : SpanFeatureComponent (atomOwner ⟨6634,by decide⟩) 130 (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) (⟨219496927,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6634_0_0v (by simp) n6634_0_0t2
private theorem n6634_0_0j3 : SpanFeatureComponent (atomOwner ⟨6634,by decide⟩) 130 (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) (⟨219496927,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6634_0_0v (by simp) n6634_0_0t3
private theorem n6634_0_0j5 : SpanFeatureComponent (atomOwner ⟨6634,by decide⟩) 130 (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) (⟨219496927,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6634_0_0v (by simp) n6634_0_0t5
private theorem n6634_0_0j6 : SpanFeatureComponent (atomOwner ⟨6634,by decide⟩) 130 (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) (⟨219496927,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6634_0_0v (fun _ => activeSpan130) n6634_0_0t6
private theorem n6634_0_0j7 : SpanFeatureComponent (atomOwner ⟨6634,by decide⟩) 130 (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) (⟨219496927,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6634_0_0v (by simp) n6634_0_0t7
private theorem n6634_0_0j8 : SpanFeatureComponent (atomOwner ⟨6634,by decide⟩) 130 (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) (⟨219496927,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6634_0_0v (by simp) n6634_0_0t8
private theorem n6634_0_0j9 : SpanFeatureComponent (atomOwner ⟨6634,by decide⟩) 130 (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) (⟨219496927,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6634_0_0v (by simp) n6634_0_0t9
private theorem n6634_0_0j4 : SpanFeatureComponent (atomOwner ⟨6634,by decide⟩) 130 (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) (⟨219496927,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6634_valid endpointValue6635_valid endpointPass6634_4
private theorem n6634_0_0j10 : SpanFeatureComponent (atomOwner ⟨6634,by decide⟩) 130 (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) (⟨219496927,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6634_valid endpointValue6635_valid endpointPass6634_10
theorem atomReplay6634 : Numerics.SpanFeatureBounds (atomOwner ⟨6634,by decide⟩) (atomSpan ⟨6634,by decide⟩) (atomLeft ⟨6634,by decide⟩) (atomRight ⟨6634,by decide⟩) := by
  have hs : atomSpan ⟨6634,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6634,by decide⟩ = (⟨3703967837,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6634,by decide⟩ = (⟨219496927,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6634_0_0j0
  · exact n6634_0_0j1
  · exact n6634_0_0j2
  · exact n6634_0_0j3
  · exact n6634_0_0j4
  · exact n6634_0_0j5
  · exact n6634_0_0j6
  · exact n6634_0_0j7
  · exact n6634_0_0j8
  · exact n6634_0_0j9
  · exact n6634_0_0j10
private theorem n6635_0_0j0 : SpanFeatureComponent (atomOwner ⟨6635,by decide⟩) 130 (⟨219496927,335544320,by decide,by decide⟩ : ℚ) (⟨57875833,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6635_0_0v (by simp) n6635_0_0t0
private theorem n6635_0_0j1 : SpanFeatureComponent (atomOwner ⟨6635,by decide⟩) 130 (⟨219496927,335544320,by decide,by decide⟩ : ℚ) (⟨57875833,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6635_0_0v (by simp) n6635_0_0t1
private theorem n6635_0_0j2 : SpanFeatureComponent (atomOwner ⟨6635,by decide⟩) 130 (⟨219496927,335544320,by decide,by decide⟩ : ℚ) (⟨57875833,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6635_0_0v (by simp) n6635_0_0t2
private theorem n6635_0_0j3 : SpanFeatureComponent (atomOwner ⟨6635,by decide⟩) 130 (⟨219496927,335544320,by decide,by decide⟩ : ℚ) (⟨57875833,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6635_0_0v (by simp) n6635_0_0t3
private theorem n6635_0_0j5 : SpanFeatureComponent (atomOwner ⟨6635,by decide⟩) 130 (⟨219496927,335544320,by decide,by decide⟩ : ℚ) (⟨57875833,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6635_0_0v (by simp) n6635_0_0t5
private theorem n6635_0_0j6 : SpanFeatureComponent (atomOwner ⟨6635,by decide⟩) 130 (⟨219496927,335544320,by decide,by decide⟩ : ℚ) (⟨57875833,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6635_0_0v (fun _ => activeSpan130) n6635_0_0t6
private theorem n6635_0_0j7 : SpanFeatureComponent (atomOwner ⟨6635,by decide⟩) 130 (⟨219496927,335544320,by decide,by decide⟩ : ℚ) (⟨57875833,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6635_0_0v (by simp) n6635_0_0t7
private theorem n6635_0_0j8 : SpanFeatureComponent (atomOwner ⟨6635,by decide⟩) 130 (⟨219496927,335544320,by decide,by decide⟩ : ℚ) (⟨57875833,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6635_0_0v (by simp) n6635_0_0t8
private theorem n6635_0_0j9 : SpanFeatureComponent (atomOwner ⟨6635,by decide⟩) 130 (⟨219496927,335544320,by decide,by decide⟩ : ℚ) (⟨57875833,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6635_0_0v (by simp) n6635_0_0t9
private theorem n6635_0_0j4 : SpanFeatureComponent (atomOwner ⟨6635,by decide⟩) 130 (⟨219496927,335544320,by decide,by decide⟩ : ℚ) (⟨57875833,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6635_valid endpointValue6636_valid endpointPass6635_4
private theorem n6635_0_0j10 : SpanFeatureComponent (atomOwner ⟨6635,by decide⟩) 130 (⟨219496927,335544320,by decide,by decide⟩ : ℚ) (⟨57875833,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6635_valid endpointValue6636_valid endpointPass6635_10
theorem atomReplay6635 : Numerics.SpanFeatureBounds (atomOwner ⟨6635,by decide⟩) (atomSpan ⟨6635,by decide⟩) (atomLeft ⟨6635,by decide⟩) (atomRight ⟨6635,by decide⟩) := by
  have hs : atomSpan ⟨6635,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6635,by decide⟩ = (⟨219496927,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6635,by decide⟩ = (⟨57875833,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6635_0_0j0
  · exact n6635_0_0j1
  · exact n6635_0_0j2
  · exact n6635_0_0j3
  · exact n6635_0_0j4
  · exact n6635_0_0j5
  · exact n6635_0_0j6
  · exact n6635_0_0j7
  · exact n6635_0_0j8
  · exact n6635_0_0j9
  · exact n6635_0_0j10
private theorem n6636_0_0j0 : SpanFeatureComponent (atomOwner ⟨6636,by decide⟩) 130 (⟨57875833,88473600,by decide,by decide⟩ : ℚ) (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6636_0_0v (by simp) n6636_0_0t0
private theorem n6636_0_0j1 : SpanFeatureComponent (atomOwner ⟨6636,by decide⟩) 130 (⟨57875833,88473600,by decide,by decide⟩ : ℚ) (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6636_0_0v (by simp) n6636_0_0t1
private theorem n6636_0_0j2 : SpanFeatureComponent (atomOwner ⟨6636,by decide⟩) 130 (⟨57875833,88473600,by decide,by decide⟩ : ℚ) (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6636_0_0v (by simp) n6636_0_0t2
private theorem n6636_0_0j3 : SpanFeatureComponent (atomOwner ⟨6636,by decide⟩) 130 (⟨57875833,88473600,by decide,by decide⟩ : ℚ) (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6636_0_0v (by simp) n6636_0_0t3
private theorem n6636_0_0j5 : SpanFeatureComponent (atomOwner ⟨6636,by decide⟩) 130 (⟨57875833,88473600,by decide,by decide⟩ : ℚ) (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6636_0_0v (by simp) n6636_0_0t5
private theorem n6636_0_0j6 : SpanFeatureComponent (atomOwner ⟨6636,by decide⟩) 130 (⟨57875833,88473600,by decide,by decide⟩ : ℚ) (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6636_0_0v (fun _ => activeSpan130) n6636_0_0t6
private theorem n6636_0_0j7 : SpanFeatureComponent (atomOwner ⟨6636,by decide⟩) 130 (⟨57875833,88473600,by decide,by decide⟩ : ℚ) (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6636_0_0v (by simp) n6636_0_0t7
private theorem n6636_0_0j8 : SpanFeatureComponent (atomOwner ⟨6636,by decide⟩) 130 (⟨57875833,88473600,by decide,by decide⟩ : ℚ) (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6636_0_0v (by simp) n6636_0_0t8
private theorem n6636_0_0j9 : SpanFeatureComponent (atomOwner ⟨6636,by decide⟩) 130 (⟨57875833,88473600,by decide,by decide⟩ : ℚ) (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6636_0_0v (by simp) n6636_0_0t9
private theorem n6636_0_0j4 : SpanFeatureComponent (atomOwner ⟨6636,by decide⟩) 130 (⟨57875833,88473600,by decide,by decide⟩ : ℚ) (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6636_valid endpointValue6637_valid endpointPass6636_4
private theorem n6636_0_0j10 : SpanFeatureComponent (atomOwner ⟨6636,by decide⟩) 130 (⟨57875833,88473600,by decide,by decide⟩ : ℚ) (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6636_valid endpointValue6637_valid endpointPass6636_10
theorem atomReplay6636 : Numerics.SpanFeatureBounds (atomOwner ⟨6636,by decide⟩) (atomSpan ⟨6636,by decide⟩) (atomLeft ⟨6636,by decide⟩) (atomRight ⟨6636,by decide⟩) := by
  have hs : atomSpan ⟨6636,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6636,by decide⟩ = (⟨57875833,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6636,by decide⟩ = (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6636_0_0j0
  · exact n6636_0_0j1
  · exact n6636_0_0j2
  · exact n6636_0_0j3
  · exact n6636_0_0j4
  · exact n6636_0_0j5
  · exact n6636_0_0j6
  · exact n6636_0_0j7
  · exact n6636_0_0j8
  · exact n6636_0_0j9
  · exact n6636_0_0j10
private theorem n6637_0_0j0 : SpanFeatureComponent (atomOwner ⟨6637,by decide⟩) 130 (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) (⟨27438061,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6637_0_0v (by simp) n6637_0_0t0
private theorem n6637_0_0j1 : SpanFeatureComponent (atomOwner ⟨6637,by decide⟩) 130 (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) (⟨27438061,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6637_0_0v (by simp) n6637_0_0t1
private theorem n6637_0_0j2 : SpanFeatureComponent (atomOwner ⟨6637,by decide⟩) 130 (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) (⟨27438061,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6637_0_0v (by simp) n6637_0_0t2
private theorem n6637_0_0j3 : SpanFeatureComponent (atomOwner ⟨6637,by decide⟩) 130 (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) (⟨27438061,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6637_0_0v (by simp) n6637_0_0t3
private theorem n6637_0_0j5 : SpanFeatureComponent (atomOwner ⟨6637,by decide⟩) 130 (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) (⟨27438061,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6637_0_0v (by simp) n6637_0_0t5
private theorem n6637_0_0j6 : SpanFeatureComponent (atomOwner ⟨6637,by decide⟩) 130 (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) (⟨27438061,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6637_0_0v (fun _ => activeSpan130) n6637_0_0t6
private theorem n6637_0_0j7 : SpanFeatureComponent (atomOwner ⟨6637,by decide⟩) 130 (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) (⟨27438061,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6637_0_0v (by simp) n6637_0_0t7
private theorem n6637_0_0j8 : SpanFeatureComponent (atomOwner ⟨6637,by decide⟩) 130 (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) (⟨27438061,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6637_0_0v (by simp) n6637_0_0t8
private theorem n6637_0_0j9 : SpanFeatureComponent (atomOwner ⟨6637,by decide⟩) 130 (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) (⟨27438061,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6637_0_0v (by simp) n6637_0_0t9
private theorem n6637_0_0j4 : SpanFeatureComponent (atomOwner ⟨6637,by decide⟩) 130 (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) (⟨27438061,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6637_valid endpointValue6638_valid endpointPass6637_4
private theorem n6637_0_0j10 : SpanFeatureComponent (atomOwner ⟨6637,by decide⟩) 130 (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) (⟨27438061,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6637_valid endpointValue6638_valid endpointPass6637_10
theorem atomReplay6637 : Numerics.SpanFeatureBounds (atomOwner ⟨6637,by decide⟩) (atomSpan ⟨6637,by decide⟩) (atomLeft ⟨6637,by decide⟩) (atomRight ⟨6637,by decide⟩) := by
  have hs : atomSpan ⟨6637,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6637,by decide⟩ = (⟨29632766743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6637,by decide⟩ = (⟨27438061,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6637_0_0j0
  · exact n6637_0_0j1
  · exact n6637_0_0j2
  · exact n6637_0_0j3
  · exact n6637_0_0j4
  · exact n6637_0_0j5
  · exact n6637_0_0j6
  · exact n6637_0_0j7
  · exact n6637_0_0j8
  · exact n6637_0_0j9
  · exact n6637_0_0j10
private theorem n6638_0_0j0 : SpanFeatureComponent (atomOwner ⟨6638,by decide⟩) 130 (⟨27438061,41943040,by decide,by decide⟩ : ℚ) (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6638_0_0v (by simp) n6638_0_0t0
private theorem n6638_0_0j1 : SpanFeatureComponent (atomOwner ⟨6638,by decide⟩) 130 (⟨27438061,41943040,by decide,by decide⟩ : ℚ) (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6638_0_0v (by simp) n6638_0_0t1
private theorem n6638_0_0j2 : SpanFeatureComponent (atomOwner ⟨6638,by decide⟩) 130 (⟨27438061,41943040,by decide,by decide⟩ : ℚ) (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6638_0_0v (by simp) n6638_0_0t2
private theorem n6638_0_0j3 : SpanFeatureComponent (atomOwner ⟨6638,by decide⟩) 130 (⟨27438061,41943040,by decide,by decide⟩ : ℚ) (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6638_0_0v (by simp) n6638_0_0t3
private theorem n6638_0_0j5 : SpanFeatureComponent (atomOwner ⟨6638,by decide⟩) 130 (⟨27438061,41943040,by decide,by decide⟩ : ℚ) (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6638_0_0v (by simp) n6638_0_0t5
private theorem n6638_0_0j6 : SpanFeatureComponent (atomOwner ⟨6638,by decide⟩) 130 (⟨27438061,41943040,by decide,by decide⟩ : ℚ) (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6638_0_0v (fun _ => activeSpan130) n6638_0_0t6
private theorem n6638_0_0j7 : SpanFeatureComponent (atomOwner ⟨6638,by decide⟩) 130 (⟨27438061,41943040,by decide,by decide⟩ : ℚ) (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6638_0_0v (by simp) n6638_0_0t7
private theorem n6638_0_0j8 : SpanFeatureComponent (atomOwner ⟨6638,by decide⟩) 130 (⟨27438061,41943040,by decide,by decide⟩ : ℚ) (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6638_0_0v (by simp) n6638_0_0t8
private theorem n6638_0_0j9 : SpanFeatureComponent (atomOwner ⟨6638,by decide⟩) 130 (⟨27438061,41943040,by decide,by decide⟩ : ℚ) (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6638_0_0v (by simp) n6638_0_0t9
private theorem n6638_0_0j4 : SpanFeatureComponent (atomOwner ⟨6638,by decide⟩) 130 (⟨27438061,41943040,by decide,by decide⟩ : ℚ) (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6638_valid endpointValue6639_valid endpointPass6638_4
private theorem n6638_0_0j10 : SpanFeatureComponent (atomOwner ⟨6638,by decide⟩) 130 (⟨27438061,41943040,by decide,by decide⟩ : ℚ) (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6638_valid endpointValue6639_valid endpointPass6638_10
theorem atomReplay6638 : Numerics.SpanFeatureBounds (atomOwner ⟨6638,by decide⟩) (atomSpan ⟨6638,by decide⟩) (atomLeft ⟨6638,by decide⟩) (atomRight ⟨6638,by decide⟩) := by
  have hs : atomSpan ⟨6638,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6638,by decide⟩ = (⟨27438061,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6638,by decide⟩ = (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6638_0_0j0
  · exact n6638_0_0j1
  · exact n6638_0_0j2
  · exact n6638_0_0j3
  · exact n6638_0_0j4
  · exact n6638_0_0j5
  · exact n6638_0_0j6
  · exact n6638_0_0j7
  · exact n6638_0_0j8
  · exact n6638_0_0j9
  · exact n6638_0_0j10
private theorem n6639_0_0j0 : SpanFeatureComponent (atomOwner ⟨6639,by decide⟩) 130 (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) (⟨18521113,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6639_0_0v (by simp) n6639_0_0t0
private theorem n6639_0_0j1 : SpanFeatureComponent (atomOwner ⟨6639,by decide⟩) 130 (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) (⟨18521113,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6639_0_0v (by simp) n6639_0_0t1
private theorem n6639_0_0j2 : SpanFeatureComponent (atomOwner ⟨6639,by decide⟩) 130 (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) (⟨18521113,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6639_0_0v (by simp) n6639_0_0t2
private theorem n6639_0_0j3 : SpanFeatureComponent (atomOwner ⟨6639,by decide⟩) 130 (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) (⟨18521113,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6639_0_0v (by simp) n6639_0_0t3
private theorem n6639_0_0j5 : SpanFeatureComponent (atomOwner ⟨6639,by decide⟩) 130 (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) (⟨18521113,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6639_0_0v (by simp) n6639_0_0t5
private theorem n6639_0_0j6 : SpanFeatureComponent (atomOwner ⟨6639,by decide⟩) 130 (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) (⟨18521113,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6639_0_0v (fun _ => activeSpan130) n6639_0_0t6
private theorem n6639_0_0j7 : SpanFeatureComponent (atomOwner ⟨6639,by decide⟩) 130 (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) (⟨18521113,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6639_0_0v (by simp) n6639_0_0t7
private theorem n6639_0_0j8 : SpanFeatureComponent (atomOwner ⟨6639,by decide⟩) 130 (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) (⟨18521113,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6639_0_0v (by simp) n6639_0_0t8
private theorem n6639_0_0j9 : SpanFeatureComponent (atomOwner ⟨6639,by decide⟩) 130 (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) (⟨18521113,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6639_0_0v (by simp) n6639_0_0t9
private theorem n6639_0_0j4 : SpanFeatureComponent (atomOwner ⟨6639,by decide⟩) 130 (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) (⟨18521113,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6639_valid endpointValue6640_valid endpointPass6639_4
private theorem n6639_0_0j10 : SpanFeatureComponent (atomOwner ⟨6639,by decide⟩) 130 (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) (⟨18521113,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6639_valid endpointValue6640_valid endpointPass6639_10
theorem atomReplay6639 : Numerics.SpanFeatureBounds (atomOwner ⟨6639,by decide⟩) (atomSpan ⟨6639,by decide⟩) (atomLeft ⟨6639,by decide⟩) (atomRight ⟨6639,by decide⟩) := by
  have hs : atomSpan ⟨6639,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6639,by decide⟩ = (⟨29633443901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6639,by decide⟩ = (⟨18521113,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6639_0_0j0
  · exact n6639_0_0j1
  · exact n6639_0_0j2
  · exact n6639_0_0j3
  · exact n6639_0_0j4
  · exact n6639_0_0j5
  · exact n6639_0_0j6
  · exact n6639_0_0j7
  · exact n6639_0_0j8
  · exact n6639_0_0j9
  · exact n6639_0_0j10
private theorem n6640_0_0j0 : SpanFeatureComponent (atomOwner ⟨6640,by decide⟩) 130 (⟨18521113,28311552,by decide,by decide⟩ : ℚ) (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6640_0_0v (by simp) n6640_0_0t0
private theorem n6640_0_0j1 : SpanFeatureComponent (atomOwner ⟨6640,by decide⟩) 130 (⟨18521113,28311552,by decide,by decide⟩ : ℚ) (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6640_0_0v (by simp) n6640_0_0t1
private theorem n6640_0_0j2 : SpanFeatureComponent (atomOwner ⟨6640,by decide⟩) 130 (⟨18521113,28311552,by decide,by decide⟩ : ℚ) (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6640_0_0v (by simp) n6640_0_0t2
private theorem n6640_0_0j3 : SpanFeatureComponent (atomOwner ⟨6640,by decide⟩) 130 (⟨18521113,28311552,by decide,by decide⟩ : ℚ) (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6640_0_0v (by simp) n6640_0_0t3
private theorem n6640_0_0j5 : SpanFeatureComponent (atomOwner ⟨6640,by decide⟩) 130 (⟨18521113,28311552,by decide,by decide⟩ : ℚ) (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6640_0_0v (by simp) n6640_0_0t5
private theorem n6640_0_0j6 : SpanFeatureComponent (atomOwner ⟨6640,by decide⟩) 130 (⟨18521113,28311552,by decide,by decide⟩ : ℚ) (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6640_0_0v (fun _ => activeSpan130) n6640_0_0t6
private theorem n6640_0_0j7 : SpanFeatureComponent (atomOwner ⟨6640,by decide⟩) 130 (⟨18521113,28311552,by decide,by decide⟩ : ℚ) (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6640_0_0v (by simp) n6640_0_0t7
private theorem n6640_0_0j8 : SpanFeatureComponent (atomOwner ⟨6640,by decide⟩) 130 (⟨18521113,28311552,by decide,by decide⟩ : ℚ) (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6640_0_0v (by simp) n6640_0_0t8
private theorem n6640_0_0j9 : SpanFeatureComponent (atomOwner ⟨6640,by decide⟩) 130 (⟨18521113,28311552,by decide,by decide⟩ : ℚ) (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6640_0_0v (by simp) n6640_0_0t9
private theorem n6640_0_0j4 : SpanFeatureComponent (atomOwner ⟨6640,by decide⟩) 130 (⟨18521113,28311552,by decide,by decide⟩ : ℚ) (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6640_valid endpointValue6641_valid endpointPass6640_4
private theorem n6640_0_0j10 : SpanFeatureComponent (atomOwner ⟨6640,by decide⟩) 130 (⟨18521113,28311552,by decide,by decide⟩ : ℚ) (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6640_valid endpointValue6641_valid endpointPass6640_10
theorem atomReplay6640 : Numerics.SpanFeatureBounds (atomOwner ⟨6640,by decide⟩) (atomSpan ⟨6640,by decide⟩) (atomLeft ⟨6640,by decide⟩) (atomRight ⟨6640,by decide⟩) := by
  have hs : atomSpan ⟨6640,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6640,by decide⟩ = (⟨18521113,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6640,by decide⟩ = (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6640_0_0j0
  · exact n6640_0_0j1
  · exact n6640_0_0j2
  · exact n6640_0_0j3
  · exact n6640_0_0j4
  · exact n6640_0_0j5
  · exact n6640_0_0j6
  · exact n6640_0_0j7
  · exact n6640_0_0j8
  · exact n6640_0_0j9
  · exact n6640_0_0j10
private theorem n6641_0_0j0 : SpanFeatureComponent (atomOwner ⟨6641,by decide⟩) 130 (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6641_0_0v (by simp) n6641_0_0t0
private theorem n6641_0_0j1 : SpanFeatureComponent (atomOwner ⟨6641,by decide⟩) 130 (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6641_0_0v (by simp) n6641_0_0t1
private theorem n6641_0_0j2 : SpanFeatureComponent (atomOwner ⟨6641,by decide⟩) 130 (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6641_0_0v (by simp) n6641_0_0t2
private theorem n6641_0_0j3 : SpanFeatureComponent (atomOwner ⟨6641,by decide⟩) 130 (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6641_0_0v (by simp) n6641_0_0t3
private theorem n6641_0_0j5 : SpanFeatureComponent (atomOwner ⟨6641,by decide⟩) 130 (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6641_0_0v (by simp) n6641_0_0t5
private theorem n6641_0_0j6 : SpanFeatureComponent (atomOwner ⟨6641,by decide⟩) 130 (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6641_0_0v (fun _ => activeSpan130) n6641_0_0t6
private theorem n6641_0_0j7 : SpanFeatureComponent (atomOwner ⟨6641,by decide⟩) 130 (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6641_0_0v (by simp) n6641_0_0t7
private theorem n6641_0_0j8 : SpanFeatureComponent (atomOwner ⟨6641,by decide⟩) 130 (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6641_0_0v (by simp) n6641_0_0t8
private theorem n6641_0_0j9 : SpanFeatureComponent (atomOwner ⟨6641,by decide⟩) 130 (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6641_0_0v (by simp) n6641_0_0t9
private theorem n6641_0_0j4 : SpanFeatureComponent (atomOwner ⟨6641,by decide⟩) 130 (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6641_valid endpointValue6642_valid endpointPass6641_4
private theorem n6641_0_0j10 : SpanFeatureComponent (atomOwner ⟨6641,by decide⟩) 130 (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6641_valid endpointValue6642_valid endpointPass6641_10
theorem atomReplay6641 : Numerics.SpanFeatureBounds (atomOwner ⟨6641,by decide⟩) (atomSpan ⟨6641,by decide⟩) (atomLeft ⟨6641,by decide⟩) (atomRight ⟨6641,by decide⟩) := by
  have hs : atomSpan ⟨6641,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6641,by decide⟩ = (⟨1097559873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6641,by decide⟩ = (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6641_0_0j0
  · exact n6641_0_0j1
  · exact n6641_0_0j2
  · exact n6641_0_0j3
  · exact n6641_0_0j4
  · exact n6641_0_0j5
  · exact n6641_0_0j6
  · exact n6641_0_0j7
  · exact n6641_0_0j8
  · exact n6641_0_0j9
  · exact n6641_0_0j10
private theorem n6642_0_0j0 : SpanFeatureComponent (atomOwner ⟨6642,by decide⟩) 130 (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6642_0_0v (by simp) n6642_0_0t0
private theorem n6642_0_0j1 : SpanFeatureComponent (atomOwner ⟨6642,by decide⟩) 130 (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6642_0_0v (by simp) n6642_0_0t1
private theorem n6642_0_0j2 : SpanFeatureComponent (atomOwner ⟨6642,by decide⟩) 130 (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6642_0_0v (by simp) n6642_0_0t2
private theorem n6642_0_0j3 : SpanFeatureComponent (atomOwner ⟨6642,by decide⟩) 130 (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6642_0_0v (by simp) n6642_0_0t3
private theorem n6642_0_0j5 : SpanFeatureComponent (atomOwner ⟨6642,by decide⟩) 130 (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6642_0_0v (by simp) n6642_0_0t5
private theorem n6642_0_0j6 : SpanFeatureComponent (atomOwner ⟨6642,by decide⟩) 130 (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6642_0_0v (fun _ => activeSpan130) n6642_0_0t6
private theorem n6642_0_0j7 : SpanFeatureComponent (atomOwner ⟨6642,by decide⟩) 130 (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6642_0_0v (by simp) n6642_0_0t7
private theorem n6642_0_0j8 : SpanFeatureComponent (atomOwner ⟨6642,by decide⟩) 130 (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6642_0_0v (by simp) n6642_0_0t8
private theorem n6642_0_0j9 : SpanFeatureComponent (atomOwner ⟨6642,by decide⟩) 130 (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6642_0_0v (by simp) n6642_0_0t9
private theorem n6642_0_0j4 : SpanFeatureComponent (atomOwner ⟨6642,by decide⟩) 130 (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6642_valid endpointValue6643_valid endpointPass6642_4
private theorem n6642_0_0j10 : SpanFeatureComponent (atomOwner ⟨6642,by decide⟩) 130 (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6642_valid endpointValue6643_valid endpointPass6642_10
theorem atomReplay6642 : Numerics.SpanFeatureBounds (atomOwner ⟨6642,by decide⟩) (atomSpan ⟨6642,by decide⟩) (atomLeft ⟨6642,by decide⟩) (atomRight ⟨6642,by decide⟩) := by
  have hs : atomSpan ⟨6642,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6642,by decide⟩ = (⟨3704306401,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6642,by decide⟩ = (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6642_0_0j0
  · exact n6642_0_0j1
  · exact n6642_0_0j2
  · exact n6642_0_0j3
  · exact n6642_0_0j4
  · exact n6642_0_0j5
  · exact n6642_0_0j6
  · exact n6642_0_0j7
  · exact n6642_0_0j8
  · exact n6642_0_0j9
  · exact n6642_0_0j10
private theorem n6643_0_0j0 : SpanFeatureComponent (atomOwner ⟨6643,by decide⟩) 130 (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) (⟨4187,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6643_0_0v (by simp) n6643_0_0t0
private theorem n6643_0_0j1 : SpanFeatureComponent (atomOwner ⟨6643,by decide⟩) 130 (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) (⟨4187,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6643_0_0v (by simp) n6643_0_0t1
private theorem n6643_0_0j2 : SpanFeatureComponent (atomOwner ⟨6643,by decide⟩) 130 (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) (⟨4187,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6643_0_0v (by simp) n6643_0_0t2
private theorem n6643_0_0j3 : SpanFeatureComponent (atomOwner ⟨6643,by decide⟩) 130 (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) (⟨4187,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6643_0_0v (by simp) n6643_0_0t3
private theorem n6643_0_0j5 : SpanFeatureComponent (atomOwner ⟨6643,by decide⟩) 130 (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) (⟨4187,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6643_0_0v (by simp) n6643_0_0t5
private theorem n6643_0_0j6 : SpanFeatureComponent (atomOwner ⟨6643,by decide⟩) 130 (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) (⟨4187,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6643_0_0v (fun _ => activeSpan130) n6643_0_0t6
private theorem n6643_0_0j7 : SpanFeatureComponent (atomOwner ⟨6643,by decide⟩) 130 (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) (⟨4187,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6643_0_0v (by simp) n6643_0_0t7
private theorem n6643_0_0j8 : SpanFeatureComponent (atomOwner ⟨6643,by decide⟩) 130 (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) (⟨4187,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6643_0_0v (by simp) n6643_0_0t8
private theorem n6643_0_0j9 : SpanFeatureComponent (atomOwner ⟨6643,by decide⟩) 130 (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) (⟨4187,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6643_0_0v (by simp) n6643_0_0t9
private theorem n6643_0_0j4 : SpanFeatureComponent (atomOwner ⟨6643,by decide⟩) 130 (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) (⟨4187,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6643_valid endpointValue6644_valid endpointPass6643_4
private theorem n6643_0_0j10 : SpanFeatureComponent (atomOwner ⟨6643,by decide⟩) 130 (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) (⟨4187,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6643_valid endpointValue6644_valid endpointPass6643_10
theorem atomReplay6643 : Numerics.SpanFeatureBounds (atomOwner ⟨6643,by decide⟩) (atomSpan ⟨6643,by decide⟩) (atomLeft ⟨6643,by decide⟩) (atomRight ⟨6643,by decide⟩) := by
  have hs : atomSpan ⟨6643,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6643,by decide⟩ = (⟨5926956941,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6643,by decide⟩ = (⟨4187,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6643_0_0j0
  · exact n6643_0_0j1
  · exact n6643_0_0j2
  · exact n6643_0_0j3
  · exact n6643_0_0j4
  · exact n6643_0_0j5
  · exact n6643_0_0j6
  · exact n6643_0_0j7
  · exact n6643_0_0j8
  · exact n6643_0_0j9
  · exact n6643_0_0j10
private theorem n6644_0_0j0 : SpanFeatureComponent (atomOwner ⟨6644,by decide⟩) 130 (⟨4187,6400,by decide,by decide⟩ : ℚ) (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6644_0_0v (by simp) n6644_0_0t0
private theorem n6644_0_0j1 : SpanFeatureComponent (atomOwner ⟨6644,by decide⟩) 130 (⟨4187,6400,by decide,by decide⟩ : ℚ) (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6644_0_0v (by simp) n6644_0_0t1
private theorem n6644_0_0j2 : SpanFeatureComponent (atomOwner ⟨6644,by decide⟩) 130 (⟨4187,6400,by decide,by decide⟩ : ℚ) (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6644_0_0v (by simp) n6644_0_0t2
private theorem n6644_0_0j3 : SpanFeatureComponent (atomOwner ⟨6644,by decide⟩) 130 (⟨4187,6400,by decide,by decide⟩ : ℚ) (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6644_0_0v (by simp) n6644_0_0t3
private theorem n6644_0_0j5 : SpanFeatureComponent (atomOwner ⟨6644,by decide⟩) 130 (⟨4187,6400,by decide,by decide⟩ : ℚ) (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6644_0_0v (by simp) n6644_0_0t5
private theorem n6644_0_0j6 : SpanFeatureComponent (atomOwner ⟨6644,by decide⟩) 130 (⟨4187,6400,by decide,by decide⟩ : ℚ) (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6644_0_0v (fun _ => activeSpan130) n6644_0_0t6
private theorem n6644_0_0j7 : SpanFeatureComponent (atomOwner ⟨6644,by decide⟩) 130 (⟨4187,6400,by decide,by decide⟩ : ℚ) (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6644_0_0v (by simp) n6644_0_0t7
private theorem n6644_0_0j8 : SpanFeatureComponent (atomOwner ⟨6644,by decide⟩) 130 (⟨4187,6400,by decide,by decide⟩ : ℚ) (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6644_0_0v (by simp) n6644_0_0t8
private theorem n6644_0_0j9 : SpanFeatureComponent (atomOwner ⟨6644,by decide⟩) 130 (⟨4187,6400,by decide,by decide⟩ : ℚ) (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6644_0_0v (by simp) n6644_0_0t9
private theorem n6644_0_0j4 : SpanFeatureComponent (atomOwner ⟨6644,by decide⟩) 130 (⟨4187,6400,by decide,by decide⟩ : ℚ) (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6644_valid endpointValue6645_valid endpointPass6644_4
private theorem n6644_0_0j10 : SpanFeatureComponent (atomOwner ⟨6644,by decide⟩) 130 (⟨4187,6400,by decide,by decide⟩ : ℚ) (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6644_valid endpointValue6645_valid endpointPass6644_10
theorem atomReplay6644 : Numerics.SpanFeatureBounds (atomOwner ⟨6644,by decide⟩) (atomSpan ⟨6644,by decide⟩) (atomLeft ⟨6644,by decide⟩) (atomRight ⟨6644,by decide⟩) := by
  have hs : atomSpan ⟨6644,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6644,by decide⟩ = (⟨4187,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6644,by decide⟩ = (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6644_0_0j0
  · exact n6644_0_0j1
  · exact n6644_0_0j2
  · exact n6644_0_0j3
  · exact n6644_0_0j4
  · exact n6644_0_0j5
  · exact n6644_0_0j6
  · exact n6644_0_0j7
  · exact n6644_0_0j8
  · exact n6644_0_0j9
  · exact n6644_0_0j10
private theorem n6645_0_0j0 : SpanFeatureComponent (atomOwner ⟨6645,by decide⟩) 130 (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6645_0_0v (by simp) n6645_0_0t0
private theorem n6645_0_0j1 : SpanFeatureComponent (atomOwner ⟨6645,by decide⟩) 130 (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6645_0_0v (by simp) n6645_0_0t1
private theorem n6645_0_0j2 : SpanFeatureComponent (atomOwner ⟨6645,by decide⟩) 130 (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6645_0_0v (by simp) n6645_0_0t2
private theorem n6645_0_0j3 : SpanFeatureComponent (atomOwner ⟨6645,by decide⟩) 130 (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6645_0_0v (by simp) n6645_0_0t3
private theorem n6645_0_0j5 : SpanFeatureComponent (atomOwner ⟨6645,by decide⟩) 130 (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6645_0_0v (by simp) n6645_0_0t5
private theorem n6645_0_0j6 : SpanFeatureComponent (atomOwner ⟨6645,by decide⟩) 130 (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6645_0_0v (fun _ => activeSpan130) n6645_0_0t6
private theorem n6645_0_0j7 : SpanFeatureComponent (atomOwner ⟨6645,by decide⟩) 130 (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6645_0_0v (by simp) n6645_0_0t7
private theorem n6645_0_0j8 : SpanFeatureComponent (atomOwner ⟨6645,by decide⟩) 130 (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6645_0_0v (by simp) n6645_0_0t8
private theorem n6645_0_0j9 : SpanFeatureComponent (atomOwner ⟨6645,by decide⟩) 130 (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6645_0_0v (by simp) n6645_0_0t9
private theorem n6645_0_0j4 : SpanFeatureComponent (atomOwner ⟨6645,by decide⟩) 130 (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6645_valid endpointValue6646_valid endpointPass6645_4
private theorem n6645_0_0j10 : SpanFeatureComponent (atomOwner ⟨6645,by decide⟩) 130 (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6645_valid endpointValue6646_valid endpointPass6645_10
theorem atomReplay6645 : Numerics.SpanFeatureBounds (atomOwner ⟨6645,by decide⟩) (atomSpan ⟨6645,by decide⟩) (atomLeft ⟨6645,by decide⟩) (atomRight ⟨6645,by decide⟩) := by
  have hs : atomSpan ⟨6645,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6645,by decide⟩ = (⟨5927089651,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6645,by decide⟩ = (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6645_0_0j0
  · exact n6645_0_0j1
  · exact n6645_0_0j2
  · exact n6645_0_0j3
  · exact n6645_0_0j4
  · exact n6645_0_0j5
  · exact n6645_0_0j6
  · exact n6645_0_0j7
  · exact n6645_0_0j8
  · exact n6645_0_0j9
  · exact n6645_0_0j10
private theorem n6646_0_0j0 : SpanFeatureComponent (atomOwner ⟨6646,by decide⟩) 130 (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6646_0_0v (by simp) n6646_0_0t0
private theorem n6646_0_0j1 : SpanFeatureComponent (atomOwner ⟨6646,by decide⟩) 130 (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6646_0_0v (by simp) n6646_0_0t1
private theorem n6646_0_0j2 : SpanFeatureComponent (atomOwner ⟨6646,by decide⟩) 130 (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6646_0_0v (by simp) n6646_0_0t2
private theorem n6646_0_0j3 : SpanFeatureComponent (atomOwner ⟨6646,by decide⟩) 130 (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6646_0_0v (by simp) n6646_0_0t3
private theorem n6646_0_0j5 : SpanFeatureComponent (atomOwner ⟨6646,by decide⟩) 130 (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6646_0_0v (by simp) n6646_0_0t5
private theorem n6646_0_0j6 : SpanFeatureComponent (atomOwner ⟨6646,by decide⟩) 130 (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6646_0_0v (fun _ => activeSpan130) n6646_0_0t6
private theorem n6646_0_0j7 : SpanFeatureComponent (atomOwner ⟨6646,by decide⟩) 130 (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6646_0_0v (by simp) n6646_0_0t7
private theorem n6646_0_0j8 : SpanFeatureComponent (atomOwner ⟨6646,by decide⟩) 130 (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6646_0_0v (by simp) n6646_0_0t8
private theorem n6646_0_0j9 : SpanFeatureComponent (atomOwner ⟨6646,by decide⟩) 130 (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6646_0_0v (by simp) n6646_0_0t9
private theorem n6646_0_0j4 : SpanFeatureComponent (atomOwner ⟨6646,by decide⟩) 130 (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6646_valid endpointValue6647_valid endpointPass6646_4
private theorem n6646_0_0j10 : SpanFeatureComponent (atomOwner ⟨6646,by decide⟩) 130 (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6646_valid endpointValue6647_valid endpointPass6646_10
theorem atomReplay6646 : Numerics.SpanFeatureBounds (atomOwner ⟨6646,by decide⟩) (atomSpan ⟨6646,by decide⟩) (atomLeft ⟨6646,by decide⟩) (atomRight ⟨6646,by decide⟩) := by
  have hs : atomSpan ⟨6646,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6646,by decide⟩ = (⟨3704472287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6646,by decide⟩ = (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6646_0_0j0
  · exact n6646_0_0j1
  · exact n6646_0_0j2
  · exact n6646_0_0j3
  · exact n6646_0_0j4
  · exact n6646_0_0j5
  · exact n6646_0_0j6
  · exact n6646_0_0j7
  · exact n6646_0_0j8
  · exact n6646_0_0j9
  · exact n6646_0_0j10
private theorem n6647_0_0j0 : SpanFeatureComponent (atomOwner ⟨6647,by decide⟩) 130 (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) (⟨92613859,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6647_0_0v (by simp) n6647_0_0t0
private theorem n6647_0_0j1 : SpanFeatureComponent (atomOwner ⟨6647,by decide⟩) 130 (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) (⟨92613859,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6647_0_0v (by simp) n6647_0_0t1
private theorem n6647_0_0j2 : SpanFeatureComponent (atomOwner ⟨6647,by decide⟩) 130 (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) (⟨92613859,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6647_0_0v (by simp) n6647_0_0t2
private theorem n6647_0_0j3 : SpanFeatureComponent (atomOwner ⟨6647,by decide⟩) 130 (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) (⟨92613859,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6647_0_0v (by simp) n6647_0_0t3
private theorem n6647_0_0j5 : SpanFeatureComponent (atomOwner ⟨6647,by decide⟩) 130 (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) (⟨92613859,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6647_0_0v (by simp) n6647_0_0t5
private theorem n6647_0_0j6 : SpanFeatureComponent (atomOwner ⟨6647,by decide⟩) 130 (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) (⟨92613859,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6647_0_0v (fun _ => activeSpan130) n6647_0_0t6
private theorem n6647_0_0j7 : SpanFeatureComponent (atomOwner ⟨6647,by decide⟩) 130 (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) (⟨92613859,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6647_0_0v (by simp) n6647_0_0t7
private theorem n6647_0_0j8 : SpanFeatureComponent (atomOwner ⟨6647,by decide⟩) 130 (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) (⟨92613859,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6647_0_0v (by simp) n6647_0_0t8
private theorem n6647_0_0j9 : SpanFeatureComponent (atomOwner ⟨6647,by decide⟩) 130 (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) (⟨92613859,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6647_0_0v (by simp) n6647_0_0t9
private theorem n6647_0_0j4 : SpanFeatureComponent (atomOwner ⟨6647,by decide⟩) 130 (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) (⟨92613859,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6647_valid endpointValue6648_valid endpointPass6647_4
private theorem n6647_0_0j10 : SpanFeatureComponent (atomOwner ⟨6647,by decide⟩) 130 (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) (⟨92613859,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6647_valid endpointValue6648_valid endpointPass6647_10
theorem atomReplay6647 : Numerics.SpanFeatureBounds (atomOwner ⟨6647,by decide⟩) (atomSpan ⟨6647,by decide⟩) (atomLeft ⟨6647,by decide⟩) (atomRight ⟨6647,by decide⟩) := by
  have hs : atomSpan ⟨6647,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6647,by decide⟩ = (⟨1097633599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6647,by decide⟩ = (⟨92613859,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6647_0_0j0
  · exact n6647_0_0j1
  · exact n6647_0_0j2
  · exact n6647_0_0j3
  · exact n6647_0_0j4
  · exact n6647_0_0j5
  · exact n6647_0_0j6
  · exact n6647_0_0j7
  · exact n6647_0_0j8
  · exact n6647_0_0j9
  · exact n6647_0_0j10
private theorem n6648_0_0j0 : SpanFeatureComponent (atomOwner ⟨6648,by decide⟩) 130 (⟨92613859,141557760,by decide,by decide⟩ : ℚ) (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6648_0_0v (by simp) n6648_0_0t0
private theorem n6648_0_0j1 : SpanFeatureComponent (atomOwner ⟨6648,by decide⟩) 130 (⟨92613859,141557760,by decide,by decide⟩ : ℚ) (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6648_0_0v (by simp) n6648_0_0t1
private theorem n6648_0_0j2 : SpanFeatureComponent (atomOwner ⟨6648,by decide⟩) 130 (⟨92613859,141557760,by decide,by decide⟩ : ℚ) (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6648_0_0v (by simp) n6648_0_0t2
private theorem n6648_0_0j3 : SpanFeatureComponent (atomOwner ⟨6648,by decide⟩) 130 (⟨92613859,141557760,by decide,by decide⟩ : ℚ) (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6648_0_0v (by simp) n6648_0_0t3
private theorem n6648_0_0j5 : SpanFeatureComponent (atomOwner ⟨6648,by decide⟩) 130 (⟨92613859,141557760,by decide,by decide⟩ : ℚ) (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6648_0_0v (by simp) n6648_0_0t5
private theorem n6648_0_0j6 : SpanFeatureComponent (atomOwner ⟨6648,by decide⟩) 130 (⟨92613859,141557760,by decide,by decide⟩ : ℚ) (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6648_0_0v (fun _ => activeSpan130) n6648_0_0t6
private theorem n6648_0_0j7 : SpanFeatureComponent (atomOwner ⟨6648,by decide⟩) 130 (⟨92613859,141557760,by decide,by decide⟩ : ℚ) (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6648_0_0v (by simp) n6648_0_0t7
private theorem n6648_0_0j8 : SpanFeatureComponent (atomOwner ⟨6648,by decide⟩) 130 (⟨92613859,141557760,by decide,by decide⟩ : ℚ) (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6648_0_0v (by simp) n6648_0_0t8
private theorem n6648_0_0j9 : SpanFeatureComponent (atomOwner ⟨6648,by decide⟩) 130 (⟨92613859,141557760,by decide,by decide⟩ : ℚ) (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6648_0_0v (by simp) n6648_0_0t9
private theorem n6648_0_0j4 : SpanFeatureComponent (atomOwner ⟨6648,by decide⟩) 130 (⟨92613859,141557760,by decide,by decide⟩ : ℚ) (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6648_valid endpointValue6649_valid endpointPass6648_4
private theorem n6648_0_0j10 : SpanFeatureComponent (atomOwner ⟨6648,by decide⟩) 130 (⟨92613859,141557760,by decide,by decide⟩ : ℚ) (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6648_valid endpointValue6649_valid endpointPass6648_10
theorem atomReplay6648 : Numerics.SpanFeatureBounds (atomOwner ⟨6648,by decide⟩) (atomSpan ⟨6648,by decide⟩) (atomLeft ⟨6648,by decide⟩) (atomRight ⟨6648,by decide⟩) := by
  have hs : atomSpan ⟨6648,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6648,by decide⟩ = (⟨92613859,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6648,by decide⟩ = (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6648_0_0j0
  · exact n6648_0_0j1
  · exact n6648_0_0j2
  · exact n6648_0_0j3
  · exact n6648_0_0j4
  · exact n6648_0_0j5
  · exact n6648_0_0j6
  · exact n6648_0_0j7
  · exact n6648_0_0j8
  · exact n6648_0_0j9
  · exact n6648_0_0j10
private theorem n6649_0_0j0 : SpanFeatureComponent (atomOwner ⟨6649,by decide⟩) 130 (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) (⟨27441747,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6649_0_0v (by simp) n6649_0_0t0
private theorem n6649_0_0j1 : SpanFeatureComponent (atomOwner ⟨6649,by decide⟩) 130 (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) (⟨27441747,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6649_0_0v (by simp) n6649_0_0t1
private theorem n6649_0_0j2 : SpanFeatureComponent (atomOwner ⟨6649,by decide⟩) 130 (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) (⟨27441747,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6649_0_0v (by simp) n6649_0_0t2
private theorem n6649_0_0j3 : SpanFeatureComponent (atomOwner ⟨6649,by decide⟩) 130 (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) (⟨27441747,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6649_0_0v (by simp) n6649_0_0t3
private theorem n6649_0_0j5 : SpanFeatureComponent (atomOwner ⟨6649,by decide⟩) 130 (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) (⟨27441747,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6649_0_0v (by simp) n6649_0_0t5
private theorem n6649_0_0j6 : SpanFeatureComponent (atomOwner ⟨6649,by decide⟩) 130 (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) (⟨27441747,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6649_0_0v (fun _ => activeSpan130) n6649_0_0t6
private theorem n6649_0_0j7 : SpanFeatureComponent (atomOwner ⟨6649,by decide⟩) 130 (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) (⟨27441747,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6649_0_0v (by simp) n6649_0_0t7
private theorem n6649_0_0j8 : SpanFeatureComponent (atomOwner ⟨6649,by decide⟩) 130 (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) (⟨27441747,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6649_0_0v (by simp) n6649_0_0t8
private theorem n6649_0_0j9 : SpanFeatureComponent (atomOwner ⟨6649,by decide⟩) 130 (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) (⟨27441747,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6649_0_0v (by simp) n6649_0_0t9
private theorem n6649_0_0j4 : SpanFeatureComponent (atomOwner ⟨6649,by decide⟩) 130 (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) (⟨27441747,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6649_valid endpointValue6650_valid endpointPass6649_4
private theorem n6649_0_0j10 : SpanFeatureComponent (atomOwner ⟨6649,by decide⟩) 130 (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) (⟨27441747,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6649_valid endpointValue6650_valid endpointPass6649_10
theorem atomReplay6649 : Numerics.SpanFeatureBounds (atomOwner ⟨6649,by decide⟩) (atomSpan ⟨6649,by decide⟩) (atomLeft ⟨6649,by decide⟩) (atomRight ⟨6649,by decide⟩) := by
  have hs : atomSpan ⟨6649,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6649,by decide⟩ = (⟨29636761411,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6649,by decide⟩ = (⟨27441747,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6649_0_0j0
  · exact n6649_0_0j1
  · exact n6649_0_0j2
  · exact n6649_0_0j3
  · exact n6649_0_0j4
  · exact n6649_0_0j5
  · exact n6649_0_0j6
  · exact n6649_0_0j7
  · exact n6649_0_0j8
  · exact n6649_0_0j9
  · exact n6649_0_0j10
private theorem n6650_0_0j0 : SpanFeatureComponent (atomOwner ⟨6650,by decide⟩) 130 (⟨27441747,41943040,by decide,by decide⟩ : ℚ) (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6650_0_0v (by simp) n6650_0_0t0
private theorem n6650_0_0j1 : SpanFeatureComponent (atomOwner ⟨6650,by decide⟩) 130 (⟨27441747,41943040,by decide,by decide⟩ : ℚ) (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6650_0_0v (by simp) n6650_0_0t1
private theorem n6650_0_0j2 : SpanFeatureComponent (atomOwner ⟨6650,by decide⟩) 130 (⟨27441747,41943040,by decide,by decide⟩ : ℚ) (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6650_0_0v (by simp) n6650_0_0t2
private theorem n6650_0_0j3 : SpanFeatureComponent (atomOwner ⟨6650,by decide⟩) 130 (⟨27441747,41943040,by decide,by decide⟩ : ℚ) (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6650_0_0v (by simp) n6650_0_0t3
private theorem n6650_0_0j5 : SpanFeatureComponent (atomOwner ⟨6650,by decide⟩) 130 (⟨27441747,41943040,by decide,by decide⟩ : ℚ) (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6650_0_0v (by simp) n6650_0_0t5
private theorem n6650_0_0j6 : SpanFeatureComponent (atomOwner ⟨6650,by decide⟩) 130 (⟨27441747,41943040,by decide,by decide⟩ : ℚ) (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6650_0_0v (fun _ => activeSpan130) n6650_0_0t6
private theorem n6650_0_0j7 : SpanFeatureComponent (atomOwner ⟨6650,by decide⟩) 130 (⟨27441747,41943040,by decide,by decide⟩ : ℚ) (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6650_0_0v (by simp) n6650_0_0t7
private theorem n6650_0_0j8 : SpanFeatureComponent (atomOwner ⟨6650,by decide⟩) 130 (⟨27441747,41943040,by decide,by decide⟩ : ℚ) (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6650_0_0v (by simp) n6650_0_0t8
private theorem n6650_0_0j9 : SpanFeatureComponent (atomOwner ⟨6650,by decide⟩) 130 (⟨27441747,41943040,by decide,by decide⟩ : ℚ) (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6650_0_0v (by simp) n6650_0_0t9
private theorem n6650_0_0j4 : SpanFeatureComponent (atomOwner ⟨6650,by decide⟩) 130 (⟨27441747,41943040,by decide,by decide⟩ : ℚ) (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6650_valid endpointValue6651_valid endpointPass6650_4
private theorem n6650_0_0j10 : SpanFeatureComponent (atomOwner ⟨6650,by decide⟩) 130 (⟨27441747,41943040,by decide,by decide⟩ : ℚ) (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6650_valid endpointValue6651_valid endpointPass6650_10
theorem atomReplay6650 : Numerics.SpanFeatureBounds (atomOwner ⟨6650,by decide⟩) (atomSpan ⟨6650,by decide⟩) (atomLeft ⟨6650,by decide⟩) (atomRight ⟨6650,by decide⟩) := by
  have hs : atomSpan ⟨6650,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6650,by decide⟩ = (⟨27441747,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6650,by decide⟩ = (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6650_0_0j0
  · exact n6650_0_0j1
  · exact n6650_0_0j2
  · exact n6650_0_0j3
  · exact n6650_0_0j4
  · exact n6650_0_0j5
  · exact n6650_0_0j6
  · exact n6650_0_0j7
  · exact n6650_0_0j8
  · exact n6650_0_0j9
  · exact n6650_0_0j10
private theorem n6651_0_0j0 : SpanFeatureComponent (atomOwner ⟨6651,by decide⟩) 130 (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) (⟨57886199,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6651_0_0v (by simp) n6651_0_0t0
private theorem n6651_0_0j1 : SpanFeatureComponent (atomOwner ⟨6651,by decide⟩) 130 (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) (⟨57886199,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6651_0_0v (by simp) n6651_0_0t1
private theorem n6651_0_0j2 : SpanFeatureComponent (atomOwner ⟨6651,by decide⟩) 130 (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) (⟨57886199,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6651_0_0v (by simp) n6651_0_0t2
private theorem n6651_0_0j3 : SpanFeatureComponent (atomOwner ⟨6651,by decide⟩) 130 (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) (⟨57886199,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6651_0_0v (by simp) n6651_0_0t3
private theorem n6651_0_0j5 : SpanFeatureComponent (atomOwner ⟨6651,by decide⟩) 130 (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) (⟨57886199,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6651_0_0v (by simp) n6651_0_0t5
private theorem n6651_0_0j6 : SpanFeatureComponent (atomOwner ⟨6651,by decide⟩) 130 (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) (⟨57886199,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6651_0_0v (fun _ => activeSpan130) n6651_0_0t6
private theorem n6651_0_0j7 : SpanFeatureComponent (atomOwner ⟨6651,by decide⟩) 130 (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) (⟨57886199,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6651_0_0v (by simp) n6651_0_0t7
private theorem n6651_0_0j8 : SpanFeatureComponent (atomOwner ⟨6651,by decide⟩) 130 (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) (⟨57886199,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6651_0_0v (by simp) n6651_0_0t8
private theorem n6651_0_0j9 : SpanFeatureComponent (atomOwner ⟨6651,by decide⟩) 130 (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) (⟨57886199,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6651_0_0v (by simp) n6651_0_0t9
private theorem n6651_0_0j4 : SpanFeatureComponent (atomOwner ⟨6651,by decide⟩) 130 (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) (⟨57886199,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6651_valid endpointValue6652_valid endpointPass6651_4
private theorem n6651_0_0j10 : SpanFeatureComponent (atomOwner ⟨6651,by decide⟩) 130 (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) (⟨57886199,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6651_valid endpointValue6652_valid endpointPass6651_10
theorem atomReplay6651 : Numerics.SpanFeatureBounds (atomOwner ⟨6651,by decide⟩) (atomSpan ⟨6651,by decide⟩) (atomLeft ⟨6651,by decide⟩) (atomRight ⟨6651,by decide⟩) := by
  have hs : atomSpan ⟨6651,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6651,by decide⟩ = (⟨29637410921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6651,by decide⟩ = (⟨57886199,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6651_0_0j0
  · exact n6651_0_0j1
  · exact n6651_0_0j2
  · exact n6651_0_0j3
  · exact n6651_0_0j4
  · exact n6651_0_0j5
  · exact n6651_0_0j6
  · exact n6651_0_0j7
  · exact n6651_0_0j8
  · exact n6651_0_0j9
  · exact n6651_0_0j10
private theorem n6652_0_0j0 : SpanFeatureComponent (atomOwner ⟨6652,by decide⟩) 130 (⟨57886199,88473600,by decide,by decide⟩ : ℚ) (⟨219541153,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6652_0_0v (by simp) n6652_0_0t0
private theorem n6652_0_0j1 : SpanFeatureComponent (atomOwner ⟨6652,by decide⟩) 130 (⟨57886199,88473600,by decide,by decide⟩ : ℚ) (⟨219541153,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6652_0_0v (by simp) n6652_0_0t1
private theorem n6652_0_0j2 : SpanFeatureComponent (atomOwner ⟨6652,by decide⟩) 130 (⟨57886199,88473600,by decide,by decide⟩ : ℚ) (⟨219541153,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6652_0_0v (by simp) n6652_0_0t2
private theorem n6652_0_0j3 : SpanFeatureComponent (atomOwner ⟨6652,by decide⟩) 130 (⟨57886199,88473600,by decide,by decide⟩ : ℚ) (⟨219541153,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6652_0_0v (by simp) n6652_0_0t3
private theorem n6652_0_0j5 : SpanFeatureComponent (atomOwner ⟨6652,by decide⟩) 130 (⟨57886199,88473600,by decide,by decide⟩ : ℚ) (⟨219541153,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6652_0_0v (by simp) n6652_0_0t5
private theorem n6652_0_0j6 : SpanFeatureComponent (atomOwner ⟨6652,by decide⟩) 130 (⟨57886199,88473600,by decide,by decide⟩ : ℚ) (⟨219541153,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6652_0_0v (fun _ => activeSpan130) n6652_0_0t6
private theorem n6652_0_0j7 : SpanFeatureComponent (atomOwner ⟨6652,by decide⟩) 130 (⟨57886199,88473600,by decide,by decide⟩ : ℚ) (⟨219541153,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6652_0_0v (by simp) n6652_0_0t7
private theorem n6652_0_0j8 : SpanFeatureComponent (atomOwner ⟨6652,by decide⟩) 130 (⟨57886199,88473600,by decide,by decide⟩ : ℚ) (⟨219541153,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6652_0_0v (by simp) n6652_0_0t8
private theorem n6652_0_0j9 : SpanFeatureComponent (atomOwner ⟨6652,by decide⟩) 130 (⟨57886199,88473600,by decide,by decide⟩ : ℚ) (⟨219541153,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6652_0_0v (by simp) n6652_0_0t9
private theorem n6652_0_0j4 : SpanFeatureComponent (atomOwner ⟨6652,by decide⟩) 130 (⟨57886199,88473600,by decide,by decide⟩ : ℚ) (⟨219541153,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6652_valid endpointValue6653_valid endpointPass6652_4
private theorem n6652_0_0j10 : SpanFeatureComponent (atomOwner ⟨6652,by decide⟩) 130 (⟨57886199,88473600,by decide,by decide⟩ : ℚ) (⟨219541153,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6652_valid endpointValue6653_valid endpointPass6652_10
theorem atomReplay6652 : Numerics.SpanFeatureBounds (atomOwner ⟨6652,by decide⟩) (atomSpan ⟨6652,by decide⟩) (atomLeft ⟨6652,by decide⟩) (atomRight ⟨6652,by decide⟩) := by
  have hs : atomSpan ⟨6652,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6652,by decide⟩ = (⟨57886199,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6652,by decide⟩ = (⟨219541153,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6652_0_0j0
  · exact n6652_0_0j1
  · exact n6652_0_0j2
  · exact n6652_0_0j3
  · exact n6652_0_0j4
  · exact n6652_0_0j5
  · exact n6652_0_0j6
  · exact n6652_0_0j7
  · exact n6652_0_0j8
  · exact n6652_0_0j9
  · exact n6652_0_0j10
private theorem n6653_0_0j0 : SpanFeatureComponent (atomOwner ⟨6653,by decide⟩) 130 (⟨219541153,335544320,by decide,by decide⟩ : ℚ) (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6653_0_0v (by simp) n6653_0_0t0
private theorem n6653_0_0j1 : SpanFeatureComponent (atomOwner ⟨6653,by decide⟩) 130 (⟨219541153,335544320,by decide,by decide⟩ : ℚ) (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6653_0_0v (by simp) n6653_0_0t1
private theorem n6653_0_0j2 : SpanFeatureComponent (atomOwner ⟨6653,by decide⟩) 130 (⟨219541153,335544320,by decide,by decide⟩ : ℚ) (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6653_0_0v (by simp) n6653_0_0t2
private theorem n6653_0_0j3 : SpanFeatureComponent (atomOwner ⟨6653,by decide⟩) 130 (⟨219541153,335544320,by decide,by decide⟩ : ℚ) (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6653_0_0v (by simp) n6653_0_0t3
private theorem n6653_0_0j5 : SpanFeatureComponent (atomOwner ⟨6653,by decide⟩) 130 (⟨219541153,335544320,by decide,by decide⟩ : ℚ) (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6653_0_0v (by simp) n6653_0_0t5
private theorem n6653_0_0j6 : SpanFeatureComponent (atomOwner ⟨6653,by decide⟩) 130 (⟨219541153,335544320,by decide,by decide⟩ : ℚ) (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6653_0_0v (fun _ => activeSpan130) n6653_0_0t6
private theorem n6653_0_0j7 : SpanFeatureComponent (atomOwner ⟨6653,by decide⟩) 130 (⟨219541153,335544320,by decide,by decide⟩ : ℚ) (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6653_0_0v (by simp) n6653_0_0t7
private theorem n6653_0_0j8 : SpanFeatureComponent (atomOwner ⟨6653,by decide⟩) 130 (⟨219541153,335544320,by decide,by decide⟩ : ℚ) (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6653_0_0v (by simp) n6653_0_0t8
private theorem n6653_0_0j9 : SpanFeatureComponent (atomOwner ⟨6653,by decide⟩) 130 (⟨219541153,335544320,by decide,by decide⟩ : ℚ) (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6653_0_0v (by simp) n6653_0_0t9
private theorem n6653_0_0j4 : SpanFeatureComponent (atomOwner ⟨6653,by decide⟩) 130 (⟨219541153,335544320,by decide,by decide⟩ : ℚ) (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6653_valid endpointValue6654_valid endpointPass6653_4
private theorem n6653_0_0j10 : SpanFeatureComponent (atomOwner ⟨6653,by decide⟩) 130 (⟨219541153,335544320,by decide,by decide⟩ : ℚ) (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6653_valid endpointValue6654_valid endpointPass6653_10
theorem atomReplay6653 : Numerics.SpanFeatureBounds (atomOwner ⟨6653,by decide⟩) (atomSpan ⟨6653,by decide⟩) (atomLeft ⟨6653,by decide⟩) (atomRight ⟨6653,by decide⟩) := by
  have hs : atomSpan ⟨6653,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6653,by decide⟩ = (⟨219541153,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6653,by decide⟩ = (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6653_0_0j0
  · exact n6653_0_0j1
  · exact n6653_0_0j2
  · exact n6653_0_0j3
  · exact n6653_0_0j4
  · exact n6653_0_0j5
  · exact n6653_0_0j6
  · exact n6653_0_0j7
  · exact n6653_0_0j8
  · exact n6653_0_0j9
  · exact n6653_0_0j10
private theorem n6654_0_0j0 : SpanFeatureComponent (atomOwner ⟨6654,by decide⟩) 130 (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6654_0_0v (by simp) n6654_0_0t0
private theorem n6654_0_0j1 : SpanFeatureComponent (atomOwner ⟨6654,by decide⟩) 130 (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6654_0_0v (by simp) n6654_0_0t1
private theorem n6654_0_0j2 : SpanFeatureComponent (atomOwner ⟨6654,by decide⟩) 130 (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6654_0_0v (by simp) n6654_0_0t2
private theorem n6654_0_0j3 : SpanFeatureComponent (atomOwner ⟨6654,by decide⟩) 130 (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6654_0_0v (by simp) n6654_0_0t3
private theorem n6654_0_0j5 : SpanFeatureComponent (atomOwner ⟨6654,by decide⟩) 130 (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6654_0_0v (by simp) n6654_0_0t5
private theorem n6654_0_0j6 : SpanFeatureComponent (atomOwner ⟨6654,by decide⟩) 130 (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6654_0_0v (fun _ => activeSpan130) n6654_0_0t6
private theorem n6654_0_0j7 : SpanFeatureComponent (atomOwner ⟨6654,by decide⟩) 130 (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6654_0_0v (by simp) n6654_0_0t7
private theorem n6654_0_0j8 : SpanFeatureComponent (atomOwner ⟨6654,by decide⟩) 130 (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6654_0_0v (by simp) n6654_0_0t8
private theorem n6654_0_0j9 : SpanFeatureComponent (atomOwner ⟨6654,by decide⟩) 130 (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6654_0_0v (by simp) n6654_0_0t9
private theorem n6654_0_0j4 : SpanFeatureComponent (atomOwner ⟨6654,by decide⟩) 130 (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6654_valid endpointValue6655_valid endpointPass6654_4
private theorem n6654_0_0j10 : SpanFeatureComponent (atomOwner ⟨6654,by decide⟩) 130 (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6654_valid endpointValue6655_valid endpointPass6654_10
theorem atomReplay6654 : Numerics.SpanFeatureBounds (atomOwner ⟨6654,by decide⟩) (atomSpan ⟨6654,by decide⟩) (atomLeft ⟨6654,by decide⟩) (atomRight ⟨6654,by decide⟩) := by
  have hs : atomSpan ⟨6654,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6654,by decide⟩ = (⟨3704797027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6654,by decide⟩ = (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6654_0_0j0
  · exact n6654_0_0j1
  · exact n6654_0_0j2
  · exact n6654_0_0j3
  · exact n6654_0_0j4
  · exact n6654_0_0j5
  · exact n6654_0_0j6
  · exact n6654_0_0j7
  · exact n6654_0_0j8
  · exact n6654_0_0j9
  · exact n6654_0_0j10
private theorem n6655_0_0j0 : SpanFeatureComponent (atomOwner ⟨6655,by decide⟩) 130 (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) (⟨17152207,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6655_0_0v (by simp) n6655_0_0t0
private theorem n6655_0_0j1 : SpanFeatureComponent (atomOwner ⟨6655,by decide⟩) 130 (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) (⟨17152207,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6655_0_0v (by simp) n6655_0_0t1
private theorem n6655_0_0j2 : SpanFeatureComponent (atomOwner ⟨6655,by decide⟩) 130 (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) (⟨17152207,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6655_0_0v (by simp) n6655_0_0t2
private theorem n6655_0_0j3 : SpanFeatureComponent (atomOwner ⟨6655,by decide⟩) 130 (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) (⟨17152207,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6655_0_0v (by simp) n6655_0_0t3
private theorem n6655_0_0j5 : SpanFeatureComponent (atomOwner ⟨6655,by decide⟩) 130 (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) (⟨17152207,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6655_0_0v (by simp) n6655_0_0t5
private theorem n6655_0_0j6 : SpanFeatureComponent (atomOwner ⟨6655,by decide⟩) 130 (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) (⟨17152207,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6655_0_0v (fun _ => activeSpan130) n6655_0_0t6
private theorem n6655_0_0j7 : SpanFeatureComponent (atomOwner ⟨6655,by decide⟩) 130 (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) (⟨17152207,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6655_0_0v (by simp) n6655_0_0t7
private theorem n6655_0_0j8 : SpanFeatureComponent (atomOwner ⟨6655,by decide⟩) 130 (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) (⟨17152207,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6655_0_0v (by simp) n6655_0_0t8
private theorem n6655_0_0j9 : SpanFeatureComponent (atomOwner ⟨6655,by decide⟩) 130 (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) (⟨17152207,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6655_0_0v (by simp) n6655_0_0t9
private theorem n6655_0_0j4 : SpanFeatureComponent (atomOwner ⟨6655,by decide⟩) 130 (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) (⟨17152207,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6655_valid endpointValue6656_valid endpointPass6655_4
private theorem n6655_0_0j10 : SpanFeatureComponent (atomOwner ⟨6655,by decide⟩) 130 (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) (⟨17152207,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6655_valid endpointValue6656_valid endpointPass6655_10
theorem atomReplay6655 : Numerics.SpanFeatureBounds (atomOwner ⟨6655,by decide⟩) (atomSpan ⟨6655,by decide⟩) (atomLeft ⟨6655,by decide⟩) (atomRight ⟨6655,by decide⟩) := by
  have hs : atomSpan ⟨6655,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6655,by decide⟩ = (⟨5927739113,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6655,by decide⟩ = (⟨17152207,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6655_0_0j0
  · exact n6655_0_0j1
  · exact n6655_0_0j2
  · exact n6655_0_0j3
  · exact n6655_0_0j4
  · exact n6655_0_0j5
  · exact n6655_0_0j6
  · exact n6655_0_0j7
  · exact n6655_0_0j8
  · exact n6655_0_0j9
  · exact n6655_0_0j10

theorem replayPart207 : CoversIndices AtomReplayed 6624 6656 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6624 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6624
  · intro h
    exact atomReplay6625
  · intro h
    exact atomReplay6626
  · intro h
    exact atomReplay6627
  · intro h
    exact atomReplay6628
  · intro h
    exact atomReplay6629
  · intro h
    exact atomReplay6630
  · intro h
    exact atomReplay6631
  · intro h
    exact atomReplay6632
  · intro h
    exact atomReplay6633
  · intro h
    exact atomReplay6634
  · intro h
    exact atomReplay6635
  · intro h
    exact atomReplay6636
  · intro h
    exact atomReplay6637
  · intro h
    exact atomReplay6638
  · intro h
    exact atomReplay6639
  · intro h
    exact atomReplay6640
  · intro h
    exact atomReplay6641
  · intro h
    exact atomReplay6642
  · intro h
    exact atomReplay6643
  · intro h
    exact atomReplay6644
  · intro h
    exact atomReplay6645
  · intro h
    exact atomReplay6646
  · intro h
    exact atomReplay6647
  · intro h
    exact atomReplay6648
  · intro h
    exact atomReplay6649
  · intro h
    exact atomReplay6650
  · intro h
    exact atomReplay6651
  · intro h
    exact atomReplay6652
  · intro h
    exact atomReplay6653
  · intro h
    exact atomReplay6654
  · intro h
    exact atomReplay6655
end Frankl.CertificateFeature
