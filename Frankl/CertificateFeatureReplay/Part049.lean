import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part049
import Frankl.CertificateFeatureReplay.Part047
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1568_0_0j0 : SpanFeatureComponent (atomOwner ⟨1568,by decide⟩) 122 (⟨128536233,209715200,by decide,by decide⟩ : ℚ) (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1568_0_0v (by simp) n1568_0_0t0
private theorem n1568_0_0j1 : SpanFeatureComponent (atomOwner ⟨1568,by decide⟩) 122 (⟨128536233,209715200,by decide,by decide⟩ : ℚ) (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1568_0_0v (by simp) n1568_0_0t1
private theorem n1568_0_0j2 : SpanFeatureComponent (atomOwner ⟨1568,by decide⟩) 122 (⟨128536233,209715200,by decide,by decide⟩ : ℚ) (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1568_0_0v (by simp) n1568_0_0t2
private theorem n1568_0_0j3 : SpanFeatureComponent (atomOwner ⟨1568,by decide⟩) 122 (⟨128536233,209715200,by decide,by decide⟩ : ℚ) (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1568_0_0v (by simp) n1568_0_0t3
private theorem n1568_0_0j5 : SpanFeatureComponent (atomOwner ⟨1568,by decide⟩) 122 (⟨128536233,209715200,by decide,by decide⟩ : ℚ) (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1568_0_0v (by simp) n1568_0_0t5
private theorem n1568_0_0j6 : SpanFeatureComponent (atomOwner ⟨1568,by decide⟩) 122 (⟨128536233,209715200,by decide,by decide⟩ : ℚ) (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1568_0_0v (fun _ => activeSpan122) n1568_0_0t6
private theorem n1568_0_0j7 : SpanFeatureComponent (atomOwner ⟨1568,by decide⟩) 122 (⟨128536233,209715200,by decide,by decide⟩ : ℚ) (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1568_0_0v (by simp) n1568_0_0t7
private theorem n1568_0_0j8 : SpanFeatureComponent (atomOwner ⟨1568,by decide⟩) 122 (⟨128536233,209715200,by decide,by decide⟩ : ℚ) (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1568_0_0v (by simp) n1568_0_0t8
private theorem n1568_0_0j9 : SpanFeatureComponent (atomOwner ⟨1568,by decide⟩) 122 (⟨128536233,209715200,by decide,by decide⟩ : ℚ) (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1568_0_0v (by simp) n1568_0_0t9
private theorem n1568_0_0j4 : SpanFeatureComponent (atomOwner ⟨1568,by decide⟩) 122 (⟨128536233,209715200,by decide,by decide⟩ : ℚ) (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1568_valid endpointValue1569_valid endpointPass1568_4
private theorem n1568_0_0j10 : SpanFeatureComponent (atomOwner ⟨1568,by decide⟩) 122 (⟨128536233,209715200,by decide,by decide⟩ : ℚ) (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1568_valid endpointValue1569_valid endpointPass1568_10
theorem atomReplay1568 : Numerics.SpanFeatureBounds (atomOwner ⟨1568,by decide⟩) (atomSpan ⟨1568,by decide⟩) (atomLeft ⟨1568,by decide⟩) (atomRight ⟨1568,by decide⟩) := by
  have hs : atomSpan ⟨1568,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1568,by decide⟩ = (⟨128536233,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1568,by decide⟩ = (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1568_0_0j0
  · exact n1568_0_0j1
  · exact n1568_0_0j2
  · exact n1568_0_0j3
  · exact n1568_0_0j4
  · exact n1568_0_0j5
  · exact n1568_0_0j6
  · exact n1568_0_0j7
  · exact n1568_0_0j8
  · exact n1568_0_0j9
  · exact n1568_0_0j10
private theorem n1569_0_0j0 : SpanFeatureComponent (atomOwner ⟨1569,by decide⟩) 122 (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) (⟨433823437,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1569_0_0v (by simp) n1569_0_0t0
private theorem n1569_0_0j1 : SpanFeatureComponent (atomOwner ⟨1569,by decide⟩) 122 (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) (⟨433823437,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1569_0_0v (by simp) n1569_0_0t1
private theorem n1569_0_0j2 : SpanFeatureComponent (atomOwner ⟨1569,by decide⟩) 122 (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) (⟨433823437,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1569_0_0v (by simp) n1569_0_0t2
private theorem n1569_0_0j3 : SpanFeatureComponent (atomOwner ⟨1569,by decide⟩) 122 (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) (⟨433823437,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1569_0_0v (by simp) n1569_0_0t3
private theorem n1569_0_0j5 : SpanFeatureComponent (atomOwner ⟨1569,by decide⟩) 122 (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) (⟨433823437,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1569_0_0v (by simp) n1569_0_0t5
private theorem n1569_0_0j6 : SpanFeatureComponent (atomOwner ⟨1569,by decide⟩) 122 (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) (⟨433823437,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1569_0_0v (fun _ => activeSpan122) n1569_0_0t6
private theorem n1569_0_0j7 : SpanFeatureComponent (atomOwner ⟨1569,by decide⟩) 122 (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) (⟨433823437,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1569_0_0v (by simp) n1569_0_0t7
private theorem n1569_0_0j8 : SpanFeatureComponent (atomOwner ⟨1569,by decide⟩) 122 (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) (⟨433823437,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1569_0_0v (by simp) n1569_0_0t8
private theorem n1569_0_0j9 : SpanFeatureComponent (atomOwner ⟨1569,by decide⟩) 122 (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) (⟨433823437,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1569_0_0v (by simp) n1569_0_0t9
private theorem n1569_0_0j4 : SpanFeatureComponent (atomOwner ⟨1569,by decide⟩) 122 (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) (⟨433823437,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1569_valid endpointValue1570_valid endpointPass1569_4
private theorem n1569_0_0j10 : SpanFeatureComponent (atomOwner ⟨1569,by decide⟩) 122 (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) (⟨433823437,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1569_valid endpointValue1570_valid endpointPass1569_10
theorem atomReplay1569 : Numerics.SpanFeatureBounds (atomOwner ⟨1569,by decide⟩) (atomSpan ⟨1569,by decide⟩) (atomLeft ⟨1569,by decide⟩) (atomRight ⟨1569,by decide⟩) := by
  have hs : atomSpan ⟨1569,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1569,by decide⟩ = (⟨27764263277,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1569,by decide⟩ = (⟨433823437,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1569_0_0j0
  · exact n1569_0_0j1
  · exact n1569_0_0j2
  · exact n1569_0_0j3
  · exact n1569_0_0j4
  · exact n1569_0_0j5
  · exact n1569_0_0j6
  · exact n1569_0_0j7
  · exact n1569_0_0j8
  · exact n1569_0_0j9
  · exact n1569_0_0j10
private theorem n1570_0_0j0 : SpanFeatureComponent (atomOwner ⟨1570,by decide⟩) 122 (⟨433823437,707788800,by decide,by decide⟩ : ℚ) (⟨205667677,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1570_0_0v (by simp) n1570_0_0t0
private theorem n1570_0_0j1 : SpanFeatureComponent (atomOwner ⟨1570,by decide⟩) 122 (⟨433823437,707788800,by decide,by decide⟩ : ℚ) (⟨205667677,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1570_0_0v (by simp) n1570_0_0t1
private theorem n1570_0_0j2 : SpanFeatureComponent (atomOwner ⟨1570,by decide⟩) 122 (⟨433823437,707788800,by decide,by decide⟩ : ℚ) (⟨205667677,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1570_0_0v (by simp) n1570_0_0t2
private theorem n1570_0_0j3 : SpanFeatureComponent (atomOwner ⟨1570,by decide⟩) 122 (⟨433823437,707788800,by decide,by decide⟩ : ℚ) (⟨205667677,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1570_0_0v (by simp) n1570_0_0t3
private theorem n1570_0_0j5 : SpanFeatureComponent (atomOwner ⟨1570,by decide⟩) 122 (⟨433823437,707788800,by decide,by decide⟩ : ℚ) (⟨205667677,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1570_0_0v (by simp) n1570_0_0t5
private theorem n1570_0_0j6 : SpanFeatureComponent (atomOwner ⟨1570,by decide⟩) 122 (⟨433823437,707788800,by decide,by decide⟩ : ℚ) (⟨205667677,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1570_0_0v (fun _ => activeSpan122) n1570_0_0t6
private theorem n1570_0_0j7 : SpanFeatureComponent (atomOwner ⟨1570,by decide⟩) 122 (⟨433823437,707788800,by decide,by decide⟩ : ℚ) (⟨205667677,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1570_0_0v (by simp) n1570_0_0t7
private theorem n1570_0_0j8 : SpanFeatureComponent (atomOwner ⟨1570,by decide⟩) 122 (⟨433823437,707788800,by decide,by decide⟩ : ℚ) (⟨205667677,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1570_0_0v (by simp) n1570_0_0t8
private theorem n1570_0_0j9 : SpanFeatureComponent (atomOwner ⟨1570,by decide⟩) 122 (⟨433823437,707788800,by decide,by decide⟩ : ℚ) (⟨205667677,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1570_0_0v (by simp) n1570_0_0t9
private theorem n1570_0_0j4 : SpanFeatureComponent (atomOwner ⟨1570,by decide⟩) 122 (⟨433823437,707788800,by decide,by decide⟩ : ℚ) (⟨205667677,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1570_valid endpointValue1571_valid endpointPass1570_4
private theorem n1570_0_0j10 : SpanFeatureComponent (atomOwner ⟨1570,by decide⟩) 122 (⟨433823437,707788800,by decide,by decide⟩ : ℚ) (⟨205667677,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1570_valid endpointValue1571_valid endpointPass1570_10
theorem atomReplay1570 : Numerics.SpanFeatureBounds (atomOwner ⟨1570,by decide⟩) (atomSpan ⟨1570,by decide⟩) (atomLeft ⟨1570,by decide⟩) (atomRight ⟨1570,by decide⟩) := by
  have hs : atomSpan ⟨1570,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1570,by decide⟩ = (⟨433823437,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1570,by decide⟩ = (⟨205667677,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1570_0_0j0
  · exact n1570_0_0j1
  · exact n1570_0_0j2
  · exact n1570_0_0j3
  · exact n1570_0_0j4
  · exact n1570_0_0j5
  · exact n1570_0_0j6
  · exact n1570_0_0j7
  · exact n1570_0_0j8
  · exact n1570_0_0j9
  · exact n1570_0_0j10
private theorem n1571_0_0j0 : SpanFeatureComponent (atomOwner ⟨1571,by decide⟩) 122 (⟨205667677,335544320,by decide,by decide⟩ : ℚ) (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1571_0_0v (by simp) n1571_0_0t0
private theorem n1571_0_0j1 : SpanFeatureComponent (atomOwner ⟨1571,by decide⟩) 122 (⟨205667677,335544320,by decide,by decide⟩ : ℚ) (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1571_0_0v (by simp) n1571_0_0t1
private theorem n1571_0_0j2 : SpanFeatureComponent (atomOwner ⟨1571,by decide⟩) 122 (⟨205667677,335544320,by decide,by decide⟩ : ℚ) (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1571_0_0v (by simp) n1571_0_0t2
private theorem n1571_0_0j3 : SpanFeatureComponent (atomOwner ⟨1571,by decide⟩) 122 (⟨205667677,335544320,by decide,by decide⟩ : ℚ) (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1571_0_0v (by simp) n1571_0_0t3
private theorem n1571_0_0j5 : SpanFeatureComponent (atomOwner ⟨1571,by decide⟩) 122 (⟨205667677,335544320,by decide,by decide⟩ : ℚ) (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1571_0_0v (by simp) n1571_0_0t5
private theorem n1571_0_0j6 : SpanFeatureComponent (atomOwner ⟨1571,by decide⟩) 122 (⟨205667677,335544320,by decide,by decide⟩ : ℚ) (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1571_0_0v (fun _ => activeSpan122) n1571_0_0t6
private theorem n1571_0_0j7 : SpanFeatureComponent (atomOwner ⟨1571,by decide⟩) 122 (⟨205667677,335544320,by decide,by decide⟩ : ℚ) (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1571_0_0v (by simp) n1571_0_0t7
private theorem n1571_0_0j8 : SpanFeatureComponent (atomOwner ⟨1571,by decide⟩) 122 (⟨205667677,335544320,by decide,by decide⟩ : ℚ) (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1571_0_0v (by simp) n1571_0_0t8
private theorem n1571_0_0j9 : SpanFeatureComponent (atomOwner ⟨1571,by decide⟩) 122 (⟨205667677,335544320,by decide,by decide⟩ : ℚ) (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1571_0_0v (by simp) n1571_0_0t9
private theorem n1571_0_0j4 : SpanFeatureComponent (atomOwner ⟨1571,by decide⟩) 122 (⟨205667677,335544320,by decide,by decide⟩ : ℚ) (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1571_valid endpointValue1572_valid endpointPass1571_4
private theorem n1571_0_0j10 : SpanFeatureComponent (atomOwner ⟨1571,by decide⟩) 122 (⟨205667677,335544320,by decide,by decide⟩ : ℚ) (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1571_valid endpointValue1572_valid endpointPass1571_10
theorem atomReplay1571 : Numerics.SpanFeatureBounds (atomOwner ⟨1571,by decide⟩) (atomSpan ⟨1571,by decide⟩) (atomLeft ⟨1571,by decide⟩) (atomRight ⟨1571,by decide⟩) := by
  have hs : atomSpan ⟨1571,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1571,by decide⟩ = (⟨205667677,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1571,by decide⟩ = (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1571_0_0j0
  · exact n1571_0_0j1
  · exact n1571_0_0j2
  · exact n1571_0_0j3
  · exact n1571_0_0j4
  · exact n1571_0_0j5
  · exact n1571_0_0j6
  · exact n1571_0_0j7
  · exact n1571_0_0j8
  · exact n1571_0_0j9
  · exact n1571_0_0j10
private theorem n1572_0_0j0 : SpanFeatureComponent (atomOwner ⟨1572,by decide⟩) 122 (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1572_0_0v (by simp) n1572_0_0t0
private theorem n1572_0_0j1 : SpanFeatureComponent (atomOwner ⟨1572,by decide⟩) 122 (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1572_0_0v (by simp) n1572_0_0t1
private theorem n1572_0_0j2 : SpanFeatureComponent (atomOwner ⟨1572,by decide⟩) 122 (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1572_0_0v (by simp) n1572_0_0t2
private theorem n1572_0_0j3 : SpanFeatureComponent (atomOwner ⟨1572,by decide⟩) 122 (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1572_0_0v (by simp) n1572_0_0t3
private theorem n1572_0_0j5 : SpanFeatureComponent (atomOwner ⟨1572,by decide⟩) 122 (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1572_0_0v (by simp) n1572_0_0t5
private theorem n1572_0_0j6 : SpanFeatureComponent (atomOwner ⟨1572,by decide⟩) 122 (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1572_0_0v (fun _ => activeSpan122) n1572_0_0t6
private theorem n1572_0_0j7 : SpanFeatureComponent (atomOwner ⟨1572,by decide⟩) 122 (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1572_0_0v (by simp) n1572_0_0t7
private theorem n1572_0_0j8 : SpanFeatureComponent (atomOwner ⟨1572,by decide⟩) 122 (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1572_0_0v (by simp) n1572_0_0t8
private theorem n1572_0_0j9 : SpanFeatureComponent (atomOwner ⟨1572,by decide⟩) 122 (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1572_0_0v (by simp) n1572_0_0t9
private theorem n1572_0_0j4 : SpanFeatureComponent (atomOwner ⟨1572,by decide⟩) 122 (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1572_valid endpointValue1573_valid endpointPass1572_4
private theorem n1572_0_0j10 : SpanFeatureComponent (atomOwner ⟨1572,by decide⟩) 122 (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1572_valid endpointValue1573_valid endpointPass1572_10
theorem atomReplay1572 : Numerics.SpanFeatureBounds (atomOwner ⟨1572,by decide⟩) (atomSpan ⟨1572,by decide⟩) (atomLeft ⟨1572,by decide⟩) (atomRight ⟨1572,by decide⟩) := by
  have hs : atomSpan ⟨1572,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1572,by decide⟩ = (⟨3470696569,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1572,by decide⟩ = (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1572_0_0j0
  · exact n1572_0_0j1
  · exact n1572_0_0j2
  · exact n1572_0_0j3
  · exact n1572_0_0j4
  · exact n1572_0_0j5
  · exact n1572_0_0j6
  · exact n1572_0_0j7
  · exact n1572_0_0j8
  · exact n1572_0_0j9
  · exact n1572_0_0j10
private theorem n1573_0_0j0 : SpanFeatureComponent (atomOwner ⟨1573,by decide⟩) 122 (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) (⟨251071,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1573_0_0v (by simp) n1573_0_0t0
private theorem n1573_0_0j1 : SpanFeatureComponent (atomOwner ⟨1573,by decide⟩) 122 (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) (⟨251071,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1573_0_0v (by simp) n1573_0_0t1
private theorem n1573_0_0j2 : SpanFeatureComponent (atomOwner ⟨1573,by decide⟩) 122 (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) (⟨251071,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1573_0_0v (by simp) n1573_0_0t2
private theorem n1573_0_0j3 : SpanFeatureComponent (atomOwner ⟨1573,by decide⟩) 122 (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) (⟨251071,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1573_0_0v (by simp) n1573_0_0t3
private theorem n1573_0_0j5 : SpanFeatureComponent (atomOwner ⟨1573,by decide⟩) 122 (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) (⟨251071,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1573_0_0v (by simp) n1573_0_0t5
private theorem n1573_0_0j6 : SpanFeatureComponent (atomOwner ⟨1573,by decide⟩) 122 (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) (⟨251071,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1573_0_0v (fun _ => activeSpan122) n1573_0_0t6
private theorem n1573_0_0j7 : SpanFeatureComponent (atomOwner ⟨1573,by decide⟩) 122 (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) (⟨251071,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1573_0_0v (by simp) n1573_0_0t7
private theorem n1573_0_0j8 : SpanFeatureComponent (atomOwner ⟨1573,by decide⟩) 122 (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) (⟨251071,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1573_0_0v (by simp) n1573_0_0t8
private theorem n1573_0_0j9 : SpanFeatureComponent (atomOwner ⟨1573,by decide⟩) 122 (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) (⟨251071,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1573_0_0v (by simp) n1573_0_0t9
private theorem n1573_0_0j4 : SpanFeatureComponent (atomOwner ⟨1573,by decide⟩) 122 (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) (⟨251071,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1573_valid endpointValue1574_valid endpointPass1573_4
private theorem n1573_0_0j10 : SpanFeatureComponent (atomOwner ⟨1573,by decide⟩) 122 (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) (⟨251071,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1573_valid endpointValue1574_valid endpointPass1573_10
theorem atomReplay1573 : Numerics.SpanFeatureBounds (atomOwner ⟨1573,by decide⟩) (atomSpan ⟨1573,by decide⟩) (atomLeft ⟨1573,by decide⟩) (atomRight ⟨1573,by decide⟩) := by
  have hs : atomSpan ⟨1573,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1573,by decide⟩ = (⟨27766008433,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1573,by decide⟩ = (⟨251071,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1573_0_0j0
  · exact n1573_0_0j1
  · exact n1573_0_0j2
  · exact n1573_0_0j3
  · exact n1573_0_0j4
  · exact n1573_0_0j5
  · exact n1573_0_0j6
  · exact n1573_0_0j7
  · exact n1573_0_0j8
  · exact n1573_0_0j9
  · exact n1573_0_0j10
private theorem n1574_0_0j0 : SpanFeatureComponent (atomOwner ⟨1574,by decide⟩) 122 (⟨251071,409600,by decide,by decide⟩ : ℚ) (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1574_0_0v (by simp) n1574_0_0t0
private theorem n1574_0_0j1 : SpanFeatureComponent (atomOwner ⟨1574,by decide⟩) 122 (⟨251071,409600,by decide,by decide⟩ : ℚ) (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1574_0_0v (by simp) n1574_0_0t1
private theorem n1574_0_0j2 : SpanFeatureComponent (atomOwner ⟨1574,by decide⟩) 122 (⟨251071,409600,by decide,by decide⟩ : ℚ) (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1574_0_0v (by simp) n1574_0_0t2
private theorem n1574_0_0j3 : SpanFeatureComponent (atomOwner ⟨1574,by decide⟩) 122 (⟨251071,409600,by decide,by decide⟩ : ℚ) (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1574_0_0v (by simp) n1574_0_0t3
private theorem n1574_0_0j5 : SpanFeatureComponent (atomOwner ⟨1574,by decide⟩) 122 (⟨251071,409600,by decide,by decide⟩ : ℚ) (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1574_0_0v (by simp) n1574_0_0t5
private theorem n1574_0_0j6 : SpanFeatureComponent (atomOwner ⟨1574,by decide⟩) 122 (⟨251071,409600,by decide,by decide⟩ : ℚ) (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1574_0_0v (fun _ => activeSpan122) n1574_0_0t6
private theorem n1574_0_0j7 : SpanFeatureComponent (atomOwner ⟨1574,by decide⟩) 122 (⟨251071,409600,by decide,by decide⟩ : ℚ) (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1574_0_0v (by simp) n1574_0_0t7
private theorem n1574_0_0j8 : SpanFeatureComponent (atomOwner ⟨1574,by decide⟩) 122 (⟨251071,409600,by decide,by decide⟩ : ℚ) (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1574_0_0v (by simp) n1574_0_0t8
private theorem n1574_0_0j9 : SpanFeatureComponent (atomOwner ⟨1574,by decide⟩) 122 (⟨251071,409600,by decide,by decide⟩ : ℚ) (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1574_0_0v (by simp) n1574_0_0t9
private theorem n1574_0_0j4 : SpanFeatureComponent (atomOwner ⟨1574,by decide⟩) 122 (⟨251071,409600,by decide,by decide⟩ : ℚ) (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1574_valid endpointValue1575_valid endpointPass1574_4
private theorem n1574_0_0j10 : SpanFeatureComponent (atomOwner ⟨1574,by decide⟩) 122 (⟨251071,409600,by decide,by decide⟩ : ℚ) (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1574_valid endpointValue1575_valid endpointPass1574_10
theorem atomReplay1574 : Numerics.SpanFeatureBounds (atomOwner ⟨1574,by decide⟩) (atomSpan ⟨1574,by decide⟩) (atomLeft ⟨1574,by decide⟩) (atomRight ⟨1574,by decide⟩) := by
  have hs : atomSpan ⟨1574,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1574,by decide⟩ = (⟨251071,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1574,by decide⟩ = (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1574_0_0j0
  · exact n1574_0_0j1
  · exact n1574_0_0j2
  · exact n1574_0_0j3
  · exact n1574_0_0j4
  · exact n1574_0_0j5
  · exact n1574_0_0j6
  · exact n1574_0_0j7
  · exact n1574_0_0j8
  · exact n1574_0_0j9
  · exact n1574_0_0j10
private theorem n1575_0_0j0 : SpanFeatureComponent (atomOwner ⟨1575,by decide⟩) 122 (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1575_0_0v (by simp) n1575_0_0t0
private theorem n1575_0_0j1 : SpanFeatureComponent (atomOwner ⟨1575,by decide⟩) 122 (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1575_0_0v (by simp) n1575_0_0t1
private theorem n1575_0_0j2 : SpanFeatureComponent (atomOwner ⟨1575,by decide⟩) 122 (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1575_0_0v (by simp) n1575_0_0t2
private theorem n1575_0_0j3 : SpanFeatureComponent (atomOwner ⟨1575,by decide⟩) 122 (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1575_0_0v (by simp) n1575_0_0t3
private theorem n1575_0_0j5 : SpanFeatureComponent (atomOwner ⟨1575,by decide⟩) 122 (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1575_0_0v (by simp) n1575_0_0t5
private theorem n1575_0_0j6 : SpanFeatureComponent (atomOwner ⟨1575,by decide⟩) 122 (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1575_0_0v (fun _ => activeSpan122) n1575_0_0t6
private theorem n1575_0_0j7 : SpanFeatureComponent (atomOwner ⟨1575,by decide⟩) 122 (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1575_0_0v (by simp) n1575_0_0t7
private theorem n1575_0_0j8 : SpanFeatureComponent (atomOwner ⟨1575,by decide⟩) 122 (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1575_0_0v (by simp) n1575_0_0t8
private theorem n1575_0_0j9 : SpanFeatureComponent (atomOwner ⟨1575,by decide⟩) 122 (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1575_0_0v (by simp) n1575_0_0t9
private theorem n1575_0_0j4 : SpanFeatureComponent (atomOwner ⟨1575,by decide⟩) 122 (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1575_valid endpointValue1576_valid endpointPass1575_4
private theorem n1575_0_0j10 : SpanFeatureComponent (atomOwner ⟨1575,by decide⟩) 122 (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1575_valid endpointValue1576_valid endpointPass1575_10
theorem atomReplay1575 : Numerics.SpanFeatureBounds (atomOwner ⟨1575,by decide⟩) (atomSpan ⟨1575,by decide⟩) (atomLeft ⟨1575,by decide⟩) (atomRight ⟨1575,by decide⟩) := by
  have hs : atomSpan ⟨1575,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1575,by decide⟩ = (⟨27766879343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1575,by decide⟩ = (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1575_0_0j0
  · exact n1575_0_0j1
  · exact n1575_0_0j2
  · exact n1575_0_0j3
  · exact n1575_0_0j4
  · exact n1575_0_0j5
  · exact n1575_0_0j6
  · exact n1575_0_0j7
  · exact n1575_0_0j8
  · exact n1575_0_0j9
  · exact n1575_0_0j10
private theorem n1576_0_0j0 : SpanFeatureComponent (atomOwner ⟨1576,by decide⟩) 122 (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1576_0_0v (by simp) n1576_0_0t0
private theorem n1576_0_0j1 : SpanFeatureComponent (atomOwner ⟨1576,by decide⟩) 122 (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1576_0_0v (by simp) n1576_0_0t1
private theorem n1576_0_0j2 : SpanFeatureComponent (atomOwner ⟨1576,by decide⟩) 122 (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1576_0_0v (by simp) n1576_0_0t2
private theorem n1576_0_0j3 : SpanFeatureComponent (atomOwner ⟨1576,by decide⟩) 122 (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1576_0_0v (by simp) n1576_0_0t3
private theorem n1576_0_0j5 : SpanFeatureComponent (atomOwner ⟨1576,by decide⟩) 122 (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1576_0_0v (by simp) n1576_0_0t5
private theorem n1576_0_0j6 : SpanFeatureComponent (atomOwner ⟨1576,by decide⟩) 122 (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1576_0_0v (fun _ => activeSpan122) n1576_0_0t6
private theorem n1576_0_0j7 : SpanFeatureComponent (atomOwner ⟨1576,by decide⟩) 122 (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1576_0_0v (by simp) n1576_0_0t7
private theorem n1576_0_0j8 : SpanFeatureComponent (atomOwner ⟨1576,by decide⟩) 122 (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1576_0_0v (by simp) n1576_0_0t8
private theorem n1576_0_0j9 : SpanFeatureComponent (atomOwner ⟨1576,by decide⟩) 122 (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1576_0_0v (by simp) n1576_0_0t9
private theorem n1576_0_0j4 : SpanFeatureComponent (atomOwner ⟨1576,by decide⟩) 122 (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1576_valid endpointValue1577_valid endpointPass1576_4
private theorem n1576_0_0j10 : SpanFeatureComponent (atomOwner ⟨1576,by decide⟩) 122 (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1576_valid endpointValue1577_valid endpointPass1576_10
theorem atomReplay1576 : Numerics.SpanFeatureBounds (atomOwner ⟨1576,by decide⟩) (atomSpan ⟨1576,by decide⟩) (atomLeft ⟨1576,by decide⟩) (atomRight ⟨1576,by decide⟩) := by
  have hs : atomSpan ⟨1576,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1576,by decide⟩ = (⟨694182859,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1576,by decide⟩ = (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1576_0_0j0
  · exact n1576_0_0j1
  · exact n1576_0_0j2
  · exact n1576_0_0j3
  · exact n1576_0_0j4
  · exact n1576_0_0j5
  · exact n1576_0_0j6
  · exact n1576_0_0j7
  · exact n1576_0_0j8
  · exact n1576_0_0j9
  · exact n1576_0_0j10
private theorem n1577_0_0j0 : SpanFeatureComponent (atomOwner ⟨1577,by decide⟩) 122 (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) (⟨433877867,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1577_0_0v (by simp) n1577_0_0t0
private theorem n1577_0_0j1 : SpanFeatureComponent (atomOwner ⟨1577,by decide⟩) 122 (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) (⟨433877867,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1577_0_0v (by simp) n1577_0_0t1
private theorem n1577_0_0j2 : SpanFeatureComponent (atomOwner ⟨1577,by decide⟩) 122 (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) (⟨433877867,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1577_0_0v (by simp) n1577_0_0t2
private theorem n1577_0_0j3 : SpanFeatureComponent (atomOwner ⟨1577,by decide⟩) 122 (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) (⟨433877867,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1577_0_0v (by simp) n1577_0_0t3
private theorem n1577_0_0j5 : SpanFeatureComponent (atomOwner ⟨1577,by decide⟩) 122 (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) (⟨433877867,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1577_0_0v (by simp) n1577_0_0t5
private theorem n1577_0_0j6 : SpanFeatureComponent (atomOwner ⟨1577,by decide⟩) 122 (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) (⟨433877867,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1577_0_0v (fun _ => activeSpan122) n1577_0_0t6
private theorem n1577_0_0j7 : SpanFeatureComponent (atomOwner ⟨1577,by decide⟩) 122 (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) (⟨433877867,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1577_0_0v (by simp) n1577_0_0t7
private theorem n1577_0_0j8 : SpanFeatureComponent (atomOwner ⟨1577,by decide⟩) 122 (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) (⟨433877867,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1577_0_0v (by simp) n1577_0_0t8
private theorem n1577_0_0j9 : SpanFeatureComponent (atomOwner ⟨1577,by decide⟩) 122 (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) (⟨433877867,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1577_0_0v (by simp) n1577_0_0t9
private theorem n1577_0_0j4 : SpanFeatureComponent (atomOwner ⟨1577,by decide⟩) 122 (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) (⟨433877867,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1577_valid endpointValue1578_valid endpointPass1577_4
private theorem n1577_0_0j10 : SpanFeatureComponent (atomOwner ⟨1577,by decide⟩) 122 (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) (⟨433877867,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1577_valid endpointValue1578_valid endpointPass1577_10
theorem atomReplay1577 : Numerics.SpanFeatureBounds (atomOwner ⟨1577,by decide⟩) (atomSpan ⟨1577,by decide⟩) (atomLeft ⟨1577,by decide⟩) (atomRight ⟨1577,by decide⟩) := by
  have hs : atomSpan ⟨1577,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1577,by decide⟩ = (⟨1028435151,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1577,by decide⟩ = (⟨433877867,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1577_0_0j0
  · exact n1577_0_0j1
  · exact n1577_0_0j2
  · exact n1577_0_0j3
  · exact n1577_0_0j4
  · exact n1577_0_0j5
  · exact n1577_0_0j6
  · exact n1577_0_0j7
  · exact n1577_0_0j8
  · exact n1577_0_0j9
  · exact n1577_0_0j10
private theorem n1578_0_0j0 : SpanFeatureComponent (atomOwner ⟨1578,by decide⟩) 122 (⟨433877867,707788800,by decide,by decide⟩ : ℚ) (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1578_0_0v (by simp) n1578_0_0t0
private theorem n1578_0_0j1 : SpanFeatureComponent (atomOwner ⟨1578,by decide⟩) 122 (⟨433877867,707788800,by decide,by decide⟩ : ℚ) (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1578_0_0v (by simp) n1578_0_0t1
private theorem n1578_0_0j2 : SpanFeatureComponent (atomOwner ⟨1578,by decide⟩) 122 (⟨433877867,707788800,by decide,by decide⟩ : ℚ) (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1578_0_0v (by simp) n1578_0_0t2
private theorem n1578_0_0j3 : SpanFeatureComponent (atomOwner ⟨1578,by decide⟩) 122 (⟨433877867,707788800,by decide,by decide⟩ : ℚ) (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1578_0_0v (by simp) n1578_0_0t3
private theorem n1578_0_0j5 : SpanFeatureComponent (atomOwner ⟨1578,by decide⟩) 122 (⟨433877867,707788800,by decide,by decide⟩ : ℚ) (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1578_0_0v (by simp) n1578_0_0t5
private theorem n1578_0_0j6 : SpanFeatureComponent (atomOwner ⟨1578,by decide⟩) 122 (⟨433877867,707788800,by decide,by decide⟩ : ℚ) (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1578_0_0v (fun _ => activeSpan122) n1578_0_0t6
private theorem n1578_0_0j7 : SpanFeatureComponent (atomOwner ⟨1578,by decide⟩) 122 (⟨433877867,707788800,by decide,by decide⟩ : ℚ) (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1578_0_0v (by simp) n1578_0_0t7
private theorem n1578_0_0j8 : SpanFeatureComponent (atomOwner ⟨1578,by decide⟩) 122 (⟨433877867,707788800,by decide,by decide⟩ : ℚ) (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1578_0_0v (by simp) n1578_0_0t8
private theorem n1578_0_0j9 : SpanFeatureComponent (atomOwner ⟨1578,by decide⟩) 122 (⟨433877867,707788800,by decide,by decide⟩ : ℚ) (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1578_0_0v (by simp) n1578_0_0t9
private theorem n1578_0_0j4 : SpanFeatureComponent (atomOwner ⟨1578,by decide⟩) 122 (⟨433877867,707788800,by decide,by decide⟩ : ℚ) (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1578_valid endpointValue1579_valid endpointPass1578_4
private theorem n1578_0_0j10 : SpanFeatureComponent (atomOwner ⟨1578,by decide⟩) 122 (⟨433877867,707788800,by decide,by decide⟩ : ℚ) (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1578_valid endpointValue1579_valid endpointPass1578_10
theorem atomReplay1578 : Numerics.SpanFeatureBounds (atomOwner ⟨1578,by decide⟩) (atomSpan ⟨1578,by decide⟩) (atomLeft ⟨1578,by decide⟩) (atomRight ⟨1578,by decide⟩) := by
  have hs : atomSpan ⟨1578,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1578,by decide⟩ = (⟨433877867,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1578,by decide⟩ = (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1578_0_0j0
  · exact n1578_0_0j1
  · exact n1578_0_0j2
  · exact n1578_0_0j3
  · exact n1578_0_0j4
  · exact n1578_0_0j5
  · exact n1578_0_0j6
  · exact n1578_0_0j7
  · exact n1578_0_0j8
  · exact n1578_0_0j9
  · exact n1578_0_0j10
private theorem n1579_0_0j0 : SpanFeatureComponent (atomOwner ⟨1579,by decide⟩) 122 (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) (⟨128560423,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1579_0_0v (by simp) n1579_0_0t0
private theorem n1579_0_0j1 : SpanFeatureComponent (atomOwner ⟨1579,by decide⟩) 122 (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) (⟨128560423,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1579_0_0v (by simp) n1579_0_0t1
private theorem n1579_0_0j2 : SpanFeatureComponent (atomOwner ⟨1579,by decide⟩) 122 (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) (⟨128560423,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1579_0_0v (by simp) n1579_0_0t2
private theorem n1579_0_0j3 : SpanFeatureComponent (atomOwner ⟨1579,by decide⟩) 122 (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) (⟨128560423,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1579_0_0v (by simp) n1579_0_0t3
private theorem n1579_0_0j5 : SpanFeatureComponent (atomOwner ⟨1579,by decide⟩) 122 (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) (⟨128560423,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1579_0_0v (by simp) n1579_0_0t5
private theorem n1579_0_0j6 : SpanFeatureComponent (atomOwner ⟨1579,by decide⟩) 122 (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) (⟨128560423,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1579_0_0v (fun _ => activeSpan122) n1579_0_0t6
private theorem n1579_0_0j7 : SpanFeatureComponent (atomOwner ⟨1579,by decide⟩) 122 (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) (⟨128560423,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1579_0_0v (by simp) n1579_0_0t7
private theorem n1579_0_0j8 : SpanFeatureComponent (atomOwner ⟨1579,by decide⟩) 122 (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) (⟨128560423,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1579_0_0v (by simp) n1579_0_0t8
private theorem n1579_0_0j9 : SpanFeatureComponent (atomOwner ⟨1579,by decide⟩) 122 (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) (⟨128560423,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1579_0_0v (by simp) n1579_0_0t9
private theorem n1579_0_0j4 : SpanFeatureComponent (atomOwner ⟨1579,by decide⟩) 122 (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) (⟨128560423,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1579_valid endpointValue1580_valid endpointPass1579_4
private theorem n1579_0_0j10 : SpanFeatureComponent (atomOwner ⟨1579,by decide⟩) 122 (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) (⟨128560423,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1579_valid endpointValue1580_valid endpointPass1579_10
theorem atomReplay1579 : Numerics.SpanFeatureBounds (atomOwner ⟨1579,by decide⟩) (atomSpan ⟨1579,by decide⟩) (atomLeft ⟨1579,by decide⟩) (atomRight ⟨1579,by decide⟩) := by
  have hs : atomSpan ⟨1579,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1579,by decide⟩ = (⟨27768617587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1579,by decide⟩ = (⟨128560423,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1579_0_0j0
  · exact n1579_0_0j1
  · exact n1579_0_0j2
  · exact n1579_0_0j3
  · exact n1579_0_0j4
  · exact n1579_0_0j5
  · exact n1579_0_0j6
  · exact n1579_0_0j7
  · exact n1579_0_0j8
  · exact n1579_0_0j9
  · exact n1579_0_0j10
private theorem n1580_0_0j0 : SpanFeatureComponent (atomOwner ⟨1580,by decide⟩) 122 (⟨128560423,209715200,by decide,by decide⟩ : ℚ) (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1580_0_0v (by simp) n1580_0_0t0
private theorem n1580_0_0j1 : SpanFeatureComponent (atomOwner ⟨1580,by decide⟩) 122 (⟨128560423,209715200,by decide,by decide⟩ : ℚ) (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1580_0_0v (by simp) n1580_0_0t1
private theorem n1580_0_0j2 : SpanFeatureComponent (atomOwner ⟨1580,by decide⟩) 122 (⟨128560423,209715200,by decide,by decide⟩ : ℚ) (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1580_0_0v (by simp) n1580_0_0t2
private theorem n1580_0_0j3 : SpanFeatureComponent (atomOwner ⟨1580,by decide⟩) 122 (⟨128560423,209715200,by decide,by decide⟩ : ℚ) (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1580_0_0v (by simp) n1580_0_0t3
private theorem n1580_0_0j5 : SpanFeatureComponent (atomOwner ⟨1580,by decide⟩) 122 (⟨128560423,209715200,by decide,by decide⟩ : ℚ) (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1580_0_0v (by simp) n1580_0_0t5
private theorem n1580_0_0j6 : SpanFeatureComponent (atomOwner ⟨1580,by decide⟩) 122 (⟨128560423,209715200,by decide,by decide⟩ : ℚ) (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1580_0_0v (fun _ => activeSpan122) n1580_0_0t6
private theorem n1580_0_0j7 : SpanFeatureComponent (atomOwner ⟨1580,by decide⟩) 122 (⟨128560423,209715200,by decide,by decide⟩ : ℚ) (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1580_0_0v (by simp) n1580_0_0t7
private theorem n1580_0_0j8 : SpanFeatureComponent (atomOwner ⟨1580,by decide⟩) 122 (⟨128560423,209715200,by decide,by decide⟩ : ℚ) (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1580_0_0v (by simp) n1580_0_0t8
private theorem n1580_0_0j9 : SpanFeatureComponent (atomOwner ⟨1580,by decide⟩) 122 (⟨128560423,209715200,by decide,by decide⟩ : ℚ) (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1580_0_0v (by simp) n1580_0_0t9
private theorem n1580_0_0j4 : SpanFeatureComponent (atomOwner ⟨1580,by decide⟩) 122 (⟨128560423,209715200,by decide,by decide⟩ : ℚ) (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1580_valid endpointValue1581_valid endpointPass1580_4
private theorem n1580_0_0j10 : SpanFeatureComponent (atomOwner ⟨1580,by decide⟩) 122 (⟨128560423,209715200,by decide,by decide⟩ : ℚ) (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1580_valid endpointValue1581_valid endpointPass1580_10
theorem atomReplay1580 : Numerics.SpanFeatureBounds (atomOwner ⟨1580,by decide⟩) (atomSpan ⟨1580,by decide⟩) (atomLeft ⟨1580,by decide⟩) (atomRight ⟨1580,by decide⟩) := by
  have hs : atomSpan ⟨1580,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1580,by decide⟩ = (⟨128560423,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1580,by decide⟩ = (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1580_0_0j0
  · exact n1580_0_0j1
  · exact n1580_0_0j2
  · exact n1580_0_0j3
  · exact n1580_0_0j4
  · exact n1580_0_0j5
  · exact n1580_0_0j6
  · exact n1580_0_0j7
  · exact n1580_0_0j8
  · exact n1580_0_0j9
  · exact n1580_0_0j10
private theorem n1581_0_0j0 : SpanFeatureComponent (atomOwner ⟨1581,by decide⟩) 122 (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) (⟨54238121,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1581_0_0v (by simp) n1581_0_0t0
private theorem n1581_0_0j1 : SpanFeatureComponent (atomOwner ⟨1581,by decide⟩) 122 (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) (⟨54238121,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1581_0_0v (by simp) n1581_0_0t1
private theorem n1581_0_0j2 : SpanFeatureComponent (atomOwner ⟨1581,by decide⟩) 122 (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) (⟨54238121,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1581_0_0v (by simp) n1581_0_0t2
private theorem n1581_0_0j3 : SpanFeatureComponent (atomOwner ⟨1581,by decide⟩) 122 (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) (⟨54238121,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1581_0_0v (by simp) n1581_0_0t3
private theorem n1581_0_0j5 : SpanFeatureComponent (atomOwner ⟨1581,by decide⟩) 122 (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) (⟨54238121,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1581_0_0v (by simp) n1581_0_0t5
private theorem n1581_0_0j6 : SpanFeatureComponent (atomOwner ⟨1581,by decide⟩) 122 (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) (⟨54238121,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1581_0_0v (fun _ => activeSpan122) n1581_0_0t6
private theorem n1581_0_0j7 : SpanFeatureComponent (atomOwner ⟨1581,by decide⟩) 122 (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) (⟨54238121,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1581_0_0v (by simp) n1581_0_0t7
private theorem n1581_0_0j8 : SpanFeatureComponent (atomOwner ⟨1581,by decide⟩) 122 (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) (⟨54238121,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1581_0_0v (by simp) n1581_0_0t8
private theorem n1581_0_0j9 : SpanFeatureComponent (atomOwner ⟨1581,by decide⟩) 122 (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) (⟨54238121,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1581_0_0v (by simp) n1581_0_0t9
private theorem n1581_0_0j4 : SpanFeatureComponent (atomOwner ⟨1581,by decide⟩) 122 (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) (⟨54238121,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1581_valid endpointValue1582_valid endpointPass1581_4
private theorem n1581_0_0j10 : SpanFeatureComponent (atomOwner ⟨1581,by decide⟩) 122 (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) (⟨54238121,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1581_valid endpointValue1582_valid endpointPass1581_10
theorem atomReplay1581 : Numerics.SpanFeatureBounds (atomOwner ⟨1581,by decide⟩) (atomSpan ⟨1581,by decide⟩) (atomLeft ⟨1581,by decide⟩) (atomRight ⟨1581,by decide⟩) := by
  have hs : atomSpan ⟨1581,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1581,by decide⟩ = (⟨1110779393,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1581,by decide⟩ = (⟨54238121,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1581_0_0j0
  · exact n1581_0_0j1
  · exact n1581_0_0j2
  · exact n1581_0_0j3
  · exact n1581_0_0j4
  · exact n1581_0_0j5
  · exact n1581_0_0j6
  · exact n1581_0_0j7
  · exact n1581_0_0j8
  · exact n1581_0_0j9
  · exact n1581_0_0j10
private theorem n1582_0_0j0 : SpanFeatureComponent (atomOwner ⟨1582,by decide⟩) 122 (⟨54238121,88473600,by decide,by decide⟩ : ℚ) (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1582_0_0v (by simp) n1582_0_0t0
private theorem n1582_0_0j1 : SpanFeatureComponent (atomOwner ⟨1582,by decide⟩) 122 (⟨54238121,88473600,by decide,by decide⟩ : ℚ) (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1582_0_0v (by simp) n1582_0_0t1
private theorem n1582_0_0j2 : SpanFeatureComponent (atomOwner ⟨1582,by decide⟩) 122 (⟨54238121,88473600,by decide,by decide⟩ : ℚ) (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1582_0_0v (by simp) n1582_0_0t2
private theorem n1582_0_0j3 : SpanFeatureComponent (atomOwner ⟨1582,by decide⟩) 122 (⟨54238121,88473600,by decide,by decide⟩ : ℚ) (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1582_0_0v (by simp) n1582_0_0t3
private theorem n1582_0_0j5 : SpanFeatureComponent (atomOwner ⟨1582,by decide⟩) 122 (⟨54238121,88473600,by decide,by decide⟩ : ℚ) (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1582_0_0v (by simp) n1582_0_0t5
private theorem n1582_0_0j6 : SpanFeatureComponent (atomOwner ⟨1582,by decide⟩) 122 (⟨54238121,88473600,by decide,by decide⟩ : ℚ) (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1582_0_0v (fun _ => activeSpan122) n1582_0_0t6
private theorem n1582_0_0j7 : SpanFeatureComponent (atomOwner ⟨1582,by decide⟩) 122 (⟨54238121,88473600,by decide,by decide⟩ : ℚ) (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1582_0_0v (by simp) n1582_0_0t7
private theorem n1582_0_0j8 : SpanFeatureComponent (atomOwner ⟨1582,by decide⟩) 122 (⟨54238121,88473600,by decide,by decide⟩ : ℚ) (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1582_0_0v (by simp) n1582_0_0t8
private theorem n1582_0_0j9 : SpanFeatureComponent (atomOwner ⟨1582,by decide⟩) 122 (⟨54238121,88473600,by decide,by decide⟩ : ℚ) (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1582_0_0v (by simp) n1582_0_0t9
private theorem n1582_0_0j4 : SpanFeatureComponent (atomOwner ⟨1582,by decide⟩) 122 (⟨54238121,88473600,by decide,by decide⟩ : ℚ) (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1582_valid endpointValue1583_valid endpointPass1582_4
private theorem n1582_0_0j10 : SpanFeatureComponent (atomOwner ⟨1582,by decide⟩) 122 (⟨54238121,88473600,by decide,by decide⟩ : ℚ) (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1582_valid endpointValue1583_valid endpointPass1582_10
theorem atomReplay1582 : Numerics.SpanFeatureBounds (atomOwner ⟨1582,by decide⟩) (atomSpan ⟨1582,by decide⟩) (atomLeft ⟨1582,by decide⟩) (atomRight ⟨1582,by decide⟩) := by
  have hs : atomSpan ⟨1582,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1582,by decide⟩ = (⟨54238121,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1582,by decide⟩ = (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1582_0_0j0
  · exact n1582_0_0j1
  · exact n1582_0_0j2
  · exact n1582_0_0j3
  · exact n1582_0_0j4
  · exact n1582_0_0j5
  · exact n1582_0_0j6
  · exact n1582_0_0j7
  · exact n1582_0_0j8
  · exact n1582_0_0j9
  · exact n1582_0_0j10
private theorem n1583_0_0j0 : SpanFeatureComponent (atomOwner ⟨1583,by decide⟩) 122 (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1583_0_0v (by simp) n1583_0_0t0
private theorem n1583_0_0j1 : SpanFeatureComponent (atomOwner ⟨1583,by decide⟩) 122 (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1583_0_0v (by simp) n1583_0_0t1
private theorem n1583_0_0j2 : SpanFeatureComponent (atomOwner ⟨1583,by decide⟩) 122 (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1583_0_0v (by simp) n1583_0_0t2
private theorem n1583_0_0j3 : SpanFeatureComponent (atomOwner ⟨1583,by decide⟩) 122 (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1583_0_0v (by simp) n1583_0_0t3
private theorem n1583_0_0j5 : SpanFeatureComponent (atomOwner ⟨1583,by decide⟩) 122 (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1583_0_0v (by simp) n1583_0_0t5
private theorem n1583_0_0j6 : SpanFeatureComponent (atomOwner ⟨1583,by decide⟩) 122 (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1583_0_0v (fun _ => activeSpan122) n1583_0_0t6
private theorem n1583_0_0j7 : SpanFeatureComponent (atomOwner ⟨1583,by decide⟩) 122 (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1583_0_0v (by simp) n1583_0_0t7
private theorem n1583_0_0j8 : SpanFeatureComponent (atomOwner ⟨1583,by decide⟩) 122 (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1583_0_0v (by simp) n1583_0_0t8
private theorem n1583_0_0j9 : SpanFeatureComponent (atomOwner ⟨1583,by decide⟩) 122 (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1583_0_0v (by simp) n1583_0_0t9
private theorem n1583_0_0j4 : SpanFeatureComponent (atomOwner ⟨1583,by decide⟩) 122 (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1583_valid endpointValue1584_valid endpointPass1583_4
private theorem n1583_0_0j10 : SpanFeatureComponent (atomOwner ⟨1583,by decide⟩) 122 (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1583_valid endpointValue1584_valid endpointPass1583_10
theorem atomReplay1583 : Numerics.SpanFeatureBounds (atomOwner ⟨1583,by decide⟩) (atomSpan ⟨1583,by decide⟩) (atomLeft ⟨1583,by decide⟩) (atomRight ⟨1583,by decide⟩) := by
  have hs : atomSpan ⟨1583,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1583,by decide⟩ = (⟨1028531509,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1583,by decide⟩ = (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1583_0_0j0
  · exact n1583_0_0j1
  · exact n1583_0_0j2
  · exact n1583_0_0j3
  · exact n1583_0_0j4
  · exact n1583_0_0j5
  · exact n1583_0_0j6
  · exact n1583_0_0j7
  · exact n1583_0_0j8
  · exact n1583_0_0j9
  · exact n1583_0_0j10
private theorem n1584_0_0j0 : SpanFeatureComponent (atomOwner ⟨1584,by decide⟩) 122 (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1584_0_0v (by simp) n1584_0_0t0
private theorem n1584_0_0j1 : SpanFeatureComponent (atomOwner ⟨1584,by decide⟩) 122 (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1584_0_0v (by simp) n1584_0_0t1
private theorem n1584_0_0j2 : SpanFeatureComponent (atomOwner ⟨1584,by decide⟩) 122 (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1584_0_0v (by simp) n1584_0_0t2
private theorem n1584_0_0j3 : SpanFeatureComponent (atomOwner ⟨1584,by decide⟩) 122 (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1584_0_0v (by simp) n1584_0_0t3
private theorem n1584_0_0j5 : SpanFeatureComponent (atomOwner ⟨1584,by decide⟩) 122 (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1584_0_0v (by simp) n1584_0_0t5
private theorem n1584_0_0j6 : SpanFeatureComponent (atomOwner ⟨1584,by decide⟩) 122 (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1584_0_0v (fun _ => activeSpan122) n1584_0_0t6
private theorem n1584_0_0j7 : SpanFeatureComponent (atomOwner ⟨1584,by decide⟩) 122 (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1584_0_0v (by simp) n1584_0_0t7
private theorem n1584_0_0j8 : SpanFeatureComponent (atomOwner ⟨1584,by decide⟩) 122 (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1584_0_0v (by simp) n1584_0_0t8
private theorem n1584_0_0j9 : SpanFeatureComponent (atomOwner ⟨1584,by decide⟩) 122 (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1584_0_0v (by simp) n1584_0_0t9
private theorem n1584_0_0j4 : SpanFeatureComponent (atomOwner ⟨1584,by decide⟩) 122 (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1584_valid endpointValue1585_valid endpointPass1584_4
private theorem n1584_0_0j10 : SpanFeatureComponent (atomOwner ⟨1584,by decide⟩) 122 (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1584_valid endpointValue1585_valid endpointPass1584_10
theorem atomReplay1584 : Numerics.SpanFeatureBounds (atomOwner ⟨1584,by decide⟩) (atomSpan ⟨1584,by decide⟩) (atomLeft ⟨1584,by decide⟩) (atomRight ⟨1584,by decide⟩) := by
  have hs : atomSpan ⟨1584,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1584,by decide⟩ = (⟨3471347899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1584,by decide⟩ = (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1584_0_0j0
  · exact n1584_0_0j1
  · exact n1584_0_0j2
  · exact n1584_0_0j3
  · exact n1584_0_0j4
  · exact n1584_0_0j5
  · exact n1584_0_0j6
  · exact n1584_0_0j7
  · exact n1584_0_0j8
  · exact n1584_0_0j9
  · exact n1584_0_0j10
private theorem n1585_0_0j0 : SpanFeatureComponent (atomOwner ⟨1585,by decide⟩) 122 (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) (⟨3214311,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1585_0_0v (by simp) n1585_0_0t0
private theorem n1585_0_0j1 : SpanFeatureComponent (atomOwner ⟨1585,by decide⟩) 122 (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) (⟨3214311,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1585_0_0v (by simp) n1585_0_0t1
private theorem n1585_0_0j2 : SpanFeatureComponent (atomOwner ⟨1585,by decide⟩) 122 (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) (⟨3214311,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1585_0_0v (by simp) n1585_0_0t2
private theorem n1585_0_0j3 : SpanFeatureComponent (atomOwner ⟨1585,by decide⟩) 122 (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) (⟨3214311,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1585_0_0v (by simp) n1585_0_0t3
private theorem n1585_0_0j5 : SpanFeatureComponent (atomOwner ⟨1585,by decide⟩) 122 (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) (⟨3214311,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1585_0_0v (by simp) n1585_0_0t5
private theorem n1585_0_0j6 : SpanFeatureComponent (atomOwner ⟨1585,by decide⟩) 122 (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) (⟨3214311,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1585_0_0v (fun _ => activeSpan122) n1585_0_0t6
private theorem n1585_0_0j7 : SpanFeatureComponent (atomOwner ⟨1585,by decide⟩) 122 (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) (⟨3214311,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1585_0_0v (by simp) n1585_0_0t7
private theorem n1585_0_0j8 : SpanFeatureComponent (atomOwner ⟨1585,by decide⟩) 122 (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) (⟨3214311,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1585_0_0v (by simp) n1585_0_0t8
private theorem n1585_0_0j9 : SpanFeatureComponent (atomOwner ⟨1585,by decide⟩) 122 (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) (⟨3214311,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1585_0_0v (by simp) n1585_0_0t9
private theorem n1585_0_0j4 : SpanFeatureComponent (atomOwner ⟨1585,by decide⟩) 122 (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) (⟨3214311,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1585_valid endpointValue1586_valid endpointPass1585_4
private theorem n1585_0_0j10 : SpanFeatureComponent (atomOwner ⟨1585,by decide⟩) 122 (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) (⟨3214311,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1585_valid endpointValue1586_valid endpointPass1585_10
theorem atomReplay1585 : Numerics.SpanFeatureBounds (atomOwner ⟨1585,by decide⟩) (atomSpan ⟨1585,by decide⟩) (atomLeft ⟨1585,by decide⟩) (atomRight ⟨1585,by decide⟩) := by
  have hs : atomSpan ⟨1585,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1585,by decide⟩ = (⟨27771215293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1585,by decide⟩ = (⟨3214311,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1585_0_0j0
  · exact n1585_0_0j1
  · exact n1585_0_0j2
  · exact n1585_0_0j3
  · exact n1585_0_0j4
  · exact n1585_0_0j5
  · exact n1585_0_0j6
  · exact n1585_0_0j7
  · exact n1585_0_0j8
  · exact n1585_0_0j9
  · exact n1585_0_0j10
private theorem n1586_0_0j0 : SpanFeatureComponent (atomOwner ⟨1586,by decide⟩) 122 (⟨3214311,5242880,by decide,by decide⟩ : ℚ) (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1586_0_0v (by simp) n1586_0_0t0
private theorem n1586_0_0j1 : SpanFeatureComponent (atomOwner ⟨1586,by decide⟩) 122 (⟨3214311,5242880,by decide,by decide⟩ : ℚ) (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1586_0_0v (by simp) n1586_0_0t1
private theorem n1586_0_0j2 : SpanFeatureComponent (atomOwner ⟨1586,by decide⟩) 122 (⟨3214311,5242880,by decide,by decide⟩ : ℚ) (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1586_0_0v (by simp) n1586_0_0t2
private theorem n1586_0_0j3 : SpanFeatureComponent (atomOwner ⟨1586,by decide⟩) 122 (⟨3214311,5242880,by decide,by decide⟩ : ℚ) (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1586_0_0v (by simp) n1586_0_0t3
private theorem n1586_0_0j5 : SpanFeatureComponent (atomOwner ⟨1586,by decide⟩) 122 (⟨3214311,5242880,by decide,by decide⟩ : ℚ) (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1586_0_0v (by simp) n1586_0_0t5
private theorem n1586_0_0j6 : SpanFeatureComponent (atomOwner ⟨1586,by decide⟩) 122 (⟨3214311,5242880,by decide,by decide⟩ : ℚ) (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1586_0_0v (fun _ => activeSpan122) n1586_0_0t6
private theorem n1586_0_0j7 : SpanFeatureComponent (atomOwner ⟨1586,by decide⟩) 122 (⟨3214311,5242880,by decide,by decide⟩ : ℚ) (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1586_0_0v (by simp) n1586_0_0t7
private theorem n1586_0_0j8 : SpanFeatureComponent (atomOwner ⟨1586,by decide⟩) 122 (⟨3214311,5242880,by decide,by decide⟩ : ℚ) (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1586_0_0v (by simp) n1586_0_0t8
private theorem n1586_0_0j9 : SpanFeatureComponent (atomOwner ⟨1586,by decide⟩) 122 (⟨3214311,5242880,by decide,by decide⟩ : ℚ) (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1586_0_0v (by simp) n1586_0_0t9
private theorem n1586_0_0j4 : SpanFeatureComponent (atomOwner ⟨1586,by decide⟩) 122 (⟨3214311,5242880,by decide,by decide⟩ : ℚ) (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1586_valid endpointValue1587_valid endpointPass1586_4
private theorem n1586_0_0j10 : SpanFeatureComponent (atomOwner ⟨1586,by decide⟩) 122 (⟨3214311,5242880,by decide,by decide⟩ : ℚ) (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1586_valid endpointValue1587_valid endpointPass1586_10
theorem atomReplay1586 : Numerics.SpanFeatureBounds (atomOwner ⟨1586,by decide⟩) (atomSpan ⟨1586,by decide⟩) (atomLeft ⟨1586,by decide⟩) (atomRight ⟨1586,by decide⟩) := by
  have hs : atomSpan ⟨1586,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1586,by decide⟩ = (⟨3214311,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1586,by decide⟩ = (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1586_0_0j0
  · exact n1586_0_0j1
  · exact n1586_0_0j2
  · exact n1586_0_0j3
  · exact n1586_0_0j4
  · exact n1586_0_0j5
  · exact n1586_0_0j6
  · exact n1586_0_0j7
  · exact n1586_0_0j8
  · exact n1586_0_0j9
  · exact n1586_0_0j10
private theorem n1587_0_0j0 : SpanFeatureComponent (atomOwner ⟨1587,by decide⟩) 122 (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1587_0_0v (by simp) n1587_0_0t0
private theorem n1587_0_0j1 : SpanFeatureComponent (atomOwner ⟨1587,by decide⟩) 122 (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1587_0_0v (by simp) n1587_0_0t1
private theorem n1587_0_0j2 : SpanFeatureComponent (atomOwner ⟨1587,by decide⟩) 122 (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1587_0_0v (by simp) n1587_0_0t2
private theorem n1587_0_0j3 : SpanFeatureComponent (atomOwner ⟨1587,by decide⟩) 122 (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1587_0_0v (by simp) n1587_0_0t3
private theorem n1587_0_0j5 : SpanFeatureComponent (atomOwner ⟨1587,by decide⟩) 122 (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1587_0_0v (by simp) n1587_0_0t5
private theorem n1587_0_0j6 : SpanFeatureComponent (atomOwner ⟨1587,by decide⟩) 122 (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1587_0_0v (fun _ => activeSpan122) n1587_0_0t6
private theorem n1587_0_0j7 : SpanFeatureComponent (atomOwner ⟨1587,by decide⟩) 122 (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1587_0_0v (by simp) n1587_0_0t7
private theorem n1587_0_0j8 : SpanFeatureComponent (atomOwner ⟨1587,by decide⟩) 122 (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1587_0_0v (by simp) n1587_0_0t8
private theorem n1587_0_0j9 : SpanFeatureComponent (atomOwner ⟨1587,by decide⟩) 122 (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1587_0_0v (by simp) n1587_0_0t9
private theorem n1587_0_0j4 : SpanFeatureComponent (atomOwner ⟨1587,by decide⟩) 122 (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1587_valid endpointValue1588_valid endpointPass1587_4
private theorem n1587_0_0j10 : SpanFeatureComponent (atomOwner ⟨1587,by decide⟩) 122 (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1587_valid endpointValue1588_valid endpointPass1587_10
theorem atomReplay1587 : Numerics.SpanFeatureBounds (atomOwner ⟨1587,by decide⟩) (atomSpan ⟨1587,by decide⟩) (atomLeft ⟨1587,by decide⟩) (atomRight ⟨1587,by decide⟩) := by
  have hs : atomSpan ⟨1587,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1587,by decide⟩ = (⟨27772078427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1587,by decide⟩ = (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1587_0_0j0
  · exact n1587_0_0j1
  · exact n1587_0_0j2
  · exact n1587_0_0j3
  · exact n1587_0_0j4
  · exact n1587_0_0j5
  · exact n1587_0_0j6
  · exact n1587_0_0j7
  · exact n1587_0_0j8
  · exact n1587_0_0j9
  · exact n1587_0_0j10
private theorem n1588_0_0j0 : SpanFeatureComponent (atomOwner ⟨1588,by decide⟩) 122 (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1588_0_0v (by simp) n1588_0_0t0
private theorem n1588_0_0j1 : SpanFeatureComponent (atomOwner ⟨1588,by decide⟩) 122 (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1588_0_0v (by simp) n1588_0_0t1
private theorem n1588_0_0j2 : SpanFeatureComponent (atomOwner ⟨1588,by decide⟩) 122 (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1588_0_0v (by simp) n1588_0_0t2
private theorem n1588_0_0j3 : SpanFeatureComponent (atomOwner ⟨1588,by decide⟩) 122 (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1588_0_0v (by simp) n1588_0_0t3
private theorem n1588_0_0j5 : SpanFeatureComponent (atomOwner ⟨1588,by decide⟩) 122 (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1588_0_0v (by simp) n1588_0_0t5
private theorem n1588_0_0j6 : SpanFeatureComponent (atomOwner ⟨1588,by decide⟩) 122 (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1588_0_0v (fun _ => activeSpan122) n1588_0_0t6
private theorem n1588_0_0j7 : SpanFeatureComponent (atomOwner ⟨1588,by decide⟩) 122 (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1588_0_0v (by simp) n1588_0_0t7
private theorem n1588_0_0j8 : SpanFeatureComponent (atomOwner ⟨1588,by decide⟩) 122 (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1588_0_0v (by simp) n1588_0_0t8
private theorem n1588_0_0j9 : SpanFeatureComponent (atomOwner ⟨1588,by decide⟩) 122 (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1588_0_0v (by simp) n1588_0_0t9
private theorem n1588_0_0j4 : SpanFeatureComponent (atomOwner ⟨1588,by decide⟩) 122 (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1588_valid endpointValue1589_valid endpointPass1588_4
private theorem n1588_0_0j10 : SpanFeatureComponent (atomOwner ⟨1588,by decide⟩) 122 (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1588_valid endpointValue1589_valid endpointPass1588_10
theorem atomReplay1588 : Numerics.SpanFeatureBounds (atomOwner ⟨1588,by decide⟩) (atomSpan ⟨1588,by decide⟩) (atomLeft ⟨1588,by decide⟩) (atomRight ⟨1588,by decide⟩) := by
  have hs : atomSpan ⟨1588,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1588,by decide⟩ = (⟨3471563681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1588,by decide⟩ = (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1588_0_0j0
  · exact n1588_0_0j1
  · exact n1588_0_0j2
  · exact n1588_0_0j3
  · exact n1588_0_0j4
  · exact n1588_0_0j5
  · exact n1588_0_0j6
  · exact n1588_0_0j7
  · exact n1588_0_0j8
  · exact n1588_0_0j9
  · exact n1588_0_0j10
private theorem n1589_0_0j0 : SpanFeatureComponent (atomOwner ⟨1589,by decide⟩) 122 (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) (⟨105947,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1589_0_0v (by simp) n1589_0_0t0
private theorem n1589_0_0j1 : SpanFeatureComponent (atomOwner ⟨1589,by decide⟩) 122 (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) (⟨105947,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1589_0_0v (by simp) n1589_0_0t1
private theorem n1589_0_0j2 : SpanFeatureComponent (atomOwner ⟨1589,by decide⟩) 122 (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) (⟨105947,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1589_0_0v (by simp) n1589_0_0t2
private theorem n1589_0_0j3 : SpanFeatureComponent (atomOwner ⟨1589,by decide⟩) 122 (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) (⟨105947,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1589_0_0v (by simp) n1589_0_0t3
private theorem n1589_0_0j5 : SpanFeatureComponent (atomOwner ⟨1589,by decide⟩) 122 (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) (⟨105947,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1589_0_0v (by simp) n1589_0_0t5
private theorem n1589_0_0j6 : SpanFeatureComponent (atomOwner ⟨1589,by decide⟩) 122 (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) (⟨105947,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1589_0_0v (fun _ => activeSpan122) n1589_0_0t6
private theorem n1589_0_0j7 : SpanFeatureComponent (atomOwner ⟨1589,by decide⟩) 122 (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) (⟨105947,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1589_0_0v (by simp) n1589_0_0t7
private theorem n1589_0_0j8 : SpanFeatureComponent (atomOwner ⟨1589,by decide⟩) 122 (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) (⟨105947,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1589_0_0v (by simp) n1589_0_0t8
private theorem n1589_0_0j9 : SpanFeatureComponent (atomOwner ⟨1589,by decide⟩) 122 (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) (⟨105947,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1589_0_0v (by simp) n1589_0_0t9
private theorem n1589_0_0j4 : SpanFeatureComponent (atomOwner ⟨1589,by decide⟩) 122 (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) (⟨105947,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1589_valid endpointValue1590_valid endpointPass1589_4
private theorem n1589_0_0j10 : SpanFeatureComponent (atomOwner ⟨1589,by decide⟩) 122 (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) (⟨105947,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1589_valid endpointValue1590_valid endpointPass1589_10
theorem atomReplay1589 : Numerics.SpanFeatureBounds (atomOwner ⟨1589,by decide⟩) (atomSpan ⟨1589,by decide⟩) (atomLeft ⟨1589,by decide⟩) (atomRight ⟨1589,by decide⟩) := by
  have hs : atomSpan ⟨1589,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1589,by decide⟩ = (⟨1028627411,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1589,by decide⟩ = (⟨105947,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1589_0_0j0
  · exact n1589_0_0j1
  · exact n1589_0_0j2
  · exact n1589_0_0j3
  · exact n1589_0_0j4
  · exact n1589_0_0j5
  · exact n1589_0_0j6
  · exact n1589_0_0j7
  · exact n1589_0_0j8
  · exact n1589_0_0j9
  · exact n1589_0_0j10
private theorem n1590_0_0j0 : SpanFeatureComponent (atomOwner ⟨1590,by decide⟩) 122 (⟨105947,172800,by decide,by decide⟩ : ℚ) (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1590_0_0v (by simp) n1590_0_0t0
private theorem n1590_0_0j1 : SpanFeatureComponent (atomOwner ⟨1590,by decide⟩) 122 (⟨105947,172800,by decide,by decide⟩ : ℚ) (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1590_0_0v (by simp) n1590_0_0t1
private theorem n1590_0_0j2 : SpanFeatureComponent (atomOwner ⟨1590,by decide⟩) 122 (⟨105947,172800,by decide,by decide⟩ : ℚ) (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1590_0_0v (by simp) n1590_0_0t2
private theorem n1590_0_0j3 : SpanFeatureComponent (atomOwner ⟨1590,by decide⟩) 122 (⟨105947,172800,by decide,by decide⟩ : ℚ) (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1590_0_0v (by simp) n1590_0_0t3
private theorem n1590_0_0j5 : SpanFeatureComponent (atomOwner ⟨1590,by decide⟩) 122 (⟨105947,172800,by decide,by decide⟩ : ℚ) (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1590_0_0v (by simp) n1590_0_0t5
private theorem n1590_0_0j6 : SpanFeatureComponent (atomOwner ⟨1590,by decide⟩) 122 (⟨105947,172800,by decide,by decide⟩ : ℚ) (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1590_0_0v (fun _ => activeSpan122) n1590_0_0t6
private theorem n1590_0_0j7 : SpanFeatureComponent (atomOwner ⟨1590,by decide⟩) 122 (⟨105947,172800,by decide,by decide⟩ : ℚ) (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1590_0_0v (by simp) n1590_0_0t7
private theorem n1590_0_0j8 : SpanFeatureComponent (atomOwner ⟨1590,by decide⟩) 122 (⟨105947,172800,by decide,by decide⟩ : ℚ) (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1590_0_0v (by simp) n1590_0_0t8
private theorem n1590_0_0j9 : SpanFeatureComponent (atomOwner ⟨1590,by decide⟩) 122 (⟨105947,172800,by decide,by decide⟩ : ℚ) (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1590_0_0v (by simp) n1590_0_0t9
private theorem n1590_0_0j4 : SpanFeatureComponent (atomOwner ⟨1590,by decide⟩) 122 (⟨105947,172800,by decide,by decide⟩ : ℚ) (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1590_valid endpointValue1591_valid endpointPass1590_4
private theorem n1590_0_0j10 : SpanFeatureComponent (atomOwner ⟨1590,by decide⟩) 122 (⟨105947,172800,by decide,by decide⟩ : ℚ) (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1590_valid endpointValue1591_valid endpointPass1590_10
theorem atomReplay1590 : Numerics.SpanFeatureBounds (atomOwner ⟨1590,by decide⟩) (atomSpan ⟨1590,by decide⟩) (atomLeft ⟨1590,by decide⟩) (atomRight ⟨1590,by decide⟩) := by
  have hs : atomSpan ⟨1590,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1590,by decide⟩ = (⟨105947,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1590,by decide⟩ = (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1590_0_0j0
  · exact n1590_0_0j1
  · exact n1590_0_0j2
  · exact n1590_0_0j3
  · exact n1590_0_0j4
  · exact n1590_0_0j5
  · exact n1590_0_0j6
  · exact n1590_0_0j7
  · exact n1590_0_0j8
  · exact n1590_0_0j9
  · exact n1590_0_0j10
private theorem n1591_0_0j0 : SpanFeatureComponent (atomOwner ⟨1591,by decide⟩) 122 (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) (⟨128584397,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1591_0_0v (by simp) n1591_0_0t0
private theorem n1591_0_0j1 : SpanFeatureComponent (atomOwner ⟨1591,by decide⟩) 122 (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) (⟨128584397,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1591_0_0v (by simp) n1591_0_0t1
private theorem n1591_0_0j2 : SpanFeatureComponent (atomOwner ⟨1591,by decide⟩) 122 (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) (⟨128584397,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1591_0_0v (by simp) n1591_0_0t2
private theorem n1591_0_0j3 : SpanFeatureComponent (atomOwner ⟨1591,by decide⟩) 122 (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) (⟨128584397,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1591_0_0v (by simp) n1591_0_0t3
private theorem n1591_0_0j5 : SpanFeatureComponent (atomOwner ⟨1591,by decide⟩) 122 (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) (⟨128584397,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1591_0_0v (by simp) n1591_0_0t5
private theorem n1591_0_0j6 : SpanFeatureComponent (atomOwner ⟨1591,by decide⟩) 122 (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) (⟨128584397,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1591_0_0v (fun _ => activeSpan122) n1591_0_0t6
private theorem n1591_0_0j7 : SpanFeatureComponent (atomOwner ⟨1591,by decide⟩) 122 (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) (⟨128584397,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1591_0_0v (by simp) n1591_0_0t7
private theorem n1591_0_0j8 : SpanFeatureComponent (atomOwner ⟨1591,by decide⟩) 122 (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) (⟨128584397,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1591_0_0v (by simp) n1591_0_0t8
private theorem n1591_0_0j9 : SpanFeatureComponent (atomOwner ⟨1591,by decide⟩) 122 (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) (⟨128584397,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1591_0_0v (by simp) n1591_0_0t9
private theorem n1591_0_0j4 : SpanFeatureComponent (atomOwner ⟨1591,by decide⟩) 122 (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) (⟨128584397,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1591_valid endpointValue1592_valid endpointPass1591_4
private theorem n1591_0_0j10 : SpanFeatureComponent (atomOwner ⟨1591,by decide⟩) 122 (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) (⟨128584397,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1591_valid endpointValue1592_valid endpointPass1591_10
theorem atomReplay1591 : Numerics.SpanFeatureBounds (atomOwner ⟨1591,by decide⟩) (atomSpan ⟨1591,by decide⟩) (atomLeft ⟨1591,by decide⟩) (atomRight ⟨1591,by decide⟩) := by
  have hs : atomSpan ⟨1591,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1591,by decide⟩ = (⟨5554760051,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1591,by decide⟩ = (⟨128584397,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1591_0_0j0
  · exact n1591_0_0j1
  · exact n1591_0_0j2
  · exact n1591_0_0j3
  · exact n1591_0_0j4
  · exact n1591_0_0j5
  · exact n1591_0_0j6
  · exact n1591_0_0j7
  · exact n1591_0_0j8
  · exact n1591_0_0j9
  · exact n1591_0_0j10
private theorem n1592_0_0j0 : SpanFeatureComponent (atomOwner ⟨1592,by decide⟩) 122 (⟨128584397,209715200,by decide,by decide⟩ : ℚ) (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1592_0_0v (by simp) n1592_0_0t0
private theorem n1592_0_0j1 : SpanFeatureComponent (atomOwner ⟨1592,by decide⟩) 122 (⟨128584397,209715200,by decide,by decide⟩ : ℚ) (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1592_0_0v (by simp) n1592_0_0t1
private theorem n1592_0_0j2 : SpanFeatureComponent (atomOwner ⟨1592,by decide⟩) 122 (⟨128584397,209715200,by decide,by decide⟩ : ℚ) (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1592_0_0v (by simp) n1592_0_0t2
private theorem n1592_0_0j3 : SpanFeatureComponent (atomOwner ⟨1592,by decide⟩) 122 (⟨128584397,209715200,by decide,by decide⟩ : ℚ) (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1592_0_0v (by simp) n1592_0_0t3
private theorem n1592_0_0j5 : SpanFeatureComponent (atomOwner ⟨1592,by decide⟩) 122 (⟨128584397,209715200,by decide,by decide⟩ : ℚ) (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1592_0_0v (by simp) n1592_0_0t5
private theorem n1592_0_0j6 : SpanFeatureComponent (atomOwner ⟨1592,by decide⟩) 122 (⟨128584397,209715200,by decide,by decide⟩ : ℚ) (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1592_0_0v (fun _ => activeSpan122) n1592_0_0t6
private theorem n1592_0_0j7 : SpanFeatureComponent (atomOwner ⟨1592,by decide⟩) 122 (⟨128584397,209715200,by decide,by decide⟩ : ℚ) (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1592_0_0v (by simp) n1592_0_0t7
private theorem n1592_0_0j8 : SpanFeatureComponent (atomOwner ⟨1592,by decide⟩) 122 (⟨128584397,209715200,by decide,by decide⟩ : ℚ) (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1592_0_0v (by simp) n1592_0_0t8
private theorem n1592_0_0j9 : SpanFeatureComponent (atomOwner ⟨1592,by decide⟩) 122 (⟨128584397,209715200,by decide,by decide⟩ : ℚ) (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1592_0_0v (by simp) n1592_0_0t9
private theorem n1592_0_0j4 : SpanFeatureComponent (atomOwner ⟨1592,by decide⟩) 122 (⟨128584397,209715200,by decide,by decide⟩ : ℚ) (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1592_valid endpointValue1593_valid endpointPass1592_4
private theorem n1592_0_0j10 : SpanFeatureComponent (atomOwner ⟨1592,by decide⟩) 122 (⟨128584397,209715200,by decide,by decide⟩ : ℚ) (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1592_valid endpointValue1593_valid endpointPass1592_10
theorem atomReplay1592 : Numerics.SpanFeatureBounds (atomOwner ⟨1592,by decide⟩) (atomSpan ⟨1592,by decide⟩) (atomLeft ⟨1592,by decide⟩) (atomRight ⟨1592,by decide⟩) := by
  have hs : atomSpan ⟨1592,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1592,by decide⟩ = (⟨128584397,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1592,by decide⟩ = (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1592_0_0j0
  · exact n1592_0_0j1
  · exact n1592_0_0j2
  · exact n1592_0_0j3
  · exact n1592_0_0j4
  · exact n1592_0_0j5
  · exact n1592_0_0j6
  · exact n1592_0_0j7
  · exact n1592_0_0j8
  · exact n1592_0_0j9
  · exact n1592_0_0j10
private theorem n1593_0_0j0 : SpanFeatureComponent (atomOwner ⟨1593,by decide⟩) 122 (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) (⟨433985743,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1593_0_0v (by simp) n1593_0_0t0
private theorem n1593_0_0j1 : SpanFeatureComponent (atomOwner ⟨1593,by decide⟩) 122 (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) (⟨433985743,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1593_0_0v (by simp) n1593_0_0t1
private theorem n1593_0_0j2 : SpanFeatureComponent (atomOwner ⟨1593,by decide⟩) 122 (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) (⟨433985743,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1593_0_0v (by simp) n1593_0_0t2
private theorem n1593_0_0j3 : SpanFeatureComponent (atomOwner ⟨1593,by decide⟩) 122 (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) (⟨433985743,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1593_0_0v (by simp) n1593_0_0t3
private theorem n1593_0_0j5 : SpanFeatureComponent (atomOwner ⟨1593,by decide⟩) 122 (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) (⟨433985743,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1593_0_0v (by simp) n1593_0_0t5
private theorem n1593_0_0j6 : SpanFeatureComponent (atomOwner ⟨1593,by decide⟩) 122 (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) (⟨433985743,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1593_0_0v (fun _ => activeSpan122) n1593_0_0t6
private theorem n1593_0_0j7 : SpanFeatureComponent (atomOwner ⟨1593,by decide⟩) 122 (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) (⟨433985743,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1593_0_0v (by simp) n1593_0_0t7
private theorem n1593_0_0j8 : SpanFeatureComponent (atomOwner ⟨1593,by decide⟩) 122 (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) (⟨433985743,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1593_0_0v (by simp) n1593_0_0t8
private theorem n1593_0_0j9 : SpanFeatureComponent (atomOwner ⟨1593,by decide⟩) 122 (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) (⟨433985743,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1593_0_0v (by simp) n1593_0_0t9
private theorem n1593_0_0j4 : SpanFeatureComponent (atomOwner ⟨1593,by decide⟩) 122 (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) (⟨433985743,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1593_valid endpointValue1594_valid endpointPass1593_4
private theorem n1593_0_0j10 : SpanFeatureComponent (atomOwner ⟨1593,by decide⟩) 122 (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) (⟨433985743,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1593_valid endpointValue1594_valid endpointPass1593_10
theorem atomReplay1593 : Numerics.SpanFeatureBounds (atomOwner ⟨1593,by decide⟩) (atomSpan ⟨1593,by decide⟩) (atomLeft ⟨1593,by decide⟩) (atomRight ⟨1593,by decide⟩) := by
  have hs : atomSpan ⟨1593,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1593,by decide⟩ = (⟨27774658853,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1593,by decide⟩ = (⟨433985743,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1593_0_0j0
  · exact n1593_0_0j1
  · exact n1593_0_0j2
  · exact n1593_0_0j3
  · exact n1593_0_0j4
  · exact n1593_0_0j5
  · exact n1593_0_0j6
  · exact n1593_0_0j7
  · exact n1593_0_0j8
  · exact n1593_0_0j9
  · exact n1593_0_0j10
private theorem n1594_0_0j0 : SpanFeatureComponent (atomOwner ⟨1594,by decide⟩) 122 (⟨433985743,707788800,by decide,by decide⟩ : ℚ) (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1594_0_0v (by simp) n1594_0_0t0
private theorem n1594_0_0j1 : SpanFeatureComponent (atomOwner ⟨1594,by decide⟩) 122 (⟨433985743,707788800,by decide,by decide⟩ : ℚ) (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1594_0_0v (by simp) n1594_0_0t1
private theorem n1594_0_0j2 : SpanFeatureComponent (atomOwner ⟨1594,by decide⟩) 122 (⟨433985743,707788800,by decide,by decide⟩ : ℚ) (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1594_0_0v (by simp) n1594_0_0t2
private theorem n1594_0_0j3 : SpanFeatureComponent (atomOwner ⟨1594,by decide⟩) 122 (⟨433985743,707788800,by decide,by decide⟩ : ℚ) (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1594_0_0v (by simp) n1594_0_0t3
private theorem n1594_0_0j5 : SpanFeatureComponent (atomOwner ⟨1594,by decide⟩) 122 (⟨433985743,707788800,by decide,by decide⟩ : ℚ) (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1594_0_0v (by simp) n1594_0_0t5
private theorem n1594_0_0j6 : SpanFeatureComponent (atomOwner ⟨1594,by decide⟩) 122 (⟨433985743,707788800,by decide,by decide⟩ : ℚ) (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1594_0_0v (fun _ => activeSpan122) n1594_0_0t6
private theorem n1594_0_0j7 : SpanFeatureComponent (atomOwner ⟨1594,by decide⟩) 122 (⟨433985743,707788800,by decide,by decide⟩ : ℚ) (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1594_0_0v (by simp) n1594_0_0t7
private theorem n1594_0_0j8 : SpanFeatureComponent (atomOwner ⟨1594,by decide⟩) 122 (⟨433985743,707788800,by decide,by decide⟩ : ℚ) (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1594_0_0v (by simp) n1594_0_0t8
private theorem n1594_0_0j9 : SpanFeatureComponent (atomOwner ⟨1594,by decide⟩) 122 (⟨433985743,707788800,by decide,by decide⟩ : ℚ) (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1594_0_0v (by simp) n1594_0_0t9
private theorem n1594_0_0j4 : SpanFeatureComponent (atomOwner ⟨1594,by decide⟩) 122 (⟨433985743,707788800,by decide,by decide⟩ : ℚ) (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1594_valid endpointValue1595_valid endpointPass1594_4
private theorem n1594_0_0j10 : SpanFeatureComponent (atomOwner ⟨1594,by decide⟩) 122 (⟨433985743,707788800,by decide,by decide⟩ : ℚ) (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1594_valid endpointValue1595_valid endpointPass1594_10
theorem atomReplay1594 : Numerics.SpanFeatureBounds (atomOwner ⟨1594,by decide⟩) (atomSpan ⟨1594,by decide⟩) (atomLeft ⟨1594,by decide⟩) (atomRight ⟨1594,by decide⟩) := by
  have hs : atomSpan ⟨1594,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1594,by decide⟩ = (⟨433985743,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1594,by decide⟩ = (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1594_0_0j0
  · exact n1594_0_0j1
  · exact n1594_0_0j2
  · exact n1594_0_0j3
  · exact n1594_0_0j4
  · exact n1594_0_0j5
  · exact n1594_0_0j6
  · exact n1594_0_0j7
  · exact n1594_0_0j8
  · exact n1594_0_0j9
  · exact n1594_0_0j10
private theorem n1595_0_0j0 : SpanFeatureComponent (atomOwner ⟨1595,by decide⟩) 122 (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1595_0_0v (by simp) n1595_0_0t0
private theorem n1595_0_0j1 : SpanFeatureComponent (atomOwner ⟨1595,by decide⟩) 122 (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1595_0_0v (by simp) n1595_0_0t1
private theorem n1595_0_0j2 : SpanFeatureComponent (atomOwner ⟨1595,by decide⟩) 122 (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1595_0_0v (by simp) n1595_0_0t2
private theorem n1595_0_0j3 : SpanFeatureComponent (atomOwner ⟨1595,by decide⟩) 122 (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1595_0_0v (by simp) n1595_0_0t3
private theorem n1595_0_0j5 : SpanFeatureComponent (atomOwner ⟨1595,by decide⟩) 122 (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1595_0_0v (by simp) n1595_0_0t5
private theorem n1595_0_0j6 : SpanFeatureComponent (atomOwner ⟨1595,by decide⟩) 122 (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1595_0_0v (fun _ => activeSpan122) n1595_0_0t6
private theorem n1595_0_0j7 : SpanFeatureComponent (atomOwner ⟨1595,by decide⟩) 122 (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1595_0_0v (by simp) n1595_0_0t7
private theorem n1595_0_0j8 : SpanFeatureComponent (atomOwner ⟨1595,by decide⟩) 122 (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1595_0_0v (by simp) n1595_0_0t8
private theorem n1595_0_0j9 : SpanFeatureComponent (atomOwner ⟨1595,by decide⟩) 122 (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1595_0_0v (by simp) n1595_0_0t9
private theorem n1595_0_0j4 : SpanFeatureComponent (atomOwner ⟨1595,by decide⟩) 122 (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1595_valid endpointValue1596_valid endpointPass1595_4
private theorem n1595_0_0j10 : SpanFeatureComponent (atomOwner ⟨1595,by decide⟩) 122 (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1595_valid endpointValue1596_valid endpointPass1595_10
theorem atomReplay1595 : Numerics.SpanFeatureBounds (atomOwner ⟨1595,by decide⟩) (atomSpan ⟨1595,by decide⟩) (atomLeft ⟨1595,by decide⟩) (atomRight ⟨1595,by decide⟩) := by
  have hs : atomSpan ⟨1595,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1595,by decide⟩ = (⟨1028722809,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1595,by decide⟩ = (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1595_0_0j0
  · exact n1595_0_0j1
  · exact n1595_0_0j2
  · exact n1595_0_0j3
  · exact n1595_0_0j4
  · exact n1595_0_0j5
  · exact n1595_0_0j6
  · exact n1595_0_0j7
  · exact n1595_0_0j8
  · exact n1595_0_0j9
  · exact n1595_0_0j10
private theorem n1596_0_0j0 : SpanFeatureComponent (atomOwner ⟨1596,by decide⟩) 122 (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1596_0_0v (by simp) n1596_0_0t0
private theorem n1596_0_0j1 : SpanFeatureComponent (atomOwner ⟨1596,by decide⟩) 122 (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1596_0_0v (by simp) n1596_0_0t1
private theorem n1596_0_0j2 : SpanFeatureComponent (atomOwner ⟨1596,by decide⟩) 122 (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1596_0_0v (by simp) n1596_0_0t2
private theorem n1596_0_0j3 : SpanFeatureComponent (atomOwner ⟨1596,by decide⟩) 122 (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1596_0_0v (by simp) n1596_0_0t3
private theorem n1596_0_0j5 : SpanFeatureComponent (atomOwner ⟨1596,by decide⟩) 122 (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1596_0_0v (by simp) n1596_0_0t5
private theorem n1596_0_0j6 : SpanFeatureComponent (atomOwner ⟨1596,by decide⟩) 122 (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1596_0_0v (fun _ => activeSpan122) n1596_0_0t6
private theorem n1596_0_0j7 : SpanFeatureComponent (atomOwner ⟨1596,by decide⟩) 122 (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1596_0_0v (by simp) n1596_0_0t7
private theorem n1596_0_0j8 : SpanFeatureComponent (atomOwner ⟨1596,by decide⟩) 122 (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1596_0_0v (by simp) n1596_0_0t8
private theorem n1596_0_0j9 : SpanFeatureComponent (atomOwner ⟨1596,by decide⟩) 122 (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1596_0_0v (by simp) n1596_0_0t9
private theorem n1596_0_0j4 : SpanFeatureComponent (atomOwner ⟨1596,by decide⟩) 122 (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1596_valid endpointValue1597_valid endpointPass1596_4
private theorem n1596_0_0j10 : SpanFeatureComponent (atomOwner ⟨1596,by decide⟩) 122 (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1596_valid endpointValue1597_valid endpointPass1596_10
theorem atomReplay1596 : Numerics.SpanFeatureBounds (atomOwner ⟨1596,by decide⟩) (atomSpan ⟨1596,by decide⟩) (atomLeft ⟨1596,by decide⟩) (atomRight ⟨1596,by decide⟩) := by
  have hs : atomSpan ⟨1596,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1596,by decide⟩ = (⟨694398593,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1596,by decide⟩ = (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1596_0_0j0
  · exact n1596_0_0j1
  · exact n1596_0_0j2
  · exact n1596_0_0j3
  · exact n1596_0_0j4
  · exact n1596_0_0j5
  · exact n1596_0_0j6
  · exact n1596_0_0j7
  · exact n1596_0_0j8
  · exact n1596_0_0j9
  · exact n1596_0_0j10
private theorem n1597_0_0j0 : SpanFeatureComponent (atomOwner ⟨1597,by decide⟩) 122 (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) (⟨2009317,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1597_0_0v (by simp) n1597_0_0t0
private theorem n1597_0_0j1 : SpanFeatureComponent (atomOwner ⟨1597,by decide⟩) 122 (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) (⟨2009317,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1597_0_0v (by simp) n1597_0_0t1
private theorem n1597_0_0j2 : SpanFeatureComponent (atomOwner ⟨1597,by decide⟩) 122 (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) (⟨2009317,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1597_0_0v (by simp) n1597_0_0t2
private theorem n1597_0_0j3 : SpanFeatureComponent (atomOwner ⟨1597,by decide⟩) 122 (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) (⟨2009317,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1597_0_0v (by simp) n1597_0_0t3
private theorem n1597_0_0j5 : SpanFeatureComponent (atomOwner ⟨1597,by decide⟩) 122 (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) (⟨2009317,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1597_0_0v (by simp) n1597_0_0t5
private theorem n1597_0_0j6 : SpanFeatureComponent (atomOwner ⟨1597,by decide⟩) 122 (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) (⟨2009317,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1597_0_0v (fun _ => activeSpan122) n1597_0_0t6
private theorem n1597_0_0j7 : SpanFeatureComponent (atomOwner ⟨1597,by decide⟩) 122 (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) (⟨2009317,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1597_0_0v (by simp) n1597_0_0t7
private theorem n1597_0_0j8 : SpanFeatureComponent (atomOwner ⟨1597,by decide⟩) 122 (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) (⟨2009317,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1597_0_0v (by simp) n1597_0_0t8
private theorem n1597_0_0j9 : SpanFeatureComponent (atomOwner ⟨1597,by decide⟩) 122 (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) (⟨2009317,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1597_0_0v (by simp) n1597_0_0t9
private theorem n1597_0_0j4 : SpanFeatureComponent (atomOwner ⟨1597,by decide⟩) 122 (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) (⟨2009317,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1597_valid endpointValue1598_valid endpointPass1597_4
private theorem n1597_0_0j10 : SpanFeatureComponent (atomOwner ⟨1597,by decide⟩) 122 (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) (⟨2009317,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1597_valid endpointValue1598_valid endpointPass1597_10
theorem atomReplay1597 : Numerics.SpanFeatureBounds (atomOwner ⟨1597,by decide⟩) (atomSpan ⟨1597,by decide⟩) (atomLeft ⟨1597,by decide⟩) (atomRight ⟨1597,by decide⟩) := by
  have hs : atomSpan ⟨1597,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1597,by decide⟩ = (⟨27776371177,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1597,by decide⟩ = (⟨2009317,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1597_0_0j0
  · exact n1597_0_0j1
  · exact n1597_0_0j2
  · exact n1597_0_0j3
  · exact n1597_0_0j4
  · exact n1597_0_0j5
  · exact n1597_0_0j6
  · exact n1597_0_0j7
  · exact n1597_0_0j8
  · exact n1597_0_0j9
  · exact n1597_0_0j10
private theorem n1598_0_0j0 : SpanFeatureComponent (atomOwner ⟨1598,by decide⟩) 122 (⟨2009317,3276800,by decide,by decide⟩ : ℚ) (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1598_0_0v (by simp) n1598_0_0t0
private theorem n1598_0_0j1 : SpanFeatureComponent (atomOwner ⟨1598,by decide⟩) 122 (⟨2009317,3276800,by decide,by decide⟩ : ℚ) (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1598_0_0v (by simp) n1598_0_0t1
private theorem n1598_0_0j2 : SpanFeatureComponent (atomOwner ⟨1598,by decide⟩) 122 (⟨2009317,3276800,by decide,by decide⟩ : ℚ) (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1598_0_0v (by simp) n1598_0_0t2
private theorem n1598_0_0j3 : SpanFeatureComponent (atomOwner ⟨1598,by decide⟩) 122 (⟨2009317,3276800,by decide,by decide⟩ : ℚ) (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1598_0_0v (by simp) n1598_0_0t3
private theorem n1598_0_0j5 : SpanFeatureComponent (atomOwner ⟨1598,by decide⟩) 122 (⟨2009317,3276800,by decide,by decide⟩ : ℚ) (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1598_0_0v (by simp) n1598_0_0t5
private theorem n1598_0_0j6 : SpanFeatureComponent (atomOwner ⟨1598,by decide⟩) 122 (⟨2009317,3276800,by decide,by decide⟩ : ℚ) (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1598_0_0v (fun _ => activeSpan122) n1598_0_0t6
private theorem n1598_0_0j7 : SpanFeatureComponent (atomOwner ⟨1598,by decide⟩) 122 (⟨2009317,3276800,by decide,by decide⟩ : ℚ) (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1598_0_0v (by simp) n1598_0_0t7
private theorem n1598_0_0j8 : SpanFeatureComponent (atomOwner ⟨1598,by decide⟩) 122 (⟨2009317,3276800,by decide,by decide⟩ : ℚ) (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1598_0_0v (by simp) n1598_0_0t8
private theorem n1598_0_0j9 : SpanFeatureComponent (atomOwner ⟨1598,by decide⟩) 122 (⟨2009317,3276800,by decide,by decide⟩ : ℚ) (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1598_0_0v (by simp) n1598_0_0t9
private theorem n1598_0_0j4 : SpanFeatureComponent (atomOwner ⟨1598,by decide⟩) 122 (⟨2009317,3276800,by decide,by decide⟩ : ℚ) (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1598_valid endpointValue1599_valid endpointPass1598_4
private theorem n1598_0_0j10 : SpanFeatureComponent (atomOwner ⟨1598,by decide⟩) 122 (⟨2009317,3276800,by decide,by decide⟩ : ℚ) (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1598_valid endpointValue1599_valid endpointPass1598_10
theorem atomReplay1598 : Numerics.SpanFeatureBounds (atomOwner ⟨1598,by decide⟩) (atomSpan ⟨1598,by decide⟩) (atomLeft ⟨1598,by decide⟩) (atomRight ⟨1598,by decide⟩) := by
  have hs : atomSpan ⟨1598,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1598,by decide⟩ = (⟨2009317,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1598,by decide⟩ = (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1598_0_0j0
  · exact n1598_0_0j1
  · exact n1598_0_0j2
  · exact n1598_0_0j3
  · exact n1598_0_0j4
  · exact n1598_0_0j5
  · exact n1598_0_0j6
  · exact n1598_0_0j7
  · exact n1598_0_0j8
  · exact n1598_0_0j9
  · exact n1598_0_0j10
private theorem n1599_0_0j0 : SpanFeatureComponent (atomOwner ⟨1599,by decide⟩) 122 (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1599_0_0v (by simp) n1599_0_0t0
private theorem n1599_0_0j1 : SpanFeatureComponent (atomOwner ⟨1599,by decide⟩) 122 (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1599_0_0v (by simp) n1599_0_0t1
private theorem n1599_0_0j2 : SpanFeatureComponent (atomOwner ⟨1599,by decide⟩) 122 (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1599_0_0v (by simp) n1599_0_0t2
private theorem n1599_0_0j3 : SpanFeatureComponent (atomOwner ⟨1599,by decide⟩) 122 (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1599_0_0v (by simp) n1599_0_0t3
private theorem n1599_0_0j5 : SpanFeatureComponent (atomOwner ⟨1599,by decide⟩) 122 (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1599_0_0v (by simp) n1599_0_0t5
private theorem n1599_0_0j6 : SpanFeatureComponent (atomOwner ⟨1599,by decide⟩) 122 (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1599_0_0v (fun _ => activeSpan122) n1599_0_0t6
private theorem n1599_0_0j7 : SpanFeatureComponent (atomOwner ⟨1599,by decide⟩) 122 (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1599_0_0v (by simp) n1599_0_0t7
private theorem n1599_0_0j8 : SpanFeatureComponent (atomOwner ⟨1599,by decide⟩) 122 (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1599_0_0v (by simp) n1599_0_0t8
private theorem n1599_0_0j9 : SpanFeatureComponent (atomOwner ⟨1599,by decide⟩) 122 (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1599_0_0v (by simp) n1599_0_0t9
private theorem n1599_0_0j4 : SpanFeatureComponent (atomOwner ⟨1599,by decide⟩) 122 (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1599_valid endpointValue1600_valid endpointPass1599_4
private theorem n1599_0_0j10 : SpanFeatureComponent (atomOwner ⟨1599,by decide⟩) 122 (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1599_valid endpointValue1600_valid endpointPass1599_10
theorem atomReplay1599 : Numerics.SpanFeatureBounds (atomOwner ⟨1599,by decide⟩) (atomSpan ⟨1599,by decide⟩) (atomLeft ⟨1599,by decide⟩) (atomRight ⟨1599,by decide⟩) := by
  have hs : atomSpan ⟨1599,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1599,by decide⟩ = (⟨27777224807,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1599,by decide⟩ = (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1599_0_0j0
  · exact n1599_0_0j1
  · exact n1599_0_0j2
  · exact n1599_0_0j3
  · exact n1599_0_0j4
  · exact n1599_0_0j5
  · exact n1599_0_0j6
  · exact n1599_0_0j7
  · exact n1599_0_0j8
  · exact n1599_0_0j9
  · exact n1599_0_0j10

theorem replayPart49 : CoversIndices AtomReplayed 1568 1600 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1568 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1568
  · intro h
    exact atomReplay1569
  · intro h
    exact atomReplay1570
  · intro h
    exact atomReplay1571
  · intro h
    exact atomReplay1572
  · intro h
    exact atomReplay1573
  · intro h
    exact atomReplay1574
  · intro h
    exact atomReplay1575
  · intro h
    exact atomReplay1576
  · intro h
    exact atomReplay1577
  · intro h
    exact atomReplay1578
  · intro h
    exact atomReplay1579
  · intro h
    exact atomReplay1580
  · intro h
    exact atomReplay1581
  · intro h
    exact atomReplay1582
  · intro h
    exact atomReplay1583
  · intro h
    exact atomReplay1584
  · intro h
    exact atomReplay1585
  · intro h
    exact atomReplay1586
  · intro h
    exact atomReplay1587
  · intro h
    exact atomReplay1588
  · intro h
    exact atomReplay1589
  · intro h
    exact atomReplay1590
  · intro h
    exact atomReplay1591
  · intro h
    exact atomReplay1592
  · intro h
    exact atomReplay1593
  · intro h
    exact atomReplay1594
  · intro h
    exact atomReplay1595
  · intro h
    exact atomReplay1596
  · intro h
    exact atomReplay1597
  · intro h
    exact atomReplay1598
  · intro h
    exact atomReplay1599
end Frankl.CertificateFeature
