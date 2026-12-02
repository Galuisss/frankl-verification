import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part239
import Frankl.CertificateFeatureReplay.Part237
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7648_0_0j0 : SpanFeatureComponent (atomOwner ⟨7648,by decide⟩) 132 (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7648_0_0v (by simp) n7648_0_0t0
private theorem n7648_0_0j1 : SpanFeatureComponent (atomOwner ⟨7648,by decide⟩) 132 (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7648_0_0v (by simp) n7648_0_0t1
private theorem n7648_0_0j2 : SpanFeatureComponent (atomOwner ⟨7648,by decide⟩) 132 (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7648_0_0v (by simp) n7648_0_0t2
private theorem n7648_0_0j3 : SpanFeatureComponent (atomOwner ⟨7648,by decide⟩) 132 (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7648_0_0v (by simp) n7648_0_0t3
private theorem n7648_0_0j5 : SpanFeatureComponent (atomOwner ⟨7648,by decide⟩) 132 (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7648_0_0v (by simp) n7648_0_0t5
private theorem n7648_0_0j6 : SpanFeatureComponent (atomOwner ⟨7648,by decide⟩) 132 (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7648_0_0v (fun _ => activeSpan132) n7648_0_0t6
private theorem n7648_0_0j7 : SpanFeatureComponent (atomOwner ⟨7648,by decide⟩) 132 (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7648_0_0v (by simp) n7648_0_0t7
private theorem n7648_0_0j8 : SpanFeatureComponent (atomOwner ⟨7648,by decide⟩) 132 (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7648_0_0v (by simp) n7648_0_0t8
private theorem n7648_0_0j9 : SpanFeatureComponent (atomOwner ⟨7648,by decide⟩) 132 (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7648_0_0v (by simp) n7648_0_0t9
private theorem n7648_0_0j4 : SpanFeatureComponent (atomOwner ⟨7648,by decide⟩) 132 (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7648_valid endpointValue7649_valid endpointPass7648_4
private theorem n7648_0_0j10 : SpanFeatureComponent (atomOwner ⟨7648,by decide⟩) 132 (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7648_valid endpointValue7649_valid endpointPass7648_10
theorem atomReplay7648 : Numerics.SpanFeatureBounds (atomOwner ⟨7648,by decide⟩) (atomSpan ⟨7648,by decide⟩) (atomLeft ⟨7648,by decide⟩) (atomRight ⟨7648,by decide⟩) := by
  have hs : atomSpan ⟨7648,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7648,by decide⟩ = (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7648,by decide⟩ = (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7648_0_0j0
  · exact n7648_0_0j1
  · exact n7648_0_0j2
  · exact n7648_0_0j3
  · exact n7648_0_0j4
  · exact n7648_0_0j5
  · exact n7648_0_0j6
  · exact n7648_0_0j7
  · exact n7648_0_0j8
  · exact n7648_0_0j9
  · exact n7648_0_0j10
private theorem n7649_0_0j0 : SpanFeatureComponent (atomOwner ⟨7649,by decide⟩) 132 (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) (⟨222151331,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7649_0_0v (by simp) n7649_0_0t0
private theorem n7649_0_0j1 : SpanFeatureComponent (atomOwner ⟨7649,by decide⟩) 132 (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) (⟨222151331,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7649_0_0v (by simp) n7649_0_0t1
private theorem n7649_0_0j2 : SpanFeatureComponent (atomOwner ⟨7649,by decide⟩) 132 (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) (⟨222151331,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7649_0_0v (by simp) n7649_0_0t2
private theorem n7649_0_0j3 : SpanFeatureComponent (atomOwner ⟨7649,by decide⟩) 132 (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) (⟨222151331,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7649_0_0v (by simp) n7649_0_0t3
private theorem n7649_0_0j5 : SpanFeatureComponent (atomOwner ⟨7649,by decide⟩) 132 (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) (⟨222151331,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7649_0_0v (by simp) n7649_0_0t5
private theorem n7649_0_0j6 : SpanFeatureComponent (atomOwner ⟨7649,by decide⟩) 132 (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) (⟨222151331,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7649_0_0v (fun _ => activeSpan132) n7649_0_0t6
private theorem n7649_0_0j7 : SpanFeatureComponent (atomOwner ⟨7649,by decide⟩) 132 (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) (⟨222151331,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7649_0_0v (by simp) n7649_0_0t7
private theorem n7649_0_0j8 : SpanFeatureComponent (atomOwner ⟨7649,by decide⟩) 132 (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) (⟨222151331,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7649_0_0v (by simp) n7649_0_0t8
private theorem n7649_0_0j9 : SpanFeatureComponent (atomOwner ⟨7649,by decide⟩) 132 (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) (⟨222151331,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7649_0_0v (by simp) n7649_0_0t9
private theorem n7649_0_0j4 : SpanFeatureComponent (atomOwner ⟨7649,by decide⟩) 132 (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) (⟨222151331,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7649_valid endpointValue7650_valid endpointPass7649_4
private theorem n7649_0_0j10 : SpanFeatureComponent (atomOwner ⟨7649,by decide⟩) 132 (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) (⟨222151331,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7649_valid endpointValue7650_valid endpointPass7649_10
theorem atomReplay7649 : Numerics.SpanFeatureBounds (atomOwner ⟨7649,by decide⟩) (atomSpan ⟨7649,by decide⟩) (atomLeft ⟨7649,by decide⟩) (atomRight ⟨7649,by decide⟩) := by
  have hs : atomSpan ⟨7649,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7649,by decide⟩ = (⟨3748749191,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7649,by decide⟩ = (⟨222151331,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7649_0_0j0
  · exact n7649_0_0j1
  · exact n7649_0_0j2
  · exact n7649_0_0j3
  · exact n7649_0_0j4
  · exact n7649_0_0j5
  · exact n7649_0_0j6
  · exact n7649_0_0j7
  · exact n7649_0_0j8
  · exact n7649_0_0j9
  · exact n7649_0_0j10
private theorem n7650_0_0j0 : SpanFeatureComponent (atomOwner ⟨7650,by decide⟩) 132 (⟨222151331,335544320,by decide,by decide⟩ : ℚ) (⟨468607283,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7650_0_0v (by simp) n7650_0_0t0
private theorem n7650_0_0j1 : SpanFeatureComponent (atomOwner ⟨7650,by decide⟩) 132 (⟨222151331,335544320,by decide,by decide⟩ : ℚ) (⟨468607283,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7650_0_0v (by simp) n7650_0_0t1
private theorem n7650_0_0j2 : SpanFeatureComponent (atomOwner ⟨7650,by decide⟩) 132 (⟨222151331,335544320,by decide,by decide⟩ : ℚ) (⟨468607283,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7650_0_0v (by simp) n7650_0_0t2
private theorem n7650_0_0j3 : SpanFeatureComponent (atomOwner ⟨7650,by decide⟩) 132 (⟨222151331,335544320,by decide,by decide⟩ : ℚ) (⟨468607283,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7650_0_0v (by simp) n7650_0_0t3
private theorem n7650_0_0j5 : SpanFeatureComponent (atomOwner ⟨7650,by decide⟩) 132 (⟨222151331,335544320,by decide,by decide⟩ : ℚ) (⟨468607283,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7650_0_0v (by simp) n7650_0_0t5
private theorem n7650_0_0j6 : SpanFeatureComponent (atomOwner ⟨7650,by decide⟩) 132 (⟨222151331,335544320,by decide,by decide⟩ : ℚ) (⟨468607283,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7650_0_0v (fun _ => activeSpan132) n7650_0_0t6
private theorem n7650_0_0j7 : SpanFeatureComponent (atomOwner ⟨7650,by decide⟩) 132 (⟨222151331,335544320,by decide,by decide⟩ : ℚ) (⟨468607283,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7650_0_0v (by simp) n7650_0_0t7
private theorem n7650_0_0j8 : SpanFeatureComponent (atomOwner ⟨7650,by decide⟩) 132 (⟨222151331,335544320,by decide,by decide⟩ : ℚ) (⟨468607283,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7650_0_0v (by simp) n7650_0_0t8
private theorem n7650_0_0j9 : SpanFeatureComponent (atomOwner ⟨7650,by decide⟩) 132 (⟨222151331,335544320,by decide,by decide⟩ : ℚ) (⟨468607283,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7650_0_0v (by simp) n7650_0_0t9
private theorem n7650_0_0j4 : SpanFeatureComponent (atomOwner ⟨7650,by decide⟩) 132 (⟨222151331,335544320,by decide,by decide⟩ : ℚ) (⟨468607283,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7650_valid endpointValue7651_valid endpointPass7650_4
private theorem n7650_0_0j10 : SpanFeatureComponent (atomOwner ⟨7650,by decide⟩) 132 (⟨222151331,335544320,by decide,by decide⟩ : ℚ) (⟨468607283,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7650_valid endpointValue7651_valid endpointPass7650_10
theorem atomReplay7650 : Numerics.SpanFeatureBounds (atomOwner ⟨7650,by decide⟩) (atomSpan ⟨7650,by decide⟩) (atomLeft ⟨7650,by decide⟩) (atomRight ⟨7650,by decide⟩) := by
  have hs : atomSpan ⟨7650,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7650,by decide⟩ = (⟨222151331,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7650,by decide⟩ = (⟨468607283,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7650_0_0j0
  · exact n7650_0_0j1
  · exact n7650_0_0j2
  · exact n7650_0_0j3
  · exact n7650_0_0j4
  · exact n7650_0_0j5
  · exact n7650_0_0j6
  · exact n7650_0_0j7
  · exact n7650_0_0j8
  · exact n7650_0_0j9
  · exact n7650_0_0j10
private theorem n7651_0_0j0 : SpanFeatureComponent (atomOwner ⟨7651,by decide⟩) 132 (⟨468607283,707788800,by decide,by decide⟩ : ℚ) (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7651_0_0v (by simp) n7651_0_0t0
private theorem n7651_0_0j1 : SpanFeatureComponent (atomOwner ⟨7651,by decide⟩) 132 (⟨468607283,707788800,by decide,by decide⟩ : ℚ) (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7651_0_0v (by simp) n7651_0_0t1
private theorem n7651_0_0j2 : SpanFeatureComponent (atomOwner ⟨7651,by decide⟩) 132 (⟨468607283,707788800,by decide,by decide⟩ : ℚ) (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7651_0_0v (by simp) n7651_0_0t2
private theorem n7651_0_0j3 : SpanFeatureComponent (atomOwner ⟨7651,by decide⟩) 132 (⟨468607283,707788800,by decide,by decide⟩ : ℚ) (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7651_0_0v (by simp) n7651_0_0t3
private theorem n7651_0_0j5 : SpanFeatureComponent (atomOwner ⟨7651,by decide⟩) 132 (⟨468607283,707788800,by decide,by decide⟩ : ℚ) (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7651_0_0v (by simp) n7651_0_0t5
private theorem n7651_0_0j6 : SpanFeatureComponent (atomOwner ⟨7651,by decide⟩) 132 (⟨468607283,707788800,by decide,by decide⟩ : ℚ) (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7651_0_0v (fun _ => activeSpan132) n7651_0_0t6
private theorem n7651_0_0j7 : SpanFeatureComponent (atomOwner ⟨7651,by decide⟩) 132 (⟨468607283,707788800,by decide,by decide⟩ : ℚ) (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7651_0_0v (by simp) n7651_0_0t7
private theorem n7651_0_0j8 : SpanFeatureComponent (atomOwner ⟨7651,by decide⟩) 132 (⟨468607283,707788800,by decide,by decide⟩ : ℚ) (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7651_0_0v (by simp) n7651_0_0t8
private theorem n7651_0_0j9 : SpanFeatureComponent (atomOwner ⟨7651,by decide⟩) 132 (⟨468607283,707788800,by decide,by decide⟩ : ℚ) (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7651_0_0v (by simp) n7651_0_0t9
private theorem n7651_0_0j4 : SpanFeatureComponent (atomOwner ⟨7651,by decide⟩) 132 (⟨468607283,707788800,by decide,by decide⟩ : ℚ) (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7651_valid endpointValue7652_valid endpointPass7651_4
private theorem n7651_0_0j10 : SpanFeatureComponent (atomOwner ⟨7651,by decide⟩) 132 (⟨468607283,707788800,by decide,by decide⟩ : ℚ) (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7651_valid endpointValue7652_valid endpointPass7651_10
theorem atomReplay7651 : Numerics.SpanFeatureBounds (atomOwner ⟨7651,by decide⟩) (atomSpan ⟨7651,by decide⟩) (atomLeft ⟨7651,by decide⟩) (atomRight ⟨7651,by decide⟩) := by
  have hs : atomSpan ⟨7651,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7651,by decide⟩ = (⟨468607283,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7651,by decide⟩ = (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7651_0_0j0
  · exact n7651_0_0j1
  · exact n7651_0_0j2
  · exact n7651_0_0j3
  · exact n7651_0_0j4
  · exact n7651_0_0j5
  · exact n7651_0_0j6
  · exact n7651_0_0j7
  · exact n7651_0_0j8
  · exact n7651_0_0j9
  · exact n7651_0_0j10
private theorem n7652_0_0j0 : SpanFeatureComponent (atomOwner ⟨7652,by decide⟩) 132 (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) (⟨138850647,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7652_0_0v (by simp) n7652_0_0t0
private theorem n7652_0_0j1 : SpanFeatureComponent (atomOwner ⟨7652,by decide⟩) 132 (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) (⟨138850647,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7652_0_0v (by simp) n7652_0_0t1
private theorem n7652_0_0j2 : SpanFeatureComponent (atomOwner ⟨7652,by decide⟩) 132 (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) (⟨138850647,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7652_0_0v (by simp) n7652_0_0t2
private theorem n7652_0_0j3 : SpanFeatureComponent (atomOwner ⟨7652,by decide⟩) 132 (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) (⟨138850647,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7652_0_0v (by simp) n7652_0_0t3
private theorem n7652_0_0j5 : SpanFeatureComponent (atomOwner ⟨7652,by decide⟩) 132 (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) (⟨138850647,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7652_0_0v (by simp) n7652_0_0t5
private theorem n7652_0_0j6 : SpanFeatureComponent (atomOwner ⟨7652,by decide⟩) 132 (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) (⟨138850647,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7652_0_0v (fun _ => activeSpan132) n7652_0_0t6
private theorem n7652_0_0j7 : SpanFeatureComponent (atomOwner ⟨7652,by decide⟩) 132 (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) (⟨138850647,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7652_0_0v (by simp) n7652_0_0t7
private theorem n7652_0_0j8 : SpanFeatureComponent (atomOwner ⟨7652,by decide⟩) 132 (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) (⟨138850647,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7652_0_0v (by simp) n7652_0_0t8
private theorem n7652_0_0j9 : SpanFeatureComponent (atomOwner ⟨7652,by decide⟩) 132 (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) (⟨138850647,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7652_0_0v (by simp) n7652_0_0t9
private theorem n7652_0_0j4 : SpanFeatureComponent (atomOwner ⟨7652,by decide⟩) 132 (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) (⟨138850647,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7652_valid endpointValue7653_valid endpointPass7652_4
private theorem n7652_0_0j10 : SpanFeatureComponent (atomOwner ⟨7652,by decide⟩) 132 (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) (⟨138850647,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7652_valid endpointValue7653_valid endpointPass7652_10
theorem atomReplay7652 : Numerics.SpanFeatureBounds (atomOwner ⟨7652,by decide⟩) (atomSpan ⟨7652,by decide⟩) (atomLeft ⟨7652,by decide⟩) (atomRight ⟨7652,by decide⟩) := by
  have hs : atomSpan ⟨7652,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7652,by decide⟩ = (⟨29991302803,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7652,by decide⟩ = (⟨138850647,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7652_0_0j0
  · exact n7652_0_0j1
  · exact n7652_0_0j2
  · exact n7652_0_0j3
  · exact n7652_0_0j4
  · exact n7652_0_0j5
  · exact n7652_0_0j6
  · exact n7652_0_0j7
  · exact n7652_0_0j8
  · exact n7652_0_0j9
  · exact n7652_0_0j10
private theorem n7653_0_0j0 : SpanFeatureComponent (atomOwner ⟨7653,by decide⟩) 132 (⟨138850647,209715200,by decide,by decide⟩ : ℚ) (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7653_0_0v (by simp) n7653_0_0t0
private theorem n7653_0_0j1 : SpanFeatureComponent (atomOwner ⟨7653,by decide⟩) 132 (⟨138850647,209715200,by decide,by decide⟩ : ℚ) (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7653_0_0v (by simp) n7653_0_0t1
private theorem n7653_0_0j2 : SpanFeatureComponent (atomOwner ⟨7653,by decide⟩) 132 (⟨138850647,209715200,by decide,by decide⟩ : ℚ) (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7653_0_0v (by simp) n7653_0_0t2
private theorem n7653_0_0j3 : SpanFeatureComponent (atomOwner ⟨7653,by decide⟩) 132 (⟨138850647,209715200,by decide,by decide⟩ : ℚ) (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7653_0_0v (by simp) n7653_0_0t3
private theorem n7653_0_0j5 : SpanFeatureComponent (atomOwner ⟨7653,by decide⟩) 132 (⟨138850647,209715200,by decide,by decide⟩ : ℚ) (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7653_0_0v (by simp) n7653_0_0t5
private theorem n7653_0_0j6 : SpanFeatureComponent (atomOwner ⟨7653,by decide⟩) 132 (⟨138850647,209715200,by decide,by decide⟩ : ℚ) (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7653_0_0v (fun _ => activeSpan132) n7653_0_0t6
private theorem n7653_0_0j7 : SpanFeatureComponent (atomOwner ⟨7653,by decide⟩) 132 (⟨138850647,209715200,by decide,by decide⟩ : ℚ) (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7653_0_0v (by simp) n7653_0_0t7
private theorem n7653_0_0j8 : SpanFeatureComponent (atomOwner ⟨7653,by decide⟩) 132 (⟨138850647,209715200,by decide,by decide⟩ : ℚ) (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7653_0_0v (by simp) n7653_0_0t8
private theorem n7653_0_0j9 : SpanFeatureComponent (atomOwner ⟨7653,by decide⟩) 132 (⟨138850647,209715200,by decide,by decide⟩ : ℚ) (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7653_0_0v (by simp) n7653_0_0t9
private theorem n7653_0_0j4 : SpanFeatureComponent (atomOwner ⟨7653,by decide⟩) 132 (⟨138850647,209715200,by decide,by decide⟩ : ℚ) (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7653_valid endpointValue7654_valid endpointPass7653_4
private theorem n7653_0_0j10 : SpanFeatureComponent (atomOwner ⟨7653,by decide⟩) 132 (⟨138850647,209715200,by decide,by decide⟩ : ℚ) (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7653_valid endpointValue7654_valid endpointPass7653_10
theorem atomReplay7653 : Numerics.SpanFeatureBounds (atomOwner ⟨7653,by decide⟩) (atomSpan ⟨7653,by decide⟩) (atomLeft ⟨7653,by decide⟩) (atomRight ⟨7653,by decide⟩) := by
  have hs : atomSpan ⟨7653,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7653,by decide⟩ = (⟨138850647,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7653,by decide⟩ = (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7653_0_0j0
  · exact n7653_0_0j1
  · exact n7653_0_0j2
  · exact n7653_0_0j3
  · exact n7653_0_0j4
  · exact n7653_0_0j5
  · exact n7653_0_0j6
  · exact n7653_0_0j7
  · exact n7653_0_0j8
  · exact n7653_0_0j9
  · exact n7653_0_0j10
private theorem n7654_0_0j0 : SpanFeatureComponent (atomOwner ⟨7654,by decide⟩) 132 (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) (⟨2343173,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7654_0_0v (by simp) n7654_0_0t0
private theorem n7654_0_0j1 : SpanFeatureComponent (atomOwner ⟨7654,by decide⟩) 132 (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) (⟨2343173,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7654_0_0v (by simp) n7654_0_0t1
private theorem n7654_0_0j2 : SpanFeatureComponent (atomOwner ⟨7654,by decide⟩) 132 (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) (⟨2343173,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7654_0_0v (by simp) n7654_0_0t2
private theorem n7654_0_0j3 : SpanFeatureComponent (atomOwner ⟨7654,by decide⟩) 132 (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) (⟨2343173,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7654_0_0v (by simp) n7654_0_0t3
private theorem n7654_0_0j5 : SpanFeatureComponent (atomOwner ⟨7654,by decide⟩) 132 (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) (⟨2343173,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7654_0_0v (by simp) n7654_0_0t5
private theorem n7654_0_0j6 : SpanFeatureComponent (atomOwner ⟨7654,by decide⟩) 132 (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) (⟨2343173,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7654_0_0v (fun _ => activeSpan132) n7654_0_0t6
private theorem n7654_0_0j7 : SpanFeatureComponent (atomOwner ⟨7654,by decide⟩) 132 (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) (⟨2343173,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7654_0_0v (by simp) n7654_0_0t7
private theorem n7654_0_0j8 : SpanFeatureComponent (atomOwner ⟨7654,by decide⟩) 132 (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) (⟨2343173,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7654_0_0v (by simp) n7654_0_0t8
private theorem n7654_0_0j9 : SpanFeatureComponent (atomOwner ⟨7654,by decide⟩) 132 (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) (⟨2343173,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7654_0_0v (by simp) n7654_0_0t9
private theorem n7654_0_0j4 : SpanFeatureComponent (atomOwner ⟨7654,by decide⟩) 132 (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) (⟨2343173,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7654_valid endpointValue7655_valid endpointPass7654_4
private theorem n7654_0_0j10 : SpanFeatureComponent (atomOwner ⟨7654,by decide⟩) 132 (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) (⟨2343173,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7654_valid endpointValue7655_valid endpointPass7654_10
theorem atomReplay7654 : Numerics.SpanFeatureBounds (atomOwner ⟨7654,by decide⟩) (atomSpan ⟨7654,by decide⟩) (atomLeft ⟨7654,by decide⟩) (atomRight ⟨7654,by decide⟩) := by
  have hs : atomSpan ⟨7654,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7654,by decide⟩ = (⟨29992176953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7654,by decide⟩ = (⟨2343173,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7654_0_0j0
  · exact n7654_0_0j1
  · exact n7654_0_0j2
  · exact n7654_0_0j3
  · exact n7654_0_0j4
  · exact n7654_0_0j5
  · exact n7654_0_0j6
  · exact n7654_0_0j7
  · exact n7654_0_0j8
  · exact n7654_0_0j9
  · exact n7654_0_0j10
private theorem n7655_0_0j0 : SpanFeatureComponent (atomOwner ⟨7655,by decide⟩) 132 (⟨2343173,3538944,by decide,by decide⟩ : ℚ) (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7655_0_0v (by simp) n7655_0_0t0
private theorem n7655_0_0j1 : SpanFeatureComponent (atomOwner ⟨7655,by decide⟩) 132 (⟨2343173,3538944,by decide,by decide⟩ : ℚ) (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7655_0_0v (by simp) n7655_0_0t1
private theorem n7655_0_0j2 : SpanFeatureComponent (atomOwner ⟨7655,by decide⟩) 132 (⟨2343173,3538944,by decide,by decide⟩ : ℚ) (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7655_0_0v (by simp) n7655_0_0t2
private theorem n7655_0_0j3 : SpanFeatureComponent (atomOwner ⟨7655,by decide⟩) 132 (⟨2343173,3538944,by decide,by decide⟩ : ℚ) (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7655_0_0v (by simp) n7655_0_0t3
private theorem n7655_0_0j5 : SpanFeatureComponent (atomOwner ⟨7655,by decide⟩) 132 (⟨2343173,3538944,by decide,by decide⟩ : ℚ) (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7655_0_0v (by simp) n7655_0_0t5
private theorem n7655_0_0j6 : SpanFeatureComponent (atomOwner ⟨7655,by decide⟩) 132 (⟨2343173,3538944,by decide,by decide⟩ : ℚ) (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7655_0_0v (fun _ => activeSpan132) n7655_0_0t6
private theorem n7655_0_0j7 : SpanFeatureComponent (atomOwner ⟨7655,by decide⟩) 132 (⟨2343173,3538944,by decide,by decide⟩ : ℚ) (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7655_0_0v (by simp) n7655_0_0t7
private theorem n7655_0_0j8 : SpanFeatureComponent (atomOwner ⟨7655,by decide⟩) 132 (⟨2343173,3538944,by decide,by decide⟩ : ℚ) (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7655_0_0v (by simp) n7655_0_0t8
private theorem n7655_0_0j9 : SpanFeatureComponent (atomOwner ⟨7655,by decide⟩) 132 (⟨2343173,3538944,by decide,by decide⟩ : ℚ) (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7655_0_0v (by simp) n7655_0_0t9
private theorem n7655_0_0j4 : SpanFeatureComponent (atomOwner ⟨7655,by decide⟩) 132 (⟨2343173,3538944,by decide,by decide⟩ : ℚ) (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7655_valid endpointValue7656_valid endpointPass7655_4
private theorem n7655_0_0j10 : SpanFeatureComponent (atomOwner ⟨7655,by decide⟩) 132 (⟨2343173,3538944,by decide,by decide⟩ : ℚ) (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7655_valid endpointValue7656_valid endpointPass7655_10
theorem atomReplay7655 : Numerics.SpanFeatureBounds (atomOwner ⟨7655,by decide⟩) (atomSpan ⟨7655,by decide⟩) (atomLeft ⟨7655,by decide⟩) (atomRight ⟨7655,by decide⟩) := by
  have hs : atomSpan ⟨7655,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7655,by decide⟩ = (⟨2343173,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7655,by decide⟩ = (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7655_0_0j0
  · exact n7655_0_0j1
  · exact n7655_0_0j2
  · exact n7655_0_0j3
  · exact n7655_0_0j4
  · exact n7655_0_0j5
  · exact n7655_0_0j6
  · exact n7655_0_0j7
  · exact n7655_0_0j8
  · exact n7655_0_0j9
  · exact n7655_0_0j10
private theorem n7656_0_0j0 : SpanFeatureComponent (atomOwner ⟨7656,by decide⟩) 132 (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7656_0_0v (by simp) n7656_0_0t0
private theorem n7656_0_0j1 : SpanFeatureComponent (atomOwner ⟨7656,by decide⟩) 132 (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7656_0_0v (by simp) n7656_0_0t1
private theorem n7656_0_0j2 : SpanFeatureComponent (atomOwner ⟨7656,by decide⟩) 132 (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7656_0_0v (by simp) n7656_0_0t2
private theorem n7656_0_0j3 : SpanFeatureComponent (atomOwner ⟨7656,by decide⟩) 132 (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7656_0_0v (by simp) n7656_0_0t3
private theorem n7656_0_0j5 : SpanFeatureComponent (atomOwner ⟨7656,by decide⟩) 132 (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7656_0_0v (by simp) n7656_0_0t5
private theorem n7656_0_0j6 : SpanFeatureComponent (atomOwner ⟨7656,by decide⟩) 132 (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7656_0_0v (fun _ => activeSpan132) n7656_0_0t6
private theorem n7656_0_0j7 : SpanFeatureComponent (atomOwner ⟨7656,by decide⟩) 132 (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7656_0_0v (by simp) n7656_0_0t7
private theorem n7656_0_0j8 : SpanFeatureComponent (atomOwner ⟨7656,by decide⟩) 132 (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7656_0_0v (by simp) n7656_0_0t8
private theorem n7656_0_0j9 : SpanFeatureComponent (atomOwner ⟨7656,by decide⟩) 132 (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7656_0_0v (by simp) n7656_0_0t9
private theorem n7656_0_0j4 : SpanFeatureComponent (atomOwner ⟨7656,by decide⟩) 132 (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7656_valid endpointValue7657_valid endpointPass7656_4
private theorem n7656_0_0j10 : SpanFeatureComponent (atomOwner ⟨7656,by decide⟩) 132 (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7656_valid endpointValue7657_valid endpointPass7656_10
theorem atomReplay7656 : Numerics.SpanFeatureBounds (atomOwner ⟨7656,by decide⟩) (atomSpan ⟨7656,by decide⟩) (atomLeft ⟨7656,by decide⟩) (atomRight ⟨7656,by decide⟩) := by
  have hs : atomSpan ⟨7656,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7656,by decide⟩ = (⟨1110853781,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7656,by decide⟩ = (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7656_0_0j0
  · exact n7656_0_0j1
  · exact n7656_0_0j2
  · exact n7656_0_0j3
  · exact n7656_0_0j4
  · exact n7656_0_0j5
  · exact n7656_0_0j6
  · exact n7656_0_0j7
  · exact n7656_0_0j8
  · exact n7656_0_0j9
  · exact n7656_0_0j10
private theorem n7657_0_0j0 : SpanFeatureComponent (atomOwner ⟨7657,by decide⟩) 132 (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7657_0_0v (by simp) n7657_0_0t0
private theorem n7657_0_0j1 : SpanFeatureComponent (atomOwner ⟨7657,by decide⟩) 132 (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7657_0_0v (by simp) n7657_0_0t1
private theorem n7657_0_0j2 : SpanFeatureComponent (atomOwner ⟨7657,by decide⟩) 132 (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7657_0_0v (by simp) n7657_0_0t2
private theorem n7657_0_0j3 : SpanFeatureComponent (atomOwner ⟨7657,by decide⟩) 132 (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7657_0_0v (by simp) n7657_0_0t3
private theorem n7657_0_0j5 : SpanFeatureComponent (atomOwner ⟨7657,by decide⟩) 132 (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7657_0_0v (by simp) n7657_0_0t5
private theorem n7657_0_0j6 : SpanFeatureComponent (atomOwner ⟨7657,by decide⟩) 132 (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7657_0_0v (fun _ => activeSpan132) n7657_0_0t6
private theorem n7657_0_0j7 : SpanFeatureComponent (atomOwner ⟨7657,by decide⟩) 132 (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7657_0_0v (by simp) n7657_0_0t7
private theorem n7657_0_0j8 : SpanFeatureComponent (atomOwner ⟨7657,by decide⟩) 132 (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7657_0_0v (by simp) n7657_0_0t8
private theorem n7657_0_0j9 : SpanFeatureComponent (atomOwner ⟨7657,by decide⟩) 132 (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7657_0_0v (by simp) n7657_0_0t9
private theorem n7657_0_0j4 : SpanFeatureComponent (atomOwner ⟨7657,by decide⟩) 132 (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7657_valid endpointValue7658_valid endpointPass7657_4
private theorem n7657_0_0j10 : SpanFeatureComponent (atomOwner ⟨7657,by decide⟩) 132 (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7657_valid endpointValue7658_valid endpointPass7657_10
theorem atomReplay7657 : Numerics.SpanFeatureBounds (atomOwner ⟨7657,by decide⟩) (atomSpan ⟨7657,by decide⟩) (atomLeft ⟨7657,by decide⟩) (atomRight ⟨7657,by decide⟩) := by
  have hs : atomSpan ⟨7657,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7657,by decide⟩ = (⟨3749186251,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7657,by decide⟩ = (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7657_0_0j0
  · exact n7657_0_0j1
  · exact n7657_0_0j2
  · exact n7657_0_0j3
  · exact n7657_0_0j4
  · exact n7657_0_0j5
  · exact n7657_0_0j6
  · exact n7657_0_0j7
  · exact n7657_0_0j8
  · exact n7657_0_0j9
  · exact n7657_0_0j10
private theorem n7658_0_0j0 : SpanFeatureComponent (atomOwner ⟨7658,by decide⟩) 132 (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) (⟨17357851,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7658_0_0v (by simp) n7658_0_0t0
private theorem n7658_0_0j1 : SpanFeatureComponent (atomOwner ⟨7658,by decide⟩) 132 (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) (⟨17357851,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7658_0_0v (by simp) n7658_0_0t1
private theorem n7658_0_0j2 : SpanFeatureComponent (atomOwner ⟨7658,by decide⟩) 132 (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) (⟨17357851,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7658_0_0v (by simp) n7658_0_0t2
private theorem n7658_0_0j3 : SpanFeatureComponent (atomOwner ⟨7658,by decide⟩) 132 (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) (⟨17357851,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7658_0_0v (by simp) n7658_0_0t3
private theorem n7658_0_0j5 : SpanFeatureComponent (atomOwner ⟨7658,by decide⟩) 132 (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) (⟨17357851,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7658_0_0v (by simp) n7658_0_0t5
private theorem n7658_0_0j6 : SpanFeatureComponent (atomOwner ⟨7658,by decide⟩) 132 (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) (⟨17357851,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7658_0_0v (fun _ => activeSpan132) n7658_0_0t6
private theorem n7658_0_0j7 : SpanFeatureComponent (atomOwner ⟨7658,by decide⟩) 132 (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) (⟨17357851,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7658_0_0v (by simp) n7658_0_0t7
private theorem n7658_0_0j8 : SpanFeatureComponent (atomOwner ⟨7658,by decide⟩) 132 (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) (⟨17357851,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7658_0_0v (by simp) n7658_0_0t8
private theorem n7658_0_0j9 : SpanFeatureComponent (atomOwner ⟨7658,by decide⟩) 132 (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) (⟨17357851,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7658_0_0v (by simp) n7658_0_0t9
private theorem n7658_0_0j4 : SpanFeatureComponent (atomOwner ⟨7658,by decide⟩) 132 (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) (⟨17357851,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7658_valid endpointValue7659_valid endpointPass7658_4
private theorem n7658_0_0j10 : SpanFeatureComponent (atomOwner ⟨7658,by decide⟩) 132 (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) (⟨17357851,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7658_valid endpointValue7659_valid endpointPass7658_10
theorem atomReplay7658 : Numerics.SpanFeatureBounds (atomOwner ⟨7658,by decide⟩) (atomSpan ⟨7658,by decide⟩) (atomLeft ⟨7658,by decide⟩) (atomRight ⟨7658,by decide⟩) := by
  have hs : atomSpan ⟨7658,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7658,by decide⟩ = (⟨29993928157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7658,by decide⟩ = (⟨17357851,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7658_0_0j0
  · exact n7658_0_0j1
  · exact n7658_0_0j2
  · exact n7658_0_0j3
  · exact n7658_0_0j4
  · exact n7658_0_0j5
  · exact n7658_0_0j6
  · exact n7658_0_0j7
  · exact n7658_0_0j8
  · exact n7658_0_0j9
  · exact n7658_0_0j10
private theorem n7659_0_0j0 : SpanFeatureComponent (atomOwner ⟨7659,by decide⟩) 132 (⟨17357851,26214400,by decide,by decide⟩ : ℚ) (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7659_0_0v (by simp) n7659_0_0t0
private theorem n7659_0_0j1 : SpanFeatureComponent (atomOwner ⟨7659,by decide⟩) 132 (⟨17357851,26214400,by decide,by decide⟩ : ℚ) (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7659_0_0v (by simp) n7659_0_0t1
private theorem n7659_0_0j2 : SpanFeatureComponent (atomOwner ⟨7659,by decide⟩) 132 (⟨17357851,26214400,by decide,by decide⟩ : ℚ) (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7659_0_0v (by simp) n7659_0_0t2
private theorem n7659_0_0j3 : SpanFeatureComponent (atomOwner ⟨7659,by decide⟩) 132 (⟨17357851,26214400,by decide,by decide⟩ : ℚ) (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7659_0_0v (by simp) n7659_0_0t3
private theorem n7659_0_0j5 : SpanFeatureComponent (atomOwner ⟨7659,by decide⟩) 132 (⟨17357851,26214400,by decide,by decide⟩ : ℚ) (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7659_0_0v (by simp) n7659_0_0t5
private theorem n7659_0_0j6 : SpanFeatureComponent (atomOwner ⟨7659,by decide⟩) 132 (⟨17357851,26214400,by decide,by decide⟩ : ℚ) (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7659_0_0v (fun _ => activeSpan132) n7659_0_0t6
private theorem n7659_0_0j7 : SpanFeatureComponent (atomOwner ⟨7659,by decide⟩) 132 (⟨17357851,26214400,by decide,by decide⟩ : ℚ) (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7659_0_0v (by simp) n7659_0_0t7
private theorem n7659_0_0j8 : SpanFeatureComponent (atomOwner ⟨7659,by decide⟩) 132 (⟨17357851,26214400,by decide,by decide⟩ : ℚ) (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7659_0_0v (by simp) n7659_0_0t8
private theorem n7659_0_0j9 : SpanFeatureComponent (atomOwner ⟨7659,by decide⟩) 132 (⟨17357851,26214400,by decide,by decide⟩ : ℚ) (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7659_0_0v (by simp) n7659_0_0t9
private theorem n7659_0_0j4 : SpanFeatureComponent (atomOwner ⟨7659,by decide⟩) 132 (⟨17357851,26214400,by decide,by decide⟩ : ℚ) (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7659_valid endpointValue7660_valid endpointPass7659_4
private theorem n7659_0_0j10 : SpanFeatureComponent (atomOwner ⟨7659,by decide⟩) 132 (⟨17357851,26214400,by decide,by decide⟩ : ℚ) (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7659_valid endpointValue7660_valid endpointPass7659_10
theorem atomReplay7659 : Numerics.SpanFeatureBounds (atomOwner ⟨7659,by decide⟩) (atomSpan ⟨7659,by decide⟩) (atomLeft ⟨7659,by decide⟩) (atomRight ⟨7659,by decide⟩) := by
  have hs : atomSpan ⟨7659,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7659,by decide⟩ = (⟨17357851,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7659,by decide⟩ = (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7659_0_0j0
  · exact n7659_0_0j1
  · exact n7659_0_0j2
  · exact n7659_0_0j3
  · exact n7659_0_0j4
  · exact n7659_0_0j5
  · exact n7659_0_0j6
  · exact n7659_0_0j7
  · exact n7659_0_0j8
  · exact n7659_0_0j9
  · exact n7659_0_0j10
private theorem n7660_0_0j0 : SpanFeatureComponent (atomOwner ⟨7660,by decide⟩) 132 (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7660_0_0v (by simp) n7660_0_0t0
private theorem n7660_0_0j1 : SpanFeatureComponent (atomOwner ⟨7660,by decide⟩) 132 (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7660_0_0v (by simp) n7660_0_0t1
private theorem n7660_0_0j2 : SpanFeatureComponent (atomOwner ⟨7660,by decide⟩) 132 (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7660_0_0v (by simp) n7660_0_0t2
private theorem n7660_0_0j3 : SpanFeatureComponent (atomOwner ⟨7660,by decide⟩) 132 (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7660_0_0v (by simp) n7660_0_0t3
private theorem n7660_0_0j5 : SpanFeatureComponent (atomOwner ⟨7660,by decide⟩) 132 (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7660_0_0v (by simp) n7660_0_0t5
private theorem n7660_0_0j6 : SpanFeatureComponent (atomOwner ⟨7660,by decide⟩) 132 (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7660_0_0v (fun _ => activeSpan132) n7660_0_0t6
private theorem n7660_0_0j7 : SpanFeatureComponent (atomOwner ⟨7660,by decide⟩) 132 (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7660_0_0v (by simp) n7660_0_0t7
private theorem n7660_0_0j8 : SpanFeatureComponent (atomOwner ⟨7660,by decide⟩) 132 (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7660_0_0v (by simp) n7660_0_0t8
private theorem n7660_0_0j9 : SpanFeatureComponent (atomOwner ⟨7660,by decide⟩) 132 (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7660_0_0v (by simp) n7660_0_0t9
private theorem n7660_0_0j4 : SpanFeatureComponent (atomOwner ⟨7660,by decide⟩) 132 (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7660_valid endpointValue7661_valid endpointPass7660_4
private theorem n7660_0_0j10 : SpanFeatureComponent (atomOwner ⟨7660,by decide⟩) 132 (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7660_valid endpointValue7661_valid endpointPass7660_10
theorem atomReplay7660 : Numerics.SpanFeatureBounds (atomOwner ⟨7660,by decide⟩) (atomSpan ⟨7660,by decide⟩) (atomLeft ⟨7660,by decide⟩) (atomRight ⟨7660,by decide⟩) := by
  have hs : atomSpan ⟨7660,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7660,by decide⟩ = (⟨5998961023,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7660,by decide⟩ = (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7660_0_0j0
  · exact n7660_0_0j1
  · exact n7660_0_0j2
  · exact n7660_0_0j3
  · exact n7660_0_0j4
  · exact n7660_0_0j5
  · exact n7660_0_0j6
  · exact n7660_0_0j7
  · exact n7660_0_0j8
  · exact n7660_0_0j9
  · exact n7660_0_0j10
private theorem n7661_0_0j0 : SpanFeatureComponent (atomOwner ⟨7661,by decide⟩) 132 (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7661_0_0v (by simp) n7661_0_0t0
private theorem n7661_0_0j1 : SpanFeatureComponent (atomOwner ⟨7661,by decide⟩) 132 (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7661_0_0v (by simp) n7661_0_0t1
private theorem n7661_0_0j2 : SpanFeatureComponent (atomOwner ⟨7661,by decide⟩) 132 (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7661_0_0v (by simp) n7661_0_0t2
private theorem n7661_0_0j3 : SpanFeatureComponent (atomOwner ⟨7661,by decide⟩) 132 (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7661_0_0v (by simp) n7661_0_0t3
private theorem n7661_0_0j5 : SpanFeatureComponent (atomOwner ⟨7661,by decide⟩) 132 (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7661_0_0v (by simp) n7661_0_0t5
private theorem n7661_0_0j6 : SpanFeatureComponent (atomOwner ⟨7661,by decide⟩) 132 (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7661_0_0v (fun _ => activeSpan132) n7661_0_0t6
private theorem n7661_0_0j7 : SpanFeatureComponent (atomOwner ⟨7661,by decide⟩) 132 (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7661_0_0v (by simp) n7661_0_0t7
private theorem n7661_0_0j8 : SpanFeatureComponent (atomOwner ⟨7661,by decide⟩) 132 (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7661_0_0v (by simp) n7661_0_0t8
private theorem n7661_0_0j9 : SpanFeatureComponent (atomOwner ⟨7661,by decide⟩) 132 (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7661_0_0v (by simp) n7661_0_0t9
private theorem n7661_0_0j4 : SpanFeatureComponent (atomOwner ⟨7661,by decide⟩) 132 (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7661_valid endpointValue7662_valid endpointPass7661_4
private theorem n7661_0_0j10 : SpanFeatureComponent (atomOwner ⟨7661,by decide⟩) 132 (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7661_valid endpointValue7662_valid endpointPass7661_10
theorem atomReplay7661 : Numerics.SpanFeatureBounds (atomOwner ⟨7661,by decide⟩) (atomSpan ⟨7661,by decide⟩) (atomLeft ⟨7661,by decide⟩) (atomRight ⟨7661,by decide⟩) := by
  have hs : atomSpan ⟨7661,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7661,by decide⟩ = (⟨3749405489,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7661,by decide⟩ = (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7661_0_0j0
  · exact n7661_0_0j1
  · exact n7661_0_0j2
  · exact n7661_0_0j3
  · exact n7661_0_0j4
  · exact n7661_0_0j5
  · exact n7661_0_0j6
  · exact n7661_0_0j7
  · exact n7661_0_0j8
  · exact n7661_0_0j9
  · exact n7661_0_0j10
private theorem n7662_0_0j0 : SpanFeatureComponent (atomOwner ⟨7662,by decide⟩) 132 (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) (⟨915409,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7662_0_0v (by simp) n7662_0_0t0
private theorem n7662_0_0j1 : SpanFeatureComponent (atomOwner ⟨7662,by decide⟩) 132 (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) (⟨915409,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7662_0_0v (by simp) n7662_0_0t1
private theorem n7662_0_0j2 : SpanFeatureComponent (atomOwner ⟨7662,by decide⟩) 132 (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) (⟨915409,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7662_0_0v (by simp) n7662_0_0t2
private theorem n7662_0_0j3 : SpanFeatureComponent (atomOwner ⟨7662,by decide⟩) 132 (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) (⟨915409,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7662_0_0v (by simp) n7662_0_0t3
private theorem n7662_0_0j5 : SpanFeatureComponent (atomOwner ⟨7662,by decide⟩) 132 (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) (⟨915409,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7662_0_0v (by simp) n7662_0_0t5
private theorem n7662_0_0j6 : SpanFeatureComponent (atomOwner ⟨7662,by decide⟩) 132 (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) (⟨915409,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7662_0_0v (fun _ => activeSpan132) n7662_0_0t6
private theorem n7662_0_0j7 : SpanFeatureComponent (atomOwner ⟨7662,by decide⟩) 132 (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) (⟨915409,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7662_0_0v (by simp) n7662_0_0t7
private theorem n7662_0_0j8 : SpanFeatureComponent (atomOwner ⟨7662,by decide⟩) 132 (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) (⟨915409,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7662_0_0v (by simp) n7662_0_0t8
private theorem n7662_0_0j9 : SpanFeatureComponent (atomOwner ⟨7662,by decide⟩) 132 (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) (⟨915409,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7662_0_0v (by simp) n7662_0_0t9
private theorem n7662_0_0j4 : SpanFeatureComponent (atomOwner ⟨7662,by decide⟩) 132 (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) (⟨915409,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7662_valid endpointValue7663_valid endpointPass7662_4
private theorem n7662_0_0j10 : SpanFeatureComponent (atomOwner ⟨7662,by decide⟩) 132 (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) (⟨915409,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7662_valid endpointValue7663_valid endpointPass7662_10
theorem atomReplay7662 : Numerics.SpanFeatureBounds (atomOwner ⟨7662,by decide⟩) (atomSpan ⟨7662,by decide⟩) (atomLeft ⟨7662,by decide⟩) (atomRight ⟨7662,by decide⟩) := by
  have hs : atomSpan ⟨7662,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7662,by decide⟩ = (⟨1110951219,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7662,by decide⟩ = (⟨915409,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7662_0_0j0
  · exact n7662_0_0j1
  · exact n7662_0_0j2
  · exact n7662_0_0j3
  · exact n7662_0_0j4
  · exact n7662_0_0j5
  · exact n7662_0_0j6
  · exact n7662_0_0j7
  · exact n7662_0_0j8
  · exact n7662_0_0j9
  · exact n7662_0_0j10
private theorem n7663_0_0j0 : SpanFeatureComponent (atomOwner ⟨7663,by decide⟩) 132 (⟨915409,1382400,by decide,by decide⟩ : ℚ) (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7663_0_0v (by simp) n7663_0_0t0
private theorem n7663_0_0j1 : SpanFeatureComponent (atomOwner ⟨7663,by decide⟩) 132 (⟨915409,1382400,by decide,by decide⟩ : ℚ) (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7663_0_0v (by simp) n7663_0_0t1
private theorem n7663_0_0j2 : SpanFeatureComponent (atomOwner ⟨7663,by decide⟩) 132 (⟨915409,1382400,by decide,by decide⟩ : ℚ) (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7663_0_0v (by simp) n7663_0_0t2
private theorem n7663_0_0j3 : SpanFeatureComponent (atomOwner ⟨7663,by decide⟩) 132 (⟨915409,1382400,by decide,by decide⟩ : ℚ) (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7663_0_0v (by simp) n7663_0_0t3
private theorem n7663_0_0j5 : SpanFeatureComponent (atomOwner ⟨7663,by decide⟩) 132 (⟨915409,1382400,by decide,by decide⟩ : ℚ) (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7663_0_0v (by simp) n7663_0_0t5
private theorem n7663_0_0j6 : SpanFeatureComponent (atomOwner ⟨7663,by decide⟩) 132 (⟨915409,1382400,by decide,by decide⟩ : ℚ) (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7663_0_0v (fun _ => activeSpan132) n7663_0_0t6
private theorem n7663_0_0j7 : SpanFeatureComponent (atomOwner ⟨7663,by decide⟩) 132 (⟨915409,1382400,by decide,by decide⟩ : ℚ) (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7663_0_0v (by simp) n7663_0_0t7
private theorem n7663_0_0j8 : SpanFeatureComponent (atomOwner ⟨7663,by decide⟩) 132 (⟨915409,1382400,by decide,by decide⟩ : ℚ) (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7663_0_0v (by simp) n7663_0_0t8
private theorem n7663_0_0j9 : SpanFeatureComponent (atomOwner ⟨7663,by decide⟩) 132 (⟨915409,1382400,by decide,by decide⟩ : ℚ) (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7663_0_0v (by simp) n7663_0_0t9
private theorem n7663_0_0j4 : SpanFeatureComponent (atomOwner ⟨7663,by decide⟩) 132 (⟨915409,1382400,by decide,by decide⟩ : ℚ) (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7663_valid endpointValue7664_valid endpointPass7663_4
private theorem n7663_0_0j10 : SpanFeatureComponent (atomOwner ⟨7663,by decide⟩) 132 (⟨915409,1382400,by decide,by decide⟩ : ℚ) (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7663_valid endpointValue7664_valid endpointPass7663_10
theorem atomReplay7663 : Numerics.SpanFeatureBounds (atomOwner ⟨7663,by decide⟩) (atomSpan ⟨7663,by decide⟩) (atomLeft ⟨7663,by decide⟩) (atomRight ⟨7663,by decide⟩) := by
  have hs : atomSpan ⟨7663,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7663,by decide⟩ = (⟨915409,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7663,by decide⟩ = (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7663_0_0j0
  · exact n7663_0_0j1
  · exact n7663_0_0j2
  · exact n7663_0_0j3
  · exact n7663_0_0j4
  · exact n7663_0_0j5
  · exact n7663_0_0j6
  · exact n7663_0_0j7
  · exact n7663_0_0j8
  · exact n7663_0_0j9
  · exact n7663_0_0j10
private theorem n7664_0_0j0 : SpanFeatureComponent (atomOwner ⟨7664,by decide⟩) 132 (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) (⟨27775001,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7664_0_0v (by simp) n7664_0_0t0
private theorem n7664_0_0j1 : SpanFeatureComponent (atomOwner ⟨7664,by decide⟩) 132 (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) (⟨27775001,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7664_0_0v (by simp) n7664_0_0t1
private theorem n7664_0_0j2 : SpanFeatureComponent (atomOwner ⟨7664,by decide⟩) 132 (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) (⟨27775001,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7664_0_0v (by simp) n7664_0_0t2
private theorem n7664_0_0j3 : SpanFeatureComponent (atomOwner ⟨7664,by decide⟩) 132 (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) (⟨27775001,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7664_0_0v (by simp) n7664_0_0t3
private theorem n7664_0_0j5 : SpanFeatureComponent (atomOwner ⟨7664,by decide⟩) 132 (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) (⟨27775001,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7664_0_0v (by simp) n7664_0_0t5
private theorem n7664_0_0j6 : SpanFeatureComponent (atomOwner ⟨7664,by decide⟩) 132 (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) (⟨27775001,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7664_0_0v (fun _ => activeSpan132) n7664_0_0t6
private theorem n7664_0_0j7 : SpanFeatureComponent (atomOwner ⟨7664,by decide⟩) 132 (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) (⟨27775001,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7664_0_0v (by simp) n7664_0_0t7
private theorem n7664_0_0j8 : SpanFeatureComponent (atomOwner ⟨7664,by decide⟩) 132 (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) (⟨27775001,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7664_0_0v (by simp) n7664_0_0t8
private theorem n7664_0_0j9 : SpanFeatureComponent (atomOwner ⟨7664,by decide⟩) 132 (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) (⟨27775001,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7664_0_0v (by simp) n7664_0_0t9
private theorem n7664_0_0j4 : SpanFeatureComponent (atomOwner ⟨7664,by decide⟩) 132 (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) (⟨27775001,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7664_valid endpointValue7665_valid endpointPass7664_4
private theorem n7664_0_0j10 : SpanFeatureComponent (atomOwner ⟨7664,by decide⟩) 132 (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) (⟨27775001,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7664_valid endpointValue7665_valid endpointPass7664_10
theorem atomReplay7664 : Numerics.SpanFeatureBounds (atomOwner ⟨7664,by decide⟩) (atomSpan ⟨7664,by decide⟩) (atomLeft ⟨7664,by decide⟩) (atomRight ⟨7664,by decide⟩) := by
  have hs : atomSpan ⟨7664,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7664,by decide⟩ = (⟨29996561503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7664,by decide⟩ = (⟨27775001,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7664_0_0j0
  · exact n7664_0_0j1
  · exact n7664_0_0j2
  · exact n7664_0_0j3
  · exact n7664_0_0j4
  · exact n7664_0_0j5
  · exact n7664_0_0j6
  · exact n7664_0_0j7
  · exact n7664_0_0j8
  · exact n7664_0_0j9
  · exact n7664_0_0j10
private theorem n7665_0_0j0 : SpanFeatureComponent (atomOwner ⟨7665,by decide⟩) 132 (⟨27775001,41943040,by decide,by decide⟩ : ℚ) (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7665_0_0v (by simp) n7665_0_0t0
private theorem n7665_0_0j1 : SpanFeatureComponent (atomOwner ⟨7665,by decide⟩) 132 (⟨27775001,41943040,by decide,by decide⟩ : ℚ) (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7665_0_0v (by simp) n7665_0_0t1
private theorem n7665_0_0j2 : SpanFeatureComponent (atomOwner ⟨7665,by decide⟩) 132 (⟨27775001,41943040,by decide,by decide⟩ : ℚ) (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7665_0_0v (by simp) n7665_0_0t2
private theorem n7665_0_0j3 : SpanFeatureComponent (atomOwner ⟨7665,by decide⟩) 132 (⟨27775001,41943040,by decide,by decide⟩ : ℚ) (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7665_0_0v (by simp) n7665_0_0t3
private theorem n7665_0_0j5 : SpanFeatureComponent (atomOwner ⟨7665,by decide⟩) 132 (⟨27775001,41943040,by decide,by decide⟩ : ℚ) (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7665_0_0v (by simp) n7665_0_0t5
private theorem n7665_0_0j6 : SpanFeatureComponent (atomOwner ⟨7665,by decide⟩) 132 (⟨27775001,41943040,by decide,by decide⟩ : ℚ) (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7665_0_0v (fun _ => activeSpan132) n7665_0_0t6
private theorem n7665_0_0j7 : SpanFeatureComponent (atomOwner ⟨7665,by decide⟩) 132 (⟨27775001,41943040,by decide,by decide⟩ : ℚ) (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7665_0_0v (by simp) n7665_0_0t7
private theorem n7665_0_0j8 : SpanFeatureComponent (atomOwner ⟨7665,by decide⟩) 132 (⟨27775001,41943040,by decide,by decide⟩ : ℚ) (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7665_0_0v (by simp) n7665_0_0t8
private theorem n7665_0_0j9 : SpanFeatureComponent (atomOwner ⟨7665,by decide⟩) 132 (⟨27775001,41943040,by decide,by decide⟩ : ℚ) (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7665_0_0v (by simp) n7665_0_0t9
private theorem n7665_0_0j4 : SpanFeatureComponent (atomOwner ⟨7665,by decide⟩) 132 (⟨27775001,41943040,by decide,by decide⟩ : ℚ) (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7665_valid endpointValue7666_valid endpointPass7665_4
private theorem n7665_0_0j10 : SpanFeatureComponent (atomOwner ⟨7665,by decide⟩) 132 (⟨27775001,41943040,by decide,by decide⟩ : ℚ) (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7665_valid endpointValue7666_valid endpointPass7665_10
theorem atomReplay7665 : Numerics.SpanFeatureBounds (atomOwner ⟨7665,by decide⟩) (atomSpan ⟨7665,by decide⟩) (atomLeft ⟨7665,by decide⟩) (atomRight ⟨7665,by decide⟩) := by
  have hs : atomSpan ⟨7665,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7665,by decide⟩ = (⟨27775001,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7665,by decide⟩ = (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7665_0_0j0
  · exact n7665_0_0j1
  · exact n7665_0_0j2
  · exact n7665_0_0j3
  · exact n7665_0_0j4
  · exact n7665_0_0j5
  · exact n7665_0_0j6
  · exact n7665_0_0j7
  · exact n7665_0_0j8
  · exact n7665_0_0j9
  · exact n7665_0_0j10
private theorem n7666_0_0j0 : SpanFeatureComponent (atomOwner ⟨7666,by decide⟩) 132 (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) (⟨468716887,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7666_0_0v (by simp) n7666_0_0t0
private theorem n7666_0_0j1 : SpanFeatureComponent (atomOwner ⟨7666,by decide⟩) 132 (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) (⟨468716887,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7666_0_0v (by simp) n7666_0_0t1
private theorem n7666_0_0j2 : SpanFeatureComponent (atomOwner ⟨7666,by decide⟩) 132 (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) (⟨468716887,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7666_0_0v (by simp) n7666_0_0t2
private theorem n7666_0_0j3 : SpanFeatureComponent (atomOwner ⟨7666,by decide⟩) 132 (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) (⟨468716887,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7666_0_0v (by simp) n7666_0_0t3
private theorem n7666_0_0j5 : SpanFeatureComponent (atomOwner ⟨7666,by decide⟩) 132 (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) (⟨468716887,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7666_0_0v (by simp) n7666_0_0t5
private theorem n7666_0_0j6 : SpanFeatureComponent (atomOwner ⟨7666,by decide⟩) 132 (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) (⟨468716887,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7666_0_0v (fun _ => activeSpan132) n7666_0_0t6
private theorem n7666_0_0j7 : SpanFeatureComponent (atomOwner ⟨7666,by decide⟩) 132 (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) (⟨468716887,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7666_0_0v (by simp) n7666_0_0t7
private theorem n7666_0_0j8 : SpanFeatureComponent (atomOwner ⟨7666,by decide⟩) 132 (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) (⟨468716887,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7666_0_0v (by simp) n7666_0_0t8
private theorem n7666_0_0j9 : SpanFeatureComponent (atomOwner ⟨7666,by decide⟩) 132 (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) (⟨468716887,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7666_0_0v (by simp) n7666_0_0t9
private theorem n7666_0_0j4 : SpanFeatureComponent (atomOwner ⟨7666,by decide⟩) 132 (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) (⟨468716887,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7666_valid endpointValue7667_valid endpointPass7666_4
private theorem n7666_0_0j10 : SpanFeatureComponent (atomOwner ⟨7666,by decide⟩) 132 (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) (⟨468716887,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7666_valid endpointValue7667_valid endpointPass7666_10
theorem atomReplay7666 : Numerics.SpanFeatureBounds (atomOwner ⟨7666,by decide⟩) (atomSpan ⟨7666,by decide⟩) (atomLeft ⟨7666,by decide⟩) (atomRight ⟨7666,by decide⟩) := by
  have hs : atomSpan ⟨7666,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7666,by decide⟩ = (⟨29997440837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7666,by decide⟩ = (⟨468716887,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7666_0_0j0
  · exact n7666_0_0j1
  · exact n7666_0_0j2
  · exact n7666_0_0j3
  · exact n7666_0_0j4
  · exact n7666_0_0j5
  · exact n7666_0_0j6
  · exact n7666_0_0j7
  · exact n7666_0_0j8
  · exact n7666_0_0j9
  · exact n7666_0_0j10
private theorem n7667_0_0j0 : SpanFeatureComponent (atomOwner ⟨7667,by decide⟩) 132 (⟨468716887,707788800,by decide,by decide⟩ : ℚ) (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7667_0_0v (by simp) n7667_0_0t0
private theorem n7667_0_0j1 : SpanFeatureComponent (atomOwner ⟨7667,by decide⟩) 132 (⟨468716887,707788800,by decide,by decide⟩ : ℚ) (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7667_0_0v (by simp) n7667_0_0t1
private theorem n7667_0_0j2 : SpanFeatureComponent (atomOwner ⟨7667,by decide⟩) 132 (⟨468716887,707788800,by decide,by decide⟩ : ℚ) (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7667_0_0v (by simp) n7667_0_0t2
private theorem n7667_0_0j3 : SpanFeatureComponent (atomOwner ⟨7667,by decide⟩) 132 (⟨468716887,707788800,by decide,by decide⟩ : ℚ) (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7667_0_0v (by simp) n7667_0_0t3
private theorem n7667_0_0j5 : SpanFeatureComponent (atomOwner ⟨7667,by decide⟩) 132 (⟨468716887,707788800,by decide,by decide⟩ : ℚ) (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7667_0_0v (by simp) n7667_0_0t5
private theorem n7667_0_0j6 : SpanFeatureComponent (atomOwner ⟨7667,by decide⟩) 132 (⟨468716887,707788800,by decide,by decide⟩ : ℚ) (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7667_0_0v (fun _ => activeSpan132) n7667_0_0t6
private theorem n7667_0_0j7 : SpanFeatureComponent (atomOwner ⟨7667,by decide⟩) 132 (⟨468716887,707788800,by decide,by decide⟩ : ℚ) (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7667_0_0v (by simp) n7667_0_0t7
private theorem n7667_0_0j8 : SpanFeatureComponent (atomOwner ⟨7667,by decide⟩) 132 (⟨468716887,707788800,by decide,by decide⟩ : ℚ) (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7667_0_0v (by simp) n7667_0_0t8
private theorem n7667_0_0j9 : SpanFeatureComponent (atomOwner ⟨7667,by decide⟩) 132 (⟨468716887,707788800,by decide,by decide⟩ : ℚ) (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7667_0_0v (by simp) n7667_0_0t9
private theorem n7667_0_0j4 : SpanFeatureComponent (atomOwner ⟨7667,by decide⟩) 132 (⟨468716887,707788800,by decide,by decide⟩ : ℚ) (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7667_valid endpointValue7668_valid endpointPass7667_4
private theorem n7667_0_0j10 : SpanFeatureComponent (atomOwner ⟨7667,by decide⟩) 132 (⟨468716887,707788800,by decide,by decide⟩ : ℚ) (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7667_valid endpointValue7668_valid endpointPass7667_10
theorem atomReplay7667 : Numerics.SpanFeatureBounds (atomOwner ⟨7667,by decide⟩) (atomSpan ⟨7667,by decide⟩) (atomLeft ⟨7667,by decide⟩) (atomRight ⟨7667,by decide⟩) := by
  have hs : atomSpan ⟨7667,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7667,by decide⟩ = (⟨468716887,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7667,by decide⟩ = (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7667_0_0j0
  · exact n7667_0_0j1
  · exact n7667_0_0j2
  · exact n7667_0_0j3
  · exact n7667_0_0j4
  · exact n7667_0_0j5
  · exact n7667_0_0j6
  · exact n7667_0_0j7
  · exact n7667_0_0j8
  · exact n7667_0_0j9
  · exact n7667_0_0j10
private theorem n7668_0_0j0 : SpanFeatureComponent (atomOwner ⟨7668,by decide⟩) 132 (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7668_0_0v (by simp) n7668_0_0t0
private theorem n7668_0_0j1 : SpanFeatureComponent (atomOwner ⟨7668,by decide⟩) 132 (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7668_0_0v (by simp) n7668_0_0t1
private theorem n7668_0_0j2 : SpanFeatureComponent (atomOwner ⟨7668,by decide⟩) 132 (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7668_0_0v (by simp) n7668_0_0t2
private theorem n7668_0_0j3 : SpanFeatureComponent (atomOwner ⟨7668,by decide⟩) 132 (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7668_0_0v (by simp) n7668_0_0t3
private theorem n7668_0_0j5 : SpanFeatureComponent (atomOwner ⟨7668,by decide⟩) 132 (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7668_0_0v (by simp) n7668_0_0t5
private theorem n7668_0_0j6 : SpanFeatureComponent (atomOwner ⟨7668,by decide⟩) 132 (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7668_0_0v (fun _ => activeSpan132) n7668_0_0t6
private theorem n7668_0_0j7 : SpanFeatureComponent (atomOwner ⟨7668,by decide⟩) 132 (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7668_0_0v (by simp) n7668_0_0t7
private theorem n7668_0_0j8 : SpanFeatureComponent (atomOwner ⟨7668,by decide⟩) 132 (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7668_0_0v (by simp) n7668_0_0t8
private theorem n7668_0_0j9 : SpanFeatureComponent (atomOwner ⟨7668,by decide⟩) 132 (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7668_0_0v (by simp) n7668_0_0t9
private theorem n7668_0_0j4 : SpanFeatureComponent (atomOwner ⟨7668,by decide⟩) 132 (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7668_valid endpointValue7669_valid endpointPass7668_4
private theorem n7668_0_0j10 : SpanFeatureComponent (atomOwner ⟨7668,by decide⟩) 132 (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7668_valid endpointValue7669_valid endpointPass7668_10
theorem atomReplay7668 : Numerics.SpanFeatureBounds (atomOwner ⟨7668,by decide⟩) (atomSpan ⟨7668,by decide⟩) (atomLeft ⟨7668,by decide⟩) (atomRight ⟨7668,by decide⟩) := by
  have hs : atomSpan ⟨7668,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7668,by decide⟩ = (⟨1111048921,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7668,by decide⟩ = (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7668_0_0j0
  · exact n7668_0_0j1
  · exact n7668_0_0j2
  · exact n7668_0_0j3
  · exact n7668_0_0j4
  · exact n7668_0_0j5
  · exact n7668_0_0j6
  · exact n7668_0_0j7
  · exact n7668_0_0j8
  · exact n7668_0_0j9
  · exact n7668_0_0j10
private theorem n7669_0_0j0 : SpanFeatureComponent (atomOwner ⟨7669,by decide⟩) 132 (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7669_0_0v (by simp) n7669_0_0t0
private theorem n7669_0_0j1 : SpanFeatureComponent (atomOwner ⟨7669,by decide⟩) 132 (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7669_0_0v (by simp) n7669_0_0t1
private theorem n7669_0_0j2 : SpanFeatureComponent (atomOwner ⟨7669,by decide⟩) 132 (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7669_0_0v (by simp) n7669_0_0t2
private theorem n7669_0_0j3 : SpanFeatureComponent (atomOwner ⟨7669,by decide⟩) 132 (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7669_0_0v (by simp) n7669_0_0t3
private theorem n7669_0_0j5 : SpanFeatureComponent (atomOwner ⟨7669,by decide⟩) 132 (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7669_0_0v (by simp) n7669_0_0t5
private theorem n7669_0_0j6 : SpanFeatureComponent (atomOwner ⟨7669,by decide⟩) 132 (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7669_0_0v (fun _ => activeSpan132) n7669_0_0t6
private theorem n7669_0_0j7 : SpanFeatureComponent (atomOwner ⟨7669,by decide⟩) 132 (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7669_0_0v (by simp) n7669_0_0t7
private theorem n7669_0_0j8 : SpanFeatureComponent (atomOwner ⟨7669,by decide⟩) 132 (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7669_0_0v (by simp) n7669_0_0t8
private theorem n7669_0_0j9 : SpanFeatureComponent (atomOwner ⟨7669,by decide⟩) 132 (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7669_0_0v (by simp) n7669_0_0t9
private theorem n7669_0_0j4 : SpanFeatureComponent (atomOwner ⟨7669,by decide⟩) 132 (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7669_valid endpointValue7670_valid endpointPass7669_4
private theorem n7669_0_0j10 : SpanFeatureComponent (atomOwner ⟨7669,by decide⟩) 132 (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7669_valid endpointValue7670_valid endpointPass7669_10
theorem atomReplay7669 : Numerics.SpanFeatureBounds (atomOwner ⟨7669,by decide⟩) (atomSpan ⟨7669,by decide⟩) (atomLeft ⟨7669,by decide⟩) (atomRight ⟨7669,by decide⟩) := by
  have hs : atomSpan ⟨7669,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7669,by decide⟩ = (⟨3749845141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7669,by decide⟩ = (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7669_0_0j0
  · exact n7669_0_0j1
  · exact n7669_0_0j2
  · exact n7669_0_0j3
  · exact n7669_0_0j4
  · exact n7669_0_0j5
  · exact n7669_0_0j6
  · exact n7669_0_0j7
  · exact n7669_0_0j8
  · exact n7669_0_0j9
  · exact n7669_0_0j10
private theorem n7670_0_0j0 : SpanFeatureComponent (atomOwner ⟨7670,by decide⟩) 132 (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) (⟨2170113,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7670_0_0v (by simp) n7670_0_0t0
private theorem n7670_0_0j1 : SpanFeatureComponent (atomOwner ⟨7670,by decide⟩) 132 (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) (⟨2170113,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7670_0_0v (by simp) n7670_0_0t1
private theorem n7670_0_0j2 : SpanFeatureComponent (atomOwner ⟨7670,by decide⟩) 132 (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) (⟨2170113,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7670_0_0v (by simp) n7670_0_0t2
private theorem n7670_0_0j3 : SpanFeatureComponent (atomOwner ⟨7670,by decide⟩) 132 (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) (⟨2170113,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7670_0_0v (by simp) n7670_0_0t3
private theorem n7670_0_0j5 : SpanFeatureComponent (atomOwner ⟨7670,by decide⟩) 132 (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) (⟨2170113,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7670_0_0v (by simp) n7670_0_0t5
private theorem n7670_0_0j6 : SpanFeatureComponent (atomOwner ⟨7670,by decide⟩) 132 (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) (⟨2170113,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7670_0_0v (fun _ => activeSpan132) n7670_0_0t6
private theorem n7670_0_0j7 : SpanFeatureComponent (atomOwner ⟨7670,by decide⟩) 132 (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) (⟨2170113,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7670_0_0v (by simp) n7670_0_0t7
private theorem n7670_0_0j8 : SpanFeatureComponent (atomOwner ⟨7670,by decide⟩) 132 (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) (⟨2170113,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7670_0_0v (by simp) n7670_0_0t8
private theorem n7670_0_0j9 : SpanFeatureComponent (atomOwner ⟨7670,by decide⟩) 132 (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) (⟨2170113,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7670_0_0v (by simp) n7670_0_0t9
private theorem n7670_0_0j4 : SpanFeatureComponent (atomOwner ⟨7670,by decide⟩) 132 (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) (⟨2170113,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7670_valid endpointValue7671_valid endpointPass7670_4
private theorem n7670_0_0j10 : SpanFeatureComponent (atomOwner ⟨7670,by decide⟩) 132 (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) (⟨2170113,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7670_valid endpointValue7671_valid endpointPass7670_10
theorem atomReplay7670 : Numerics.SpanFeatureBounds (atomOwner ⟨7670,by decide⟩) (atomSpan ⟨7670,by decide⟩) (atomLeft ⟨7670,by decide⟩) (atomRight ⟨7670,by decide⟩) := by
  have hs : atomSpan ⟨7670,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7670,by decide⟩ = (⟨5999840309,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7670,by decide⟩ = (⟨2170113,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7670_0_0j0
  · exact n7670_0_0j1
  · exact n7670_0_0j2
  · exact n7670_0_0j3
  · exact n7670_0_0j4
  · exact n7670_0_0j5
  · exact n7670_0_0j6
  · exact n7670_0_0j7
  · exact n7670_0_0j8
  · exact n7670_0_0j9
  · exact n7670_0_0j10
private theorem n7671_0_0j0 : SpanFeatureComponent (atomOwner ⟨7671,by decide⟩) 132 (⟨2170113,3276800,by decide,by decide⟩ : ℚ) (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7671_0_0v (by simp) n7671_0_0t0
private theorem n7671_0_0j1 : SpanFeatureComponent (atomOwner ⟨7671,by decide⟩) 132 (⟨2170113,3276800,by decide,by decide⟩ : ℚ) (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7671_0_0v (by simp) n7671_0_0t1
private theorem n7671_0_0j2 : SpanFeatureComponent (atomOwner ⟨7671,by decide⟩) 132 (⟨2170113,3276800,by decide,by decide⟩ : ℚ) (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7671_0_0v (by simp) n7671_0_0t2
private theorem n7671_0_0j3 : SpanFeatureComponent (atomOwner ⟨7671,by decide⟩) 132 (⟨2170113,3276800,by decide,by decide⟩ : ℚ) (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7671_0_0v (by simp) n7671_0_0t3
private theorem n7671_0_0j5 : SpanFeatureComponent (atomOwner ⟨7671,by decide⟩) 132 (⟨2170113,3276800,by decide,by decide⟩ : ℚ) (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7671_0_0v (by simp) n7671_0_0t5
private theorem n7671_0_0j6 : SpanFeatureComponent (atomOwner ⟨7671,by decide⟩) 132 (⟨2170113,3276800,by decide,by decide⟩ : ℚ) (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7671_0_0v (fun _ => activeSpan132) n7671_0_0t6
private theorem n7671_0_0j7 : SpanFeatureComponent (atomOwner ⟨7671,by decide⟩) 132 (⟨2170113,3276800,by decide,by decide⟩ : ℚ) (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7671_0_0v (by simp) n7671_0_0t7
private theorem n7671_0_0j8 : SpanFeatureComponent (atomOwner ⟨7671,by decide⟩) 132 (⟨2170113,3276800,by decide,by decide⟩ : ℚ) (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7671_0_0v (by simp) n7671_0_0t8
private theorem n7671_0_0j9 : SpanFeatureComponent (atomOwner ⟨7671,by decide⟩) 132 (⟨2170113,3276800,by decide,by decide⟩ : ℚ) (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7671_0_0v (by simp) n7671_0_0t9
private theorem n7671_0_0j4 : SpanFeatureComponent (atomOwner ⟨7671,by decide⟩) 132 (⟨2170113,3276800,by decide,by decide⟩ : ℚ) (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7671_valid endpointValue7672_valid endpointPass7671_4
private theorem n7671_0_0j10 : SpanFeatureComponent (atomOwner ⟨7671,by decide⟩) 132 (⟨2170113,3276800,by decide,by decide⟩ : ℚ) (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7671_valid endpointValue7672_valid endpointPass7671_10
theorem atomReplay7671 : Numerics.SpanFeatureBounds (atomOwner ⟨7671,by decide⟩) (atomSpan ⟨7671,by decide⟩) (atomLeft ⟨7671,by decide⟩) (atomRight ⟨7671,by decide⟩) := by
  have hs : atomSpan ⟨7671,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7671,by decide⟩ = (⟨2170113,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7671,by decide⟩ = (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7671_0_0j0
  · exact n7671_0_0j1
  · exact n7671_0_0j2
  · exact n7671_0_0j3
  · exact n7671_0_0j4
  · exact n7671_0_0j5
  · exact n7671_0_0j6
  · exact n7671_0_0j7
  · exact n7671_0_0j8
  · exact n7671_0_0j9
  · exact n7671_0_0j10
private theorem n7672_0_0j0 : SpanFeatureComponent (atomOwner ⟨7672,by decide⟩) 132 (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7672_0_0v (by simp) n7672_0_0t0
private theorem n7672_0_0j1 : SpanFeatureComponent (atomOwner ⟨7672,by decide⟩) 132 (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7672_0_0v (by simp) n7672_0_0t1
private theorem n7672_0_0j2 : SpanFeatureComponent (atomOwner ⟨7672,by decide⟩) 132 (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7672_0_0v (by simp) n7672_0_0t2
private theorem n7672_0_0j3 : SpanFeatureComponent (atomOwner ⟨7672,by decide⟩) 132 (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7672_0_0v (by simp) n7672_0_0t3
private theorem n7672_0_0j5 : SpanFeatureComponent (atomOwner ⟨7672,by decide⟩) 132 (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7672_0_0v (by simp) n7672_0_0t5
private theorem n7672_0_0j6 : SpanFeatureComponent (atomOwner ⟨7672,by decide⟩) 132 (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7672_0_0v (fun _ => activeSpan132) n7672_0_0t6
private theorem n7672_0_0j7 : SpanFeatureComponent (atomOwner ⟨7672,by decide⟩) 132 (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7672_0_0v (by simp) n7672_0_0t7
private theorem n7672_0_0j8 : SpanFeatureComponent (atomOwner ⟨7672,by decide⟩) 132 (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7672_0_0v (by simp) n7672_0_0t8
private theorem n7672_0_0j9 : SpanFeatureComponent (atomOwner ⟨7672,by decide⟩) 132 (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7672_0_0v (by simp) n7672_0_0t9
private theorem n7672_0_0j4 : SpanFeatureComponent (atomOwner ⟨7672,by decide⟩) 132 (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7672_valid endpointValue7673_valid endpointPass7672_4
private theorem n7672_0_0j10 : SpanFeatureComponent (atomOwner ⟨7672,by decide⟩) 132 (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7672_valid endpointValue7673_valid endpointPass7672_10
theorem atomReplay7672 : Numerics.SpanFeatureBounds (atomOwner ⟨7672,by decide⟩) (atomSpan ⟨7672,by decide⟩) (atomLeft ⟨7672,by decide⟩) (atomRight ⟨7672,by decide⟩) := by
  have hs : atomSpan ⟨7672,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7672,by decide⟩ = (⟨30000082823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7672,by decide⟩ = (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7672_0_0j0
  · exact n7672_0_0j1
  · exact n7672_0_0j2
  · exact n7672_0_0j3
  · exact n7672_0_0j4
  · exact n7672_0_0j5
  · exact n7672_0_0j6
  · exact n7672_0_0j7
  · exact n7672_0_0j8
  · exact n7672_0_0j9
  · exact n7672_0_0j10
private theorem n7673_0_0j0 : SpanFeatureComponent (atomOwner ⟨7673,by decide⟩) 132 (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7673_0_0v (by simp) n7673_0_0t0
private theorem n7673_0_0j1 : SpanFeatureComponent (atomOwner ⟨7673,by decide⟩) 132 (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7673_0_0v (by simp) n7673_0_0t1
private theorem n7673_0_0j2 : SpanFeatureComponent (atomOwner ⟨7673,by decide⟩) 132 (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7673_0_0v (by simp) n7673_0_0t2
private theorem n7673_0_0j3 : SpanFeatureComponent (atomOwner ⟨7673,by decide⟩) 132 (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7673_0_0v (by simp) n7673_0_0t3
private theorem n7673_0_0j5 : SpanFeatureComponent (atomOwner ⟨7673,by decide⟩) 132 (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7673_0_0v (by simp) n7673_0_0t5
private theorem n7673_0_0j6 : SpanFeatureComponent (atomOwner ⟨7673,by decide⟩) 132 (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7673_0_0v (fun _ => activeSpan132) n7673_0_0t6
private theorem n7673_0_0j7 : SpanFeatureComponent (atomOwner ⟨7673,by decide⟩) 132 (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7673_0_0v (by simp) n7673_0_0t7
private theorem n7673_0_0j8 : SpanFeatureComponent (atomOwner ⟨7673,by decide⟩) 132 (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7673_0_0v (by simp) n7673_0_0t8
private theorem n7673_0_0j9 : SpanFeatureComponent (atomOwner ⟨7673,by decide⟩) 132 (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7673_0_0v (by simp) n7673_0_0t9
private theorem n7673_0_0j4 : SpanFeatureComponent (atomOwner ⟨7673,by decide⟩) 132 (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7673_valid endpointValue7674_valid endpointPass7673_4
private theorem n7673_0_0j10 : SpanFeatureComponent (atomOwner ⟨7673,by decide⟩) 132 (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7673_valid endpointValue7674_valid endpointPass7673_10
theorem atomReplay7673 : Numerics.SpanFeatureBounds (atomOwner ⟨7673,by decide⟩) (atomSpan ⟨7673,by decide⟩) (atomLeft ⟨7673,by decide⟩) (atomRight ⟨7673,by decide⟩) := by
  have hs : atomSpan ⟨7673,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7673,by decide⟩ = (⟨3750065459,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7673,by decide⟩ = (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7673_0_0j0
  · exact n7673_0_0j1
  · exact n7673_0_0j2
  · exact n7673_0_0j3
  · exact n7673_0_0j4
  · exact n7673_0_0j5
  · exact n7673_0_0j6
  · exact n7673_0_0j7
  · exact n7673_0_0j8
  · exact n7673_0_0j9
  · exact n7673_0_0j10
private theorem n7674_0_0j0 : SpanFeatureComponent (atomOwner ⟨7674,by decide⟩) 132 (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) (⟨93754393,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7674_0_0v (by simp) n7674_0_0t0
private theorem n7674_0_0j1 : SpanFeatureComponent (atomOwner ⟨7674,by decide⟩) 132 (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) (⟨93754393,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7674_0_0v (by simp) n7674_0_0t1
private theorem n7674_0_0j2 : SpanFeatureComponent (atomOwner ⟨7674,by decide⟩) 132 (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) (⟨93754393,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7674_0_0v (by simp) n7674_0_0t2
private theorem n7674_0_0j3 : SpanFeatureComponent (atomOwner ⟨7674,by decide⟩) 132 (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) (⟨93754393,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7674_0_0v (by simp) n7674_0_0t3
private theorem n7674_0_0j5 : SpanFeatureComponent (atomOwner ⟨7674,by decide⟩) 132 (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) (⟨93754393,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7674_0_0v (by simp) n7674_0_0t5
private theorem n7674_0_0j6 : SpanFeatureComponent (atomOwner ⟨7674,by decide⟩) 132 (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) (⟨93754393,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7674_0_0v (fun _ => activeSpan132) n7674_0_0t6
private theorem n7674_0_0j7 : SpanFeatureComponent (atomOwner ⟨7674,by decide⟩) 132 (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) (⟨93754393,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7674_0_0v (by simp) n7674_0_0t7
private theorem n7674_0_0j8 : SpanFeatureComponent (atomOwner ⟨7674,by decide⟩) 132 (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) (⟨93754393,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7674_0_0v (by simp) n7674_0_0t8
private theorem n7674_0_0j9 : SpanFeatureComponent (atomOwner ⟨7674,by decide⟩) 132 (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) (⟨93754393,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7674_0_0v (by simp) n7674_0_0t9
private theorem n7674_0_0j4 : SpanFeatureComponent (atomOwner ⟨7674,by decide⟩) 132 (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) (⟨93754393,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7674_valid endpointValue7675_valid endpointPass7674_4
private theorem n7674_0_0j10 : SpanFeatureComponent (atomOwner ⟨7674,by decide⟩) 132 (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) (⟨93754393,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7674_valid endpointValue7675_valid endpointPass7674_10
theorem atomReplay7674 : Numerics.SpanFeatureBounds (atomOwner ⟨7674,by decide⟩) (atomSpan ⟨7674,by decide⟩) (atomLeft ⟨7674,by decide⟩) (atomRight ⟨7674,by decide⟩) := by
  have hs : atomSpan ⟨7674,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7674,by decide⟩ = (⟨1111146839,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7674,by decide⟩ = (⟨93754393,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7674_0_0j0
  · exact n7674_0_0j1
  · exact n7674_0_0j2
  · exact n7674_0_0j3
  · exact n7674_0_0j4
  · exact n7674_0_0j5
  · exact n7674_0_0j6
  · exact n7674_0_0j7
  · exact n7674_0_0j8
  · exact n7674_0_0j9
  · exact n7674_0_0j10
private theorem n7675_0_0j0 : SpanFeatureComponent (atomOwner ⟨7675,by decide⟩) 132 (⟨93754393,141557760,by decide,by decide⟩ : ℚ) (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7675_0_0v (by simp) n7675_0_0t0
private theorem n7675_0_0j1 : SpanFeatureComponent (atomOwner ⟨7675,by decide⟩) 132 (⟨93754393,141557760,by decide,by decide⟩ : ℚ) (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7675_0_0v (by simp) n7675_0_0t1
private theorem n7675_0_0j2 : SpanFeatureComponent (atomOwner ⟨7675,by decide⟩) 132 (⟨93754393,141557760,by decide,by decide⟩ : ℚ) (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7675_0_0v (by simp) n7675_0_0t2
private theorem n7675_0_0j3 : SpanFeatureComponent (atomOwner ⟨7675,by decide⟩) 132 (⟨93754393,141557760,by decide,by decide⟩ : ℚ) (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7675_0_0v (by simp) n7675_0_0t3
private theorem n7675_0_0j5 : SpanFeatureComponent (atomOwner ⟨7675,by decide⟩) 132 (⟨93754393,141557760,by decide,by decide⟩ : ℚ) (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7675_0_0v (by simp) n7675_0_0t5
private theorem n7675_0_0j6 : SpanFeatureComponent (atomOwner ⟨7675,by decide⟩) 132 (⟨93754393,141557760,by decide,by decide⟩ : ℚ) (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7675_0_0v (fun _ => activeSpan132) n7675_0_0t6
private theorem n7675_0_0j7 : SpanFeatureComponent (atomOwner ⟨7675,by decide⟩) 132 (⟨93754393,141557760,by decide,by decide⟩ : ℚ) (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7675_0_0v (by simp) n7675_0_0t7
private theorem n7675_0_0j8 : SpanFeatureComponent (atomOwner ⟨7675,by decide⟩) 132 (⟨93754393,141557760,by decide,by decide⟩ : ℚ) (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7675_0_0v (by simp) n7675_0_0t8
private theorem n7675_0_0j9 : SpanFeatureComponent (atomOwner ⟨7675,by decide⟩) 132 (⟨93754393,141557760,by decide,by decide⟩ : ℚ) (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7675_0_0v (by simp) n7675_0_0t9
private theorem n7675_0_0j4 : SpanFeatureComponent (atomOwner ⟨7675,by decide⟩) 132 (⟨93754393,141557760,by decide,by decide⟩ : ℚ) (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7675_valid endpointValue7676_valid endpointPass7675_4
private theorem n7675_0_0j10 : SpanFeatureComponent (atomOwner ⟨7675,by decide⟩) 132 (⟨93754393,141557760,by decide,by decide⟩ : ℚ) (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7675_valid endpointValue7676_valid endpointPass7675_10
theorem atomReplay7675 : Numerics.SpanFeatureBounds (atomOwner ⟨7675,by decide⟩) (atomSpan ⟨7675,by decide⟩) (atomLeft ⟨7675,by decide⟩) (atomRight ⟨7675,by decide⟩) := by
  have hs : atomSpan ⟨7675,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7675,by decide⟩ = (⟨93754393,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7675,by decide⟩ = (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7675_0_0j0
  · exact n7675_0_0j1
  · exact n7675_0_0j2
  · exact n7675_0_0j3
  · exact n7675_0_0j4
  · exact n7675_0_0j5
  · exact n7675_0_0j6
  · exact n7675_0_0j7
  · exact n7675_0_0j8
  · exact n7675_0_0j9
  · exact n7675_0_0j10
private theorem n7676_0_0j0 : SpanFeatureComponent (atomOwner ⟨7676,by decide⟩) 132 (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) (⟨138899483,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7676_0_0v (by simp) n7676_0_0t0
private theorem n7676_0_0j1 : SpanFeatureComponent (atomOwner ⟨7676,by decide⟩) 132 (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) (⟨138899483,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7676_0_0v (by simp) n7676_0_0t1
private theorem n7676_0_0j2 : SpanFeatureComponent (atomOwner ⟨7676,by decide⟩) 132 (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) (⟨138899483,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7676_0_0v (by simp) n7676_0_0t2
private theorem n7676_0_0j3 : SpanFeatureComponent (atomOwner ⟨7676,by decide⟩) 132 (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) (⟨138899483,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7676_0_0v (by simp) n7676_0_0t3
private theorem n7676_0_0j5 : SpanFeatureComponent (atomOwner ⟨7676,by decide⟩) 132 (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) (⟨138899483,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7676_0_0v (by simp) n7676_0_0t5
private theorem n7676_0_0j6 : SpanFeatureComponent (atomOwner ⟨7676,by decide⟩) 132 (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) (⟨138899483,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7676_0_0v (fun _ => activeSpan132) n7676_0_0t6
private theorem n7676_0_0j7 : SpanFeatureComponent (atomOwner ⟨7676,by decide⟩) 132 (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) (⟨138899483,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7676_0_0v (by simp) n7676_0_0t7
private theorem n7676_0_0j8 : SpanFeatureComponent (atomOwner ⟨7676,by decide⟩) 132 (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) (⟨138899483,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7676_0_0v (by simp) n7676_0_0t8
private theorem n7676_0_0j9 : SpanFeatureComponent (atomOwner ⟨7676,by decide⟩) 132 (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) (⟨138899483,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7676_0_0v (by simp) n7676_0_0t9
private theorem n7676_0_0j4 : SpanFeatureComponent (atomOwner ⟨7676,by decide⟩) 132 (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) (⟨138899483,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7676_valid endpointValue7677_valid endpointPass7676_4
private theorem n7676_0_0j10 : SpanFeatureComponent (atomOwner ⟨7676,by decide⟩) 132 (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) (⟨138899483,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7676_valid endpointValue7677_valid endpointPass7676_10
theorem atomReplay7676 : Numerics.SpanFeatureBounds (atomOwner ⟨7676,by decide⟩) (atomSpan ⟨7676,by decide⟩) (atomLeft ⟨7676,by decide⟩) (atomRight ⟨7676,by decide⟩) := by
  have hs : atomSpan ⟨7676,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7676,by decide⟩ = (⟨30001846987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7676,by decide⟩ = (⟨138899483,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7676_0_0j0
  · exact n7676_0_0j1
  · exact n7676_0_0j2
  · exact n7676_0_0j3
  · exact n7676_0_0j4
  · exact n7676_0_0j5
  · exact n7676_0_0j6
  · exact n7676_0_0j7
  · exact n7676_0_0j8
  · exact n7676_0_0j9
  · exact n7676_0_0j10
private theorem n7677_0_0j0 : SpanFeatureComponent (atomOwner ⟨7677,by decide⟩) 132 (⟨138899483,209715200,by decide,by decide⟩ : ℚ) (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7677_0_0v (by simp) n7677_0_0t0
private theorem n7677_0_0j1 : SpanFeatureComponent (atomOwner ⟨7677,by decide⟩) 132 (⟨138899483,209715200,by decide,by decide⟩ : ℚ) (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7677_0_0v (by simp) n7677_0_0t1
private theorem n7677_0_0j2 : SpanFeatureComponent (atomOwner ⟨7677,by decide⟩) 132 (⟨138899483,209715200,by decide,by decide⟩ : ℚ) (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7677_0_0v (by simp) n7677_0_0t2
private theorem n7677_0_0j3 : SpanFeatureComponent (atomOwner ⟨7677,by decide⟩) 132 (⟨138899483,209715200,by decide,by decide⟩ : ℚ) (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7677_0_0v (by simp) n7677_0_0t3
private theorem n7677_0_0j5 : SpanFeatureComponent (atomOwner ⟨7677,by decide⟩) 132 (⟨138899483,209715200,by decide,by decide⟩ : ℚ) (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7677_0_0v (by simp) n7677_0_0t5
private theorem n7677_0_0j6 : SpanFeatureComponent (atomOwner ⟨7677,by decide⟩) 132 (⟨138899483,209715200,by decide,by decide⟩ : ℚ) (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7677_0_0v (fun _ => activeSpan132) n7677_0_0t6
private theorem n7677_0_0j7 : SpanFeatureComponent (atomOwner ⟨7677,by decide⟩) 132 (⟨138899483,209715200,by decide,by decide⟩ : ℚ) (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7677_0_0v (by simp) n7677_0_0t7
private theorem n7677_0_0j8 : SpanFeatureComponent (atomOwner ⟨7677,by decide⟩) 132 (⟨138899483,209715200,by decide,by decide⟩ : ℚ) (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7677_0_0v (by simp) n7677_0_0t8
private theorem n7677_0_0j9 : SpanFeatureComponent (atomOwner ⟨7677,by decide⟩) 132 (⟨138899483,209715200,by decide,by decide⟩ : ℚ) (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7677_0_0v (by simp) n7677_0_0t9
private theorem n7677_0_0j4 : SpanFeatureComponent (atomOwner ⟨7677,by decide⟩) 132 (⟨138899483,209715200,by decide,by decide⟩ : ℚ) (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7677_valid endpointValue7678_valid endpointPass7677_4
private theorem n7677_0_0j10 : SpanFeatureComponent (atomOwner ⟨7677,by decide⟩) 132 (⟨138899483,209715200,by decide,by decide⟩ : ℚ) (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7677_valid endpointValue7678_valid endpointPass7677_10
theorem atomReplay7677 : Numerics.SpanFeatureBounds (atomOwner ⟨7677,by decide⟩) (atomSpan ⟨7677,by decide⟩) (atomLeft ⟨7677,by decide⟩) (atomRight ⟨7677,by decide⟩) := by
  have hs : atomSpan ⟨7677,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7677,by decide⟩ = (⟨138899483,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7677,by decide⟩ = (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7677_0_0j0
  · exact n7677_0_0j1
  · exact n7677_0_0j2
  · exact n7677_0_0j3
  · exact n7677_0_0j4
  · exact n7677_0_0j5
  · exact n7677_0_0j6
  · exact n7677_0_0j7
  · exact n7677_0_0j8
  · exact n7677_0_0j9
  · exact n7677_0_0j10
private theorem n7678_0_0j0 : SpanFeatureComponent (atomOwner ⟨7678,by decide⟩) 132 (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) (⟨7324993,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7678_0_0v (by simp) n7678_0_0t0
private theorem n7678_0_0j1 : SpanFeatureComponent (atomOwner ⟨7678,by decide⟩) 132 (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) (⟨7324993,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7678_0_0v (by simp) n7678_0_0t1
private theorem n7678_0_0j2 : SpanFeatureComponent (atomOwner ⟨7678,by decide⟩) 132 (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) (⟨7324993,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7678_0_0v (by simp) n7678_0_0t2
private theorem n7678_0_0j3 : SpanFeatureComponent (atomOwner ⟨7678,by decide⟩) 132 (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) (⟨7324993,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7678_0_0v (by simp) n7678_0_0t3
private theorem n7678_0_0j5 : SpanFeatureComponent (atomOwner ⟨7678,by decide⟩) 132 (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) (⟨7324993,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7678_0_0v (by simp) n7678_0_0t5
private theorem n7678_0_0j6 : SpanFeatureComponent (atomOwner ⟨7678,by decide⟩) 132 (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) (⟨7324993,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7678_0_0v (fun _ => activeSpan132) n7678_0_0t6
private theorem n7678_0_0j7 : SpanFeatureComponent (atomOwner ⟨7678,by decide⟩) 132 (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) (⟨7324993,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7678_0_0v (by simp) n7678_0_0t7
private theorem n7678_0_0j8 : SpanFeatureComponent (atomOwner ⟨7678,by decide⟩) 132 (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) (⟨7324993,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7678_0_0v (by simp) n7678_0_0t8
private theorem n7678_0_0j9 : SpanFeatureComponent (atomOwner ⟨7678,by decide⟩) 132 (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) (⟨7324993,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7678_0_0v (by simp) n7678_0_0t9
private theorem n7678_0_0j4 : SpanFeatureComponent (atomOwner ⟨7678,by decide⟩) 132 (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) (⟨7324993,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7678_valid endpointValue7679_valid endpointPass7678_4
private theorem n7678_0_0j10 : SpanFeatureComponent (atomOwner ⟨7678,by decide⟩) 132 (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) (⟨7324993,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7678_valid endpointValue7679_valid endpointPass7678_10
theorem atomReplay7678 : Numerics.SpanFeatureBounds (atomOwner ⟨7678,by decide⟩) (atomSpan ⟨7678,by decide⟩) (atomLeft ⟨7678,by decide⟩) (atomRight ⟨7678,by decide⟩) := by
  have hs : atomSpan ⟨7678,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7678,by decide⟩ = (⟨30002729777,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7678,by decide⟩ = (⟨7324993,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7678_0_0j0
  · exact n7678_0_0j1
  · exact n7678_0_0j2
  · exact n7678_0_0j3
  · exact n7678_0_0j4
  · exact n7678_0_0j5
  · exact n7678_0_0j6
  · exact n7678_0_0j7
  · exact n7678_0_0j8
  · exact n7678_0_0j9
  · exact n7678_0_0j10
private theorem n7679_0_0j0 : SpanFeatureComponent (atomOwner ⟨7679,by decide⟩) 132 (⟨7324993,11059200,by decide,by decide⟩ : ℚ) (⟨44449797,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7679_0_0v (by simp) n7679_0_0t0
private theorem n7679_0_0j1 : SpanFeatureComponent (atomOwner ⟨7679,by decide⟩) 132 (⟨7324993,11059200,by decide,by decide⟩ : ℚ) (⟨44449797,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7679_0_0v (by simp) n7679_0_0t1
private theorem n7679_0_0j2 : SpanFeatureComponent (atomOwner ⟨7679,by decide⟩) 132 (⟨7324993,11059200,by decide,by decide⟩ : ℚ) (⟨44449797,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7679_0_0v (by simp) n7679_0_0t2
private theorem n7679_0_0j3 : SpanFeatureComponent (atomOwner ⟨7679,by decide⟩) 132 (⟨7324993,11059200,by decide,by decide⟩ : ℚ) (⟨44449797,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7679_0_0v (by simp) n7679_0_0t3
private theorem n7679_0_0j5 : SpanFeatureComponent (atomOwner ⟨7679,by decide⟩) 132 (⟨7324993,11059200,by decide,by decide⟩ : ℚ) (⟨44449797,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7679_0_0v (by simp) n7679_0_0t5
private theorem n7679_0_0j6 : SpanFeatureComponent (atomOwner ⟨7679,by decide⟩) 132 (⟨7324993,11059200,by decide,by decide⟩ : ℚ) (⟨44449797,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7679_0_0v (fun _ => activeSpan132) n7679_0_0t6
private theorem n7679_0_0j7 : SpanFeatureComponent (atomOwner ⟨7679,by decide⟩) 132 (⟨7324993,11059200,by decide,by decide⟩ : ℚ) (⟨44449797,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7679_0_0v (by simp) n7679_0_0t7
private theorem n7679_0_0j8 : SpanFeatureComponent (atomOwner ⟨7679,by decide⟩) 132 (⟨7324993,11059200,by decide,by decide⟩ : ℚ) (⟨44449797,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7679_0_0v (by simp) n7679_0_0t8
private theorem n7679_0_0j9 : SpanFeatureComponent (atomOwner ⟨7679,by decide⟩) 132 (⟨7324993,11059200,by decide,by decide⟩ : ℚ) (⟨44449797,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7679_0_0v (by simp) n7679_0_0t9
private theorem n7679_0_0j4 : SpanFeatureComponent (atomOwner ⟨7679,by decide⟩) 132 (⟨7324993,11059200,by decide,by decide⟩ : ℚ) (⟨44449797,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7679_valid endpointValue7680_valid endpointPass7679_4
private theorem n7679_0_0j10 : SpanFeatureComponent (atomOwner ⟨7679,by decide⟩) 132 (⟨7324993,11059200,by decide,by decide⟩ : ℚ) (⟨44449797,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7679_valid endpointValue7680_valid endpointPass7679_10
theorem atomReplay7679 : Numerics.SpanFeatureBounds (atomOwner ⟨7679,by decide⟩) (atomSpan ⟨7679,by decide⟩) (atomLeft ⟨7679,by decide⟩) (atomRight ⟨7679,by decide⟩) := by
  have hs : atomSpan ⟨7679,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7679,by decide⟩ = (⟨7324993,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7679,by decide⟩ = (⟨44449797,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7679_0_0j0
  · exact n7679_0_0j1
  · exact n7679_0_0j2
  · exact n7679_0_0j3
  · exact n7679_0_0j4
  · exact n7679_0_0j5
  · exact n7679_0_0j6
  · exact n7679_0_0j7
  · exact n7679_0_0j8
  · exact n7679_0_0j9
  · exact n7679_0_0j10

theorem replayPart239 : CoversIndices AtomReplayed 7648 7680 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7648 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7648
  · intro h
    exact atomReplay7649
  · intro h
    exact atomReplay7650
  · intro h
    exact atomReplay7651
  · intro h
    exact atomReplay7652
  · intro h
    exact atomReplay7653
  · intro h
    exact atomReplay7654
  · intro h
    exact atomReplay7655
  · intro h
    exact atomReplay7656
  · intro h
    exact atomReplay7657
  · intro h
    exact atomReplay7658
  · intro h
    exact atomReplay7659
  · intro h
    exact atomReplay7660
  · intro h
    exact atomReplay7661
  · intro h
    exact atomReplay7662
  · intro h
    exact atomReplay7663
  · intro h
    exact atomReplay7664
  · intro h
    exact atomReplay7665
  · intro h
    exact atomReplay7666
  · intro h
    exact atomReplay7667
  · intro h
    exact atomReplay7668
  · intro h
    exact atomReplay7669
  · intro h
    exact atomReplay7670
  · intro h
    exact atomReplay7671
  · intro h
    exact atomReplay7672
  · intro h
    exact atomReplay7673
  · intro h
    exact atomReplay7674
  · intro h
    exact atomReplay7675
  · intro h
    exact atomReplay7676
  · intro h
    exact atomReplay7677
  · intro h
    exact atomReplay7678
  · intro h
    exact atomReplay7679
end Frankl.CertificateFeature
