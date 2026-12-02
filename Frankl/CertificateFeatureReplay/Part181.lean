import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part181
import Frankl.CertificateFeatureReplay.Part179
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5792_0_0j0 : SpanFeatureComponent (atomOwner ⟨5792,by decide⟩) 129 (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5792_0_0v (by simp) n5792_0_0t0
private theorem n5792_0_0j1 : SpanFeatureComponent (atomOwner ⟨5792,by decide⟩) 129 (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5792_0_0v (by simp) n5792_0_0t1
private theorem n5792_0_0j2 : SpanFeatureComponent (atomOwner ⟨5792,by decide⟩) 129 (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5792_0_0v (by simp) n5792_0_0t2
private theorem n5792_0_0j3 : SpanFeatureComponent (atomOwner ⟨5792,by decide⟩) 129 (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5792_0_0v (by simp) n5792_0_0t3
private theorem n5792_0_0j5 : SpanFeatureComponent (atomOwner ⟨5792,by decide⟩) 129 (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5792_0_0v (by simp) n5792_0_0t5
private theorem n5792_0_0j6 : SpanFeatureComponent (atomOwner ⟨5792,by decide⟩) 129 (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5792_0_0v (fun _ => activeSpan129) n5792_0_0t6
private theorem n5792_0_0j7 : SpanFeatureComponent (atomOwner ⟨5792,by decide⟩) 129 (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5792_0_0v (by simp) n5792_0_0t7
private theorem n5792_0_0j8 : SpanFeatureComponent (atomOwner ⟨5792,by decide⟩) 129 (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5792_0_0v (by simp) n5792_0_0t8
private theorem n5792_0_0j9 : SpanFeatureComponent (atomOwner ⟨5792,by decide⟩) 129 (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5792_0_0v (by simp) n5792_0_0t9
private theorem n5792_0_0j4 : SpanFeatureComponent (atomOwner ⟨5792,by decide⟩) 129 (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5792_valid endpointValue5793_valid endpointPass5792_4
private theorem n5792_0_0j10 : SpanFeatureComponent (atomOwner ⟨5792,by decide⟩) 129 (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5792_valid endpointValue5793_valid endpointPass5792_10
theorem atomReplay5792 : Numerics.SpanFeatureBounds (atomOwner ⟨5792,by decide⟩) (atomSpan ⟨5792,by decide⟩) (atomLeft ⟨5792,by decide⟩) (atomRight ⟨5792,by decide⟩) := by
  have hs : atomSpan ⟨5792,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5792,by decide⟩ = (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5792,by decide⟩ = (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5792_0_0j0
  · exact n5792_0_0j1
  · exact n5792_0_0j2
  · exact n5792_0_0j3
  · exact n5792_0_0j4
  · exact n5792_0_0j5
  · exact n5792_0_0j6
  · exact n5792_0_0j7
  · exact n5792_0_0j8
  · exact n5792_0_0j9
  · exact n5792_0_0j10
private theorem n5793_0_0j0 : SpanFeatureComponent (atomOwner ⟨5793,by decide⟩) 129 (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) (⟨217196203,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5793_0_0v (by simp) n5793_0_0t0
private theorem n5793_0_0j1 : SpanFeatureComponent (atomOwner ⟨5793,by decide⟩) 129 (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) (⟨217196203,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5793_0_0v (by simp) n5793_0_0t1
private theorem n5793_0_0j2 : SpanFeatureComponent (atomOwner ⟨5793,by decide⟩) 129 (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) (⟨217196203,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5793_0_0v (by simp) n5793_0_0t2
private theorem n5793_0_0j3 : SpanFeatureComponent (atomOwner ⟨5793,by decide⟩) 129 (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) (⟨217196203,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5793_0_0v (by simp) n5793_0_0t3
private theorem n5793_0_0j5 : SpanFeatureComponent (atomOwner ⟨5793,by decide⟩) 129 (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) (⟨217196203,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5793_0_0v (by simp) n5793_0_0t5
private theorem n5793_0_0j6 : SpanFeatureComponent (atomOwner ⟨5793,by decide⟩) 129 (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) (⟨217196203,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5793_0_0v (fun _ => activeSpan129) n5793_0_0t6
private theorem n5793_0_0j7 : SpanFeatureComponent (atomOwner ⟨5793,by decide⟩) 129 (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) (⟨217196203,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5793_0_0v (by simp) n5793_0_0t7
private theorem n5793_0_0j8 : SpanFeatureComponent (atomOwner ⟨5793,by decide⟩) 129 (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) (⟨217196203,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5793_0_0v (by simp) n5793_0_0t8
private theorem n5793_0_0j9 : SpanFeatureComponent (atomOwner ⟨5793,by decide⟩) 129 (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) (⟨217196203,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5793_0_0v (by simp) n5793_0_0t9
private theorem n5793_0_0j4 : SpanFeatureComponent (atomOwner ⟨5793,by decide⟩) 129 (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) (⟨217196203,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5793_valid endpointValue5794_valid endpointPass5793_4
private theorem n5793_0_0j10 : SpanFeatureComponent (atomOwner ⟨5793,by decide⟩) 129 (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) (⟨217196203,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5793_valid endpointValue5794_valid endpointPass5793_10
theorem atomReplay5793 : Numerics.SpanFeatureBounds (atomOwner ⟨5793,by decide⟩) (atomSpan ⟨5793,by decide⟩) (atomLeft ⟨5793,by decide⟩) (atomRight ⟨5793,by decide⟩) := by
  have hs : atomSpan ⟨5793,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5793,by decide⟩ = (⟨3665130803,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5793,by decide⟩ = (⟨217196203,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5793_0_0j0
  · exact n5793_0_0j1
  · exact n5793_0_0j2
  · exact n5793_0_0j3
  · exact n5793_0_0j4
  · exact n5793_0_0j5
  · exact n5793_0_0j6
  · exact n5793_0_0j7
  · exact n5793_0_0j8
  · exact n5793_0_0j9
  · exact n5793_0_0j10
private theorem n5794_0_0j0 : SpanFeatureComponent (atomOwner ⟨5794,by decide⟩) 129 (⟨217196203,335544320,by decide,by decide⟩ : ℚ) (⟨458155133,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5794_0_0v (by simp) n5794_0_0t0
private theorem n5794_0_0j1 : SpanFeatureComponent (atomOwner ⟨5794,by decide⟩) 129 (⟨217196203,335544320,by decide,by decide⟩ : ℚ) (⟨458155133,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5794_0_0v (by simp) n5794_0_0t1
private theorem n5794_0_0j2 : SpanFeatureComponent (atomOwner ⟨5794,by decide⟩) 129 (⟨217196203,335544320,by decide,by decide⟩ : ℚ) (⟨458155133,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5794_0_0v (by simp) n5794_0_0t2
private theorem n5794_0_0j3 : SpanFeatureComponent (atomOwner ⟨5794,by decide⟩) 129 (⟨217196203,335544320,by decide,by decide⟩ : ℚ) (⟨458155133,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5794_0_0v (by simp) n5794_0_0t3
private theorem n5794_0_0j5 : SpanFeatureComponent (atomOwner ⟨5794,by decide⟩) 129 (⟨217196203,335544320,by decide,by decide⟩ : ℚ) (⟨458155133,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5794_0_0v (by simp) n5794_0_0t5
private theorem n5794_0_0j6 : SpanFeatureComponent (atomOwner ⟨5794,by decide⟩) 129 (⟨217196203,335544320,by decide,by decide⟩ : ℚ) (⟨458155133,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5794_0_0v (fun _ => activeSpan129) n5794_0_0t6
private theorem n5794_0_0j7 : SpanFeatureComponent (atomOwner ⟨5794,by decide⟩) 129 (⟨217196203,335544320,by decide,by decide⟩ : ℚ) (⟨458155133,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5794_0_0v (by simp) n5794_0_0t7
private theorem n5794_0_0j8 : SpanFeatureComponent (atomOwner ⟨5794,by decide⟩) 129 (⟨217196203,335544320,by decide,by decide⟩ : ℚ) (⟨458155133,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5794_0_0v (by simp) n5794_0_0t8
private theorem n5794_0_0j9 : SpanFeatureComponent (atomOwner ⟨5794,by decide⟩) 129 (⟨217196203,335544320,by decide,by decide⟩ : ℚ) (⟨458155133,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5794_0_0v (by simp) n5794_0_0t9
private theorem n5794_0_0j4 : SpanFeatureComponent (atomOwner ⟨5794,by decide⟩) 129 (⟨217196203,335544320,by decide,by decide⟩ : ℚ) (⟨458155133,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5794_valid endpointValue5795_valid endpointPass5794_4
private theorem n5794_0_0j10 : SpanFeatureComponent (atomOwner ⟨5794,by decide⟩) 129 (⟨217196203,335544320,by decide,by decide⟩ : ℚ) (⟨458155133,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5794_valid endpointValue5795_valid endpointPass5794_10
theorem atomReplay5794 : Numerics.SpanFeatureBounds (atomOwner ⟨5794,by decide⟩) (atomSpan ⟨5794,by decide⟩) (atomLeft ⟨5794,by decide⟩) (atomRight ⟨5794,by decide⟩) := by
  have hs : atomSpan ⟨5794,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5794,by decide⟩ = (⟨217196203,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5794,by decide⟩ = (⟨458155133,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5794_0_0j0
  · exact n5794_0_0j1
  · exact n5794_0_0j2
  · exact n5794_0_0j3
  · exact n5794_0_0j4
  · exact n5794_0_0j5
  · exact n5794_0_0j6
  · exact n5794_0_0j7
  · exact n5794_0_0j8
  · exact n5794_0_0j9
  · exact n5794_0_0j10
private theorem n5795_0_0j0 : SpanFeatureComponent (atomOwner ⟨5795,by decide⟩) 129 (⟨458155133,707788800,by decide,by decide⟩ : ℚ) (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5795_0_0v (by simp) n5795_0_0t0
private theorem n5795_0_0j1 : SpanFeatureComponent (atomOwner ⟨5795,by decide⟩) 129 (⟨458155133,707788800,by decide,by decide⟩ : ℚ) (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5795_0_0v (by simp) n5795_0_0t1
private theorem n5795_0_0j2 : SpanFeatureComponent (atomOwner ⟨5795,by decide⟩) 129 (⟨458155133,707788800,by decide,by decide⟩ : ℚ) (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5795_0_0v (by simp) n5795_0_0t2
private theorem n5795_0_0j3 : SpanFeatureComponent (atomOwner ⟨5795,by decide⟩) 129 (⟨458155133,707788800,by decide,by decide⟩ : ℚ) (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5795_0_0v (by simp) n5795_0_0t3
private theorem n5795_0_0j5 : SpanFeatureComponent (atomOwner ⟨5795,by decide⟩) 129 (⟨458155133,707788800,by decide,by decide⟩ : ℚ) (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5795_0_0v (by simp) n5795_0_0t5
private theorem n5795_0_0j6 : SpanFeatureComponent (atomOwner ⟨5795,by decide⟩) 129 (⟨458155133,707788800,by decide,by decide⟩ : ℚ) (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5795_0_0v (fun _ => activeSpan129) n5795_0_0t6
private theorem n5795_0_0j7 : SpanFeatureComponent (atomOwner ⟨5795,by decide⟩) 129 (⟨458155133,707788800,by decide,by decide⟩ : ℚ) (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5795_0_0v (by simp) n5795_0_0t7
private theorem n5795_0_0j8 : SpanFeatureComponent (atomOwner ⟨5795,by decide⟩) 129 (⟨458155133,707788800,by decide,by decide⟩ : ℚ) (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5795_0_0v (by simp) n5795_0_0t8
private theorem n5795_0_0j9 : SpanFeatureComponent (atomOwner ⟨5795,by decide⟩) 129 (⟨458155133,707788800,by decide,by decide⟩ : ℚ) (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5795_0_0v (by simp) n5795_0_0t9
private theorem n5795_0_0j4 : SpanFeatureComponent (atomOwner ⟨5795,by decide⟩) 129 (⟨458155133,707788800,by decide,by decide⟩ : ℚ) (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5795_valid endpointValue5796_valid endpointPass5795_4
private theorem n5795_0_0j10 : SpanFeatureComponent (atomOwner ⟨5795,by decide⟩) 129 (⟨458155133,707788800,by decide,by decide⟩ : ℚ) (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5795_valid endpointValue5796_valid endpointPass5795_10
theorem atomReplay5795 : Numerics.SpanFeatureBounds (atomOwner ⟨5795,by decide⟩) (atomSpan ⟨5795,by decide⟩) (atomLeft ⟨5795,by decide⟩) (atomRight ⟨5795,by decide⟩) := by
  have hs : atomSpan ⟨5795,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5795,by decide⟩ = (⟨458155133,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5795,by decide⟩ = (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5795_0_0j0
  · exact n5795_0_0j1
  · exact n5795_0_0j2
  · exact n5795_0_0j3
  · exact n5795_0_0j4
  · exact n5795_0_0j5
  · exact n5795_0_0j6
  · exact n5795_0_0j7
  · exact n5795_0_0j8
  · exact n5795_0_0j9
  · exact n5795_0_0j10
private theorem n5796_0_0j0 : SpanFeatureComponent (atomOwner ⟨5796,by decide⟩) 129 (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) (⟨27150751,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5796_0_0v (by simp) n5796_0_0t0
private theorem n5796_0_0j1 : SpanFeatureComponent (atomOwner ⟨5796,by decide⟩) 129 (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) (⟨27150751,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5796_0_0v (by simp) n5796_0_0t1
private theorem n5796_0_0j2 : SpanFeatureComponent (atomOwner ⟨5796,by decide⟩) 129 (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) (⟨27150751,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5796_0_0v (by simp) n5796_0_0t2
private theorem n5796_0_0j3 : SpanFeatureComponent (atomOwner ⟨5796,by decide⟩) 129 (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) (⟨27150751,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5796_0_0v (by simp) n5796_0_0t3
private theorem n5796_0_0j5 : SpanFeatureComponent (atomOwner ⟨5796,by decide⟩) 129 (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) (⟨27150751,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5796_0_0v (by simp) n5796_0_0t5
private theorem n5796_0_0j6 : SpanFeatureComponent (atomOwner ⟨5796,by decide⟩) 129 (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) (⟨27150751,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5796_0_0v (fun _ => activeSpan129) n5796_0_0t6
private theorem n5796_0_0j7 : SpanFeatureComponent (atomOwner ⟨5796,by decide⟩) 129 (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) (⟨27150751,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5796_0_0v (by simp) n5796_0_0t7
private theorem n5796_0_0j8 : SpanFeatureComponent (atomOwner ⟨5796,by decide⟩) 129 (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) (⟨27150751,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5796_0_0v (by simp) n5796_0_0t8
private theorem n5796_0_0j9 : SpanFeatureComponent (atomOwner ⟨5796,by decide⟩) 129 (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) (⟨27150751,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5796_0_0v (by simp) n5796_0_0t9
private theorem n5796_0_0j4 : SpanFeatureComponent (atomOwner ⟨5796,by decide⟩) 129 (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) (⟨27150751,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5796_valid endpointValue5797_valid endpointPass5796_4
private theorem n5796_0_0j10 : SpanFeatureComponent (atomOwner ⟨5796,by decide⟩) 129 (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) (⟨27150751,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5796_valid endpointValue5797_valid endpointPass5796_10
theorem atomReplay5796 : Numerics.SpanFeatureBounds (atomOwner ⟨5796,by decide⟩) (atomSpan ⟨5796,by decide⟩) (atomLeft ⟨5796,by decide⟩) (atomRight ⟨5796,by decide⟩) := by
  have hs : atomSpan ⟨5796,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5796,by decide⟩ = (⟨29322369739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5796,by decide⟩ = (⟨27150751,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5796_0_0j0
  · exact n5796_0_0j1
  · exact n5796_0_0j2
  · exact n5796_0_0j3
  · exact n5796_0_0j4
  · exact n5796_0_0j5
  · exact n5796_0_0j6
  · exact n5796_0_0j7
  · exact n5796_0_0j8
  · exact n5796_0_0j9
  · exact n5796_0_0j10
private theorem n5797_0_0j0 : SpanFeatureComponent (atomOwner ⟨5797,by decide⟩) 129 (⟨27150751,41943040,by decide,by decide⟩ : ℚ) (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5797_0_0v (by simp) n5797_0_0t0
private theorem n5797_0_0j1 : SpanFeatureComponent (atomOwner ⟨5797,by decide⟩) 129 (⟨27150751,41943040,by decide,by decide⟩ : ℚ) (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5797_0_0v (by simp) n5797_0_0t1
private theorem n5797_0_0j2 : SpanFeatureComponent (atomOwner ⟨5797,by decide⟩) 129 (⟨27150751,41943040,by decide,by decide⟩ : ℚ) (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5797_0_0v (by simp) n5797_0_0t2
private theorem n5797_0_0j3 : SpanFeatureComponent (atomOwner ⟨5797,by decide⟩) 129 (⟨27150751,41943040,by decide,by decide⟩ : ℚ) (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5797_0_0v (by simp) n5797_0_0t3
private theorem n5797_0_0j5 : SpanFeatureComponent (atomOwner ⟨5797,by decide⟩) 129 (⟨27150751,41943040,by decide,by decide⟩ : ℚ) (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5797_0_0v (by simp) n5797_0_0t5
private theorem n5797_0_0j6 : SpanFeatureComponent (atomOwner ⟨5797,by decide⟩) 129 (⟨27150751,41943040,by decide,by decide⟩ : ℚ) (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5797_0_0v (fun _ => activeSpan129) n5797_0_0t6
private theorem n5797_0_0j7 : SpanFeatureComponent (atomOwner ⟨5797,by decide⟩) 129 (⟨27150751,41943040,by decide,by decide⟩ : ℚ) (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5797_0_0v (by simp) n5797_0_0t7
private theorem n5797_0_0j8 : SpanFeatureComponent (atomOwner ⟨5797,by decide⟩) 129 (⟨27150751,41943040,by decide,by decide⟩ : ℚ) (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5797_0_0v (by simp) n5797_0_0t8
private theorem n5797_0_0j9 : SpanFeatureComponent (atomOwner ⟨5797,by decide⟩) 129 (⟨27150751,41943040,by decide,by decide⟩ : ℚ) (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5797_0_0v (by simp) n5797_0_0t9
private theorem n5797_0_0j4 : SpanFeatureComponent (atomOwner ⟨5797,by decide⟩) 129 (⟨27150751,41943040,by decide,by decide⟩ : ℚ) (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5797_valid endpointValue5798_valid endpointPass5797_4
private theorem n5797_0_0j10 : SpanFeatureComponent (atomOwner ⟨5797,by decide⟩) 129 (⟨27150751,41943040,by decide,by decide⟩ : ℚ) (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5797_valid endpointValue5798_valid endpointPass5797_10
theorem atomReplay5797 : Numerics.SpanFeatureBounds (atomOwner ⟨5797,by decide⟩) (atomSpan ⟨5797,by decide⟩) (atomLeft ⟨5797,by decide⟩) (atomRight ⟨5797,by decide⟩) := by
  have hs : atomSpan ⟨5797,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5797,by decide⟩ = (⟨27150751,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5797,by decide⟩ = (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5797_0_0j0
  · exact n5797_0_0j1
  · exact n5797_0_0j2
  · exact n5797_0_0j3
  · exact n5797_0_0j4
  · exact n5797_0_0j5
  · exact n5797_0_0j6
  · exact n5797_0_0j7
  · exact n5797_0_0j8
  · exact n5797_0_0j9
  · exact n5797_0_0j10
private theorem n5798_0_0j0 : SpanFeatureComponent (atomOwner ⟨5798,by decide⟩) 129 (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) (⟨1431821,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5798_0_0v (by simp) n5798_0_0t0
private theorem n5798_0_0j1 : SpanFeatureComponent (atomOwner ⟨5798,by decide⟩) 129 (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) (⟨1431821,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5798_0_0v (by simp) n5798_0_0t1
private theorem n5798_0_0j2 : SpanFeatureComponent (atomOwner ⟨5798,by decide⟩) 129 (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) (⟨1431821,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5798_0_0v (by simp) n5798_0_0t2
private theorem n5798_0_0j3 : SpanFeatureComponent (atomOwner ⟨5798,by decide⟩) 129 (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) (⟨1431821,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5798_0_0v (by simp) n5798_0_0t3
private theorem n5798_0_0j5 : SpanFeatureComponent (atomOwner ⟨5798,by decide⟩) 129 (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) (⟨1431821,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5798_0_0v (by simp) n5798_0_0t5
private theorem n5798_0_0j6 : SpanFeatureComponent (atomOwner ⟨5798,by decide⟩) 129 (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) (⟨1431821,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5798_0_0v (fun _ => activeSpan129) n5798_0_0t6
private theorem n5798_0_0j7 : SpanFeatureComponent (atomOwner ⟨5798,by decide⟩) 129 (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) (⟨1431821,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5798_0_0v (by simp) n5798_0_0t7
private theorem n5798_0_0j8 : SpanFeatureComponent (atomOwner ⟨5798,by decide⟩) 129 (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) (⟨1431821,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5798_0_0v (by simp) n5798_0_0t8
private theorem n5798_0_0j9 : SpanFeatureComponent (atomOwner ⟨5798,by decide⟩) 129 (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) (⟨1431821,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5798_0_0v (by simp) n5798_0_0t9
private theorem n5798_0_0j4 : SpanFeatureComponent (atomOwner ⟨5798,by decide⟩) 129 (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) (⟨1431821,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5798_valid endpointValue5799_valid endpointPass5798_4
private theorem n5798_0_0j10 : SpanFeatureComponent (atomOwner ⟨5798,by decide⟩) 129 (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) (⟨1431821,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5798_valid endpointValue5799_valid endpointPass5798_10
theorem atomReplay5798 : Numerics.SpanFeatureBounds (atomOwner ⟨5798,by decide⟩) (atomSpan ⟨5798,by decide⟩) (atomLeft ⟨5798,by decide⟩) (atomRight ⟨5798,by decide⟩) := by
  have hs : atomSpan ⟨5798,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5798,by decide⟩ = (⟨29323252529,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5798,by decide⟩ = (⟨1431821,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5798_0_0j0
  · exact n5798_0_0j1
  · exact n5798_0_0j2
  · exact n5798_0_0j3
  · exact n5798_0_0j4
  · exact n5798_0_0j5
  · exact n5798_0_0j6
  · exact n5798_0_0j7
  · exact n5798_0_0j8
  · exact n5798_0_0j9
  · exact n5798_0_0j10
private theorem n5799_0_0j0 : SpanFeatureComponent (atomOwner ⟨5799,by decide⟩) 129 (⟨1431821,2211840,by decide,by decide⟩ : ℚ) (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5799_0_0v (by simp) n5799_0_0t0
private theorem n5799_0_0j1 : SpanFeatureComponent (atomOwner ⟨5799,by decide⟩) 129 (⟨1431821,2211840,by decide,by decide⟩ : ℚ) (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5799_0_0v (by simp) n5799_0_0t1
private theorem n5799_0_0j2 : SpanFeatureComponent (atomOwner ⟨5799,by decide⟩) 129 (⟨1431821,2211840,by decide,by decide⟩ : ℚ) (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5799_0_0v (by simp) n5799_0_0t2
private theorem n5799_0_0j3 : SpanFeatureComponent (atomOwner ⟨5799,by decide⟩) 129 (⟨1431821,2211840,by decide,by decide⟩ : ℚ) (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5799_0_0v (by simp) n5799_0_0t3
private theorem n5799_0_0j5 : SpanFeatureComponent (atomOwner ⟨5799,by decide⟩) 129 (⟨1431821,2211840,by decide,by decide⟩ : ℚ) (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5799_0_0v (by simp) n5799_0_0t5
private theorem n5799_0_0j6 : SpanFeatureComponent (atomOwner ⟨5799,by decide⟩) 129 (⟨1431821,2211840,by decide,by decide⟩ : ℚ) (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5799_0_0v (fun _ => activeSpan129) n5799_0_0t6
private theorem n5799_0_0j7 : SpanFeatureComponent (atomOwner ⟨5799,by decide⟩) 129 (⟨1431821,2211840,by decide,by decide⟩ : ℚ) (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5799_0_0v (by simp) n5799_0_0t7
private theorem n5799_0_0j8 : SpanFeatureComponent (atomOwner ⟨5799,by decide⟩) 129 (⟨1431821,2211840,by decide,by decide⟩ : ℚ) (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5799_0_0v (by simp) n5799_0_0t8
private theorem n5799_0_0j9 : SpanFeatureComponent (atomOwner ⟨5799,by decide⟩) 129 (⟨1431821,2211840,by decide,by decide⟩ : ℚ) (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5799_0_0v (by simp) n5799_0_0t9
private theorem n5799_0_0j4 : SpanFeatureComponent (atomOwner ⟨5799,by decide⟩) 129 (⟨1431821,2211840,by decide,by decide⟩ : ℚ) (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5799_valid endpointValue5800_valid endpointPass5799_4
private theorem n5799_0_0j10 : SpanFeatureComponent (atomOwner ⟨5799,by decide⟩) 129 (⟨1431821,2211840,by decide,by decide⟩ : ℚ) (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5799_valid endpointValue5800_valid endpointPass5799_10
theorem atomReplay5799 : Numerics.SpanFeatureBounds (atomOwner ⟨5799,by decide⟩) (atomSpan ⟨5799,by decide⟩) (atomLeft ⟨5799,by decide⟩) (atomRight ⟨5799,by decide⟩) := by
  have hs : atomSpan ⟨5799,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5799,by decide⟩ = (⟨1431821,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5799,by decide⟩ = (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5799_0_0j0
  · exact n5799_0_0j1
  · exact n5799_0_0j2
  · exact n5799_0_0j3
  · exact n5799_0_0j4
  · exact n5799_0_0j5
  · exact n5799_0_0j6
  · exact n5799_0_0j7
  · exact n5799_0_0j8
  · exact n5799_0_0j9
  · exact n5799_0_0j10
private theorem n5800_0_0j0 : SpanFeatureComponent (atomOwner ⟨5800,by decide⟩) 129 (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5800_0_0v (by simp) n5800_0_0t0
private theorem n5800_0_0j1 : SpanFeatureComponent (atomOwner ⟨5800,by decide⟩) 129 (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5800_0_0v (by simp) n5800_0_0t1
private theorem n5800_0_0j2 : SpanFeatureComponent (atomOwner ⟨5800,by decide⟩) 129 (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5800_0_0v (by simp) n5800_0_0t2
private theorem n5800_0_0j3 : SpanFeatureComponent (atomOwner ⟨5800,by decide⟩) 129 (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5800_0_0v (by simp) n5800_0_0t3
private theorem n5800_0_0j5 : SpanFeatureComponent (atomOwner ⟨5800,by decide⟩) 129 (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5800_0_0v (by simp) n5800_0_0t5
private theorem n5800_0_0j6 : SpanFeatureComponent (atomOwner ⟨5800,by decide⟩) 129 (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5800_0_0v (fun _ => activeSpan129) n5800_0_0t6
private theorem n5800_0_0j7 : SpanFeatureComponent (atomOwner ⟨5800,by decide⟩) 129 (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5800_0_0v (by simp) n5800_0_0t7
private theorem n5800_0_0j8 : SpanFeatureComponent (atomOwner ⟨5800,by decide⟩) 129 (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5800_0_0v (by simp) n5800_0_0t8
private theorem n5800_0_0j9 : SpanFeatureComponent (atomOwner ⟨5800,by decide⟩) 129 (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5800_0_0v (by simp) n5800_0_0t9
private theorem n5800_0_0j4 : SpanFeatureComponent (atomOwner ⟨5800,by decide⟩) 129 (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5800_valid endpointValue5801_valid endpointPass5800_4
private theorem n5800_0_0j10 : SpanFeatureComponent (atomOwner ⟨5800,by decide⟩) 129 (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5800_valid endpointValue5801_valid endpointPass5800_10
theorem atomReplay5800 : Numerics.SpanFeatureBounds (atomOwner ⟨5800,by decide⟩) (atomSpan ⟨5800,by decide⟩) (atomLeft ⟨5800,by decide⟩) (atomRight ⟨5800,by decide⟩) := by
  have hs : atomSpan ⟨5800,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5800,by decide⟩ = (⟨1086079101,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5800,by decide⟩ = (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5800_0_0j0
  · exact n5800_0_0j1
  · exact n5800_0_0j2
  · exact n5800_0_0j3
  · exact n5800_0_0j4
  · exact n5800_0_0j5
  · exact n5800_0_0j6
  · exact n5800_0_0j7
  · exact n5800_0_0j8
  · exact n5800_0_0j9
  · exact n5800_0_0j10
private theorem n5801_0_0j0 : SpanFeatureComponent (atomOwner ⟨5801,by decide⟩) 129 (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5801_0_0v (by simp) n5801_0_0t0
private theorem n5801_0_0j1 : SpanFeatureComponent (atomOwner ⟨5801,by decide⟩) 129 (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5801_0_0v (by simp) n5801_0_0t1
private theorem n5801_0_0j2 : SpanFeatureComponent (atomOwner ⟨5801,by decide⟩) 129 (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5801_0_0v (by simp) n5801_0_0t2
private theorem n5801_0_0j3 : SpanFeatureComponent (atomOwner ⟨5801,by decide⟩) 129 (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5801_0_0v (by simp) n5801_0_0t3
private theorem n5801_0_0j5 : SpanFeatureComponent (atomOwner ⟨5801,by decide⟩) 129 (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5801_0_0v (by simp) n5801_0_0t5
private theorem n5801_0_0j6 : SpanFeatureComponent (atomOwner ⟨5801,by decide⟩) 129 (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5801_0_0v (fun _ => activeSpan129) n5801_0_0t6
private theorem n5801_0_0j7 : SpanFeatureComponent (atomOwner ⟨5801,by decide⟩) 129 (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5801_0_0v (by simp) n5801_0_0t7
private theorem n5801_0_0j8 : SpanFeatureComponent (atomOwner ⟨5801,by decide⟩) 129 (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5801_0_0v (by simp) n5801_0_0t8
private theorem n5801_0_0j9 : SpanFeatureComponent (atomOwner ⟨5801,by decide⟩) 129 (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5801_0_0v (by simp) n5801_0_0t9
private theorem n5801_0_0j4 : SpanFeatureComponent (atomOwner ⟨5801,by decide⟩) 129 (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5801_valid endpointValue5802_valid endpointPass5801_4
private theorem n5801_0_0j10 : SpanFeatureComponent (atomOwner ⟨5801,by decide⟩) 129 (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5801_valid endpointValue5802_valid endpointPass5801_10
theorem atomReplay5801 : Numerics.SpanFeatureBounds (atomOwner ⟨5801,by decide⟩) (atomSpan ⟨5801,by decide⟩) (atomLeft ⟨5801,by decide⟩) (atomRight ⟨5801,by decide⟩) := by
  have hs : atomSpan ⟨5801,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5801,by decide⟩ = (⟨3665572183,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5801,by decide⟩ = (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5801_0_0j0
  · exact n5801_0_0j1
  · exact n5801_0_0j2
  · exact n5801_0_0j3
  · exact n5801_0_0j4
  · exact n5801_0_0j5
  · exact n5801_0_0j6
  · exact n5801_0_0j7
  · exact n5801_0_0j8
  · exact n5801_0_0j9
  · exact n5801_0_0j10
private theorem n5802_0_0j0 : SpanFeatureComponent (atomOwner ⟨5802,by decide⟩) 129 (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) (⟨16970753,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5802_0_0v (by simp) n5802_0_0t0
private theorem n5802_0_0j1 : SpanFeatureComponent (atomOwner ⟨5802,by decide⟩) 129 (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) (⟨16970753,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5802_0_0v (by simp) n5802_0_0t1
private theorem n5802_0_0j2 : SpanFeatureComponent (atomOwner ⟨5802,by decide⟩) 129 (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) (⟨16970753,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5802_0_0v (by simp) n5802_0_0t2
private theorem n5802_0_0j3 : SpanFeatureComponent (atomOwner ⟨5802,by decide⟩) 129 (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) (⟨16970753,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5802_0_0v (by simp) n5802_0_0t3
private theorem n5802_0_0j5 : SpanFeatureComponent (atomOwner ⟨5802,by decide⟩) 129 (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) (⟨16970753,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5802_0_0v (by simp) n5802_0_0t5
private theorem n5802_0_0j6 : SpanFeatureComponent (atomOwner ⟨5802,by decide⟩) 129 (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) (⟨16970753,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5802_0_0v (fun _ => activeSpan129) n5802_0_0t6
private theorem n5802_0_0j7 : SpanFeatureComponent (atomOwner ⟨5802,by decide⟩) 129 (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) (⟨16970753,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5802_0_0v (by simp) n5802_0_0t7
private theorem n5802_0_0j8 : SpanFeatureComponent (atomOwner ⟨5802,by decide⟩) 129 (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) (⟨16970753,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5802_0_0v (by simp) n5802_0_0t8
private theorem n5802_0_0j9 : SpanFeatureComponent (atomOwner ⟨5802,by decide⟩) 129 (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) (⟨16970753,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5802_0_0v (by simp) n5802_0_0t9
private theorem n5802_0_0j4 : SpanFeatureComponent (atomOwner ⟨5802,by decide⟩) 129 (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) (⟨16970753,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5802_valid endpointValue5803_valid endpointPass5802_4
private theorem n5802_0_0j10 : SpanFeatureComponent (atomOwner ⟨5802,by decide⟩) 129 (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) (⟨16970753,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5802_valid endpointValue5803_valid endpointPass5802_10
theorem atomReplay5802 : Numerics.SpanFeatureBounds (atomOwner ⟨5802,by decide⟩) (atomSpan ⟨5802,by decide⟩) (atomLeft ⟨5802,by decide⟩) (atomRight ⟨5802,by decide⟩) := by
  have hs : atomSpan ⟨5802,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5802,by decide⟩ = (⟨5865003857,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5802,by decide⟩ = (⟨16970753,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5802_0_0j0
  · exact n5802_0_0j1
  · exact n5802_0_0j2
  · exact n5802_0_0j3
  · exact n5802_0_0j4
  · exact n5802_0_0j5
  · exact n5802_0_0j6
  · exact n5802_0_0j7
  · exact n5802_0_0j8
  · exact n5802_0_0j9
  · exact n5802_0_0j10
private theorem n5803_0_0j0 : SpanFeatureComponent (atomOwner ⟨5803,by decide⟩) 129 (⟨16970753,26214400,by decide,by decide⟩ : ℚ) (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5803_0_0v (by simp) n5803_0_0t0
private theorem n5803_0_0j1 : SpanFeatureComponent (atomOwner ⟨5803,by decide⟩) 129 (⟨16970753,26214400,by decide,by decide⟩ : ℚ) (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5803_0_0v (by simp) n5803_0_0t1
private theorem n5803_0_0j2 : SpanFeatureComponent (atomOwner ⟨5803,by decide⟩) 129 (⟨16970753,26214400,by decide,by decide⟩ : ℚ) (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5803_0_0v (by simp) n5803_0_0t2
private theorem n5803_0_0j3 : SpanFeatureComponent (atomOwner ⟨5803,by decide⟩) 129 (⟨16970753,26214400,by decide,by decide⟩ : ℚ) (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5803_0_0v (by simp) n5803_0_0t3
private theorem n5803_0_0j5 : SpanFeatureComponent (atomOwner ⟨5803,by decide⟩) 129 (⟨16970753,26214400,by decide,by decide⟩ : ℚ) (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5803_0_0v (by simp) n5803_0_0t5
private theorem n5803_0_0j6 : SpanFeatureComponent (atomOwner ⟨5803,by decide⟩) 129 (⟨16970753,26214400,by decide,by decide⟩ : ℚ) (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5803_0_0v (fun _ => activeSpan129) n5803_0_0t6
private theorem n5803_0_0j7 : SpanFeatureComponent (atomOwner ⟨5803,by decide⟩) 129 (⟨16970753,26214400,by decide,by decide⟩ : ℚ) (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5803_0_0v (by simp) n5803_0_0t7
private theorem n5803_0_0j8 : SpanFeatureComponent (atomOwner ⟨5803,by decide⟩) 129 (⟨16970753,26214400,by decide,by decide⟩ : ℚ) (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5803_0_0v (by simp) n5803_0_0t8
private theorem n5803_0_0j9 : SpanFeatureComponent (atomOwner ⟨5803,by decide⟩) 129 (⟨16970753,26214400,by decide,by decide⟩ : ℚ) (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5803_0_0v (by simp) n5803_0_0t9
private theorem n5803_0_0j4 : SpanFeatureComponent (atomOwner ⟨5803,by decide⟩) 129 (⟨16970753,26214400,by decide,by decide⟩ : ℚ) (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5803_valid endpointValue5804_valid endpointPass5803_4
private theorem n5803_0_0j10 : SpanFeatureComponent (atomOwner ⟨5803,by decide⟩) 129 (⟨16970753,26214400,by decide,by decide⟩ : ℚ) (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5803_valid endpointValue5804_valid endpointPass5803_10
theorem atomReplay5803 : Numerics.SpanFeatureBounds (atomOwner ⟨5803,by decide⟩) (atomSpan ⟨5803,by decide⟩) (atomLeft ⟨5803,by decide⟩) (atomRight ⟨5803,by decide⟩) := by
  have hs : atomSpan ⟨5803,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5803,by decide⟩ = (⟨16970753,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5803,by decide⟩ = (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5803_0_0j0
  · exact n5803_0_0j1
  · exact n5803_0_0j2
  · exact n5803_0_0j3
  · exact n5803_0_0j4
  · exact n5803_0_0j5
  · exact n5803_0_0j6
  · exact n5803_0_0j7
  · exact n5803_0_0j8
  · exact n5803_0_0j9
  · exact n5803_0_0j10
private theorem n5804_0_0j0 : SpanFeatureComponent (atomOwner ⟨5804,by decide⟩) 129 (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5804_0_0v (by simp) n5804_0_0t0
private theorem n5804_0_0j1 : SpanFeatureComponent (atomOwner ⟨5804,by decide⟩) 129 (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5804_0_0v (by simp) n5804_0_0t1
private theorem n5804_0_0j2 : SpanFeatureComponent (atomOwner ⟨5804,by decide⟩) 129 (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5804_0_0v (by simp) n5804_0_0t2
private theorem n5804_0_0j3 : SpanFeatureComponent (atomOwner ⟨5804,by decide⟩) 129 (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5804_0_0v (by simp) n5804_0_0t3
private theorem n5804_0_0j5 : SpanFeatureComponent (atomOwner ⟨5804,by decide⟩) 129 (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5804_0_0v (by simp) n5804_0_0t5
private theorem n5804_0_0j6 : SpanFeatureComponent (atomOwner ⟨5804,by decide⟩) 129 (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5804_0_0v (fun _ => activeSpan129) n5804_0_0t6
private theorem n5804_0_0j7 : SpanFeatureComponent (atomOwner ⟨5804,by decide⟩) 129 (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5804_0_0v (by simp) n5804_0_0t7
private theorem n5804_0_0j8 : SpanFeatureComponent (atomOwner ⟨5804,by decide⟩) 129 (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5804_0_0v (by simp) n5804_0_0t8
private theorem n5804_0_0j9 : SpanFeatureComponent (atomOwner ⟨5804,by decide⟩) 129 (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5804_0_0v (by simp) n5804_0_0t9
private theorem n5804_0_0j4 : SpanFeatureComponent (atomOwner ⟨5804,by decide⟩) 129 (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5804_valid endpointValue5805_valid endpointPass5804_4
private theorem n5804_0_0j10 : SpanFeatureComponent (atomOwner ⟨5804,by decide⟩) 129 (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5804_valid endpointValue5805_valid endpointPass5804_10
theorem atomReplay5804 : Numerics.SpanFeatureBounds (atomOwner ⟨5804,by decide⟩) (atomSpan ⟨5804,by decide⟩) (atomLeft ⟨5804,by decide⟩) (atomRight ⟨5804,by decide⟩) := by
  have hs : atomSpan ⟨5804,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5804,by decide⟩ = (⟨5865180631,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5804,by decide⟩ = (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5804_0_0j0
  · exact n5804_0_0j1
  · exact n5804_0_0j2
  · exact n5804_0_0j3
  · exact n5804_0_0j4
  · exact n5804_0_0j5
  · exact n5804_0_0j6
  · exact n5804_0_0j7
  · exact n5804_0_0j8
  · exact n5804_0_0j9
  · exact n5804_0_0j10
private theorem n5805_0_0j0 : SpanFeatureComponent (atomOwner ⟨5805,by decide⟩) 129 (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5805_0_0v (by simp) n5805_0_0t0
private theorem n5805_0_0j1 : SpanFeatureComponent (atomOwner ⟨5805,by decide⟩) 129 (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5805_0_0v (by simp) n5805_0_0t1
private theorem n5805_0_0j2 : SpanFeatureComponent (atomOwner ⟨5805,by decide⟩) 129 (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5805_0_0v (by simp) n5805_0_0t2
private theorem n5805_0_0j3 : SpanFeatureComponent (atomOwner ⟨5805,by decide⟩) 129 (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5805_0_0v (by simp) n5805_0_0t3
private theorem n5805_0_0j5 : SpanFeatureComponent (atomOwner ⟨5805,by decide⟩) 129 (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5805_0_0v (by simp) n5805_0_0t5
private theorem n5805_0_0j6 : SpanFeatureComponent (atomOwner ⟨5805,by decide⟩) 129 (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5805_0_0v (fun _ => activeSpan129) n5805_0_0t6
private theorem n5805_0_0j7 : SpanFeatureComponent (atomOwner ⟨5805,by decide⟩) 129 (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5805_0_0v (by simp) n5805_0_0t7
private theorem n5805_0_0j8 : SpanFeatureComponent (atomOwner ⟨5805,by decide⟩) 129 (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5805_0_0v (by simp) n5805_0_0t8
private theorem n5805_0_0j9 : SpanFeatureComponent (atomOwner ⟨5805,by decide⟩) 129 (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5805_0_0v (by simp) n5805_0_0t9
private theorem n5805_0_0j4 : SpanFeatureComponent (atomOwner ⟨5805,by decide⟩) 129 (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5805_valid endpointValue5806_valid endpointPass5805_4
private theorem n5805_0_0j10 : SpanFeatureComponent (atomOwner ⟨5805,by decide⟩) 129 (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5805_valid endpointValue5806_valid endpointPass5805_10
theorem atomReplay5805 : Numerics.SpanFeatureBounds (atomOwner ⟨5805,by decide⟩) (atomSpan ⟨5805,by decide⟩) (atomLeft ⟨5805,by decide⟩) (atomRight ⟨5805,by decide⟩) := by
  have hs : atomSpan ⟨5805,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5805,by decide⟩ = (⟨3665793149,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5805,by decide⟩ = (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5805_0_0j0
  · exact n5805_0_0j1
  · exact n5805_0_0j2
  · exact n5805_0_0j3
  · exact n5805_0_0j4
  · exact n5805_0_0j5
  · exact n5805_0_0j6
  · exact n5805_0_0j7
  · exact n5805_0_0j8
  · exact n5805_0_0j9
  · exact n5805_0_0j10
private theorem n5806_0_0j0 : SpanFeatureComponent (atomOwner ⟨5806,by decide⟩) 129 (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) (⟨11455949,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5806_0_0v (by simp) n5806_0_0t0
private theorem n5806_0_0j1 : SpanFeatureComponent (atomOwner ⟨5806,by decide⟩) 129 (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) (⟨11455949,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5806_0_0v (by simp) n5806_0_0t1
private theorem n5806_0_0j2 : SpanFeatureComponent (atomOwner ⟨5806,by decide⟩) 129 (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) (⟨11455949,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5806_0_0v (by simp) n5806_0_0t2
private theorem n5806_0_0j3 : SpanFeatureComponent (atomOwner ⟨5806,by decide⟩) 129 (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) (⟨11455949,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5806_0_0v (by simp) n5806_0_0t3
private theorem n5806_0_0j5 : SpanFeatureComponent (atomOwner ⟨5806,by decide⟩) 129 (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) (⟨11455949,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5806_0_0v (by simp) n5806_0_0t5
private theorem n5806_0_0j6 : SpanFeatureComponent (atomOwner ⟨5806,by decide⟩) 129 (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) (⟨11455949,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5806_0_0v (fun _ => activeSpan129) n5806_0_0t6
private theorem n5806_0_0j7 : SpanFeatureComponent (atomOwner ⟨5806,by decide⟩) 129 (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) (⟨11455949,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5806_0_0v (by simp) n5806_0_0t7
private theorem n5806_0_0j8 : SpanFeatureComponent (atomOwner ⟨5806,by decide⟩) 129 (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) (⟨11455949,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5806_0_0v (by simp) n5806_0_0t8
private theorem n5806_0_0j9 : SpanFeatureComponent (atomOwner ⟨5806,by decide⟩) 129 (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) (⟨11455949,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5806_0_0v (by simp) n5806_0_0t9
private theorem n5806_0_0j4 : SpanFeatureComponent (atomOwner ⟨5806,by decide⟩) 129 (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) (⟨11455949,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5806_valid endpointValue5807_valid endpointPass5806_4
private theorem n5806_0_0j10 : SpanFeatureComponent (atomOwner ⟨5806,by decide⟩) 129 (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) (⟨11455949,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5806_valid endpointValue5807_valid endpointPass5806_10
theorem atomReplay5806 : Numerics.SpanFeatureBounds (atomOwner ⟨5806,by decide⟩) (atomSpan ⟨5806,by decide⟩) (atomLeft ⟨5806,by decide⟩) (atomRight ⟨5806,by decide⟩) := by
  have hs : atomSpan ⟨5806,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5806,by decide⟩ = (⟨1086177307,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5806,by decide⟩ = (⟨11455949,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5806_0_0j0
  · exact n5806_0_0j1
  · exact n5806_0_0j2
  · exact n5806_0_0j3
  · exact n5806_0_0j4
  · exact n5806_0_0j5
  · exact n5806_0_0j6
  · exact n5806_0_0j7
  · exact n5806_0_0j8
  · exact n5806_0_0j9
  · exact n5806_0_0j10
private theorem n5807_0_0j0 : SpanFeatureComponent (atomOwner ⟨5807,by decide⟩) 129 (⟨11455949,17694720,by decide,by decide⟩ : ℚ) (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5807_0_0v (by simp) n5807_0_0t0
private theorem n5807_0_0j1 : SpanFeatureComponent (atomOwner ⟨5807,by decide⟩) 129 (⟨11455949,17694720,by decide,by decide⟩ : ℚ) (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5807_0_0v (by simp) n5807_0_0t1
private theorem n5807_0_0j2 : SpanFeatureComponent (atomOwner ⟨5807,by decide⟩) 129 (⟨11455949,17694720,by decide,by decide⟩ : ℚ) (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5807_0_0v (by simp) n5807_0_0t2
private theorem n5807_0_0j3 : SpanFeatureComponent (atomOwner ⟨5807,by decide⟩) 129 (⟨11455949,17694720,by decide,by decide⟩ : ℚ) (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5807_0_0v (by simp) n5807_0_0t3
private theorem n5807_0_0j5 : SpanFeatureComponent (atomOwner ⟨5807,by decide⟩) 129 (⟨11455949,17694720,by decide,by decide⟩ : ℚ) (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5807_0_0v (by simp) n5807_0_0t5
private theorem n5807_0_0j6 : SpanFeatureComponent (atomOwner ⟨5807,by decide⟩) 129 (⟨11455949,17694720,by decide,by decide⟩ : ℚ) (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5807_0_0v (fun _ => activeSpan129) n5807_0_0t6
private theorem n5807_0_0j7 : SpanFeatureComponent (atomOwner ⟨5807,by decide⟩) 129 (⟨11455949,17694720,by decide,by decide⟩ : ℚ) (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5807_0_0v (by simp) n5807_0_0t7
private theorem n5807_0_0j8 : SpanFeatureComponent (atomOwner ⟨5807,by decide⟩) 129 (⟨11455949,17694720,by decide,by decide⟩ : ℚ) (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5807_0_0v (by simp) n5807_0_0t8
private theorem n5807_0_0j9 : SpanFeatureComponent (atomOwner ⟨5807,by decide⟩) 129 (⟨11455949,17694720,by decide,by decide⟩ : ℚ) (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5807_0_0v (by simp) n5807_0_0t9
private theorem n5807_0_0j4 : SpanFeatureComponent (atomOwner ⟨5807,by decide⟩) 129 (⟨11455949,17694720,by decide,by decide⟩ : ℚ) (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5807_valid endpointValue5808_valid endpointPass5807_4
private theorem n5807_0_0j10 : SpanFeatureComponent (atomOwner ⟨5807,by decide⟩) 129 (⟨11455949,17694720,by decide,by decide⟩ : ℚ) (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5807_valid endpointValue5808_valid endpointPass5807_10
theorem atomReplay5807 : Numerics.SpanFeatureBounds (atomOwner ⟨5807,by decide⟩) (atomSpan ⟨5807,by decide⟩) (atomLeft ⟨5807,by decide⟩) (atomRight ⟨5807,by decide⟩) := by
  have hs : atomSpan ⟨5807,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5807,by decide⟩ = (⟨11455949,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5807,by decide⟩ = (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5807_0_0j0
  · exact n5807_0_0j1
  · exact n5807_0_0j2
  · exact n5807_0_0j3
  · exact n5807_0_0j4
  · exact n5807_0_0j5
  · exact n5807_0_0j6
  · exact n5807_0_0j7
  · exact n5807_0_0j8
  · exact n5807_0_0j9
  · exact n5807_0_0j10
private theorem n5808_0_0j0 : SpanFeatureComponent (atomOwner ⟨5808,by decide⟩) 129 (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) (⟨27155661,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5808_0_0v (by simp) n5808_0_0t0
private theorem n5808_0_0j1 : SpanFeatureComponent (atomOwner ⟨5808,by decide⟩) 129 (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) (⟨27155661,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5808_0_0v (by simp) n5808_0_0t1
private theorem n5808_0_0j2 : SpanFeatureComponent (atomOwner ⟨5808,by decide⟩) 129 (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) (⟨27155661,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5808_0_0v (by simp) n5808_0_0t2
private theorem n5808_0_0j3 : SpanFeatureComponent (atomOwner ⟨5808,by decide⟩) 129 (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) (⟨27155661,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5808_0_0v (by simp) n5808_0_0t3
private theorem n5808_0_0j5 : SpanFeatureComponent (atomOwner ⟨5808,by decide⟩) 129 (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) (⟨27155661,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5808_0_0v (by simp) n5808_0_0t5
private theorem n5808_0_0j6 : SpanFeatureComponent (atomOwner ⟨5808,by decide⟩) 129 (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) (⟨27155661,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5808_0_0v (fun _ => activeSpan129) n5808_0_0t6
private theorem n5808_0_0j7 : SpanFeatureComponent (atomOwner ⟨5808,by decide⟩) 129 (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) (⟨27155661,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5808_0_0v (by simp) n5808_0_0t7
private theorem n5808_0_0j8 : SpanFeatureComponent (atomOwner ⟨5808,by decide⟩) 129 (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) (⟨27155661,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5808_0_0v (by simp) n5808_0_0t8
private theorem n5808_0_0j9 : SpanFeatureComponent (atomOwner ⟨5808,by decide⟩) 129 (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) (⟨27155661,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5808_0_0v (by simp) n5808_0_0t9
private theorem n5808_0_0j4 : SpanFeatureComponent (atomOwner ⟨5808,by decide⟩) 129 (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) (⟨27155661,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5808_valid endpointValue5809_valid endpointPass5808_4
private theorem n5808_0_0j10 : SpanFeatureComponent (atomOwner ⟨5808,by decide⟩) 129 (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) (⟨27155661,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5808_valid endpointValue5809_valid endpointPass5808_10
theorem atomReplay5808 : Numerics.SpanFeatureBounds (atomOwner ⟨5808,by decide⟩) (atomSpan ⟨5808,by decide⟩) (atomLeft ⟨5808,by decide⟩) (atomRight ⟨5808,by decide⟩) := by
  have hs : atomSpan ⟨5808,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5808,by decide⟩ = (⟨29327671639,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5808,by decide⟩ = (⟨27155661,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5808_0_0j0
  · exact n5808_0_0j1
  · exact n5808_0_0j2
  · exact n5808_0_0j3
  · exact n5808_0_0j4
  · exact n5808_0_0j5
  · exact n5808_0_0j6
  · exact n5808_0_0j7
  · exact n5808_0_0j8
  · exact n5808_0_0j9
  · exact n5808_0_0j10
private theorem n5809_0_0j0 : SpanFeatureComponent (atomOwner ⟨5809,by decide⟩) 129 (⟨27155661,41943040,by decide,by decide⟩ : ℚ) (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5809_0_0v (by simp) n5809_0_0t0
private theorem n5809_0_0j1 : SpanFeatureComponent (atomOwner ⟨5809,by decide⟩) 129 (⟨27155661,41943040,by decide,by decide⟩ : ℚ) (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5809_0_0v (by simp) n5809_0_0t1
private theorem n5809_0_0j2 : SpanFeatureComponent (atomOwner ⟨5809,by decide⟩) 129 (⟨27155661,41943040,by decide,by decide⟩ : ℚ) (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5809_0_0v (by simp) n5809_0_0t2
private theorem n5809_0_0j3 : SpanFeatureComponent (atomOwner ⟨5809,by decide⟩) 129 (⟨27155661,41943040,by decide,by decide⟩ : ℚ) (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5809_0_0v (by simp) n5809_0_0t3
private theorem n5809_0_0j5 : SpanFeatureComponent (atomOwner ⟨5809,by decide⟩) 129 (⟨27155661,41943040,by decide,by decide⟩ : ℚ) (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5809_0_0v (by simp) n5809_0_0t5
private theorem n5809_0_0j6 : SpanFeatureComponent (atomOwner ⟨5809,by decide⟩) 129 (⟨27155661,41943040,by decide,by decide⟩ : ℚ) (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5809_0_0v (fun _ => activeSpan129) n5809_0_0t6
private theorem n5809_0_0j7 : SpanFeatureComponent (atomOwner ⟨5809,by decide⟩) 129 (⟨27155661,41943040,by decide,by decide⟩ : ℚ) (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5809_0_0v (by simp) n5809_0_0t7
private theorem n5809_0_0j8 : SpanFeatureComponent (atomOwner ⟨5809,by decide⟩) 129 (⟨27155661,41943040,by decide,by decide⟩ : ℚ) (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5809_0_0v (by simp) n5809_0_0t8
private theorem n5809_0_0j9 : SpanFeatureComponent (atomOwner ⟨5809,by decide⟩) 129 (⟨27155661,41943040,by decide,by decide⟩ : ℚ) (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5809_0_0v (by simp) n5809_0_0t9
private theorem n5809_0_0j4 : SpanFeatureComponent (atomOwner ⟨5809,by decide⟩) 129 (⟨27155661,41943040,by decide,by decide⟩ : ℚ) (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5809_valid endpointValue5810_valid endpointPass5809_4
private theorem n5809_0_0j10 : SpanFeatureComponent (atomOwner ⟨5809,by decide⟩) 129 (⟨27155661,41943040,by decide,by decide⟩ : ℚ) (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5809_valid endpointValue5810_valid endpointPass5809_10
theorem atomReplay5809 : Numerics.SpanFeatureBounds (atomOwner ⟨5809,by decide⟩) (atomSpan ⟨5809,by decide⟩) (atomLeft ⟨5809,by decide⟩) (atomRight ⟨5809,by decide⟩) := by
  have hs : atomSpan ⟨5809,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5809,by decide⟩ = (⟨27155661,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5809,by decide⟩ = (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5809_0_0j0
  · exact n5809_0_0j1
  · exact n5809_0_0j2
  · exact n5809_0_0j3
  · exact n5809_0_0j4
  · exact n5809_0_0j5
  · exact n5809_0_0j6
  · exact n5809_0_0j7
  · exact n5809_0_0j8
  · exact n5809_0_0j9
  · exact n5809_0_0j10
private theorem n5810_0_0j0 : SpanFeatureComponent (atomOwner ⟨5810,by decide⟩) 129 (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) (⟨458265601,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5810_0_0v (by simp) n5810_0_0t0
private theorem n5810_0_0j1 : SpanFeatureComponent (atomOwner ⟨5810,by decide⟩) 129 (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) (⟨458265601,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5810_0_0v (by simp) n5810_0_0t1
private theorem n5810_0_0j2 : SpanFeatureComponent (atomOwner ⟨5810,by decide⟩) 129 (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) (⟨458265601,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5810_0_0v (by simp) n5810_0_0t2
private theorem n5810_0_0j3 : SpanFeatureComponent (atomOwner ⟨5810,by decide⟩) 129 (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) (⟨458265601,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5810_0_0v (by simp) n5810_0_0t3
private theorem n5810_0_0j5 : SpanFeatureComponent (atomOwner ⟨5810,by decide⟩) 129 (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) (⟨458265601,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5810_0_0v (by simp) n5810_0_0t5
private theorem n5810_0_0j6 : SpanFeatureComponent (atomOwner ⟨5810,by decide⟩) 129 (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) (⟨458265601,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5810_0_0v (fun _ => activeSpan129) n5810_0_0t6
private theorem n5810_0_0j7 : SpanFeatureComponent (atomOwner ⟨5810,by decide⟩) 129 (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) (⟨458265601,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5810_0_0v (by simp) n5810_0_0t7
private theorem n5810_0_0j8 : SpanFeatureComponent (atomOwner ⟨5810,by decide⟩) 129 (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) (⟨458265601,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5810_0_0v (by simp) n5810_0_0t8
private theorem n5810_0_0j9 : SpanFeatureComponent (atomOwner ⟨5810,by decide⟩) 129 (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) (⟨458265601,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5810_0_0v (by simp) n5810_0_0t9
private theorem n5810_0_0j4 : SpanFeatureComponent (atomOwner ⟨5810,by decide⟩) 129 (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) (⟨458265601,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5810_valid endpointValue5811_valid endpointPass5810_4
private theorem n5810_0_0j10 : SpanFeatureComponent (atomOwner ⟨5810,by decide⟩) 129 (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) (⟨458265601,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5810_valid endpointValue5811_valid endpointPass5810_10
theorem atomReplay5810 : Numerics.SpanFeatureBounds (atomOwner ⟨5810,by decide⟩) (atomSpan ⟨5810,by decide⟩) (atomLeft ⟨5810,by decide⟩) (atomRight ⟨5810,by decide⟩) := by
  have hs : atomSpan ⟨5810,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5810,by decide⟩ = (⟨29328556157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5810,by decide⟩ = (⟨458265601,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5810_0_0j0
  · exact n5810_0_0j1
  · exact n5810_0_0j2
  · exact n5810_0_0j3
  · exact n5810_0_0j4
  · exact n5810_0_0j5
  · exact n5810_0_0j6
  · exact n5810_0_0j7
  · exact n5810_0_0j8
  · exact n5810_0_0j9
  · exact n5810_0_0j10
private theorem n5811_0_0j0 : SpanFeatureComponent (atomOwner ⟨5811,by decide⟩) 129 (⟨458265601,707788800,by decide,by decide⟩ : ℚ) (⟨217255117,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5811_0_0v (by simp) n5811_0_0t0
private theorem n5811_0_0j1 : SpanFeatureComponent (atomOwner ⟨5811,by decide⟩) 129 (⟨458265601,707788800,by decide,by decide⟩ : ℚ) (⟨217255117,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5811_0_0v (by simp) n5811_0_0t1
private theorem n5811_0_0j2 : SpanFeatureComponent (atomOwner ⟨5811,by decide⟩) 129 (⟨458265601,707788800,by decide,by decide⟩ : ℚ) (⟨217255117,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5811_0_0v (by simp) n5811_0_0t2
private theorem n5811_0_0j3 : SpanFeatureComponent (atomOwner ⟨5811,by decide⟩) 129 (⟨458265601,707788800,by decide,by decide⟩ : ℚ) (⟨217255117,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5811_0_0v (by simp) n5811_0_0t3
private theorem n5811_0_0j5 : SpanFeatureComponent (atomOwner ⟨5811,by decide⟩) 129 (⟨458265601,707788800,by decide,by decide⟩ : ℚ) (⟨217255117,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5811_0_0v (by simp) n5811_0_0t5
private theorem n5811_0_0j6 : SpanFeatureComponent (atomOwner ⟨5811,by decide⟩) 129 (⟨458265601,707788800,by decide,by decide⟩ : ℚ) (⟨217255117,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5811_0_0v (fun _ => activeSpan129) n5811_0_0t6
private theorem n5811_0_0j7 : SpanFeatureComponent (atomOwner ⟨5811,by decide⟩) 129 (⟨458265601,707788800,by decide,by decide⟩ : ℚ) (⟨217255117,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5811_0_0v (by simp) n5811_0_0t7
private theorem n5811_0_0j8 : SpanFeatureComponent (atomOwner ⟨5811,by decide⟩) 129 (⟨458265601,707788800,by decide,by decide⟩ : ℚ) (⟨217255117,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5811_0_0v (by simp) n5811_0_0t8
private theorem n5811_0_0j9 : SpanFeatureComponent (atomOwner ⟨5811,by decide⟩) 129 (⟨458265601,707788800,by decide,by decide⟩ : ℚ) (⟨217255117,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5811_0_0v (by simp) n5811_0_0t9
private theorem n5811_0_0j4 : SpanFeatureComponent (atomOwner ⟨5811,by decide⟩) 129 (⟨458265601,707788800,by decide,by decide⟩ : ℚ) (⟨217255117,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5811_valid endpointValue5812_valid endpointPass5811_4
private theorem n5811_0_0j10 : SpanFeatureComponent (atomOwner ⟨5811,by decide⟩) 129 (⟨458265601,707788800,by decide,by decide⟩ : ℚ) (⟨217255117,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5811_valid endpointValue5812_valid endpointPass5811_10
theorem atomReplay5811 : Numerics.SpanFeatureBounds (atomOwner ⟨5811,by decide⟩) (atomSpan ⟨5811,by decide⟩) (atomLeft ⟨5811,by decide⟩) (atomRight ⟨5811,by decide⟩) := by
  have hs : atomSpan ⟨5811,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5811,by decide⟩ = (⟨458265601,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5811,by decide⟩ = (⟨217255117,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5811_0_0j0
  · exact n5811_0_0j1
  · exact n5811_0_0j2
  · exact n5811_0_0j3
  · exact n5811_0_0j4
  · exact n5811_0_0j5
  · exact n5811_0_0j6
  · exact n5811_0_0j7
  · exact n5811_0_0j8
  · exact n5811_0_0j9
  · exact n5811_0_0j10
private theorem n5812_0_0j0 : SpanFeatureComponent (atomOwner ⟨5812,by decide⟩) 129 (⟨217255117,335544320,by decide,by decide⟩ : ℚ) (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5812_0_0v (by simp) n5812_0_0t0
private theorem n5812_0_0j1 : SpanFeatureComponent (atomOwner ⟨5812,by decide⟩) 129 (⟨217255117,335544320,by decide,by decide⟩ : ℚ) (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5812_0_0v (by simp) n5812_0_0t1
private theorem n5812_0_0j2 : SpanFeatureComponent (atomOwner ⟨5812,by decide⟩) 129 (⟨217255117,335544320,by decide,by decide⟩ : ℚ) (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5812_0_0v (by simp) n5812_0_0t2
private theorem n5812_0_0j3 : SpanFeatureComponent (atomOwner ⟨5812,by decide⟩) 129 (⟨217255117,335544320,by decide,by decide⟩ : ℚ) (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5812_0_0v (by simp) n5812_0_0t3
private theorem n5812_0_0j5 : SpanFeatureComponent (atomOwner ⟨5812,by decide⟩) 129 (⟨217255117,335544320,by decide,by decide⟩ : ℚ) (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5812_0_0v (by simp) n5812_0_0t5
private theorem n5812_0_0j6 : SpanFeatureComponent (atomOwner ⟨5812,by decide⟩) 129 (⟨217255117,335544320,by decide,by decide⟩ : ℚ) (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5812_0_0v (fun _ => activeSpan129) n5812_0_0t6
private theorem n5812_0_0j7 : SpanFeatureComponent (atomOwner ⟨5812,by decide⟩) 129 (⟨217255117,335544320,by decide,by decide⟩ : ℚ) (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5812_0_0v (by simp) n5812_0_0t7
private theorem n5812_0_0j8 : SpanFeatureComponent (atomOwner ⟨5812,by decide⟩) 129 (⟨217255117,335544320,by decide,by decide⟩ : ℚ) (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5812_0_0v (by simp) n5812_0_0t8
private theorem n5812_0_0j9 : SpanFeatureComponent (atomOwner ⟨5812,by decide⟩) 129 (⟨217255117,335544320,by decide,by decide⟩ : ℚ) (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5812_0_0v (by simp) n5812_0_0t9
private theorem n5812_0_0j4 : SpanFeatureComponent (atomOwner ⟨5812,by decide⟩) 129 (⟨217255117,335544320,by decide,by decide⟩ : ℚ) (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5812_valid endpointValue5813_valid endpointPass5812_4
private theorem n5812_0_0j10 : SpanFeatureComponent (atomOwner ⟨5812,by decide⟩) 129 (⟨217255117,335544320,by decide,by decide⟩ : ℚ) (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5812_valid endpointValue5813_valid endpointPass5812_10
theorem atomReplay5812 : Numerics.SpanFeatureBounds (atomOwner ⟨5812,by decide⟩) (atomSpan ⟨5812,by decide⟩) (atomLeft ⟨5812,by decide⟩) (atomRight ⟨5812,by decide⟩) := by
  have hs : atomSpan ⟨5812,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5812,by decide⟩ = (⟨217255117,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5812,by decide⟩ = (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5812_0_0j0
  · exact n5812_0_0j1
  · exact n5812_0_0j2
  · exact n5812_0_0j3
  · exact n5812_0_0j4
  · exact n5812_0_0j5
  · exact n5812_0_0j6
  · exact n5812_0_0j7
  · exact n5812_0_0j8
  · exact n5812_0_0j9
  · exact n5812_0_0j10
private theorem n5813_0_0j0 : SpanFeatureComponent (atomOwner ⟨5813,by decide⟩) 129 (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5813_0_0v (by simp) n5813_0_0t0
private theorem n5813_0_0j1 : SpanFeatureComponent (atomOwner ⟨5813,by decide⟩) 129 (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5813_0_0v (by simp) n5813_0_0t1
private theorem n5813_0_0j2 : SpanFeatureComponent (atomOwner ⟨5813,by decide⟩) 129 (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5813_0_0v (by simp) n5813_0_0t2
private theorem n5813_0_0j3 : SpanFeatureComponent (atomOwner ⟨5813,by decide⟩) 129 (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5813_0_0v (by simp) n5813_0_0t3
private theorem n5813_0_0j5 : SpanFeatureComponent (atomOwner ⟨5813,by decide⟩) 129 (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5813_0_0v (by simp) n5813_0_0t5
private theorem n5813_0_0j6 : SpanFeatureComponent (atomOwner ⟨5813,by decide⟩) 129 (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5813_0_0v (fun _ => activeSpan129) n5813_0_0t6
private theorem n5813_0_0j7 : SpanFeatureComponent (atomOwner ⟨5813,by decide⟩) 129 (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5813_0_0v (by simp) n5813_0_0t7
private theorem n5813_0_0j8 : SpanFeatureComponent (atomOwner ⟨5813,by decide⟩) 129 (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5813_0_0v (by simp) n5813_0_0t8
private theorem n5813_0_0j9 : SpanFeatureComponent (atomOwner ⟨5813,by decide⟩) 129 (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5813_0_0v (by simp) n5813_0_0t9
private theorem n5813_0_0j4 : SpanFeatureComponent (atomOwner ⟨5813,by decide⟩) 129 (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5813_valid endpointValue5814_valid endpointPass5813_4
private theorem n5813_0_0j10 : SpanFeatureComponent (atomOwner ⟨5813,by decide⟩) 129 (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5813_valid endpointValue5814_valid endpointPass5813_10
theorem atomReplay5813 : Numerics.SpanFeatureBounds (atomOwner ⟨5813,by decide⟩) (atomSpan ⟨5813,by decide⟩) (atomLeft ⟨5813,by decide⟩) (atomRight ⟨5813,by decide⟩) := by
  have hs : atomSpan ⟨5813,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5813,by decide⟩ = (⟨3666235393,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5813,by decide⟩ = (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5813_0_0j0
  · exact n5813_0_0j1
  · exact n5813_0_0j2
  · exact n5813_0_0j3
  · exact n5813_0_0j4
  · exact n5813_0_0j5
  · exact n5813_0_0j6
  · exact n5813_0_0j7
  · exact n5813_0_0j8
  · exact n5813_0_0j9
  · exact n5813_0_0j10
private theorem n5814_0_0j0 : SpanFeatureComponent (atomOwner ⟨5814,by decide⟩) 129 (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) (⟨259,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5814_0_0v (by simp) n5814_0_0t0
private theorem n5814_0_0j1 : SpanFeatureComponent (atomOwner ⟨5814,by decide⟩) 129 (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) (⟨259,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5814_0_0v (by simp) n5814_0_0t1
private theorem n5814_0_0j2 : SpanFeatureComponent (atomOwner ⟨5814,by decide⟩) 129 (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) (⟨259,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5814_0_0v (by simp) n5814_0_0t2
private theorem n5814_0_0j3 : SpanFeatureComponent (atomOwner ⟨5814,by decide⟩) 129 (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) (⟨259,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5814_0_0v (by simp) n5814_0_0t3
private theorem n5814_0_0j5 : SpanFeatureComponent (atomOwner ⟨5814,by decide⟩) 129 (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) (⟨259,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5814_0_0v (by simp) n5814_0_0t5
private theorem n5814_0_0j6 : SpanFeatureComponent (atomOwner ⟨5814,by decide⟩) 129 (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) (⟨259,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5814_0_0v (fun _ => activeSpan129) n5814_0_0t6
private theorem n5814_0_0j7 : SpanFeatureComponent (atomOwner ⟨5814,by decide⟩) 129 (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) (⟨259,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5814_0_0v (by simp) n5814_0_0t7
private theorem n5814_0_0j8 : SpanFeatureComponent (atomOwner ⟨5814,by decide⟩) 129 (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) (⟨259,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5814_0_0v (by simp) n5814_0_0t8
private theorem n5814_0_0j9 : SpanFeatureComponent (atomOwner ⟨5814,by decide⟩) 129 (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) (⟨259,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5814_0_0v (by simp) n5814_0_0t9
private theorem n5814_0_0j4 : SpanFeatureComponent (atomOwner ⟨5814,by decide⟩) 129 (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) (⟨259,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5814_valid endpointValue5815_valid endpointPass5814_4
private theorem n5814_0_0j10 : SpanFeatureComponent (atomOwner ⟨5814,by decide⟩) 129 (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) (⟨259,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5814_valid endpointValue5815_valid endpointPass5814_10
theorem atomReplay5814 : Numerics.SpanFeatureBounds (atomOwner ⟨5814,by decide⟩) (atomSpan ⟨5814,by decide⟩) (atomLeft ⟨5814,by decide⟩) (atomRight ⟨5814,by decide⟩) := by
  have hs : atomSpan ⟨5814,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5814,by decide⟩ = (⟨5866065101,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5814,by decide⟩ = (⟨259,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5814_0_0j0
  · exact n5814_0_0j1
  · exact n5814_0_0j2
  · exact n5814_0_0j3
  · exact n5814_0_0j4
  · exact n5814_0_0j5
  · exact n5814_0_0j6
  · exact n5814_0_0j7
  · exact n5814_0_0j8
  · exact n5814_0_0j9
  · exact n5814_0_0j10
private theorem n5815_0_0j0 : SpanFeatureComponent (atomOwner ⟨5815,by decide⟩) 129 (⟨259,400,by decide,by decide⟩ : ℚ) (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5815_0_0v (by simp) n5815_0_0t0
private theorem n5815_0_0j1 : SpanFeatureComponent (atomOwner ⟨5815,by decide⟩) 129 (⟨259,400,by decide,by decide⟩ : ℚ) (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5815_0_0v (by simp) n5815_0_0t1
private theorem n5815_0_0j2 : SpanFeatureComponent (atomOwner ⟨5815,by decide⟩) 129 (⟨259,400,by decide,by decide⟩ : ℚ) (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5815_0_0v (by simp) n5815_0_0t2
private theorem n5815_0_0j3 : SpanFeatureComponent (atomOwner ⟨5815,by decide⟩) 129 (⟨259,400,by decide,by decide⟩ : ℚ) (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5815_0_0v (by simp) n5815_0_0t3
private theorem n5815_0_0j5 : SpanFeatureComponent (atomOwner ⟨5815,by decide⟩) 129 (⟨259,400,by decide,by decide⟩ : ℚ) (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5815_0_0v (by simp) n5815_0_0t5
private theorem n5815_0_0j6 : SpanFeatureComponent (atomOwner ⟨5815,by decide⟩) 129 (⟨259,400,by decide,by decide⟩ : ℚ) (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5815_0_0v (fun _ => activeSpan129) n5815_0_0t6
private theorem n5815_0_0j7 : SpanFeatureComponent (atomOwner ⟨5815,by decide⟩) 129 (⟨259,400,by decide,by decide⟩ : ℚ) (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5815_0_0v (by simp) n5815_0_0t7
private theorem n5815_0_0j8 : SpanFeatureComponent (atomOwner ⟨5815,by decide⟩) 129 (⟨259,400,by decide,by decide⟩ : ℚ) (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5815_0_0v (by simp) n5815_0_0t8
private theorem n5815_0_0j9 : SpanFeatureComponent (atomOwner ⟨5815,by decide⟩) 129 (⟨259,400,by decide,by decide⟩ : ℚ) (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5815_0_0v (by simp) n5815_0_0t9
private theorem n5815_0_0j4 : SpanFeatureComponent (atomOwner ⟨5815,by decide⟩) 129 (⟨259,400,by decide,by decide⟩ : ℚ) (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5815_valid endpointValue5816_valid endpointPass5815_4
private theorem n5815_0_0j10 : SpanFeatureComponent (atomOwner ⟨5815,by decide⟩) 129 (⟨259,400,by decide,by decide⟩ : ℚ) (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5815_valid endpointValue5816_valid endpointPass5815_10
theorem atomReplay5815 : Numerics.SpanFeatureBounds (atomOwner ⟨5815,by decide⟩) (atomSpan ⟨5815,by decide⟩) (atomLeft ⟨5815,by decide⟩) (atomRight ⟨5815,by decide⟩) := by
  have hs : atomSpan ⟨5815,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5815,by decide⟩ = (⟨259,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5815,by decide⟩ = (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5815_0_0j0
  · exact n5815_0_0j1
  · exact n5815_0_0j2
  · exact n5815_0_0j3
  · exact n5815_0_0j4
  · exact n5815_0_0j5
  · exact n5815_0_0j6
  · exact n5815_0_0j7
  · exact n5815_0_0j8
  · exact n5815_0_0j9
  · exact n5815_0_0j10
private theorem n5816_0_0j0 : SpanFeatureComponent (atomOwner ⟨5816,by decide⟩) 129 (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) (⟨146658263,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5816_0_0v (by simp) n5816_0_0t0
private theorem n5816_0_0j1 : SpanFeatureComponent (atomOwner ⟨5816,by decide⟩) 129 (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) (⟨146658263,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5816_0_0v (by simp) n5816_0_0t1
private theorem n5816_0_0j2 : SpanFeatureComponent (atomOwner ⟨5816,by decide⟩) 129 (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) (⟨146658263,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5816_0_0v (by simp) n5816_0_0t2
private theorem n5816_0_0j3 : SpanFeatureComponent (atomOwner ⟨5816,by decide⟩) 129 (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) (⟨146658263,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5816_0_0v (by simp) n5816_0_0t3
private theorem n5816_0_0j5 : SpanFeatureComponent (atomOwner ⟨5816,by decide⟩) 129 (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) (⟨146658263,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5816_0_0v (by simp) n5816_0_0t5
private theorem n5816_0_0j6 : SpanFeatureComponent (atomOwner ⟨5816,by decide⟩) 129 (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) (⟨146658263,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5816_0_0v (fun _ => activeSpan129) n5816_0_0t6
private theorem n5816_0_0j7 : SpanFeatureComponent (atomOwner ⟨5816,by decide⟩) 129 (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) (⟨146658263,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5816_0_0v (by simp) n5816_0_0t7
private theorem n5816_0_0j8 : SpanFeatureComponent (atomOwner ⟨5816,by decide⟩) 129 (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) (⟨146658263,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5816_0_0v (by simp) n5816_0_0t8
private theorem n5816_0_0j9 : SpanFeatureComponent (atomOwner ⟨5816,by decide⟩) 129 (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) (⟨146658263,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5816_0_0v (by simp) n5816_0_0t9
private theorem n5816_0_0j4 : SpanFeatureComponent (atomOwner ⟨5816,by decide⟩) 129 (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) (⟨146658263,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5816_valid endpointValue5817_valid endpointPass5816_4
private theorem n5816_0_0j10 : SpanFeatureComponent (atomOwner ⟨5816,by decide⟩) 129 (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) (⟨146658263,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5816_valid endpointValue5817_valid endpointPass5816_10
theorem atomReplay5816 : Numerics.SpanFeatureBounds (atomOwner ⟨5816,by decide⟩) (atomSpan ⟨5816,by decide⟩) (atomLeft ⟨5816,by decide⟩) (atomRight ⟨5816,by decide⟩) := by
  have hs : atomSpan ⟨5816,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5816,by decide⟩ = (⟨29331210239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5816,by decide⟩ = (⟨146658263,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5816_0_0j0
  · exact n5816_0_0j1
  · exact n5816_0_0j2
  · exact n5816_0_0j3
  · exact n5816_0_0j4
  · exact n5816_0_0j5
  · exact n5816_0_0j6
  · exact n5816_0_0j7
  · exact n5816_0_0j8
  · exact n5816_0_0j9
  · exact n5816_0_0j10
private theorem n5817_0_0j0 : SpanFeatureComponent (atomOwner ⟨5817,by decide⟩) 129 (⟨146658263,226492416,by decide,by decide⟩ : ℚ) (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5817_0_0v (by simp) n5817_0_0t0
private theorem n5817_0_0j1 : SpanFeatureComponent (atomOwner ⟨5817,by decide⟩) 129 (⟨146658263,226492416,by decide,by decide⟩ : ℚ) (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5817_0_0v (by simp) n5817_0_0t1
private theorem n5817_0_0j2 : SpanFeatureComponent (atomOwner ⟨5817,by decide⟩) 129 (⟨146658263,226492416,by decide,by decide⟩ : ℚ) (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5817_0_0v (by simp) n5817_0_0t2
private theorem n5817_0_0j3 : SpanFeatureComponent (atomOwner ⟨5817,by decide⟩) 129 (⟨146658263,226492416,by decide,by decide⟩ : ℚ) (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5817_0_0v (by simp) n5817_0_0t3
private theorem n5817_0_0j5 : SpanFeatureComponent (atomOwner ⟨5817,by decide⟩) 129 (⟨146658263,226492416,by decide,by decide⟩ : ℚ) (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5817_0_0v (by simp) n5817_0_0t5
private theorem n5817_0_0j6 : SpanFeatureComponent (atomOwner ⟨5817,by decide⟩) 129 (⟨146658263,226492416,by decide,by decide⟩ : ℚ) (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5817_0_0v (fun _ => activeSpan129) n5817_0_0t6
private theorem n5817_0_0j7 : SpanFeatureComponent (atomOwner ⟨5817,by decide⟩) 129 (⟨146658263,226492416,by decide,by decide⟩ : ℚ) (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5817_0_0v (by simp) n5817_0_0t7
private theorem n5817_0_0j8 : SpanFeatureComponent (atomOwner ⟨5817,by decide⟩) 129 (⟨146658263,226492416,by decide,by decide⟩ : ℚ) (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5817_0_0v (by simp) n5817_0_0t8
private theorem n5817_0_0j9 : SpanFeatureComponent (atomOwner ⟨5817,by decide⟩) 129 (⟨146658263,226492416,by decide,by decide⟩ : ℚ) (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5817_0_0v (by simp) n5817_0_0t9
private theorem n5817_0_0j4 : SpanFeatureComponent (atomOwner ⟨5817,by decide⟩) 129 (⟨146658263,226492416,by decide,by decide⟩ : ℚ) (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5817_valid endpointValue5818_valid endpointPass5817_4
private theorem n5817_0_0j10 : SpanFeatureComponent (atomOwner ⟨5817,by decide⟩) 129 (⟨146658263,226492416,by decide,by decide⟩ : ℚ) (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5817_valid endpointValue5818_valid endpointPass5817_10
theorem atomReplay5817 : Numerics.SpanFeatureBounds (atomOwner ⟨5817,by decide⟩) (atomSpan ⟨5817,by decide⟩) (atomLeft ⟨5817,by decide⟩) (atomRight ⟨5817,by decide⟩) := by
  have hs : atomSpan ⟨5817,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5817,by decide⟩ = (⟨146658263,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5817,by decide⟩ = (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5817_0_0j0
  · exact n5817_0_0j1
  · exact n5817_0_0j2
  · exact n5817_0_0j3
  · exact n5817_0_0j4
  · exact n5817_0_0j5
  · exact n5817_0_0j6
  · exact n5817_0_0j7
  · exact n5817_0_0j8
  · exact n5817_0_0j9
  · exact n5817_0_0j10
private theorem n5818_0_0j0 : SpanFeatureComponent (atomOwner ⟨5818,by decide⟩) 129 (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) (⟨91664179,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5818_0_0v (by simp) n5818_0_0t0
private theorem n5818_0_0j1 : SpanFeatureComponent (atomOwner ⟨5818,by decide⟩) 129 (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) (⟨91664179,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5818_0_0v (by simp) n5818_0_0t1
private theorem n5818_0_0j2 : SpanFeatureComponent (atomOwner ⟨5818,by decide⟩) 129 (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) (⟨91664179,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5818_0_0v (by simp) n5818_0_0t2
private theorem n5818_0_0j3 : SpanFeatureComponent (atomOwner ⟨5818,by decide⟩) 129 (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) (⟨91664179,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5818_0_0v (by simp) n5818_0_0t3
private theorem n5818_0_0j5 : SpanFeatureComponent (atomOwner ⟨5818,by decide⟩) 129 (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) (⟨91664179,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5818_0_0v (by simp) n5818_0_0t5
private theorem n5818_0_0j6 : SpanFeatureComponent (atomOwner ⟨5818,by decide⟩) 129 (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) (⟨91664179,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5818_0_0v (fun _ => activeSpan129) n5818_0_0t6
private theorem n5818_0_0j7 : SpanFeatureComponent (atomOwner ⟨5818,by decide⟩) 129 (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) (⟨91664179,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5818_0_0v (by simp) n5818_0_0t7
private theorem n5818_0_0j8 : SpanFeatureComponent (atomOwner ⟨5818,by decide⟩) 129 (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) (⟨91664179,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5818_0_0v (by simp) n5818_0_0t8
private theorem n5818_0_0j9 : SpanFeatureComponent (atomOwner ⟨5818,by decide⟩) 129 (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) (⟨91664179,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5818_0_0v (by simp) n5818_0_0t9
private theorem n5818_0_0j4 : SpanFeatureComponent (atomOwner ⟨5818,by decide⟩) 129 (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) (⟨91664179,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5818_valid endpointValue5819_valid endpointPass5818_4
private theorem n5818_0_0j10 : SpanFeatureComponent (atomOwner ⟨5818,by decide⟩) 129 (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) (⟨91664179,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5818_valid endpointValue5819_valid endpointPass5818_10
theorem atomReplay5818 : Numerics.SpanFeatureBounds (atomOwner ⟨5818,by decide⟩) (atomSpan ⟨5818,by decide⟩) (atomLeft ⟨5818,by decide⟩) (atomRight ⟨5818,by decide⟩) := by
  have hs : atomSpan ⟨5818,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5818,by decide⟩ = (⟨1086373887,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5818,by decide⟩ = (⟨91664179,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5818_0_0j0
  · exact n5818_0_0j1
  · exact n5818_0_0j2
  · exact n5818_0_0j3
  · exact n5818_0_0j4
  · exact n5818_0_0j5
  · exact n5818_0_0j6
  · exact n5818_0_0j7
  · exact n5818_0_0j8
  · exact n5818_0_0j9
  · exact n5818_0_0j10
private theorem n5819_0_0j0 : SpanFeatureComponent (atomOwner ⟨5819,by decide⟩) 129 (⟨91664179,141557760,by decide,by decide⟩ : ℚ) (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5819_0_0v (by simp) n5819_0_0t0
private theorem n5819_0_0j1 : SpanFeatureComponent (atomOwner ⟨5819,by decide⟩) 129 (⟨91664179,141557760,by decide,by decide⟩ : ℚ) (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5819_0_0v (by simp) n5819_0_0t1
private theorem n5819_0_0j2 : SpanFeatureComponent (atomOwner ⟨5819,by decide⟩) 129 (⟨91664179,141557760,by decide,by decide⟩ : ℚ) (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5819_0_0v (by simp) n5819_0_0t2
private theorem n5819_0_0j3 : SpanFeatureComponent (atomOwner ⟨5819,by decide⟩) 129 (⟨91664179,141557760,by decide,by decide⟩ : ℚ) (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5819_0_0v (by simp) n5819_0_0t3
private theorem n5819_0_0j5 : SpanFeatureComponent (atomOwner ⟨5819,by decide⟩) 129 (⟨91664179,141557760,by decide,by decide⟩ : ℚ) (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5819_0_0v (by simp) n5819_0_0t5
private theorem n5819_0_0j6 : SpanFeatureComponent (atomOwner ⟨5819,by decide⟩) 129 (⟨91664179,141557760,by decide,by decide⟩ : ℚ) (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5819_0_0v (fun _ => activeSpan129) n5819_0_0t6
private theorem n5819_0_0j7 : SpanFeatureComponent (atomOwner ⟨5819,by decide⟩) 129 (⟨91664179,141557760,by decide,by decide⟩ : ℚ) (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5819_0_0v (by simp) n5819_0_0t7
private theorem n5819_0_0j8 : SpanFeatureComponent (atomOwner ⟨5819,by decide⟩) 129 (⟨91664179,141557760,by decide,by decide⟩ : ℚ) (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5819_0_0v (by simp) n5819_0_0t8
private theorem n5819_0_0j9 : SpanFeatureComponent (atomOwner ⟨5819,by decide⟩) 129 (⟨91664179,141557760,by decide,by decide⟩ : ℚ) (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5819_0_0v (by simp) n5819_0_0t9
private theorem n5819_0_0j4 : SpanFeatureComponent (atomOwner ⟨5819,by decide⟩) 129 (⟨91664179,141557760,by decide,by decide⟩ : ℚ) (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5819_valid endpointValue5820_valid endpointPass5819_4
private theorem n5819_0_0j10 : SpanFeatureComponent (atomOwner ⟨5819,by decide⟩) 129 (⟨91664179,141557760,by decide,by decide⟩ : ℚ) (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5819_valid endpointValue5820_valid endpointPass5819_10
theorem atomReplay5819 : Numerics.SpanFeatureBounds (atomOwner ⟨5819,by decide⟩) (atomSpan ⟨5819,by decide⟩) (atomLeft ⟨5819,by decide⟩) (atomRight ⟨5819,by decide⟩) := by
  have hs : atomSpan ⟨5819,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5819,by decide⟩ = (⟨91664179,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5819,by decide⟩ = (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5819_0_0j0
  · exact n5819_0_0j1
  · exact n5819_0_0j2
  · exact n5819_0_0j3
  · exact n5819_0_0j4
  · exact n5819_0_0j5
  · exact n5819_0_0j6
  · exact n5819_0_0j7
  · exact n5819_0_0j8
  · exact n5819_0_0j9
  · exact n5819_0_0j10
private theorem n5820_0_0j0 : SpanFeatureComponent (atomOwner ⟨5820,by decide⟩) 129 (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) (⟨135802879,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5820_0_0v (by simp) n5820_0_0t0
private theorem n5820_0_0j1 : SpanFeatureComponent (atomOwner ⟨5820,by decide⟩) 129 (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) (⟨135802879,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5820_0_0v (by simp) n5820_0_0t1
private theorem n5820_0_0j2 : SpanFeatureComponent (atomOwner ⟨5820,by decide⟩) 129 (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) (⟨135802879,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5820_0_0v (by simp) n5820_0_0t2
private theorem n5820_0_0j3 : SpanFeatureComponent (atomOwner ⟨5820,by decide⟩) 129 (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) (⟨135802879,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5820_0_0v (by simp) n5820_0_0t3
private theorem n5820_0_0j5 : SpanFeatureComponent (atomOwner ⟨5820,by decide⟩) 129 (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) (⟨135802879,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5820_0_0v (by simp) n5820_0_0t5
private theorem n5820_0_0j6 : SpanFeatureComponent (atomOwner ⟨5820,by decide⟩) 129 (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) (⟨135802879,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5820_0_0v (fun _ => activeSpan129) n5820_0_0t6
private theorem n5820_0_0j7 : SpanFeatureComponent (atomOwner ⟨5820,by decide⟩) 129 (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) (⟨135802879,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5820_0_0v (by simp) n5820_0_0t7
private theorem n5820_0_0j8 : SpanFeatureComponent (atomOwner ⟨5820,by decide⟩) 129 (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) (⟨135802879,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5820_0_0v (by simp) n5820_0_0t8
private theorem n5820_0_0j9 : SpanFeatureComponent (atomOwner ⟨5820,by decide⟩) 129 (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) (⟨135802879,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5820_0_0v (by simp) n5820_0_0t9
private theorem n5820_0_0j4 : SpanFeatureComponent (atomOwner ⟨5820,by decide⟩) 129 (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) (⟨135802879,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5820_valid endpointValue5821_valid endpointPass5820_4
private theorem n5820_0_0j10 : SpanFeatureComponent (atomOwner ⟨5820,by decide⟩) 129 (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) (⟨135802879,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5820_valid endpointValue5821_valid endpointPass5820_10
theorem atomReplay5820 : Numerics.SpanFeatureBounds (atomOwner ⟨5820,by decide⟩) (atomSpan ⟨5820,by decide⟩) (atomLeft ⟨5820,by decide⟩) (atomRight ⟨5820,by decide⟩) := by
  have hs : atomSpan ⟨5820,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5820,by decide⟩ = (⟨29332979587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5820,by decide⟩ = (⟨135802879,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5820_0_0j0
  · exact n5820_0_0j1
  · exact n5820_0_0j2
  · exact n5820_0_0j3
  · exact n5820_0_0j4
  · exact n5820_0_0j5
  · exact n5820_0_0j6
  · exact n5820_0_0j7
  · exact n5820_0_0j8
  · exact n5820_0_0j9
  · exact n5820_0_0j10
private theorem n5821_0_0j0 : SpanFeatureComponent (atomOwner ⟨5821,by decide⟩) 129 (⟨135802879,209715200,by decide,by decide⟩ : ℚ) (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5821_0_0v (by simp) n5821_0_0t0
private theorem n5821_0_0j1 : SpanFeatureComponent (atomOwner ⟨5821,by decide⟩) 129 (⟨135802879,209715200,by decide,by decide⟩ : ℚ) (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5821_0_0v (by simp) n5821_0_0t1
private theorem n5821_0_0j2 : SpanFeatureComponent (atomOwner ⟨5821,by decide⟩) 129 (⟨135802879,209715200,by decide,by decide⟩ : ℚ) (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5821_0_0v (by simp) n5821_0_0t2
private theorem n5821_0_0j3 : SpanFeatureComponent (atomOwner ⟨5821,by decide⟩) 129 (⟨135802879,209715200,by decide,by decide⟩ : ℚ) (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5821_0_0v (by simp) n5821_0_0t3
private theorem n5821_0_0j5 : SpanFeatureComponent (atomOwner ⟨5821,by decide⟩) 129 (⟨135802879,209715200,by decide,by decide⟩ : ℚ) (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5821_0_0v (by simp) n5821_0_0t5
private theorem n5821_0_0j6 : SpanFeatureComponent (atomOwner ⟨5821,by decide⟩) 129 (⟨135802879,209715200,by decide,by decide⟩ : ℚ) (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5821_0_0v (fun _ => activeSpan129) n5821_0_0t6
private theorem n5821_0_0j7 : SpanFeatureComponent (atomOwner ⟨5821,by decide⟩) 129 (⟨135802879,209715200,by decide,by decide⟩ : ℚ) (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5821_0_0v (by simp) n5821_0_0t7
private theorem n5821_0_0j8 : SpanFeatureComponent (atomOwner ⟨5821,by decide⟩) 129 (⟨135802879,209715200,by decide,by decide⟩ : ℚ) (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5821_0_0v (by simp) n5821_0_0t8
private theorem n5821_0_0j9 : SpanFeatureComponent (atomOwner ⟨5821,by decide⟩) 129 (⟨135802879,209715200,by decide,by decide⟩ : ℚ) (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5821_0_0v (by simp) n5821_0_0t9
private theorem n5821_0_0j4 : SpanFeatureComponent (atomOwner ⟨5821,by decide⟩) 129 (⟨135802879,209715200,by decide,by decide⟩ : ℚ) (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5821_valid endpointValue5822_valid endpointPass5821_4
private theorem n5821_0_0j10 : SpanFeatureComponent (atomOwner ⟨5821,by decide⟩) 129 (⟨135802879,209715200,by decide,by decide⟩ : ℚ) (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5821_valid endpointValue5822_valid endpointPass5821_10
theorem atomReplay5821 : Numerics.SpanFeatureBounds (atomOwner ⟨5821,by decide⟩) (atomSpan ⟨5821,by decide⟩) (atomLeft ⟨5821,by decide⟩) (atomRight ⟨5821,by decide⟩) := by
  have hs : atomSpan ⟨5821,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5821,by decide⟩ = (⟨135802879,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5821,by decide⟩ = (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5821_0_0j0
  · exact n5821_0_0j1
  · exact n5821_0_0j2
  · exact n5821_0_0j3
  · exact n5821_0_0j4
  · exact n5821_0_0j5
  · exact n5821_0_0j6
  · exact n5821_0_0j7
  · exact n5821_0_0j8
  · exact n5821_0_0j9
  · exact n5821_0_0j10
private theorem n5822_0_0j0 : SpanFeatureComponent (atomOwner ⟨5822,by decide⟩) 129 (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) (⟨57293567,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5822_0_0v (by simp) n5822_0_0t0
private theorem n5822_0_0j1 : SpanFeatureComponent (atomOwner ⟨5822,by decide⟩) 129 (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) (⟨57293567,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5822_0_0v (by simp) n5822_0_0t1
private theorem n5822_0_0j2 : SpanFeatureComponent (atomOwner ⟨5822,by decide⟩) 129 (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) (⟨57293567,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5822_0_0v (by simp) n5822_0_0t2
private theorem n5822_0_0j3 : SpanFeatureComponent (atomOwner ⟨5822,by decide⟩) 129 (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) (⟨57293567,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5822_0_0v (by simp) n5822_0_0t3
private theorem n5822_0_0j5 : SpanFeatureComponent (atomOwner ⟨5822,by decide⟩) 129 (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) (⟨57293567,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5822_0_0v (by simp) n5822_0_0t5
private theorem n5822_0_0j6 : SpanFeatureComponent (atomOwner ⟨5822,by decide⟩) 129 (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) (⟨57293567,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5822_0_0v (fun _ => activeSpan129) n5822_0_0t6
private theorem n5822_0_0j7 : SpanFeatureComponent (atomOwner ⟨5822,by decide⟩) 129 (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) (⟨57293567,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5822_0_0v (by simp) n5822_0_0t7
private theorem n5822_0_0j8 : SpanFeatureComponent (atomOwner ⟨5822,by decide⟩) 129 (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) (⟨57293567,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5822_0_0v (by simp) n5822_0_0t8
private theorem n5822_0_0j9 : SpanFeatureComponent (atomOwner ⟨5822,by decide⟩) 129 (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) (⟨57293567,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5822_0_0v (by simp) n5822_0_0t9
private theorem n5822_0_0j4 : SpanFeatureComponent (atomOwner ⟨5822,by decide⟩) 129 (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) (⟨57293567,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5822_valid endpointValue5823_valid endpointPass5822_4
private theorem n5822_0_0j10 : SpanFeatureComponent (atomOwner ⟨5822,by decide⟩) 129 (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) (⟨57293567,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5822_valid endpointValue5823_valid endpointPass5822_10
theorem atomReplay5822 : Numerics.SpanFeatureBounds (atomOwner ⟨5822,by decide⟩) (atomSpan ⟨5822,by decide⟩) (atomLeft ⟨5822,by decide⟩) (atomRight ⟨5822,by decide⟩) := by
  have hs : atomSpan ⟨5822,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5822,by decide⟩ = (⟨5866772821,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5822,by decide⟩ = (⟨57293567,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5822_0_0j0
  · exact n5822_0_0j1
  · exact n5822_0_0j2
  · exact n5822_0_0j3
  · exact n5822_0_0j4
  · exact n5822_0_0j5
  · exact n5822_0_0j6
  · exact n5822_0_0j7
  · exact n5822_0_0j8
  · exact n5822_0_0j9
  · exact n5822_0_0j10
private theorem n5823_0_0j0 : SpanFeatureComponent (atomOwner ⟨5823,by decide⟩) 129 (⟨57293567,88473600,by decide,by decide⟩ : ℚ) (⟨217294433,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5823_0_0v (by simp) n5823_0_0t0
private theorem n5823_0_0j1 : SpanFeatureComponent (atomOwner ⟨5823,by decide⟩) 129 (⟨57293567,88473600,by decide,by decide⟩ : ℚ) (⟨217294433,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5823_0_0v (by simp) n5823_0_0t1
private theorem n5823_0_0j2 : SpanFeatureComponent (atomOwner ⟨5823,by decide⟩) 129 (⟨57293567,88473600,by decide,by decide⟩ : ℚ) (⟨217294433,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5823_0_0v (by simp) n5823_0_0t2
private theorem n5823_0_0j3 : SpanFeatureComponent (atomOwner ⟨5823,by decide⟩) 129 (⟨57293567,88473600,by decide,by decide⟩ : ℚ) (⟨217294433,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5823_0_0v (by simp) n5823_0_0t3
private theorem n5823_0_0j5 : SpanFeatureComponent (atomOwner ⟨5823,by decide⟩) 129 (⟨57293567,88473600,by decide,by decide⟩ : ℚ) (⟨217294433,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5823_0_0v (by simp) n5823_0_0t5
private theorem n5823_0_0j6 : SpanFeatureComponent (atomOwner ⟨5823,by decide⟩) 129 (⟨57293567,88473600,by decide,by decide⟩ : ℚ) (⟨217294433,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5823_0_0v (fun _ => activeSpan129) n5823_0_0t6
private theorem n5823_0_0j7 : SpanFeatureComponent (atomOwner ⟨5823,by decide⟩) 129 (⟨57293567,88473600,by decide,by decide⟩ : ℚ) (⟨217294433,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5823_0_0v (by simp) n5823_0_0t7
private theorem n5823_0_0j8 : SpanFeatureComponent (atomOwner ⟨5823,by decide⟩) 129 (⟨57293567,88473600,by decide,by decide⟩ : ℚ) (⟨217294433,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5823_0_0v (by simp) n5823_0_0t8
private theorem n5823_0_0j9 : SpanFeatureComponent (atomOwner ⟨5823,by decide⟩) 129 (⟨57293567,88473600,by decide,by decide⟩ : ℚ) (⟨217294433,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5823_0_0v (by simp) n5823_0_0t9
private theorem n5823_0_0j4 : SpanFeatureComponent (atomOwner ⟨5823,by decide⟩) 129 (⟨57293567,88473600,by decide,by decide⟩ : ℚ) (⟨217294433,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5823_valid endpointValue5824_valid endpointPass5823_4
private theorem n5823_0_0j10 : SpanFeatureComponent (atomOwner ⟨5823,by decide⟩) 129 (⟨57293567,88473600,by decide,by decide⟩ : ℚ) (⟨217294433,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5823_valid endpointValue5824_valid endpointPass5823_10
theorem atomReplay5823 : Numerics.SpanFeatureBounds (atomOwner ⟨5823,by decide⟩) (atomSpan ⟨5823,by decide⟩) (atomLeft ⟨5823,by decide⟩) (atomRight ⟨5823,by decide⟩) := by
  have hs : atomSpan ⟨5823,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5823,by decide⟩ = (⟨57293567,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5823,by decide⟩ = (⟨217294433,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5823_0_0j0
  · exact n5823_0_0j1
  · exact n5823_0_0j2
  · exact n5823_0_0j3
  · exact n5823_0_0j4
  · exact n5823_0_0j5
  · exact n5823_0_0j6
  · exact n5823_0_0j7
  · exact n5823_0_0j8
  · exact n5823_0_0j9
  · exact n5823_0_0j10

theorem replayPart181 : CoversIndices AtomReplayed 5792 5824 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5792 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5792
  · intro h
    exact atomReplay5793
  · intro h
    exact atomReplay5794
  · intro h
    exact atomReplay5795
  · intro h
    exact atomReplay5796
  · intro h
    exact atomReplay5797
  · intro h
    exact atomReplay5798
  · intro h
    exact atomReplay5799
  · intro h
    exact atomReplay5800
  · intro h
    exact atomReplay5801
  · intro h
    exact atomReplay5802
  · intro h
    exact atomReplay5803
  · intro h
    exact atomReplay5804
  · intro h
    exact atomReplay5805
  · intro h
    exact atomReplay5806
  · intro h
    exact atomReplay5807
  · intro h
    exact atomReplay5808
  · intro h
    exact atomReplay5809
  · intro h
    exact atomReplay5810
  · intro h
    exact atomReplay5811
  · intro h
    exact atomReplay5812
  · intro h
    exact atomReplay5813
  · intro h
    exact atomReplay5814
  · intro h
    exact atomReplay5815
  · intro h
    exact atomReplay5816
  · intro h
    exact atomReplay5817
  · intro h
    exact atomReplay5818
  · intro h
    exact atomReplay5819
  · intro h
    exact atomReplay5820
  · intro h
    exact atomReplay5821
  · intro h
    exact atomReplay5822
  · intro h
    exact atomReplay5823
end Frankl.CertificateFeature
