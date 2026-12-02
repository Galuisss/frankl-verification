import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part180
import Frankl.CertificateFeatureReplay.Part178
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5760_0_0j0 : SpanFeatureComponent (atomOwner ⟨5760,by decide⟩) 129 (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) (⟨135680729,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5760_0_0v (by simp) n5760_0_0t0
private theorem n5760_0_0j1 : SpanFeatureComponent (atomOwner ⟨5760,by decide⟩) 129 (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) (⟨135680729,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5760_0_0v (by simp) n5760_0_0t1
private theorem n5760_0_0j2 : SpanFeatureComponent (atomOwner ⟨5760,by decide⟩) 129 (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) (⟨135680729,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5760_0_0v (by simp) n5760_0_0t2
private theorem n5760_0_0j3 : SpanFeatureComponent (atomOwner ⟨5760,by decide⟩) 129 (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) (⟨135680729,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5760_0_0v (by simp) n5760_0_0t3
private theorem n5760_0_0j5 : SpanFeatureComponent (atomOwner ⟨5760,by decide⟩) 129 (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) (⟨135680729,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5760_0_0v (by simp) n5760_0_0t5
private theorem n5760_0_0j6 : SpanFeatureComponent (atomOwner ⟨5760,by decide⟩) 129 (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) (⟨135680729,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5760_0_0v (fun _ => activeSpan129) n5760_0_0t6
private theorem n5760_0_0j7 : SpanFeatureComponent (atomOwner ⟨5760,by decide⟩) 129 (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) (⟨135680729,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5760_0_0v (by simp) n5760_0_0t7
private theorem n5760_0_0j8 : SpanFeatureComponent (atomOwner ⟨5760,by decide⟩) 129 (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) (⟨135680729,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5760_0_0v (by simp) n5760_0_0t8
private theorem n5760_0_0j9 : SpanFeatureComponent (atomOwner ⟨5760,by decide⟩) 129 (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) (⟨135680729,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5760_0_0v (by simp) n5760_0_0t9
private theorem n5760_0_0j4 : SpanFeatureComponent (atomOwner ⟨5760,by decide⟩) 129 (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) (⟨135680729,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5760_valid endpointValue5761_valid endpointPass5760_4
private theorem n5760_0_0j10 : SpanFeatureComponent (atomOwner ⟨5760,by decide⟩) 129 (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) (⟨135680729,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5760_valid endpointValue5761_valid endpointPass5760_10
theorem atomReplay5760 : Numerics.SpanFeatureBounds (atomOwner ⟨5760,by decide⟩) (atomSpan ⟨5760,by decide⟩) (atomLeft ⟨5760,by decide⟩) (atomRight ⟨5760,by decide⟩) := by
  have hs : atomSpan ⟨5760,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5760,by decide⟩ = (⟨29306604007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5760,by decide⟩ = (⟨135680729,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5760_0_0j0
  · exact n5760_0_0j1
  · exact n5760_0_0j2
  · exact n5760_0_0j3
  · exact n5760_0_0j4
  · exact n5760_0_0j5
  · exact n5760_0_0j6
  · exact n5760_0_0j7
  · exact n5760_0_0j8
  · exact n5760_0_0j9
  · exact n5760_0_0j10
private theorem n5761_0_0j0 : SpanFeatureComponent (atomOwner ⟨5761,by decide⟩) 129 (⟨135680729,209715200,by decide,by decide⟩ : ℚ) (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5761_0_0v (by simp) n5761_0_0t0
private theorem n5761_0_0j1 : SpanFeatureComponent (atomOwner ⟨5761,by decide⟩) 129 (⟨135680729,209715200,by decide,by decide⟩ : ℚ) (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5761_0_0v (by simp) n5761_0_0t1
private theorem n5761_0_0j2 : SpanFeatureComponent (atomOwner ⟨5761,by decide⟩) 129 (⟨135680729,209715200,by decide,by decide⟩ : ℚ) (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5761_0_0v (by simp) n5761_0_0t2
private theorem n5761_0_0j3 : SpanFeatureComponent (atomOwner ⟨5761,by decide⟩) 129 (⟨135680729,209715200,by decide,by decide⟩ : ℚ) (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5761_0_0v (by simp) n5761_0_0t3
private theorem n5761_0_0j5 : SpanFeatureComponent (atomOwner ⟨5761,by decide⟩) 129 (⟨135680729,209715200,by decide,by decide⟩ : ℚ) (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5761_0_0v (by simp) n5761_0_0t5
private theorem n5761_0_0j6 : SpanFeatureComponent (atomOwner ⟨5761,by decide⟩) 129 (⟨135680729,209715200,by decide,by decide⟩ : ℚ) (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5761_0_0v (fun _ => activeSpan129) n5761_0_0t6
private theorem n5761_0_0j7 : SpanFeatureComponent (atomOwner ⟨5761,by decide⟩) 129 (⟨135680729,209715200,by decide,by decide⟩ : ℚ) (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5761_0_0v (by simp) n5761_0_0t7
private theorem n5761_0_0j8 : SpanFeatureComponent (atomOwner ⟨5761,by decide⟩) 129 (⟨135680729,209715200,by decide,by decide⟩ : ℚ) (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5761_0_0v (by simp) n5761_0_0t8
private theorem n5761_0_0j9 : SpanFeatureComponent (atomOwner ⟨5761,by decide⟩) 129 (⟨135680729,209715200,by decide,by decide⟩ : ℚ) (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5761_0_0v (by simp) n5761_0_0t9
private theorem n5761_0_0j4 : SpanFeatureComponent (atomOwner ⟨5761,by decide⟩) 129 (⟨135680729,209715200,by decide,by decide⟩ : ℚ) (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5761_valid endpointValue5762_valid endpointPass5761_4
private theorem n5761_0_0j10 : SpanFeatureComponent (atomOwner ⟨5761,by decide⟩) 129 (⟨135680729,209715200,by decide,by decide⟩ : ℚ) (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5761_valid endpointValue5762_valid endpointPass5761_10
theorem atomReplay5761 : Numerics.SpanFeatureBounds (atomOwner ⟨5761,by decide⟩) (atomSpan ⟨5761,by decide⟩) (atomLeft ⟨5761,by decide⟩) (atomRight ⟨5761,by decide⟩) := by
  have hs : atomSpan ⟨5761,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5761,by decide⟩ = (⟨135680729,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5761,by decide⟩ = (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5761_0_0j0
  · exact n5761_0_0j1
  · exact n5761_0_0j2
  · exact n5761_0_0j3
  · exact n5761_0_0j4
  · exact n5761_0_0j5
  · exact n5761_0_0j6
  · exact n5761_0_0j7
  · exact n5761_0_0j8
  · exact n5761_0_0j9
  · exact n5761_0_0j10
private theorem n5762_0_0j0 : SpanFeatureComponent (atomOwner ⟨5762,by decide⟩) 129 (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) (⟨457936021,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5762_0_0v (by simp) n5762_0_0t0
private theorem n5762_0_0j1 : SpanFeatureComponent (atomOwner ⟨5762,by decide⟩) 129 (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) (⟨457936021,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5762_0_0v (by simp) n5762_0_0t1
private theorem n5762_0_0j2 : SpanFeatureComponent (atomOwner ⟨5762,by decide⟩) 129 (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) (⟨457936021,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5762_0_0v (by simp) n5762_0_0t2
private theorem n5762_0_0j3 : SpanFeatureComponent (atomOwner ⟨5762,by decide⟩) 129 (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) (⟨457936021,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5762_0_0v (by simp) n5762_0_0t3
private theorem n5762_0_0j5 : SpanFeatureComponent (atomOwner ⟨5762,by decide⟩) 129 (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) (⟨457936021,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5762_0_0v (by simp) n5762_0_0t5
private theorem n5762_0_0j6 : SpanFeatureComponent (atomOwner ⟨5762,by decide⟩) 129 (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) (⟨457936021,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5762_0_0v (fun _ => activeSpan129) n5762_0_0t6
private theorem n5762_0_0j7 : SpanFeatureComponent (atomOwner ⟨5762,by decide⟩) 129 (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) (⟨457936021,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5762_0_0v (by simp) n5762_0_0t7
private theorem n5762_0_0j8 : SpanFeatureComponent (atomOwner ⟨5762,by decide⟩) 129 (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) (⟨457936021,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5762_0_0v (by simp) n5762_0_0t8
private theorem n5762_0_0j9 : SpanFeatureComponent (atomOwner ⟨5762,by decide⟩) 129 (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) (⟨457936021,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5762_0_0v (by simp) n5762_0_0t9
private theorem n5762_0_0j4 : SpanFeatureComponent (atomOwner ⟨5762,by decide⟩) 129 (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) (⟨457936021,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5762_valid endpointValue5763_valid endpointPass5762_4
private theorem n5762_0_0j10 : SpanFeatureComponent (atomOwner ⟨5762,by decide⟩) 129 (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) (⟨457936021,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5762_valid endpointValue5763_valid endpointPass5762_10
theorem atomReplay5762 : Numerics.SpanFeatureBounds (atomOwner ⟨5762,by decide⟩) (atomSpan ⟨5762,by decide⟩) (atomLeft ⟨5762,by decide⟩) (atomRight ⟨5762,by decide⟩) := by
  have hs : atomSpan ⟨5762,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5762,by decide⟩ = (⟨5861494249,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5762,by decide⟩ = (⟨457936021,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5762_0_0j0
  · exact n5762_0_0j1
  · exact n5762_0_0j2
  · exact n5762_0_0j3
  · exact n5762_0_0j4
  · exact n5762_0_0j5
  · exact n5762_0_0j6
  · exact n5762_0_0j7
  · exact n5762_0_0j8
  · exact n5762_0_0j9
  · exact n5762_0_0j10
private theorem n5763_0_0j0 : SpanFeatureComponent (atomOwner ⟨5763,by decide⟩) 129 (⟨457936021,707788800,by decide,by decide⟩ : ℚ) (⟨217098813,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5763_0_0v (by simp) n5763_0_0t0
private theorem n5763_0_0j1 : SpanFeatureComponent (atomOwner ⟨5763,by decide⟩) 129 (⟨457936021,707788800,by decide,by decide⟩ : ℚ) (⟨217098813,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5763_0_0v (by simp) n5763_0_0t1
private theorem n5763_0_0j2 : SpanFeatureComponent (atomOwner ⟨5763,by decide⟩) 129 (⟨457936021,707788800,by decide,by decide⟩ : ℚ) (⟨217098813,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5763_0_0v (by simp) n5763_0_0t2
private theorem n5763_0_0j3 : SpanFeatureComponent (atomOwner ⟨5763,by decide⟩) 129 (⟨457936021,707788800,by decide,by decide⟩ : ℚ) (⟨217098813,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5763_0_0v (by simp) n5763_0_0t3
private theorem n5763_0_0j5 : SpanFeatureComponent (atomOwner ⟨5763,by decide⟩) 129 (⟨457936021,707788800,by decide,by decide⟩ : ℚ) (⟨217098813,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5763_0_0v (by simp) n5763_0_0t5
private theorem n5763_0_0j6 : SpanFeatureComponent (atomOwner ⟨5763,by decide⟩) 129 (⟨457936021,707788800,by decide,by decide⟩ : ℚ) (⟨217098813,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5763_0_0v (fun _ => activeSpan129) n5763_0_0t6
private theorem n5763_0_0j7 : SpanFeatureComponent (atomOwner ⟨5763,by decide⟩) 129 (⟨457936021,707788800,by decide,by decide⟩ : ℚ) (⟨217098813,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5763_0_0v (by simp) n5763_0_0t7
private theorem n5763_0_0j8 : SpanFeatureComponent (atomOwner ⟨5763,by decide⟩) 129 (⟨457936021,707788800,by decide,by decide⟩ : ℚ) (⟨217098813,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5763_0_0v (by simp) n5763_0_0t8
private theorem n5763_0_0j9 : SpanFeatureComponent (atomOwner ⟨5763,by decide⟩) 129 (⟨457936021,707788800,by decide,by decide⟩ : ℚ) (⟨217098813,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5763_0_0v (by simp) n5763_0_0t9
private theorem n5763_0_0j4 : SpanFeatureComponent (atomOwner ⟨5763,by decide⟩) 129 (⟨457936021,707788800,by decide,by decide⟩ : ℚ) (⟨217098813,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5763_valid endpointValue5764_valid endpointPass5763_4
private theorem n5763_0_0j10 : SpanFeatureComponent (atomOwner ⟨5763,by decide⟩) 129 (⟨457936021,707788800,by decide,by decide⟩ : ℚ) (⟨217098813,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5763_valid endpointValue5764_valid endpointPass5763_10
theorem atomReplay5763 : Numerics.SpanFeatureBounds (atomOwner ⟨5763,by decide⟩) (atomSpan ⟨5763,by decide⟩) (atomLeft ⟨5763,by decide⟩) (atomRight ⟨5763,by decide⟩) := by
  have hs : atomSpan ⟨5763,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5763,by decide⟩ = (⟨457936021,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5763,by decide⟩ = (⟨217098813,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5763_0_0j0
  · exact n5763_0_0j1
  · exact n5763_0_0j2
  · exact n5763_0_0j3
  · exact n5763_0_0j4
  · exact n5763_0_0j5
  · exact n5763_0_0j6
  · exact n5763_0_0j7
  · exact n5763_0_0j8
  · exact n5763_0_0j9
  · exact n5763_0_0j10
private theorem n5764_0_0j0 : SpanFeatureComponent (atomOwner ⟨5764,by decide⟩) 129 (⟨217098813,335544320,by decide,by decide⟩ : ℚ) (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5764_0_0v (by simp) n5764_0_0t0
private theorem n5764_0_0j1 : SpanFeatureComponent (atomOwner ⟨5764,by decide⟩) 129 (⟨217098813,335544320,by decide,by decide⟩ : ℚ) (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5764_0_0v (by simp) n5764_0_0t1
private theorem n5764_0_0j2 : SpanFeatureComponent (atomOwner ⟨5764,by decide⟩) 129 (⟨217098813,335544320,by decide,by decide⟩ : ℚ) (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5764_0_0v (by simp) n5764_0_0t2
private theorem n5764_0_0j3 : SpanFeatureComponent (atomOwner ⟨5764,by decide⟩) 129 (⟨217098813,335544320,by decide,by decide⟩ : ℚ) (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5764_0_0v (by simp) n5764_0_0t3
private theorem n5764_0_0j5 : SpanFeatureComponent (atomOwner ⟨5764,by decide⟩) 129 (⟨217098813,335544320,by decide,by decide⟩ : ℚ) (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5764_0_0v (by simp) n5764_0_0t5
private theorem n5764_0_0j6 : SpanFeatureComponent (atomOwner ⟨5764,by decide⟩) 129 (⟨217098813,335544320,by decide,by decide⟩ : ℚ) (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5764_0_0v (fun _ => activeSpan129) n5764_0_0t6
private theorem n5764_0_0j7 : SpanFeatureComponent (atomOwner ⟨5764,by decide⟩) 129 (⟨217098813,335544320,by decide,by decide⟩ : ℚ) (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5764_0_0v (by simp) n5764_0_0t7
private theorem n5764_0_0j8 : SpanFeatureComponent (atomOwner ⟨5764,by decide⟩) 129 (⟨217098813,335544320,by decide,by decide⟩ : ℚ) (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5764_0_0v (by simp) n5764_0_0t8
private theorem n5764_0_0j9 : SpanFeatureComponent (atomOwner ⟨5764,by decide⟩) 129 (⟨217098813,335544320,by decide,by decide⟩ : ℚ) (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5764_0_0v (by simp) n5764_0_0t9
private theorem n5764_0_0j4 : SpanFeatureComponent (atomOwner ⟨5764,by decide⟩) 129 (⟨217098813,335544320,by decide,by decide⟩ : ℚ) (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5764_valid endpointValue5765_valid endpointPass5764_4
private theorem n5764_0_0j10 : SpanFeatureComponent (atomOwner ⟨5764,by decide⟩) 129 (⟨217098813,335544320,by decide,by decide⟩ : ℚ) (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5764_valid endpointValue5765_valid endpointPass5764_10
theorem atomReplay5764 : Numerics.SpanFeatureBounds (atomOwner ⟨5764,by decide⟩) (atomSpan ⟨5764,by decide⟩) (atomLeft ⟨5764,by decide⟩) (atomRight ⟨5764,by decide⟩) := by
  have hs : atomSpan ⟨5764,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5764,by decide⟩ = (⟨217098813,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5764,by decide⟩ = (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5764_0_0j0
  · exact n5764_0_0j1
  · exact n5764_0_0j2
  · exact n5764_0_0j3
  · exact n5764_0_0j4
  · exact n5764_0_0j5
  · exact n5764_0_0j6
  · exact n5764_0_0j7
  · exact n5764_0_0j8
  · exact n5764_0_0j9
  · exact n5764_0_0j10
private theorem n5765_0_0j0 : SpanFeatureComponent (atomOwner ⟨5765,by decide⟩) 129 (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5765_0_0v (by simp) n5765_0_0t0
private theorem n5765_0_0j1 : SpanFeatureComponent (atomOwner ⟨5765,by decide⟩) 129 (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5765_0_0v (by simp) n5765_0_0t1
private theorem n5765_0_0j2 : SpanFeatureComponent (atomOwner ⟨5765,by decide⟩) 129 (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5765_0_0v (by simp) n5765_0_0t2
private theorem n5765_0_0j3 : SpanFeatureComponent (atomOwner ⟨5765,by decide⟩) 129 (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5765_0_0v (by simp) n5765_0_0t3
private theorem n5765_0_0j5 : SpanFeatureComponent (atomOwner ⟨5765,by decide⟩) 129 (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5765_0_0v (by simp) n5765_0_0t5
private theorem n5765_0_0j6 : SpanFeatureComponent (atomOwner ⟨5765,by decide⟩) 129 (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5765_0_0v (fun _ => activeSpan129) n5765_0_0t6
private theorem n5765_0_0j7 : SpanFeatureComponent (atomOwner ⟨5765,by decide⟩) 129 (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5765_0_0v (by simp) n5765_0_0t7
private theorem n5765_0_0j8 : SpanFeatureComponent (atomOwner ⟨5765,by decide⟩) 129 (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5765_0_0v (by simp) n5765_0_0t8
private theorem n5765_0_0j9 : SpanFeatureComponent (atomOwner ⟨5765,by decide⟩) 129 (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5765_0_0v (by simp) n5765_0_0t9
private theorem n5765_0_0j4 : SpanFeatureComponent (atomOwner ⟨5765,by decide⟩) 129 (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5765_valid endpointValue5766_valid endpointPass5765_4
private theorem n5765_0_0j10 : SpanFeatureComponent (atomOwner ⟨5765,by decide⟩) 129 (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5765_valid endpointValue5766_valid endpointPass5765_10
theorem atomReplay5765 : Numerics.SpanFeatureBounds (atomOwner ⟨5765,by decide⟩) (atomSpan ⟨5765,by decide⟩) (atomLeft ⟨5765,by decide⟩) (atomRight ⟨5765,by decide⟩) := by
  have hs : atomSpan ⟨5765,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5765,by decide⟩ = (⟨3663596809,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5765,by decide⟩ = (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5765_0_0j0
  · exact n5765_0_0j1
  · exact n5765_0_0j2
  · exact n5765_0_0j3
  · exact n5765_0_0j4
  · exact n5765_0_0j5
  · exact n5765_0_0j6
  · exact n5765_0_0j7
  · exact n5765_0_0j8
  · exact n5765_0_0j9
  · exact n5765_0_0j10
private theorem n5766_0_0j0 : SpanFeatureComponent (atomOwner ⟨5766,by decide⟩) 129 (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) (⟨10601,16384,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5766_0_0v (by simp) n5766_0_0t0
private theorem n5766_0_0j1 : SpanFeatureComponent (atomOwner ⟨5766,by decide⟩) 129 (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) (⟨10601,16384,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5766_0_0v (by simp) n5766_0_0t1
private theorem n5766_0_0j2 : SpanFeatureComponent (atomOwner ⟨5766,by decide⟩) 129 (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) (⟨10601,16384,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5766_0_0v (by simp) n5766_0_0t2
private theorem n5766_0_0j3 : SpanFeatureComponent (atomOwner ⟨5766,by decide⟩) 129 (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) (⟨10601,16384,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5766_0_0v (by simp) n5766_0_0t3
private theorem n5766_0_0j5 : SpanFeatureComponent (atomOwner ⟨5766,by decide⟩) 129 (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) (⟨10601,16384,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5766_0_0v (by simp) n5766_0_0t5
private theorem n5766_0_0j6 : SpanFeatureComponent (atomOwner ⟨5766,by decide⟩) 129 (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) (⟨10601,16384,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5766_0_0v (fun _ => activeSpan129) n5766_0_0t6
private theorem n5766_0_0j7 : SpanFeatureComponent (atomOwner ⟨5766,by decide⟩) 129 (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) (⟨10601,16384,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5766_0_0v (by simp) n5766_0_0t7
private theorem n5766_0_0j8 : SpanFeatureComponent (atomOwner ⟨5766,by decide⟩) 129 (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) (⟨10601,16384,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5766_0_0v (by simp) n5766_0_0t8
private theorem n5766_0_0j9 : SpanFeatureComponent (atomOwner ⟨5766,by decide⟩) 129 (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) (⟨10601,16384,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5766_0_0v (by simp) n5766_0_0t9
private theorem n5766_0_0j4 : SpanFeatureComponent (atomOwner ⟨5766,by decide⟩) 129 (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) (⟨10601,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5766_valid endpointValue5767_valid endpointPass5766_4
private theorem n5766_0_0j10 : SpanFeatureComponent (atomOwner ⟨5766,by decide⟩) 129 (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) (⟨10601,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5766_valid endpointValue5767_valid endpointPass5766_10
theorem atomReplay5766 : Numerics.SpanFeatureBounds (atomOwner ⟨5766,by decide⟩) (atomSpan ⟨5766,by decide⟩) (atomLeft ⟨5766,by decide⟩) (atomRight ⟨5766,by decide⟩) := by
  have hs : atomSpan ⟨5766,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5766,by decide⟩ = (⟨29309209489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5766,by decide⟩ = (⟨10601,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5766_0_0j0
  · exact n5766_0_0j1
  · exact n5766_0_0j2
  · exact n5766_0_0j3
  · exact n5766_0_0j4
  · exact n5766_0_0j5
  · exact n5766_0_0j6
  · exact n5766_0_0j7
  · exact n5766_0_0j8
  · exact n5766_0_0j9
  · exact n5766_0_0j10
private theorem n5767_0_0j0 : SpanFeatureComponent (atomOwner ⟨5767,by decide⟩) 129 (⟨10601,16384,by decide,by decide⟩ : ℚ) (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5767_0_0v (by simp) n5767_0_0t0
private theorem n5767_0_0j1 : SpanFeatureComponent (atomOwner ⟨5767,by decide⟩) 129 (⟨10601,16384,by decide,by decide⟩ : ℚ) (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5767_0_0v (by simp) n5767_0_0t1
private theorem n5767_0_0j2 : SpanFeatureComponent (atomOwner ⟨5767,by decide⟩) 129 (⟨10601,16384,by decide,by decide⟩ : ℚ) (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5767_0_0v (by simp) n5767_0_0t2
private theorem n5767_0_0j3 : SpanFeatureComponent (atomOwner ⟨5767,by decide⟩) 129 (⟨10601,16384,by decide,by decide⟩ : ℚ) (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5767_0_0v (by simp) n5767_0_0t3
private theorem n5767_0_0j5 : SpanFeatureComponent (atomOwner ⟨5767,by decide⟩) 129 (⟨10601,16384,by decide,by decide⟩ : ℚ) (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5767_0_0v (by simp) n5767_0_0t5
private theorem n5767_0_0j6 : SpanFeatureComponent (atomOwner ⟨5767,by decide⟩) 129 (⟨10601,16384,by decide,by decide⟩ : ℚ) (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5767_0_0v (fun _ => activeSpan129) n5767_0_0t6
private theorem n5767_0_0j7 : SpanFeatureComponent (atomOwner ⟨5767,by decide⟩) 129 (⟨10601,16384,by decide,by decide⟩ : ℚ) (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5767_0_0v (by simp) n5767_0_0t7
private theorem n5767_0_0j8 : SpanFeatureComponent (atomOwner ⟨5767,by decide⟩) 129 (⟨10601,16384,by decide,by decide⟩ : ℚ) (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5767_0_0v (by simp) n5767_0_0t8
private theorem n5767_0_0j9 : SpanFeatureComponent (atomOwner ⟨5767,by decide⟩) 129 (⟨10601,16384,by decide,by decide⟩ : ℚ) (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5767_0_0v (by simp) n5767_0_0t9
private theorem n5767_0_0j4 : SpanFeatureComponent (atomOwner ⟨5767,by decide⟩) 129 (⟨10601,16384,by decide,by decide⟩ : ℚ) (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5767_valid endpointValue5768_valid endpointPass5767_4
private theorem n5767_0_0j10 : SpanFeatureComponent (atomOwner ⟨5767,by decide⟩) 129 (⟨10601,16384,by decide,by decide⟩ : ℚ) (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5767_valid endpointValue5768_valid endpointPass5767_10
theorem atomReplay5767 : Numerics.SpanFeatureBounds (atomOwner ⟨5767,by decide⟩) (atomSpan ⟨5767,by decide⟩) (atomLeft ⟨5767,by decide⟩) (atomRight ⟨5767,by decide⟩) := by
  have hs : atomSpan ⟨5767,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5767,by decide⟩ = (⟨10601,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5767,by decide⟩ = (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5767_0_0j0
  · exact n5767_0_0j1
  · exact n5767_0_0j2
  · exact n5767_0_0j3
  · exact n5767_0_0j4
  · exact n5767_0_0j5
  · exact n5767_0_0j6
  · exact n5767_0_0j7
  · exact n5767_0_0j8
  · exact n5767_0_0j9
  · exact n5767_0_0j10
private theorem n5768_0_0j0 : SpanFeatureComponent (atomOwner ⟨5768,by decide⟩) 129 (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5768_0_0v (by simp) n5768_0_0t0
private theorem n5768_0_0j1 : SpanFeatureComponent (atomOwner ⟨5768,by decide⟩) 129 (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5768_0_0v (by simp) n5768_0_0t1
private theorem n5768_0_0j2 : SpanFeatureComponent (atomOwner ⟨5768,by decide⟩) 129 (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5768_0_0v (by simp) n5768_0_0t2
private theorem n5768_0_0j3 : SpanFeatureComponent (atomOwner ⟨5768,by decide⟩) 129 (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5768_0_0v (by simp) n5768_0_0t3
private theorem n5768_0_0j5 : SpanFeatureComponent (atomOwner ⟨5768,by decide⟩) 129 (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5768_0_0v (by simp) n5768_0_0t5
private theorem n5768_0_0j6 : SpanFeatureComponent (atomOwner ⟨5768,by decide⟩) 129 (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5768_0_0v (fun _ => activeSpan129) n5768_0_0t6
private theorem n5768_0_0j7 : SpanFeatureComponent (atomOwner ⟨5768,by decide⟩) 129 (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5768_0_0v (by simp) n5768_0_0t7
private theorem n5768_0_0j8 : SpanFeatureComponent (atomOwner ⟨5768,by decide⟩) 129 (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5768_0_0v (by simp) n5768_0_0t8
private theorem n5768_0_0j9 : SpanFeatureComponent (atomOwner ⟨5768,by decide⟩) 129 (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5768_0_0v (by simp) n5768_0_0t9
private theorem n5768_0_0j4 : SpanFeatureComponent (atomOwner ⟨5768,by decide⟩) 129 (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5768_valid endpointValue5769_valid endpointPass5768_4
private theorem n5768_0_0j10 : SpanFeatureComponent (atomOwner ⟨5768,by decide⟩) 129 (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5768_valid endpointValue5769_valid endpointPass5768_10
theorem atomReplay5768 : Numerics.SpanFeatureBounds (atomOwner ⟨5768,by decide⟩) (atomSpan ⟨5768,by decide⟩) (atomLeft ⟨5768,by decide⟩) (atomRight ⟨5768,by decide⟩) := by
  have hs : atomSpan ⟨5768,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5768,by decide⟩ = (⟨29310080399,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5768,by decide⟩ = (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5768_0_0j0
  · exact n5768_0_0j1
  · exact n5768_0_0j2
  · exact n5768_0_0j3
  · exact n5768_0_0j4
  · exact n5768_0_0j5
  · exact n5768_0_0j6
  · exact n5768_0_0j7
  · exact n5768_0_0j8
  · exact n5768_0_0j9
  · exact n5768_0_0j10
private theorem n5769_0_0j0 : SpanFeatureComponent (atomOwner ⟨5769,by decide⟩) 129 (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5769_0_0v (by simp) n5769_0_0t0
private theorem n5769_0_0j1 : SpanFeatureComponent (atomOwner ⟨5769,by decide⟩) 129 (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5769_0_0v (by simp) n5769_0_0t1
private theorem n5769_0_0j2 : SpanFeatureComponent (atomOwner ⟨5769,by decide⟩) 129 (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5769_0_0v (by simp) n5769_0_0t2
private theorem n5769_0_0j3 : SpanFeatureComponent (atomOwner ⟨5769,by decide⟩) 129 (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5769_0_0v (by simp) n5769_0_0t3
private theorem n5769_0_0j5 : SpanFeatureComponent (atomOwner ⟨5769,by decide⟩) 129 (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5769_0_0v (by simp) n5769_0_0t5
private theorem n5769_0_0j6 : SpanFeatureComponent (atomOwner ⟨5769,by decide⟩) 129 (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5769_0_0v (fun _ => activeSpan129) n5769_0_0t6
private theorem n5769_0_0j7 : SpanFeatureComponent (atomOwner ⟨5769,by decide⟩) 129 (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5769_0_0v (by simp) n5769_0_0t7
private theorem n5769_0_0j8 : SpanFeatureComponent (atomOwner ⟨5769,by decide⟩) 129 (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5769_0_0v (by simp) n5769_0_0t8
private theorem n5769_0_0j9 : SpanFeatureComponent (atomOwner ⟨5769,by decide⟩) 129 (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5769_0_0v (by simp) n5769_0_0t9
private theorem n5769_0_0j4 : SpanFeatureComponent (atomOwner ⟨5769,by decide⟩) 129 (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5769_valid endpointValue5770_valid endpointPass5769_4
private theorem n5769_0_0j10 : SpanFeatureComponent (atomOwner ⟨5769,by decide⟩) 129 (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5769_valid endpointValue5770_valid endpointPass5769_10
theorem atomReplay5769 : Numerics.SpanFeatureBounds (atomOwner ⟨5769,by decide⟩) (atomSpan ⟨5769,by decide⟩) (atomLeft ⟨5769,by decide⟩) (atomRight ⟨5769,by decide⟩) := by
  have hs : atomSpan ⟨5769,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5769,by decide⟩ = (⟨732762907,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5769,by decide⟩ = (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5769_0_0j0
  · exact n5769_0_0j1
  · exact n5769_0_0j2
  · exact n5769_0_0j3
  · exact n5769_0_0j4
  · exact n5769_0_0j5
  · exact n5769_0_0j6
  · exact n5769_0_0j7
  · exact n5769_0_0j8
  · exact n5769_0_0j9
  · exact n5769_0_0j10
private theorem n5770_0_0j0 : SpanFeatureComponent (atomOwner ⟨5770,by decide⟩) 129 (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) (⟨457990451,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5770_0_0v (by simp) n5770_0_0t0
private theorem n5770_0_0j1 : SpanFeatureComponent (atomOwner ⟨5770,by decide⟩) 129 (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) (⟨457990451,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5770_0_0v (by simp) n5770_0_0t1
private theorem n5770_0_0j2 : SpanFeatureComponent (atomOwner ⟨5770,by decide⟩) 129 (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) (⟨457990451,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5770_0_0v (by simp) n5770_0_0t2
private theorem n5770_0_0j3 : SpanFeatureComponent (atomOwner ⟨5770,by decide⟩) 129 (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) (⟨457990451,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5770_0_0v (by simp) n5770_0_0t3
private theorem n5770_0_0j5 : SpanFeatureComponent (atomOwner ⟨5770,by decide⟩) 129 (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) (⟨457990451,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5770_0_0v (by simp) n5770_0_0t5
private theorem n5770_0_0j6 : SpanFeatureComponent (atomOwner ⟨5770,by decide⟩) 129 (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) (⟨457990451,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5770_0_0v (fun _ => activeSpan129) n5770_0_0t6
private theorem n5770_0_0j7 : SpanFeatureComponent (atomOwner ⟨5770,by decide⟩) 129 (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) (⟨457990451,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5770_0_0v (by simp) n5770_0_0t7
private theorem n5770_0_0j8 : SpanFeatureComponent (atomOwner ⟨5770,by decide⟩) 129 (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) (⟨457990451,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5770_0_0v (by simp) n5770_0_0t8
private theorem n5770_0_0j9 : SpanFeatureComponent (atomOwner ⟨5770,by decide⟩) 129 (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) (⟨457990451,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5770_0_0v (by simp) n5770_0_0t9
private theorem n5770_0_0j4 : SpanFeatureComponent (atomOwner ⟨5770,by decide⟩) 129 (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) (⟨457990451,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5770_valid endpointValue5771_valid endpointPass5770_4
private theorem n5770_0_0j10 : SpanFeatureComponent (atomOwner ⟨5770,by decide⟩) 129 (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) (⟨457990451,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5770_valid endpointValue5771_valid endpointPass5770_10
theorem atomReplay5770 : Numerics.SpanFeatureBounds (atomOwner ⟨5770,by decide⟩) (atomSpan ⟨5770,by decide⟩) (atomLeft ⟨5770,by decide⟩) (atomRight ⟨5770,by decide⟩) := by
  have hs : atomSpan ⟨5770,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5770,by decide⟩ = (⟨1085590831,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5770,by decide⟩ = (⟨457990451,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5770_0_0j0
  · exact n5770_0_0j1
  · exact n5770_0_0j2
  · exact n5770_0_0j3
  · exact n5770_0_0j4
  · exact n5770_0_0j5
  · exact n5770_0_0j6
  · exact n5770_0_0j7
  · exact n5770_0_0j8
  · exact n5770_0_0j9
  · exact n5770_0_0j10
private theorem n5771_0_0j0 : SpanFeatureComponent (atomOwner ⟨5771,by decide⟩) 129 (⟨457990451,707788800,by decide,by decide⟩ : ℚ) (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5771_0_0v (by simp) n5771_0_0t0
private theorem n5771_0_0j1 : SpanFeatureComponent (atomOwner ⟨5771,by decide⟩) 129 (⟨457990451,707788800,by decide,by decide⟩ : ℚ) (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5771_0_0v (by simp) n5771_0_0t1
private theorem n5771_0_0j2 : SpanFeatureComponent (atomOwner ⟨5771,by decide⟩) 129 (⟨457990451,707788800,by decide,by decide⟩ : ℚ) (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5771_0_0v (by simp) n5771_0_0t2
private theorem n5771_0_0j3 : SpanFeatureComponent (atomOwner ⟨5771,by decide⟩) 129 (⟨457990451,707788800,by decide,by decide⟩ : ℚ) (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5771_0_0v (by simp) n5771_0_0t3
private theorem n5771_0_0j5 : SpanFeatureComponent (atomOwner ⟨5771,by decide⟩) 129 (⟨457990451,707788800,by decide,by decide⟩ : ℚ) (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5771_0_0v (by simp) n5771_0_0t5
private theorem n5771_0_0j6 : SpanFeatureComponent (atomOwner ⟨5771,by decide⟩) 129 (⟨457990451,707788800,by decide,by decide⟩ : ℚ) (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5771_0_0v (fun _ => activeSpan129) n5771_0_0t6
private theorem n5771_0_0j7 : SpanFeatureComponent (atomOwner ⟨5771,by decide⟩) 129 (⟨457990451,707788800,by decide,by decide⟩ : ℚ) (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5771_0_0v (by simp) n5771_0_0t7
private theorem n5771_0_0j8 : SpanFeatureComponent (atomOwner ⟨5771,by decide⟩) 129 (⟨457990451,707788800,by decide,by decide⟩ : ℚ) (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5771_0_0v (by simp) n5771_0_0t8
private theorem n5771_0_0j9 : SpanFeatureComponent (atomOwner ⟨5771,by decide⟩) 129 (⟨457990451,707788800,by decide,by decide⟩ : ℚ) (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5771_0_0v (by simp) n5771_0_0t9
private theorem n5771_0_0j4 : SpanFeatureComponent (atomOwner ⟨5771,by decide⟩) 129 (⟨457990451,707788800,by decide,by decide⟩ : ℚ) (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5771_valid endpointValue5772_valid endpointPass5771_4
private theorem n5771_0_0j10 : SpanFeatureComponent (atomOwner ⟨5771,by decide⟩) 129 (⟨457990451,707788800,by decide,by decide⟩ : ℚ) (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5771_valid endpointValue5772_valid endpointPass5771_10
theorem atomReplay5771 : Numerics.SpanFeatureBounds (atomOwner ⟨5771,by decide⟩) (atomSpan ⟨5771,by decide⟩) (atomLeft ⟨5771,by decide⟩) (atomRight ⟨5771,by decide⟩) := by
  have hs : atomSpan ⟨5771,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5771,by decide⟩ = (⟨457990451,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5771,by decide⟩ = (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5771_0_0j0
  · exact n5771_0_0j1
  · exact n5771_0_0j2
  · exact n5771_0_0j3
  · exact n5771_0_0j4
  · exact n5771_0_0j5
  · exact n5771_0_0j6
  · exact n5771_0_0j7
  · exact n5771_0_0j8
  · exact n5771_0_0j9
  · exact n5771_0_0j10
private theorem n5772_0_0j0 : SpanFeatureComponent (atomOwner ⟨5772,by decide⟩) 129 (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) (⟨135704919,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5772_0_0v (by simp) n5772_0_0t0
private theorem n5772_0_0j1 : SpanFeatureComponent (atomOwner ⟨5772,by decide⟩) 129 (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) (⟨135704919,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5772_0_0v (by simp) n5772_0_0t1
private theorem n5772_0_0j2 : SpanFeatureComponent (atomOwner ⟨5772,by decide⟩) 129 (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) (⟨135704919,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5772_0_0v (by simp) n5772_0_0t2
private theorem n5772_0_0j3 : SpanFeatureComponent (atomOwner ⟨5772,by decide⟩) 129 (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) (⟨135704919,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5772_0_0v (by simp) n5772_0_0t3
private theorem n5772_0_0j5 : SpanFeatureComponent (atomOwner ⟨5772,by decide⟩) 129 (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) (⟨135704919,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5772_0_0v (by simp) n5772_0_0t5
private theorem n5772_0_0j6 : SpanFeatureComponent (atomOwner ⟨5772,by decide⟩) 129 (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) (⟨135704919,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5772_0_0v (fun _ => activeSpan129) n5772_0_0t6
private theorem n5772_0_0j7 : SpanFeatureComponent (atomOwner ⟨5772,by decide⟩) 129 (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) (⟨135704919,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5772_0_0v (by simp) n5772_0_0t7
private theorem n5772_0_0j8 : SpanFeatureComponent (atomOwner ⟨5772,by decide⟩) 129 (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) (⟨135704919,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5772_0_0v (by simp) n5772_0_0t8
private theorem n5772_0_0j9 : SpanFeatureComponent (atomOwner ⟨5772,by decide⟩) 129 (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) (⟨135704919,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5772_0_0v (by simp) n5772_0_0t9
private theorem n5772_0_0j4 : SpanFeatureComponent (atomOwner ⟨5772,by decide⟩) 129 (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) (⟨135704919,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5772_valid endpointValue5773_valid endpointPass5772_4
private theorem n5772_0_0j10 : SpanFeatureComponent (atomOwner ⟨5772,by decide⟩) 129 (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) (⟨135704919,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5772_valid endpointValue5773_valid endpointPass5772_10
theorem atomReplay5772 : Numerics.SpanFeatureBounds (atomOwner ⟨5772,by decide⟩) (atomSpan ⟨5772,by decide⟩) (atomLeft ⟨5772,by decide⟩) (atomRight ⟨5772,by decide⟩) := by
  have hs : atomSpan ⟨5772,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5772,by decide⟩ = (⟨5862365111,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5772,by decide⟩ = (⟨135704919,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5772_0_0j0
  · exact n5772_0_0j1
  · exact n5772_0_0j2
  · exact n5772_0_0j3
  · exact n5772_0_0j4
  · exact n5772_0_0j5
  · exact n5772_0_0j6
  · exact n5772_0_0j7
  · exact n5772_0_0j8
  · exact n5772_0_0j9
  · exact n5772_0_0j10
private theorem n5773_0_0j0 : SpanFeatureComponent (atomOwner ⟨5773,by decide⟩) 129 (⟨135704919,209715200,by decide,by decide⟩ : ℚ) (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5773_0_0v (by simp) n5773_0_0t0
private theorem n5773_0_0j1 : SpanFeatureComponent (atomOwner ⟨5773,by decide⟩) 129 (⟨135704919,209715200,by decide,by decide⟩ : ℚ) (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5773_0_0v (by simp) n5773_0_0t1
private theorem n5773_0_0j2 : SpanFeatureComponent (atomOwner ⟨5773,by decide⟩) 129 (⟨135704919,209715200,by decide,by decide⟩ : ℚ) (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5773_0_0v (by simp) n5773_0_0t2
private theorem n5773_0_0j3 : SpanFeatureComponent (atomOwner ⟨5773,by decide⟩) 129 (⟨135704919,209715200,by decide,by decide⟩ : ℚ) (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5773_0_0v (by simp) n5773_0_0t3
private theorem n5773_0_0j5 : SpanFeatureComponent (atomOwner ⟨5773,by decide⟩) 129 (⟨135704919,209715200,by decide,by decide⟩ : ℚ) (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5773_0_0v (by simp) n5773_0_0t5
private theorem n5773_0_0j6 : SpanFeatureComponent (atomOwner ⟨5773,by decide⟩) 129 (⟨135704919,209715200,by decide,by decide⟩ : ℚ) (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5773_0_0v (fun _ => activeSpan129) n5773_0_0t6
private theorem n5773_0_0j7 : SpanFeatureComponent (atomOwner ⟨5773,by decide⟩) 129 (⟨135704919,209715200,by decide,by decide⟩ : ℚ) (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5773_0_0v (by simp) n5773_0_0t7
private theorem n5773_0_0j8 : SpanFeatureComponent (atomOwner ⟨5773,by decide⟩) 129 (⟨135704919,209715200,by decide,by decide⟩ : ℚ) (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5773_0_0v (by simp) n5773_0_0t8
private theorem n5773_0_0j9 : SpanFeatureComponent (atomOwner ⟨5773,by decide⟩) 129 (⟨135704919,209715200,by decide,by decide⟩ : ℚ) (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5773_0_0v (by simp) n5773_0_0t9
private theorem n5773_0_0j4 : SpanFeatureComponent (atomOwner ⟨5773,by decide⟩) 129 (⟨135704919,209715200,by decide,by decide⟩ : ℚ) (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5773_valid endpointValue5774_valid endpointPass5773_4
private theorem n5773_0_0j10 : SpanFeatureComponent (atomOwner ⟨5773,by decide⟩) 129 (⟨135704919,209715200,by decide,by decide⟩ : ℚ) (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5773_valid endpointValue5774_valid endpointPass5773_10
theorem atomReplay5773 : Numerics.SpanFeatureBounds (atomOwner ⟨5773,by decide⟩) (atomSpan ⟨5773,by decide⟩) (atomLeft ⟨5773,by decide⟩) (atomRight ⟨5773,by decide⟩) := by
  have hs : atomSpan ⟨5773,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5773,by decide⟩ = (⟨135704919,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5773,by decide⟩ = (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5773_0_0j0
  · exact n5773_0_0j1
  · exact n5773_0_0j2
  · exact n5773_0_0j3
  · exact n5773_0_0j4
  · exact n5773_0_0j5
  · exact n5773_0_0j6
  · exact n5773_0_0j7
  · exact n5773_0_0j8
  · exact n5773_0_0j9
  · exact n5773_0_0j10
private theorem n5774_0_0j0 : SpanFeatureComponent (atomOwner ⟨5774,by decide⟩) 129 (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) (⟨57252221,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5774_0_0v (by simp) n5774_0_0t0
private theorem n5774_0_0j1 : SpanFeatureComponent (atomOwner ⟨5774,by decide⟩) 129 (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) (⟨57252221,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5774_0_0v (by simp) n5774_0_0t1
private theorem n5774_0_0j2 : SpanFeatureComponent (atomOwner ⟨5774,by decide⟩) 129 (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) (⟨57252221,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5774_0_0v (by simp) n5774_0_0t2
private theorem n5774_0_0j3 : SpanFeatureComponent (atomOwner ⟨5774,by decide⟩) 129 (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) (⟨57252221,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5774_0_0v (by simp) n5774_0_0t3
private theorem n5774_0_0j5 : SpanFeatureComponent (atomOwner ⟨5774,by decide⟩) 129 (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) (⟨57252221,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5774_0_0v (by simp) n5774_0_0t5
private theorem n5774_0_0j6 : SpanFeatureComponent (atomOwner ⟨5774,by decide⟩) 129 (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) (⟨57252221,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5774_0_0v (fun _ => activeSpan129) n5774_0_0t6
private theorem n5774_0_0j7 : SpanFeatureComponent (atomOwner ⟨5774,by decide⟩) 129 (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) (⟨57252221,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5774_0_0v (by simp) n5774_0_0t7
private theorem n5774_0_0j8 : SpanFeatureComponent (atomOwner ⟨5774,by decide⟩) 129 (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) (⟨57252221,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5774_0_0v (by simp) n5774_0_0t8
private theorem n5774_0_0j9 : SpanFeatureComponent (atomOwner ⟨5774,by decide⟩) 129 (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) (⟨57252221,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5774_0_0v (by simp) n5774_0_0t9
private theorem n5774_0_0j4 : SpanFeatureComponent (atomOwner ⟨5774,by decide⟩) 129 (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) (⟨57252221,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5774_valid endpointValue5775_valid endpointPass5774_4
private theorem n5774_0_0j10 : SpanFeatureComponent (atomOwner ⟨5774,by decide⟩) 129 (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) (⟨57252221,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5774_valid endpointValue5775_valid endpointPass5774_10
theorem atomReplay5774 : Numerics.SpanFeatureBounds (atomOwner ⟨5774,by decide⟩) (atomSpan ⟨5774,by decide⟩) (atomLeft ⟨5774,by decide⟩) (atomRight ⟨5774,by decide⟩) := by
  have hs : atomSpan ⟨5774,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5774,by decide⟩ = (⟨5862539941,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5774,by decide⟩ = (⟨57252221,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5774_0_0j0
  · exact n5774_0_0j1
  · exact n5774_0_0j2
  · exact n5774_0_0j3
  · exact n5774_0_0j4
  · exact n5774_0_0j5
  · exact n5774_0_0j6
  · exact n5774_0_0j7
  · exact n5774_0_0j8
  · exact n5774_0_0j9
  · exact n5774_0_0j10
private theorem n5775_0_0j0 : SpanFeatureComponent (atomOwner ⟨5775,by decide⟩) 129 (⟨57252221,88473600,by decide,by decide⟩ : ℚ) (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5775_0_0v (by simp) n5775_0_0t0
private theorem n5775_0_0j1 : SpanFeatureComponent (atomOwner ⟨5775,by decide⟩) 129 (⟨57252221,88473600,by decide,by decide⟩ : ℚ) (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5775_0_0v (by simp) n5775_0_0t1
private theorem n5775_0_0j2 : SpanFeatureComponent (atomOwner ⟨5775,by decide⟩) 129 (⟨57252221,88473600,by decide,by decide⟩ : ℚ) (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5775_0_0v (by simp) n5775_0_0t2
private theorem n5775_0_0j3 : SpanFeatureComponent (atomOwner ⟨5775,by decide⟩) 129 (⟨57252221,88473600,by decide,by decide⟩ : ℚ) (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5775_0_0v (by simp) n5775_0_0t3
private theorem n5775_0_0j5 : SpanFeatureComponent (atomOwner ⟨5775,by decide⟩) 129 (⟨57252221,88473600,by decide,by decide⟩ : ℚ) (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5775_0_0v (by simp) n5775_0_0t5
private theorem n5775_0_0j6 : SpanFeatureComponent (atomOwner ⟨5775,by decide⟩) 129 (⟨57252221,88473600,by decide,by decide⟩ : ℚ) (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5775_0_0v (fun _ => activeSpan129) n5775_0_0t6
private theorem n5775_0_0j7 : SpanFeatureComponent (atomOwner ⟨5775,by decide⟩) 129 (⟨57252221,88473600,by decide,by decide⟩ : ℚ) (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5775_0_0v (by simp) n5775_0_0t7
private theorem n5775_0_0j8 : SpanFeatureComponent (atomOwner ⟨5775,by decide⟩) 129 (⟨57252221,88473600,by decide,by decide⟩ : ℚ) (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5775_0_0v (by simp) n5775_0_0t8
private theorem n5775_0_0j9 : SpanFeatureComponent (atomOwner ⟨5775,by decide⟩) 129 (⟨57252221,88473600,by decide,by decide⟩ : ℚ) (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5775_0_0v (by simp) n5775_0_0t9
private theorem n5775_0_0j4 : SpanFeatureComponent (atomOwner ⟨5775,by decide⟩) 129 (⟨57252221,88473600,by decide,by decide⟩ : ℚ) (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5775_valid endpointValue5776_valid endpointPass5775_4
private theorem n5775_0_0j10 : SpanFeatureComponent (atomOwner ⟨5775,by decide⟩) 129 (⟨57252221,88473600,by decide,by decide⟩ : ℚ) (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5775_valid endpointValue5776_valid endpointPass5775_10
theorem atomReplay5775 : Numerics.SpanFeatureBounds (atomOwner ⟨5775,by decide⟩) (atomSpan ⟨5775,by decide⟩) (atomLeft ⟨5775,by decide⟩) (atomRight ⟨5775,by decide⟩) := by
  have hs : atomSpan ⟨5775,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5775,by decide⟩ = (⟨57252221,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5775,by decide⟩ = (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5775_0_0j0
  · exact n5775_0_0j1
  · exact n5775_0_0j2
  · exact n5775_0_0j3
  · exact n5775_0_0j4
  · exact n5775_0_0j5
  · exact n5775_0_0j6
  · exact n5775_0_0j7
  · exact n5775_0_0j8
  · exact n5775_0_0j9
  · exact n5775_0_0j10
private theorem n5776_0_0j0 : SpanFeatureComponent (atomOwner ⟨5776,by decide⟩) 129 (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5776_0_0v (by simp) n5776_0_0t0
private theorem n5776_0_0j1 : SpanFeatureComponent (atomOwner ⟨5776,by decide⟩) 129 (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5776_0_0v (by simp) n5776_0_0t1
private theorem n5776_0_0j2 : SpanFeatureComponent (atomOwner ⟨5776,by decide⟩) 129 (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5776_0_0v (by simp) n5776_0_0t2
private theorem n5776_0_0j3 : SpanFeatureComponent (atomOwner ⟨5776,by decide⟩) 129 (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5776_0_0v (by simp) n5776_0_0t3
private theorem n5776_0_0j5 : SpanFeatureComponent (atomOwner ⟨5776,by decide⟩) 129 (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5776_0_0v (by simp) n5776_0_0t5
private theorem n5776_0_0j6 : SpanFeatureComponent (atomOwner ⟨5776,by decide⟩) 129 (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5776_0_0v (fun _ => activeSpan129) n5776_0_0t6
private theorem n5776_0_0j7 : SpanFeatureComponent (atomOwner ⟨5776,by decide⟩) 129 (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5776_0_0v (by simp) n5776_0_0t7
private theorem n5776_0_0j8 : SpanFeatureComponent (atomOwner ⟨5776,by decide⟩) 129 (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5776_0_0v (by simp) n5776_0_0t8
private theorem n5776_0_0j9 : SpanFeatureComponent (atomOwner ⟨5776,by decide⟩) 129 (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5776_0_0v (by simp) n5776_0_0t9
private theorem n5776_0_0j4 : SpanFeatureComponent (atomOwner ⟨5776,by decide⟩) 129 (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5776_valid endpointValue5777_valid endpointPass5776_4
private theorem n5776_0_0j10 : SpanFeatureComponent (atomOwner ⟨5776,by decide⟩) 129 (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5776_valid endpointValue5777_valid endpointPass5776_10
theorem atomReplay5776 : Numerics.SpanFeatureBounds (atomOwner ⟨5776,by decide⟩) (atomSpan ⟨5776,by decide⟩) (atomLeft ⟨5776,by decide⟩) (atomRight ⟨5776,by decide⟩) := by
  have hs : atomSpan ⟨5776,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5776,by decide⟩ = (⟨1085687957,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5776,by decide⟩ = (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5776_0_0j0
  · exact n5776_0_0j1
  · exact n5776_0_0j2
  · exact n5776_0_0j3
  · exact n5776_0_0j4
  · exact n5776_0_0j5
  · exact n5776_0_0j6
  · exact n5776_0_0j7
  · exact n5776_0_0j8
  · exact n5776_0_0j9
  · exact n5776_0_0j10
private theorem n5777_0_0j0 : SpanFeatureComponent (atomOwner ⟨5777,by decide⟩) 129 (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5777_0_0v (by simp) n5777_0_0t0
private theorem n5777_0_0j1 : SpanFeatureComponent (atomOwner ⟨5777,by decide⟩) 129 (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5777_0_0v (by simp) n5777_0_0t1
private theorem n5777_0_0j2 : SpanFeatureComponent (atomOwner ⟨5777,by decide⟩) 129 (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5777_0_0v (by simp) n5777_0_0t2
private theorem n5777_0_0j3 : SpanFeatureComponent (atomOwner ⟨5777,by decide⟩) 129 (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5777_0_0v (by simp) n5777_0_0t3
private theorem n5777_0_0j5 : SpanFeatureComponent (atomOwner ⟨5777,by decide⟩) 129 (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5777_0_0v (by simp) n5777_0_0t5
private theorem n5777_0_0j6 : SpanFeatureComponent (atomOwner ⟨5777,by decide⟩) 129 (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5777_0_0v (fun _ => activeSpan129) n5777_0_0t6
private theorem n5777_0_0j7 : SpanFeatureComponent (atomOwner ⟨5777,by decide⟩) 129 (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5777_0_0v (by simp) n5777_0_0t7
private theorem n5777_0_0j8 : SpanFeatureComponent (atomOwner ⟨5777,by decide⟩) 129 (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5777_0_0v (by simp) n5777_0_0t8
private theorem n5777_0_0j9 : SpanFeatureComponent (atomOwner ⟨5777,by decide⟩) 129 (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5777_0_0v (by simp) n5777_0_0t9
private theorem n5777_0_0j4 : SpanFeatureComponent (atomOwner ⟨5777,by decide⟩) 129 (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5777_valid endpointValue5778_valid endpointPass5777_4
private theorem n5777_0_0j10 : SpanFeatureComponent (atomOwner ⟨5777,by decide⟩) 129 (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5777_valid endpointValue5778_valid endpointPass5777_10
theorem atomReplay5777 : Numerics.SpanFeatureBounds (atomOwner ⟨5777,by decide⟩) (atomSpan ⟨5777,by decide⟩) (atomLeft ⟨5777,by decide⟩) (atomRight ⟨5777,by decide⟩) := by
  have hs : atomSpan ⟨5777,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5777,by decide⟩ = (⟨732850319,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5777,by decide⟩ = (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5777_0_0j0
  · exact n5777_0_0j1
  · exact n5777_0_0j2
  · exact n5777_0_0j3
  · exact n5777_0_0j4
  · exact n5777_0_0j5
  · exact n5777_0_0j6
  · exact n5777_0_0j7
  · exact n5777_0_0j8
  · exact n5777_0_0j9
  · exact n5777_0_0j10
private theorem n5778_0_0j0 : SpanFeatureComponent (atomOwner ⟨5778,by decide⟩) 129 (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) (⟨3392927,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5778_0_0v (by simp) n5778_0_0t0
private theorem n5778_0_0j1 : SpanFeatureComponent (atomOwner ⟨5778,by decide⟩) 129 (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) (⟨3392927,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5778_0_0v (by simp) n5778_0_0t1
private theorem n5778_0_0j2 : SpanFeatureComponent (atomOwner ⟨5778,by decide⟩) 129 (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) (⟨3392927,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5778_0_0v (by simp) n5778_0_0t2
private theorem n5778_0_0j3 : SpanFeatureComponent (atomOwner ⟨5778,by decide⟩) 129 (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) (⟨3392927,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5778_0_0v (by simp) n5778_0_0t3
private theorem n5778_0_0j5 : SpanFeatureComponent (atomOwner ⟨5778,by decide⟩) 129 (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) (⟨3392927,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5778_0_0v (by simp) n5778_0_0t5
private theorem n5778_0_0j6 : SpanFeatureComponent (atomOwner ⟨5778,by decide⟩) 129 (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) (⟨3392927,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5778_0_0v (fun _ => activeSpan129) n5778_0_0t6
private theorem n5778_0_0j7 : SpanFeatureComponent (atomOwner ⟨5778,by decide⟩) 129 (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) (⟨3392927,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5778_0_0v (by simp) n5778_0_0t7
private theorem n5778_0_0j8 : SpanFeatureComponent (atomOwner ⟨5778,by decide⟩) 129 (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) (⟨3392927,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5778_0_0v (by simp) n5778_0_0t8
private theorem n5778_0_0j9 : SpanFeatureComponent (atomOwner ⟨5778,by decide⟩) 129 (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) (⟨3392927,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5778_0_0v (by simp) n5778_0_0t9
private theorem n5778_0_0j4 : SpanFeatureComponent (atomOwner ⟨5778,by decide⟩) 129 (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) (⟨3392927,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5778_valid endpointValue5779_valid endpointPass5778_4
private theorem n5778_0_0j10 : SpanFeatureComponent (atomOwner ⟨5778,by decide⟩) 129 (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) (⟨3392927,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5778_valid endpointValue5779_valid endpointPass5778_10
theorem atomReplay5778 : Numerics.SpanFeatureBounds (atomOwner ⟨5778,by decide⟩) (atomSpan ⟨5778,by decide⟩) (atomLeft ⟨5778,by decide⟩) (atomRight ⟨5778,by decide⟩) := by
  have hs : atomSpan ⟨5778,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5778,by decide⟩ = (⟨29314450909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5778,by decide⟩ = (⟨3392927,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5778_0_0j0
  · exact n5778_0_0j1
  · exact n5778_0_0j2
  · exact n5778_0_0j3
  · exact n5778_0_0j4
  · exact n5778_0_0j5
  · exact n5778_0_0j6
  · exact n5778_0_0j7
  · exact n5778_0_0j8
  · exact n5778_0_0j9
  · exact n5778_0_0j10
private theorem n5779_0_0j0 : SpanFeatureComponent (atomOwner ⟨5779,by decide⟩) 129 (⟨3392927,5242880,by decide,by decide⟩ : ℚ) (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5779_0_0v (by simp) n5779_0_0t0
private theorem n5779_0_0j1 : SpanFeatureComponent (atomOwner ⟨5779,by decide⟩) 129 (⟨3392927,5242880,by decide,by decide⟩ : ℚ) (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5779_0_0v (by simp) n5779_0_0t1
private theorem n5779_0_0j2 : SpanFeatureComponent (atomOwner ⟨5779,by decide⟩) 129 (⟨3392927,5242880,by decide,by decide⟩ : ℚ) (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5779_0_0v (by simp) n5779_0_0t2
private theorem n5779_0_0j3 : SpanFeatureComponent (atomOwner ⟨5779,by decide⟩) 129 (⟨3392927,5242880,by decide,by decide⟩ : ℚ) (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5779_0_0v (by simp) n5779_0_0t3
private theorem n5779_0_0j5 : SpanFeatureComponent (atomOwner ⟨5779,by decide⟩) 129 (⟨3392927,5242880,by decide,by decide⟩ : ℚ) (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5779_0_0v (by simp) n5779_0_0t5
private theorem n5779_0_0j6 : SpanFeatureComponent (atomOwner ⟨5779,by decide⟩) 129 (⟨3392927,5242880,by decide,by decide⟩ : ℚ) (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5779_0_0v (fun _ => activeSpan129) n5779_0_0t6
private theorem n5779_0_0j7 : SpanFeatureComponent (atomOwner ⟨5779,by decide⟩) 129 (⟨3392927,5242880,by decide,by decide⟩ : ℚ) (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5779_0_0v (by simp) n5779_0_0t7
private theorem n5779_0_0j8 : SpanFeatureComponent (atomOwner ⟨5779,by decide⟩) 129 (⟨3392927,5242880,by decide,by decide⟩ : ℚ) (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5779_0_0v (by simp) n5779_0_0t8
private theorem n5779_0_0j9 : SpanFeatureComponent (atomOwner ⟨5779,by decide⟩) 129 (⟨3392927,5242880,by decide,by decide⟩ : ℚ) (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5779_0_0v (by simp) n5779_0_0t9
private theorem n5779_0_0j4 : SpanFeatureComponent (atomOwner ⟨5779,by decide⟩) 129 (⟨3392927,5242880,by decide,by decide⟩ : ℚ) (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5779_valid endpointValue5780_valid endpointPass5779_4
private theorem n5779_0_0j10 : SpanFeatureComponent (atomOwner ⟨5779,by decide⟩) 129 (⟨3392927,5242880,by decide,by decide⟩ : ℚ) (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5779_valid endpointValue5780_valid endpointPass5779_10
theorem atomReplay5779 : Numerics.SpanFeatureBounds (atomOwner ⟨5779,by decide⟩) (atomSpan ⟨5779,by decide⟩) (atomLeft ⟨5779,by decide⟩) (atomRight ⟨5779,by decide⟩) := by
  have hs : atomSpan ⟨5779,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5779,by decide⟩ = (⟨3392927,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5779,by decide⟩ = (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5779_0_0j0
  · exact n5779_0_0j1
  · exact n5779_0_0j2
  · exact n5779_0_0j3
  · exact n5779_0_0j4
  · exact n5779_0_0j5
  · exact n5779_0_0j6
  · exact n5779_0_0j7
  · exact n5779_0_0j8
  · exact n5779_0_0j9
  · exact n5779_0_0j10
private theorem n5780_0_0j0 : SpanFeatureComponent (atomOwner ⟨5780,by decide⟩) 129 (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5780_0_0v (by simp) n5780_0_0t0
private theorem n5780_0_0j1 : SpanFeatureComponent (atomOwner ⟨5780,by decide⟩) 129 (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5780_0_0v (by simp) n5780_0_0t1
private theorem n5780_0_0j2 : SpanFeatureComponent (atomOwner ⟨5780,by decide⟩) 129 (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5780_0_0v (by simp) n5780_0_0t2
private theorem n5780_0_0j3 : SpanFeatureComponent (atomOwner ⟨5780,by decide⟩) 129 (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5780_0_0v (by simp) n5780_0_0t3
private theorem n5780_0_0j5 : SpanFeatureComponent (atomOwner ⟨5780,by decide⟩) 129 (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5780_0_0v (by simp) n5780_0_0t5
private theorem n5780_0_0j6 : SpanFeatureComponent (atomOwner ⟨5780,by decide⟩) 129 (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5780_0_0v (fun _ => activeSpan129) n5780_0_0t6
private theorem n5780_0_0j7 : SpanFeatureComponent (atomOwner ⟨5780,by decide⟩) 129 (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5780_0_0v (by simp) n5780_0_0t7
private theorem n5780_0_0j8 : SpanFeatureComponent (atomOwner ⟨5780,by decide⟩) 129 (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5780_0_0v (by simp) n5780_0_0t8
private theorem n5780_0_0j9 : SpanFeatureComponent (atomOwner ⟨5780,by decide⟩) 129 (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5780_0_0v (by simp) n5780_0_0t9
private theorem n5780_0_0j4 : SpanFeatureComponent (atomOwner ⟨5780,by decide⟩) 129 (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5780_valid endpointValue5781_valid endpointPass5780_4
private theorem n5780_0_0j10 : SpanFeatureComponent (atomOwner ⟨5780,by decide⟩) 129 (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5780_valid endpointValue5781_valid endpointPass5780_10
theorem atomReplay5780 : Numerics.SpanFeatureBounds (atomOwner ⟨5780,by decide⟩) (atomSpan ⟨5780,by decide⟩) (atomLeft ⟨5780,by decide⟩) (atomRight ⟨5780,by decide⟩) := by
  have hs : atomSpan ⟨5780,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5780,by decide⟩ = (⟨29315327867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5780,by decide⟩ = (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5780_0_0j0
  · exact n5780_0_0j1
  · exact n5780_0_0j2
  · exact n5780_0_0j3
  · exact n5780_0_0j4
  · exact n5780_0_0j5
  · exact n5780_0_0j6
  · exact n5780_0_0j7
  · exact n5780_0_0j8
  · exact n5780_0_0j9
  · exact n5780_0_0j10
private theorem n5781_0_0j0 : SpanFeatureComponent (atomOwner ⟨5781,by decide⟩) 129 (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) (⟨217157079,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5781_0_0v (by simp) n5781_0_0t0
private theorem n5781_0_0j1 : SpanFeatureComponent (atomOwner ⟨5781,by decide⟩) 129 (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) (⟨217157079,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5781_0_0v (by simp) n5781_0_0t1
private theorem n5781_0_0j2 : SpanFeatureComponent (atomOwner ⟨5781,by decide⟩) 129 (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) (⟨217157079,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5781_0_0v (by simp) n5781_0_0t2
private theorem n5781_0_0j3 : SpanFeatureComponent (atomOwner ⟨5781,by decide⟩) 129 (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) (⟨217157079,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5781_0_0v (by simp) n5781_0_0t3
private theorem n5781_0_0j5 : SpanFeatureComponent (atomOwner ⟨5781,by decide⟩) 129 (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) (⟨217157079,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5781_0_0v (by simp) n5781_0_0t5
private theorem n5781_0_0j6 : SpanFeatureComponent (atomOwner ⟨5781,by decide⟩) 129 (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) (⟨217157079,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5781_0_0v (fun _ => activeSpan129) n5781_0_0t6
private theorem n5781_0_0j7 : SpanFeatureComponent (atomOwner ⟨5781,by decide⟩) 129 (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) (⟨217157079,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5781_0_0v (by simp) n5781_0_0t7
private theorem n5781_0_0j8 : SpanFeatureComponent (atomOwner ⟨5781,by decide⟩) 129 (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) (⟨217157079,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5781_0_0v (by simp) n5781_0_0t8
private theorem n5781_0_0j9 : SpanFeatureComponent (atomOwner ⟨5781,by decide⟩) 129 (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) (⟨217157079,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5781_0_0v (by simp) n5781_0_0t9
private theorem n5781_0_0j4 : SpanFeatureComponent (atomOwner ⟨5781,by decide⟩) 129 (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) (⟨217157079,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5781_valid endpointValue5782_valid endpointPass5781_4
private theorem n5781_0_0j10 : SpanFeatureComponent (atomOwner ⟨5781,by decide⟩) 129 (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) (⟨217157079,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5781_valid endpointValue5782_valid endpointPass5781_10
theorem atomReplay5781 : Numerics.SpanFeatureBounds (atomOwner ⟨5781,by decide⟩) (atomSpan ⟨5781,by decide⟩) (atomLeft ⟨5781,by decide⟩) (atomRight ⟨5781,by decide⟩) := by
  have hs : atomSpan ⟨5781,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5781,by decide⟩ = (⟨3664470833,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5781,by decide⟩ = (⟨217157079,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5781_0_0j0
  · exact n5781_0_0j1
  · exact n5781_0_0j2
  · exact n5781_0_0j3
  · exact n5781_0_0j4
  · exact n5781_0_0j5
  · exact n5781_0_0j6
  · exact n5781_0_0j7
  · exact n5781_0_0j8
  · exact n5781_0_0j9
  · exact n5781_0_0j10
private theorem n5782_0_0j0 : SpanFeatureComponent (atomOwner ⟨5782,by decide⟩) 129 (⟨217157079,335544320,by decide,by decide⟩ : ℚ) (⟨894673,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5782_0_0v (by simp) n5782_0_0t0
private theorem n5782_0_0j1 : SpanFeatureComponent (atomOwner ⟨5782,by decide⟩) 129 (⟨217157079,335544320,by decide,by decide⟩ : ℚ) (⟨894673,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5782_0_0v (by simp) n5782_0_0t1
private theorem n5782_0_0j2 : SpanFeatureComponent (atomOwner ⟨5782,by decide⟩) 129 (⟨217157079,335544320,by decide,by decide⟩ : ℚ) (⟨894673,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5782_0_0v (by simp) n5782_0_0t2
private theorem n5782_0_0j3 : SpanFeatureComponent (atomOwner ⟨5782,by decide⟩) 129 (⟨217157079,335544320,by decide,by decide⟩ : ℚ) (⟨894673,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5782_0_0v (by simp) n5782_0_0t3
private theorem n5782_0_0j5 : SpanFeatureComponent (atomOwner ⟨5782,by decide⟩) 129 (⟨217157079,335544320,by decide,by decide⟩ : ℚ) (⟨894673,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5782_0_0v (by simp) n5782_0_0t5
private theorem n5782_0_0j6 : SpanFeatureComponent (atomOwner ⟨5782,by decide⟩) 129 (⟨217157079,335544320,by decide,by decide⟩ : ℚ) (⟨894673,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5782_0_0v (fun _ => activeSpan129) n5782_0_0t6
private theorem n5782_0_0j7 : SpanFeatureComponent (atomOwner ⟨5782,by decide⟩) 129 (⟨217157079,335544320,by decide,by decide⟩ : ℚ) (⟨894673,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5782_0_0v (by simp) n5782_0_0t7
private theorem n5782_0_0j8 : SpanFeatureComponent (atomOwner ⟨5782,by decide⟩) 129 (⟨217157079,335544320,by decide,by decide⟩ : ℚ) (⟨894673,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5782_0_0v (by simp) n5782_0_0t8
private theorem n5782_0_0j9 : SpanFeatureComponent (atomOwner ⟨5782,by decide⟩) 129 (⟨217157079,335544320,by decide,by decide⟩ : ℚ) (⟨894673,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5782_0_0v (by simp) n5782_0_0t9
private theorem n5782_0_0j4 : SpanFeatureComponent (atomOwner ⟨5782,by decide⟩) 129 (⟨217157079,335544320,by decide,by decide⟩ : ℚ) (⟨894673,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5782_valid endpointValue5783_valid endpointPass5782_4
private theorem n5782_0_0j10 : SpanFeatureComponent (atomOwner ⟨5782,by decide⟩) 129 (⟨217157079,335544320,by decide,by decide⟩ : ℚ) (⟨894673,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5782_valid endpointValue5783_valid endpointPass5782_10
theorem atomReplay5782 : Numerics.SpanFeatureBounds (atomOwner ⟨5782,by decide⟩) (atomSpan ⟨5782,by decide⟩) (atomLeft ⟨5782,by decide⟩) (atomRight ⟨5782,by decide⟩) := by
  have hs : atomSpan ⟨5782,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5782,by decide⟩ = (⟨217157079,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5782,by decide⟩ = (⟨894673,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5782_0_0j0
  · exact n5782_0_0j1
  · exact n5782_0_0j2
  · exact n5782_0_0j3
  · exact n5782_0_0j4
  · exact n5782_0_0j5
  · exact n5782_0_0j6
  · exact n5782_0_0j7
  · exact n5782_0_0j8
  · exact n5782_0_0j9
  · exact n5782_0_0j10
private theorem n5783_0_0j0 : SpanFeatureComponent (atomOwner ⟨5783,by decide⟩) 129 (⟨894673,1382400,by decide,by decide⟩ : ℚ) (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5783_0_0v (by simp) n5783_0_0t0
private theorem n5783_0_0j1 : SpanFeatureComponent (atomOwner ⟨5783,by decide⟩) 129 (⟨894673,1382400,by decide,by decide⟩ : ℚ) (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5783_0_0v (by simp) n5783_0_0t1
private theorem n5783_0_0j2 : SpanFeatureComponent (atomOwner ⟨5783,by decide⟩) 129 (⟨894673,1382400,by decide,by decide⟩ : ℚ) (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5783_0_0v (by simp) n5783_0_0t2
private theorem n5783_0_0j3 : SpanFeatureComponent (atomOwner ⟨5783,by decide⟩) 129 (⟨894673,1382400,by decide,by decide⟩ : ℚ) (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5783_0_0v (by simp) n5783_0_0t3
private theorem n5783_0_0j5 : SpanFeatureComponent (atomOwner ⟨5783,by decide⟩) 129 (⟨894673,1382400,by decide,by decide⟩ : ℚ) (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5783_0_0v (by simp) n5783_0_0t5
private theorem n5783_0_0j6 : SpanFeatureComponent (atomOwner ⟨5783,by decide⟩) 129 (⟨894673,1382400,by decide,by decide⟩ : ℚ) (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5783_0_0v (fun _ => activeSpan129) n5783_0_0t6
private theorem n5783_0_0j7 : SpanFeatureComponent (atomOwner ⟨5783,by decide⟩) 129 (⟨894673,1382400,by decide,by decide⟩ : ℚ) (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5783_0_0v (by simp) n5783_0_0t7
private theorem n5783_0_0j8 : SpanFeatureComponent (atomOwner ⟨5783,by decide⟩) 129 (⟨894673,1382400,by decide,by decide⟩ : ℚ) (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5783_0_0v (by simp) n5783_0_0t8
private theorem n5783_0_0j9 : SpanFeatureComponent (atomOwner ⟨5783,by decide⟩) 129 (⟨894673,1382400,by decide,by decide⟩ : ℚ) (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5783_0_0v (by simp) n5783_0_0t9
private theorem n5783_0_0j4 : SpanFeatureComponent (atomOwner ⟨5783,by decide⟩) 129 (⟨894673,1382400,by decide,by decide⟩ : ℚ) (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5783_valid endpointValue5784_valid endpointPass5783_4
private theorem n5783_0_0j10 : SpanFeatureComponent (atomOwner ⟨5783,by decide⟩) 129 (⟨894673,1382400,by decide,by decide⟩ : ℚ) (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5783_valid endpointValue5784_valid endpointPass5783_10
theorem atomReplay5783 : Numerics.SpanFeatureBounds (atomOwner ⟨5783,by decide⟩) (atomSpan ⟨5783,by decide⟩) (atomLeft ⟨5783,by decide⟩) (atomRight ⟨5783,by decide⟩) := by
  have hs : atomSpan ⟨5783,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5783,by decide⟩ = (⟨894673,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5783,by decide⟩ = (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5783_0_0j0
  · exact n5783_0_0j1
  · exact n5783_0_0j2
  · exact n5783_0_0j3
  · exact n5783_0_0j4
  · exact n5783_0_0j5
  · exact n5783_0_0j6
  · exact n5783_0_0j7
  · exact n5783_0_0j8
  · exact n5783_0_0j9
  · exact n5783_0_0j10
private theorem n5784_0_0j0 : SpanFeatureComponent (atomOwner ⟨5784,by decide⟩) 129 (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) (⟨135729277,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5784_0_0v (by simp) n5784_0_0t0
private theorem n5784_0_0j1 : SpanFeatureComponent (atomOwner ⟨5784,by decide⟩) 129 (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) (⟨135729277,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5784_0_0v (by simp) n5784_0_0t1
private theorem n5784_0_0j2 : SpanFeatureComponent (atomOwner ⟨5784,by decide⟩) 129 (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) (⟨135729277,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5784_0_0v (by simp) n5784_0_0t2
private theorem n5784_0_0j3 : SpanFeatureComponent (atomOwner ⟨5784,by decide⟩) 129 (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) (⟨135729277,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5784_0_0v (by simp) n5784_0_0t3
private theorem n5784_0_0j5 : SpanFeatureComponent (atomOwner ⟨5784,by decide⟩) 129 (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) (⟨135729277,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5784_0_0v (by simp) n5784_0_0t5
private theorem n5784_0_0j6 : SpanFeatureComponent (atomOwner ⟨5784,by decide⟩) 129 (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) (⟨135729277,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5784_0_0v (fun _ => activeSpan129) n5784_0_0t6
private theorem n5784_0_0j7 : SpanFeatureComponent (atomOwner ⟨5784,by decide⟩) 129 (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) (⟨135729277,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5784_0_0v (by simp) n5784_0_0t7
private theorem n5784_0_0j8 : SpanFeatureComponent (atomOwner ⟨5784,by decide⟩) 129 (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) (⟨135729277,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5784_0_0v (by simp) n5784_0_0t8
private theorem n5784_0_0j9 : SpanFeatureComponent (atomOwner ⟨5784,by decide⟩) 129 (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) (⟨135729277,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5784_0_0v (by simp) n5784_0_0t9
private theorem n5784_0_0j4 : SpanFeatureComponent (atomOwner ⟨5784,by decide⟩) 129 (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) (⟨135729277,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5784_valid endpointValue5785_valid endpointPass5784_4
private theorem n5784_0_0j10 : SpanFeatureComponent (atomOwner ⟨5784,by decide⟩) 129 (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) (⟨135729277,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5784_valid endpointValue5785_valid endpointPass5784_10
theorem atomReplay5784 : Numerics.SpanFeatureBounds (atomOwner ⟨5784,by decide⟩) (atomSpan ⟨5784,by decide⟩) (atomLeft ⟨5784,by decide⟩) (atomRight ⟨5784,by decide⟩) := by
  have hs : atomSpan ⟨5784,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5784,by decide⟩ = (⟨5863416851,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5784,by decide⟩ = (⟨135729277,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5784_0_0j0
  · exact n5784_0_0j1
  · exact n5784_0_0j2
  · exact n5784_0_0j3
  · exact n5784_0_0j4
  · exact n5784_0_0j5
  · exact n5784_0_0j6
  · exact n5784_0_0j7
  · exact n5784_0_0j8
  · exact n5784_0_0j9
  · exact n5784_0_0j10
private theorem n5785_0_0j0 : SpanFeatureComponent (atomOwner ⟨5785,by decide⟩) 129 (⟨135729277,209715200,by decide,by decide⟩ : ℚ) (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5785_0_0v (by simp) n5785_0_0t0
private theorem n5785_0_0j1 : SpanFeatureComponent (atomOwner ⟨5785,by decide⟩) 129 (⟨135729277,209715200,by decide,by decide⟩ : ℚ) (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5785_0_0v (by simp) n5785_0_0t1
private theorem n5785_0_0j2 : SpanFeatureComponent (atomOwner ⟨5785,by decide⟩) 129 (⟨135729277,209715200,by decide,by decide⟩ : ℚ) (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5785_0_0v (by simp) n5785_0_0t2
private theorem n5785_0_0j3 : SpanFeatureComponent (atomOwner ⟨5785,by decide⟩) 129 (⟨135729277,209715200,by decide,by decide⟩ : ℚ) (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5785_0_0v (by simp) n5785_0_0t3
private theorem n5785_0_0j5 : SpanFeatureComponent (atomOwner ⟨5785,by decide⟩) 129 (⟨135729277,209715200,by decide,by decide⟩ : ℚ) (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5785_0_0v (by simp) n5785_0_0t5
private theorem n5785_0_0j6 : SpanFeatureComponent (atomOwner ⟨5785,by decide⟩) 129 (⟨135729277,209715200,by decide,by decide⟩ : ℚ) (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5785_0_0v (fun _ => activeSpan129) n5785_0_0t6
private theorem n5785_0_0j7 : SpanFeatureComponent (atomOwner ⟨5785,by decide⟩) 129 (⟨135729277,209715200,by decide,by decide⟩ : ℚ) (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5785_0_0v (by simp) n5785_0_0t7
private theorem n5785_0_0j8 : SpanFeatureComponent (atomOwner ⟨5785,by decide⟩) 129 (⟨135729277,209715200,by decide,by decide⟩ : ℚ) (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5785_0_0v (by simp) n5785_0_0t8
private theorem n5785_0_0j9 : SpanFeatureComponent (atomOwner ⟨5785,by decide⟩) 129 (⟨135729277,209715200,by decide,by decide⟩ : ℚ) (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5785_0_0v (by simp) n5785_0_0t9
private theorem n5785_0_0j4 : SpanFeatureComponent (atomOwner ⟨5785,by decide⟩) 129 (⟨135729277,209715200,by decide,by decide⟩ : ℚ) (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5785_valid endpointValue5786_valid endpointPass5785_4
private theorem n5785_0_0j10 : SpanFeatureComponent (atomOwner ⟨5785,by decide⟩) 129 (⟨135729277,209715200,by decide,by decide⟩ : ℚ) (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5785_valid endpointValue5786_valid endpointPass5785_10
theorem atomReplay5785 : Numerics.SpanFeatureBounds (atomOwner ⟨5785,by decide⟩) (atomSpan ⟨5785,by decide⟩) (atomLeft ⟨5785,by decide⟩) (atomRight ⟨5785,by decide⟩) := by
  have hs : atomSpan ⟨5785,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5785,by decide⟩ = (⟨135729277,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5785,by decide⟩ = (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5785_0_0j0
  · exact n5785_0_0j1
  · exact n5785_0_0j2
  · exact n5785_0_0j3
  · exact n5785_0_0j4
  · exact n5785_0_0j5
  · exact n5785_0_0j6
  · exact n5785_0_0j7
  · exact n5785_0_0j8
  · exact n5785_0_0j9
  · exact n5785_0_0j10
private theorem n5786_0_0j0 : SpanFeatureComponent (atomOwner ⟨5786,by decide⟩) 129 (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) (⟨91620011,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5786_0_0v (by simp) n5786_0_0t0
private theorem n5786_0_0j1 : SpanFeatureComponent (atomOwner ⟨5786,by decide⟩) 129 (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) (⟨91620011,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5786_0_0v (by simp) n5786_0_0t1
private theorem n5786_0_0j2 : SpanFeatureComponent (atomOwner ⟨5786,by decide⟩) 129 (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) (⟨91620011,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5786_0_0v (by simp) n5786_0_0t2
private theorem n5786_0_0j3 : SpanFeatureComponent (atomOwner ⟨5786,by decide⟩) 129 (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) (⟨91620011,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5786_0_0v (by simp) n5786_0_0t3
private theorem n5786_0_0j5 : SpanFeatureComponent (atomOwner ⟨5786,by decide⟩) 129 (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) (⟨91620011,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5786_0_0v (by simp) n5786_0_0t5
private theorem n5786_0_0j6 : SpanFeatureComponent (atomOwner ⟨5786,by decide⟩) 129 (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) (⟨91620011,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5786_0_0v (fun _ => activeSpan129) n5786_0_0t6
private theorem n5786_0_0j7 : SpanFeatureComponent (atomOwner ⟨5786,by decide⟩) 129 (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) (⟨91620011,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5786_0_0v (by simp) n5786_0_0t7
private theorem n5786_0_0j8 : SpanFeatureComponent (atomOwner ⟨5786,by decide⟩) 129 (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) (⟨91620011,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5786_0_0v (by simp) n5786_0_0t8
private theorem n5786_0_0j9 : SpanFeatureComponent (atomOwner ⟨5786,by decide⟩) 129 (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) (⟨91620011,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5786_0_0v (by simp) n5786_0_0t9
private theorem n5786_0_0j4 : SpanFeatureComponent (atomOwner ⟨5786,by decide⟩) 129 (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) (⟨91620011,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5786_valid endpointValue5787_valid endpointPass5786_4
private theorem n5786_0_0j10 : SpanFeatureComponent (atomOwner ⟨5786,by decide⟩) 129 (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) (⟨91620011,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5786_valid endpointValue5787_valid endpointPass5786_10
theorem atomReplay5786 : Numerics.SpanFeatureBounds (atomOwner ⟨5786,by decide⟩) (atomSpan ⟨5786,by decide⟩) (atomLeft ⟨5786,by decide⟩) (atomRight ⟨5786,by decide⟩) := by
  have hs : atomSpan ⟨5786,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5786,by decide⟩ = (⟨29317963589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5786,by decide⟩ = (⟨91620011,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5786_0_0j0
  · exact n5786_0_0j1
  · exact n5786_0_0j2
  · exact n5786_0_0j3
  · exact n5786_0_0j4
  · exact n5786_0_0j5
  · exact n5786_0_0j6
  · exact n5786_0_0j7
  · exact n5786_0_0j8
  · exact n5786_0_0j9
  · exact n5786_0_0j10
private theorem n5787_0_0j0 : SpanFeatureComponent (atomOwner ⟨5787,by decide⟩) 129 (⟨91620011,141557760,by decide,by decide⟩ : ℚ) (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5787_0_0v (by simp) n5787_0_0t0
private theorem n5787_0_0j1 : SpanFeatureComponent (atomOwner ⟨5787,by decide⟩) 129 (⟨91620011,141557760,by decide,by decide⟩ : ℚ) (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5787_0_0v (by simp) n5787_0_0t1
private theorem n5787_0_0j2 : SpanFeatureComponent (atomOwner ⟨5787,by decide⟩) 129 (⟨91620011,141557760,by decide,by decide⟩ : ℚ) (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5787_0_0v (by simp) n5787_0_0t2
private theorem n5787_0_0j3 : SpanFeatureComponent (atomOwner ⟨5787,by decide⟩) 129 (⟨91620011,141557760,by decide,by decide⟩ : ℚ) (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5787_0_0v (by simp) n5787_0_0t3
private theorem n5787_0_0j5 : SpanFeatureComponent (atomOwner ⟨5787,by decide⟩) 129 (⟨91620011,141557760,by decide,by decide⟩ : ℚ) (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5787_0_0v (by simp) n5787_0_0t5
private theorem n5787_0_0j6 : SpanFeatureComponent (atomOwner ⟨5787,by decide⟩) 129 (⟨91620011,141557760,by decide,by decide⟩ : ℚ) (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5787_0_0v (fun _ => activeSpan129) n5787_0_0t6
private theorem n5787_0_0j7 : SpanFeatureComponent (atomOwner ⟨5787,by decide⟩) 129 (⟨91620011,141557760,by decide,by decide⟩ : ℚ) (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5787_0_0v (by simp) n5787_0_0t7
private theorem n5787_0_0j8 : SpanFeatureComponent (atomOwner ⟨5787,by decide⟩) 129 (⟨91620011,141557760,by decide,by decide⟩ : ℚ) (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5787_0_0v (by simp) n5787_0_0t8
private theorem n5787_0_0j9 : SpanFeatureComponent (atomOwner ⟨5787,by decide⟩) 129 (⟨91620011,141557760,by decide,by decide⟩ : ℚ) (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5787_0_0v (by simp) n5787_0_0t9
private theorem n5787_0_0j4 : SpanFeatureComponent (atomOwner ⟨5787,by decide⟩) 129 (⟨91620011,141557760,by decide,by decide⟩ : ℚ) (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5787_valid endpointValue5788_valid endpointPass5787_4
private theorem n5787_0_0j10 : SpanFeatureComponent (atomOwner ⟨5787,by decide⟩) 129 (⟨91620011,141557760,by decide,by decide⟩ : ℚ) (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5787_valid endpointValue5788_valid endpointPass5787_10
theorem atomReplay5787 : Numerics.SpanFeatureBounds (atomOwner ⟨5787,by decide⟩) (atomSpan ⟨5787,by decide⟩) (atomLeft ⟨5787,by decide⟩) (atomRight ⟨5787,by decide⟩) := by
  have hs : atomSpan ⟨5787,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5787,by decide⟩ = (⟨91620011,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5787,by decide⟩ = (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5787_0_0j0
  · exact n5787_0_0j1
  · exact n5787_0_0j2
  · exact n5787_0_0j3
  · exact n5787_0_0j4
  · exact n5787_0_0j5
  · exact n5787_0_0j6
  · exact n5787_0_0j7
  · exact n5787_0_0j8
  · exact n5787_0_0j9
  · exact n5787_0_0j10
private theorem n5788_0_0j0 : SpanFeatureComponent (atomOwner ⟨5788,by decide⟩) 129 (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5788_0_0v (by simp) n5788_0_0t0
private theorem n5788_0_0j1 : SpanFeatureComponent (atomOwner ⟨5788,by decide⟩) 129 (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5788_0_0v (by simp) n5788_0_0t1
private theorem n5788_0_0j2 : SpanFeatureComponent (atomOwner ⟨5788,by decide⟩) 129 (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5788_0_0v (by simp) n5788_0_0t2
private theorem n5788_0_0j3 : SpanFeatureComponent (atomOwner ⟨5788,by decide⟩) 129 (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5788_0_0v (by simp) n5788_0_0t3
private theorem n5788_0_0j5 : SpanFeatureComponent (atomOwner ⟨5788,by decide⟩) 129 (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5788_0_0v (by simp) n5788_0_0t5
private theorem n5788_0_0j6 : SpanFeatureComponent (atomOwner ⟨5788,by decide⟩) 129 (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5788_0_0v (fun _ => activeSpan129) n5788_0_0t6
private theorem n5788_0_0j7 : SpanFeatureComponent (atomOwner ⟨5788,by decide⟩) 129 (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5788_0_0v (by simp) n5788_0_0t7
private theorem n5788_0_0j8 : SpanFeatureComponent (atomOwner ⟨5788,by decide⟩) 129 (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5788_0_0v (by simp) n5788_0_0t8
private theorem n5788_0_0j9 : SpanFeatureComponent (atomOwner ⟨5788,by decide⟩) 129 (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5788_0_0v (by simp) n5788_0_0t9
private theorem n5788_0_0j4 : SpanFeatureComponent (atomOwner ⟨5788,by decide⟩) 129 (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5788_valid endpointValue5789_valid endpointPass5788_4
private theorem n5788_0_0j10 : SpanFeatureComponent (atomOwner ⟨5788,by decide⟩) 129 (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5788_valid endpointValue5789_valid endpointPass5788_10
theorem atomReplay5788 : Numerics.SpanFeatureBounds (atomOwner ⟨5788,by decide⟩) (atomSpan ⟨5788,by decide⟩) (atomLeft ⟨5788,by decide⟩) (atomRight ⟨5788,by decide⟩) := by
  have hs : atomSpan ⟨5788,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5788,by decide⟩ = (⟨1085883097,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5788,by decide⟩ = (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5788_0_0j0
  · exact n5788_0_0j1
  · exact n5788_0_0j2
  · exact n5788_0_0j3
  · exact n5788_0_0j4
  · exact n5788_0_0j5
  · exact n5788_0_0j6
  · exact n5788_0_0j7
  · exact n5788_0_0j8
  · exact n5788_0_0j9
  · exact n5788_0_0j10
private theorem n5789_0_0j0 : SpanFeatureComponent (atomOwner ⟨5789,by decide⟩) 129 (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5789_0_0v (by simp) n5789_0_0t0
private theorem n5789_0_0j1 : SpanFeatureComponent (atomOwner ⟨5789,by decide⟩) 129 (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5789_0_0v (by simp) n5789_0_0t1
private theorem n5789_0_0j2 : SpanFeatureComponent (atomOwner ⟨5789,by decide⟩) 129 (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5789_0_0v (by simp) n5789_0_0t2
private theorem n5789_0_0j3 : SpanFeatureComponent (atomOwner ⟨5789,by decide⟩) 129 (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5789_0_0v (by simp) n5789_0_0t3
private theorem n5789_0_0j5 : SpanFeatureComponent (atomOwner ⟨5789,by decide⟩) 129 (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5789_0_0v (by simp) n5789_0_0t5
private theorem n5789_0_0j6 : SpanFeatureComponent (atomOwner ⟨5789,by decide⟩) 129 (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5789_0_0v (fun _ => activeSpan129) n5789_0_0t6
private theorem n5789_0_0j7 : SpanFeatureComponent (atomOwner ⟨5789,by decide⟩) 129 (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5789_0_0v (by simp) n5789_0_0t7
private theorem n5789_0_0j8 : SpanFeatureComponent (atomOwner ⟨5789,by decide⟩) 129 (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5789_0_0v (by simp) n5789_0_0t8
private theorem n5789_0_0j9 : SpanFeatureComponent (atomOwner ⟨5789,by decide⟩) 129 (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5789_0_0v (by simp) n5789_0_0t9
private theorem n5789_0_0j4 : SpanFeatureComponent (atomOwner ⟨5789,by decide⟩) 129 (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5789_valid endpointValue5790_valid endpointPass5789_4
private theorem n5789_0_0j10 : SpanFeatureComponent (atomOwner ⟨5789,by decide⟩) 129 (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5789_valid endpointValue5790_valid endpointPass5789_10
theorem atomReplay5789 : Numerics.SpanFeatureBounds (atomOwner ⟨5789,by decide⟩) (atomSpan ⟨5789,by decide⟩) (atomLeft ⟨5789,by decide⟩) (atomRight ⟨5789,by decide⟩) := by
  have hs : atomSpan ⟨5789,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5789,by decide⟩ = (⟨732982097,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5789,by decide⟩ = (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5789_0_0j0
  · exact n5789_0_0j1
  · exact n5789_0_0j2
  · exact n5789_0_0j3
  · exact n5789_0_0j4
  · exact n5789_0_0j5
  · exact n5789_0_0j6
  · exact n5789_0_0j7
  · exact n5789_0_0j8
  · exact n5789_0_0j9
  · exact n5789_0_0j10
private theorem n5790_0_0j0 : SpanFeatureComponent (atomOwner ⟨5790,by decide⟩) 129 (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) (⟨2120961,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5790_0_0v (by simp) n5790_0_0t0
private theorem n5790_0_0j1 : SpanFeatureComponent (atomOwner ⟨5790,by decide⟩) 129 (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) (⟨2120961,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5790_0_0v (by simp) n5790_0_0t1
private theorem n5790_0_0j2 : SpanFeatureComponent (atomOwner ⟨5790,by decide⟩) 129 (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) (⟨2120961,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5790_0_0v (by simp) n5790_0_0t2
private theorem n5790_0_0j3 : SpanFeatureComponent (atomOwner ⟨5790,by decide⟩) 129 (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) (⟨2120961,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5790_0_0v (by simp) n5790_0_0t3
private theorem n5790_0_0j5 : SpanFeatureComponent (atomOwner ⟨5790,by decide⟩) 129 (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) (⟨2120961,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5790_0_0v (by simp) n5790_0_0t5
private theorem n5790_0_0j6 : SpanFeatureComponent (atomOwner ⟨5790,by decide⟩) 129 (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) (⟨2120961,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5790_0_0v (fun _ => activeSpan129) n5790_0_0t6
private theorem n5790_0_0j7 : SpanFeatureComponent (atomOwner ⟨5790,by decide⟩) 129 (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) (⟨2120961,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5790_0_0v (by simp) n5790_0_0t7
private theorem n5790_0_0j8 : SpanFeatureComponent (atomOwner ⟨5790,by decide⟩) 129 (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) (⟨2120961,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5790_0_0v (by simp) n5790_0_0t8
private theorem n5790_0_0j9 : SpanFeatureComponent (atomOwner ⟨5790,by decide⟩) 129 (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) (⟨2120961,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5790_0_0v (by simp) n5790_0_0t9
private theorem n5790_0_0j4 : SpanFeatureComponent (atomOwner ⟨5790,by decide⟩) 129 (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) (⟨2120961,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5790_valid endpointValue5791_valid endpointPass5790_4
private theorem n5790_0_0j10 : SpanFeatureComponent (atomOwner ⟨5790,by decide⟩) 129 (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) (⟨2120961,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5790_valid endpointValue5791_valid endpointPass5790_10
theorem atomReplay5790 : Numerics.SpanFeatureBounds (atomOwner ⟨5790,by decide⟩) (atomSpan ⟨5790,by decide⟩) (atomLeft ⟨5790,by decide⟩) (atomRight ⟨5790,by decide⟩) := by
  have hs : atomSpan ⟨5790,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5790,by decide⟩ = (⟨29319724297,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5790,by decide⟩ = (⟨2120961,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5790_0_0j0
  · exact n5790_0_0j1
  · exact n5790_0_0j2
  · exact n5790_0_0j3
  · exact n5790_0_0j4
  · exact n5790_0_0j5
  · exact n5790_0_0j6
  · exact n5790_0_0j7
  · exact n5790_0_0j8
  · exact n5790_0_0j9
  · exact n5790_0_0j10
private theorem n5791_0_0j0 : SpanFeatureComponent (atomOwner ⟨5791,by decide⟩) 129 (⟨2120961,3276800,by decide,by decide⟩ : ℚ) (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5791_0_0v (by simp) n5791_0_0t0
private theorem n5791_0_0j1 : SpanFeatureComponent (atomOwner ⟨5791,by decide⟩) 129 (⟨2120961,3276800,by decide,by decide⟩ : ℚ) (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5791_0_0v (by simp) n5791_0_0t1
private theorem n5791_0_0j2 : SpanFeatureComponent (atomOwner ⟨5791,by decide⟩) 129 (⟨2120961,3276800,by decide,by decide⟩ : ℚ) (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5791_0_0v (by simp) n5791_0_0t2
private theorem n5791_0_0j3 : SpanFeatureComponent (atomOwner ⟨5791,by decide⟩) 129 (⟨2120961,3276800,by decide,by decide⟩ : ℚ) (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5791_0_0v (by simp) n5791_0_0t3
private theorem n5791_0_0j5 : SpanFeatureComponent (atomOwner ⟨5791,by decide⟩) 129 (⟨2120961,3276800,by decide,by decide⟩ : ℚ) (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5791_0_0v (by simp) n5791_0_0t5
private theorem n5791_0_0j6 : SpanFeatureComponent (atomOwner ⟨5791,by decide⟩) 129 (⟨2120961,3276800,by decide,by decide⟩ : ℚ) (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5791_0_0v (fun _ => activeSpan129) n5791_0_0t6
private theorem n5791_0_0j7 : SpanFeatureComponent (atomOwner ⟨5791,by decide⟩) 129 (⟨2120961,3276800,by decide,by decide⟩ : ℚ) (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5791_0_0v (by simp) n5791_0_0t7
private theorem n5791_0_0j8 : SpanFeatureComponent (atomOwner ⟨5791,by decide⟩) 129 (⟨2120961,3276800,by decide,by decide⟩ : ℚ) (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5791_0_0v (by simp) n5791_0_0t8
private theorem n5791_0_0j9 : SpanFeatureComponent (atomOwner ⟨5791,by decide⟩) 129 (⟨2120961,3276800,by decide,by decide⟩ : ℚ) (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5791_0_0v (by simp) n5791_0_0t9
private theorem n5791_0_0j4 : SpanFeatureComponent (atomOwner ⟨5791,by decide⟩) 129 (⟨2120961,3276800,by decide,by decide⟩ : ℚ) (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5791_valid endpointValue5792_valid endpointPass5791_4
private theorem n5791_0_0j10 : SpanFeatureComponent (atomOwner ⟨5791,by decide⟩) 129 (⟨2120961,3276800,by decide,by decide⟩ : ℚ) (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5791_valid endpointValue5792_valid endpointPass5791_10
theorem atomReplay5791 : Numerics.SpanFeatureBounds (atomOwner ⟨5791,by decide⟩) (atomSpan ⟨5791,by decide⟩) (atomLeft ⟨5791,by decide⟩) (atomRight ⟨5791,by decide⟩) := by
  have hs : atomSpan ⟨5791,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5791,by decide⟩ = (⟨2120961,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5791,by decide⟩ = (⟨1172824223,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5791_0_0j0
  · exact n5791_0_0j1
  · exact n5791_0_0j2
  · exact n5791_0_0j3
  · exact n5791_0_0j4
  · exact n5791_0_0j5
  · exact n5791_0_0j6
  · exact n5791_0_0j7
  · exact n5791_0_0j8
  · exact n5791_0_0j9
  · exact n5791_0_0j10

theorem replayPart180 : CoversIndices AtomReplayed 5760 5792 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5760 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5760
  · intro h
    exact atomReplay5761
  · intro h
    exact atomReplay5762
  · intro h
    exact atomReplay5763
  · intro h
    exact atomReplay5764
  · intro h
    exact atomReplay5765
  · intro h
    exact atomReplay5766
  · intro h
    exact atomReplay5767
  · intro h
    exact atomReplay5768
  · intro h
    exact atomReplay5769
  · intro h
    exact atomReplay5770
  · intro h
    exact atomReplay5771
  · intro h
    exact atomReplay5772
  · intro h
    exact atomReplay5773
  · intro h
    exact atomReplay5774
  · intro h
    exact atomReplay5775
  · intro h
    exact atomReplay5776
  · intro h
    exact atomReplay5777
  · intro h
    exact atomReplay5778
  · intro h
    exact atomReplay5779
  · intro h
    exact atomReplay5780
  · intro h
    exact atomReplay5781
  · intro h
    exact atomReplay5782
  · intro h
    exact atomReplay5783
  · intro h
    exact atomReplay5784
  · intro h
    exact atomReplay5785
  · intro h
    exact atomReplay5786
  · intro h
    exact atomReplay5787
  · intro h
    exact atomReplay5788
  · intro h
    exact atomReplay5789
  · intro h
    exact atomReplay5790
  · intro h
    exact atomReplay5791
end Frankl.CertificateFeature
