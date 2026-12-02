import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part197
import Frankl.CertificateFeatureReplay.Part195
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6304_0_0j0 : SpanFeatureComponent (atomOwner ⟨6304,by decide⟩) 130 (⟨460859869,707788800,by decide,by decide⟩ : ℚ) (⟨218484509,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6304_0_0v (by simp) n6304_0_0t0
private theorem n6304_0_0j1 : SpanFeatureComponent (atomOwner ⟨6304,by decide⟩) 130 (⟨460859869,707788800,by decide,by decide⟩ : ℚ) (⟨218484509,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6304_0_0v (by simp) n6304_0_0t1
private theorem n6304_0_0j2 : SpanFeatureComponent (atomOwner ⟨6304,by decide⟩) 130 (⟨460859869,707788800,by decide,by decide⟩ : ℚ) (⟨218484509,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6304_0_0v (by simp) n6304_0_0t2
private theorem n6304_0_0j3 : SpanFeatureComponent (atomOwner ⟨6304,by decide⟩) 130 (⟨460859869,707788800,by decide,by decide⟩ : ℚ) (⟨218484509,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6304_0_0v (by simp) n6304_0_0t3
private theorem n6304_0_0j5 : SpanFeatureComponent (atomOwner ⟨6304,by decide⟩) 130 (⟨460859869,707788800,by decide,by decide⟩ : ℚ) (⟨218484509,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6304_0_0v (by simp) n6304_0_0t5
private theorem n6304_0_0j6 : SpanFeatureComponent (atomOwner ⟨6304,by decide⟩) 130 (⟨460859869,707788800,by decide,by decide⟩ : ℚ) (⟨218484509,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6304_0_0v (fun _ => activeSpan130) n6304_0_0t6
private theorem n6304_0_0j7 : SpanFeatureComponent (atomOwner ⟨6304,by decide⟩) 130 (⟨460859869,707788800,by decide,by decide⟩ : ℚ) (⟨218484509,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6304_0_0v (by simp) n6304_0_0t7
private theorem n6304_0_0j8 : SpanFeatureComponent (atomOwner ⟨6304,by decide⟩) 130 (⟨460859869,707788800,by decide,by decide⟩ : ℚ) (⟨218484509,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6304_0_0v (by simp) n6304_0_0t8
private theorem n6304_0_0j9 : SpanFeatureComponent (atomOwner ⟨6304,by decide⟩) 130 (⟨460859869,707788800,by decide,by decide⟩ : ℚ) (⟨218484509,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6304_0_0v (by simp) n6304_0_0t9
private theorem n6304_0_0j4 : SpanFeatureComponent (atomOwner ⟨6304,by decide⟩) 130 (⟨460859869,707788800,by decide,by decide⟩ : ℚ) (⟨218484509,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6304_valid endpointValue6305_valid endpointPass6304_4
private theorem n6304_0_0j10 : SpanFeatureComponent (atomOwner ⟨6304,by decide⟩) 130 (⟨460859869,707788800,by decide,by decide⟩ : ℚ) (⟨218484509,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6304_valid endpointValue6305_valid endpointPass6304_10
theorem atomReplay6304 : Numerics.SpanFeatureBounds (atomOwner ⟨6304,by decide⟩) (atomSpan ⟨6304,by decide⟩) (atomLeft ⟨6304,by decide⟩) (atomRight ⟨6304,by decide⟩) := by
  have hs : atomSpan ⟨6304,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6304,by decide⟩ = (⟨460859869,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6304,by decide⟩ = (⟨218484509,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6304_0_0j0
  · exact n6304_0_0j1
  · exact n6304_0_0j2
  · exact n6304_0_0j3
  · exact n6304_0_0j4
  · exact n6304_0_0j5
  · exact n6304_0_0j6
  · exact n6304_0_0j7
  · exact n6304_0_0j8
  · exact n6304_0_0j9
  · exact n6304_0_0j10
private theorem n6305_0_0j0 : SpanFeatureComponent (atomOwner ⟨6305,by decide⟩) 130 (⟨218484509,335544320,by decide,by decide⟩ : ℚ) (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6305_0_0v (by simp) n6305_0_0t0
private theorem n6305_0_0j1 : SpanFeatureComponent (atomOwner ⟨6305,by decide⟩) 130 (⟨218484509,335544320,by decide,by decide⟩ : ℚ) (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6305_0_0v (by simp) n6305_0_0t1
private theorem n6305_0_0j2 : SpanFeatureComponent (atomOwner ⟨6305,by decide⟩) 130 (⟨218484509,335544320,by decide,by decide⟩ : ℚ) (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6305_0_0v (by simp) n6305_0_0t2
private theorem n6305_0_0j3 : SpanFeatureComponent (atomOwner ⟨6305,by decide⟩) 130 (⟨218484509,335544320,by decide,by decide⟩ : ℚ) (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6305_0_0v (by simp) n6305_0_0t3
private theorem n6305_0_0j5 : SpanFeatureComponent (atomOwner ⟨6305,by decide⟩) 130 (⟨218484509,335544320,by decide,by decide⟩ : ℚ) (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6305_0_0v (by simp) n6305_0_0t5
private theorem n6305_0_0j6 : SpanFeatureComponent (atomOwner ⟨6305,by decide⟩) 130 (⟨218484509,335544320,by decide,by decide⟩ : ℚ) (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6305_0_0v (fun _ => activeSpan130) n6305_0_0t6
private theorem n6305_0_0j7 : SpanFeatureComponent (atomOwner ⟨6305,by decide⟩) 130 (⟨218484509,335544320,by decide,by decide⟩ : ℚ) (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6305_0_0v (by simp) n6305_0_0t7
private theorem n6305_0_0j8 : SpanFeatureComponent (atomOwner ⟨6305,by decide⟩) 130 (⟨218484509,335544320,by decide,by decide⟩ : ℚ) (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6305_0_0v (by simp) n6305_0_0t8
private theorem n6305_0_0j9 : SpanFeatureComponent (atomOwner ⟨6305,by decide⟩) 130 (⟨218484509,335544320,by decide,by decide⟩ : ℚ) (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6305_0_0v (by simp) n6305_0_0t9
private theorem n6305_0_0j4 : SpanFeatureComponent (atomOwner ⟨6305,by decide⟩) 130 (⟨218484509,335544320,by decide,by decide⟩ : ℚ) (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6305_valid endpointValue6306_valid endpointPass6305_4
private theorem n6305_0_0j10 : SpanFeatureComponent (atomOwner ⟨6305,by decide⟩) 130 (⟨218484509,335544320,by decide,by decide⟩ : ℚ) (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6305_valid endpointValue6306_valid endpointPass6305_10
theorem atomReplay6305 : Numerics.SpanFeatureBounds (atomOwner ⟨6305,by decide⟩) (atomSpan ⟨6305,by decide⟩) (atomLeft ⟨6305,by decide⟩) (atomRight ⟨6305,by decide⟩) := by
  have hs : atomSpan ⟨6305,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6305,by decide⟩ = (⟨218484509,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6305,by decide⟩ = (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6305_0_0j0
  · exact n6305_0_0j1
  · exact n6305_0_0j2
  · exact n6305_0_0j3
  · exact n6305_0_0j4
  · exact n6305_0_0j5
  · exact n6305_0_0j6
  · exact n6305_0_0j7
  · exact n6305_0_0j8
  · exact n6305_0_0j9
  · exact n6305_0_0j10
private theorem n6306_0_0j0 : SpanFeatureComponent (atomOwner ⟨6306,by decide⟩) 130 (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6306_0_0v (by simp) n6306_0_0t0
private theorem n6306_0_0j1 : SpanFeatureComponent (atomOwner ⟨6306,by decide⟩) 130 (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6306_0_0v (by simp) n6306_0_0t1
private theorem n6306_0_0j2 : SpanFeatureComponent (atomOwner ⟨6306,by decide⟩) 130 (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6306_0_0v (by simp) n6306_0_0t2
private theorem n6306_0_0j3 : SpanFeatureComponent (atomOwner ⟨6306,by decide⟩) 130 (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6306_0_0v (by simp) n6306_0_0t3
private theorem n6306_0_0j5 : SpanFeatureComponent (atomOwner ⟨6306,by decide⟩) 130 (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6306_0_0v (by simp) n6306_0_0t5
private theorem n6306_0_0j6 : SpanFeatureComponent (atomOwner ⟨6306,by decide⟩) 130 (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6306_0_0v (fun _ => activeSpan130) n6306_0_0t6
private theorem n6306_0_0j7 : SpanFeatureComponent (atomOwner ⟨6306,by decide⟩) 130 (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6306_0_0v (by simp) n6306_0_0t7
private theorem n6306_0_0j8 : SpanFeatureComponent (atomOwner ⟨6306,by decide⟩) 130 (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6306_0_0v (by simp) n6306_0_0t8
private theorem n6306_0_0j9 : SpanFeatureComponent (atomOwner ⟨6306,by decide⟩) 130 (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6306_0_0v (by simp) n6306_0_0t9
private theorem n6306_0_0j4 : SpanFeatureComponent (atomOwner ⟨6306,by decide⟩) 130 (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6306_valid endpointValue6307_valid endpointPass6306_4
private theorem n6306_0_0j10 : SpanFeatureComponent (atomOwner ⟨6306,by decide⟩) 130 (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6306_valid endpointValue6307_valid endpointPass6306_10
theorem atomReplay6306 : Numerics.SpanFeatureBounds (atomOwner ⟨6306,by decide⟩) (atomSpan ⟨6306,by decide⟩) (atomLeft ⟨6306,by decide⟩) (atomRight ⟨6306,by decide⟩) := by
  have hs : atomSpan ⟨6306,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6306,by decide⟩ = (⟨3686973337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6306,by decide⟩ = (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6306_0_0j0
  · exact n6306_0_0j1
  · exact n6306_0_0j2
  · exact n6306_0_0j3
  · exact n6306_0_0j4
  · exact n6306_0_0j5
  · exact n6306_0_0j6
  · exact n6306_0_0j7
  · exact n6306_0_0j8
  · exact n6306_0_0j9
  · exact n6306_0_0j10
private theorem n6307_0_0j0 : SpanFeatureComponent (atomOwner ⟨6307,by decide⟩) 130 (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) (⟨53343,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6307_0_0v (by simp) n6307_0_0t0
private theorem n6307_0_0j1 : SpanFeatureComponent (atomOwner ⟨6307,by decide⟩) 130 (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) (⟨53343,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6307_0_0v (by simp) n6307_0_0t1
private theorem n6307_0_0j2 : SpanFeatureComponent (atomOwner ⟨6307,by decide⟩) 130 (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) (⟨53343,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6307_0_0v (by simp) n6307_0_0t2
private theorem n6307_0_0j3 : SpanFeatureComponent (atomOwner ⟨6307,by decide⟩) 130 (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) (⟨53343,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6307_0_0v (by simp) n6307_0_0t3
private theorem n6307_0_0j5 : SpanFeatureComponent (atomOwner ⟨6307,by decide⟩) 130 (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) (⟨53343,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6307_0_0v (by simp) n6307_0_0t5
private theorem n6307_0_0j6 : SpanFeatureComponent (atomOwner ⟨6307,by decide⟩) 130 (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) (⟨53343,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6307_0_0v (fun _ => activeSpan130) n6307_0_0t6
private theorem n6307_0_0j7 : SpanFeatureComponent (atomOwner ⟨6307,by decide⟩) 130 (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) (⟨53343,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6307_0_0v (by simp) n6307_0_0t7
private theorem n6307_0_0j8 : SpanFeatureComponent (atomOwner ⟨6307,by decide⟩) 130 (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) (⟨53343,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6307_0_0v (by simp) n6307_0_0t8
private theorem n6307_0_0j9 : SpanFeatureComponent (atomOwner ⟨6307,by decide⟩) 130 (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) (⟨53343,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6307_0_0v (by simp) n6307_0_0t9
private theorem n6307_0_0j4 : SpanFeatureComponent (atomOwner ⟨6307,by decide⟩) 130 (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) (⟨53343,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6307_valid endpointValue6308_valid endpointPass6307_4
private theorem n6307_0_0j10 : SpanFeatureComponent (atomOwner ⟨6307,by decide⟩) 130 (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) (⟨53343,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6307_valid endpointValue6308_valid endpointPass6307_10
theorem atomReplay6307 : Numerics.SpanFeatureBounds (atomOwner ⟨6307,by decide⟩) (atomSpan ⟨6307,by decide⟩) (atomLeft ⟨6307,by decide⟩) (atomRight ⟨6307,by decide⟩) := by
  have hs : atomSpan ⟨6307,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6307,by decide⟩ = (⟨29496165553,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6307,by decide⟩ = (⟨53343,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6307_0_0j0
  · exact n6307_0_0j1
  · exact n6307_0_0j2
  · exact n6307_0_0j3
  · exact n6307_0_0j4
  · exact n6307_0_0j5
  · exact n6307_0_0j6
  · exact n6307_0_0j7
  · exact n6307_0_0j8
  · exact n6307_0_0j9
  · exact n6307_0_0j10
private theorem n6308_0_0j0 : SpanFeatureComponent (atomOwner ⟨6308,by decide⟩) 130 (⟨53343,81920,by decide,by decide⟩ : ℚ) (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6308_0_0v (by simp) n6308_0_0t0
private theorem n6308_0_0j1 : SpanFeatureComponent (atomOwner ⟨6308,by decide⟩) 130 (⟨53343,81920,by decide,by decide⟩ : ℚ) (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6308_0_0v (by simp) n6308_0_0t1
private theorem n6308_0_0j2 : SpanFeatureComponent (atomOwner ⟨6308,by decide⟩) 130 (⟨53343,81920,by decide,by decide⟩ : ℚ) (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6308_0_0v (by simp) n6308_0_0t2
private theorem n6308_0_0j3 : SpanFeatureComponent (atomOwner ⟨6308,by decide⟩) 130 (⟨53343,81920,by decide,by decide⟩ : ℚ) (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6308_0_0v (by simp) n6308_0_0t3
private theorem n6308_0_0j5 : SpanFeatureComponent (atomOwner ⟨6308,by decide⟩) 130 (⟨53343,81920,by decide,by decide⟩ : ℚ) (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6308_0_0v (by simp) n6308_0_0t5
private theorem n6308_0_0j6 : SpanFeatureComponent (atomOwner ⟨6308,by decide⟩) 130 (⟨53343,81920,by decide,by decide⟩ : ℚ) (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6308_0_0v (fun _ => activeSpan130) n6308_0_0t6
private theorem n6308_0_0j7 : SpanFeatureComponent (atomOwner ⟨6308,by decide⟩) 130 (⟨53343,81920,by decide,by decide⟩ : ℚ) (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6308_0_0v (by simp) n6308_0_0t7
private theorem n6308_0_0j8 : SpanFeatureComponent (atomOwner ⟨6308,by decide⟩) 130 (⟨53343,81920,by decide,by decide⟩ : ℚ) (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6308_0_0v (by simp) n6308_0_0t8
private theorem n6308_0_0j9 : SpanFeatureComponent (atomOwner ⟨6308,by decide⟩) 130 (⟨53343,81920,by decide,by decide⟩ : ℚ) (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6308_0_0v (by simp) n6308_0_0t9
private theorem n6308_0_0j4 : SpanFeatureComponent (atomOwner ⟨6308,by decide⟩) 130 (⟨53343,81920,by decide,by decide⟩ : ℚ) (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6308_valid endpointValue6309_valid endpointPass6308_4
private theorem n6308_0_0j10 : SpanFeatureComponent (atomOwner ⟨6308,by decide⟩) 130 (⟨53343,81920,by decide,by decide⟩ : ℚ) (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6308_valid endpointValue6309_valid endpointPass6308_10
theorem atomReplay6308 : Numerics.SpanFeatureBounds (atomOwner ⟨6308,by decide⟩) (atomSpan ⟨6308,by decide⟩) (atomLeft ⟨6308,by decide⟩) (atomRight ⟨6308,by decide⟩) := by
  have hs : atomSpan ⟨6308,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6308,by decide⟩ = (⟨53343,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6308,by decide⟩ = (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6308_0_0j0
  · exact n6308_0_0j1
  · exact n6308_0_0j2
  · exact n6308_0_0j3
  · exact n6308_0_0j4
  · exact n6308_0_0j5
  · exact n6308_0_0j6
  · exact n6308_0_0j7
  · exact n6308_0_0j8
  · exact n6308_0_0j9
  · exact n6308_0_0j10
private theorem n6309_0_0j0 : SpanFeatureComponent (atomOwner ⟨6309,by decide⟩) 130 (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6309_0_0v (by simp) n6309_0_0t0
private theorem n6309_0_0j1 : SpanFeatureComponent (atomOwner ⟨6309,by decide⟩) 130 (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6309_0_0v (by simp) n6309_0_0t1
private theorem n6309_0_0j2 : SpanFeatureComponent (atomOwner ⟨6309,by decide⟩) 130 (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6309_0_0v (by simp) n6309_0_0t2
private theorem n6309_0_0j3 : SpanFeatureComponent (atomOwner ⟨6309,by decide⟩) 130 (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6309_0_0v (by simp) n6309_0_0t3
private theorem n6309_0_0j5 : SpanFeatureComponent (atomOwner ⟨6309,by decide⟩) 130 (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6309_0_0v (by simp) n6309_0_0t5
private theorem n6309_0_0j6 : SpanFeatureComponent (atomOwner ⟨6309,by decide⟩) 130 (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6309_0_0v (fun _ => activeSpan130) n6309_0_0t6
private theorem n6309_0_0j7 : SpanFeatureComponent (atomOwner ⟨6309,by decide⟩) 130 (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6309_0_0v (by simp) n6309_0_0t7
private theorem n6309_0_0j8 : SpanFeatureComponent (atomOwner ⟨6309,by decide⟩) 130 (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6309_0_0v (by simp) n6309_0_0t8
private theorem n6309_0_0j9 : SpanFeatureComponent (atomOwner ⟨6309,by decide⟩) 130 (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6309_0_0v (by simp) n6309_0_0t9
private theorem n6309_0_0j4 : SpanFeatureComponent (atomOwner ⟨6309,by decide⟩) 130 (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6309_valid endpointValue6310_valid endpointPass6309_4
private theorem n6309_0_0j10 : SpanFeatureComponent (atomOwner ⟨6309,by decide⟩) 130 (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6309_valid endpointValue6310_valid endpointPass6309_10
theorem atomReplay6309 : Numerics.SpanFeatureBounds (atomOwner ⟨6309,by decide⟩) (atomSpan ⟨6309,by decide⟩) (atomLeft ⟨6309,by decide⟩) (atomRight ⟨6309,by decide⟩) := by
  have hs : atomSpan ⟨6309,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6309,by decide⟩ = (⟨29496925871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6309,by decide⟩ = (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6309_0_0j0
  · exact n6309_0_0j1
  · exact n6309_0_0j2
  · exact n6309_0_0j3
  · exact n6309_0_0j4
  · exact n6309_0_0j5
  · exact n6309_0_0j6
  · exact n6309_0_0j7
  · exact n6309_0_0j8
  · exact n6309_0_0j9
  · exact n6309_0_0j10
private theorem n6310_0_0j0 : SpanFeatureComponent (atomOwner ⟨6310,by decide⟩) 130 (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6310_0_0v (by simp) n6310_0_0t0
private theorem n6310_0_0j1 : SpanFeatureComponent (atomOwner ⟨6310,by decide⟩) 130 (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6310_0_0v (by simp) n6310_0_0t1
private theorem n6310_0_0j2 : SpanFeatureComponent (atomOwner ⟨6310,by decide⟩) 130 (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6310_0_0v (by simp) n6310_0_0t2
private theorem n6310_0_0j3 : SpanFeatureComponent (atomOwner ⟨6310,by decide⟩) 130 (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6310_0_0v (by simp) n6310_0_0t3
private theorem n6310_0_0j5 : SpanFeatureComponent (atomOwner ⟨6310,by decide⟩) 130 (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6310_0_0v (by simp) n6310_0_0t5
private theorem n6310_0_0j6 : SpanFeatureComponent (atomOwner ⟨6310,by decide⟩) 130 (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6310_0_0v (fun _ => activeSpan130) n6310_0_0t6
private theorem n6310_0_0j7 : SpanFeatureComponent (atomOwner ⟨6310,by decide⟩) 130 (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6310_0_0v (by simp) n6310_0_0t7
private theorem n6310_0_0j8 : SpanFeatureComponent (atomOwner ⟨6310,by decide⟩) 130 (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6310_0_0v (by simp) n6310_0_0t8
private theorem n6310_0_0j9 : SpanFeatureComponent (atomOwner ⟨6310,by decide⟩) 130 (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6310_0_0v (by simp) n6310_0_0t9
private theorem n6310_0_0j4 : SpanFeatureComponent (atomOwner ⟨6310,by decide⟩) 130 (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6310_valid endpointValue6311_valid endpointPass6310_4
private theorem n6310_0_0j10 : SpanFeatureComponent (atomOwner ⟨6310,by decide⟩) 130 (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6310_valid endpointValue6311_valid endpointPass6310_10
theorem atomReplay6310 : Numerics.SpanFeatureBounds (atomOwner ⟨6310,by decide⟩) (atomSpan ⟨6310,by decide⟩) (atomLeft ⟨6310,by decide⟩) (atomRight ⟨6310,by decide⟩) := by
  have hs : atomSpan ⟨6310,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6310,by decide⟩ = (⟨737432683,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6310,by decide⟩ = (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6310_0_0j0
  · exact n6310_0_0j1
  · exact n6310_0_0j2
  · exact n6310_0_0j3
  · exact n6310_0_0j4
  · exact n6310_0_0j5
  · exact n6310_0_0j6
  · exact n6310_0_0j7
  · exact n6310_0_0j8
  · exact n6310_0_0j9
  · exact n6310_0_0j10
private theorem n6311_0_0j0 : SpanFeatureComponent (atomOwner ⟨6311,by decide⟩) 130 (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) (⟨460907387,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6311_0_0v (by simp) n6311_0_0t0
private theorem n6311_0_0j1 : SpanFeatureComponent (atomOwner ⟨6311,by decide⟩) 130 (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) (⟨460907387,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6311_0_0v (by simp) n6311_0_0t1
private theorem n6311_0_0j2 : SpanFeatureComponent (atomOwner ⟨6311,by decide⟩) 130 (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) (⟨460907387,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6311_0_0v (by simp) n6311_0_0t2
private theorem n6311_0_0j3 : SpanFeatureComponent (atomOwner ⟨6311,by decide⟩) 130 (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) (⟨460907387,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6311_0_0v (by simp) n6311_0_0t3
private theorem n6311_0_0j5 : SpanFeatureComponent (atomOwner ⟨6311,by decide⟩) 130 (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) (⟨460907387,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6311_0_0v (by simp) n6311_0_0t5
private theorem n6311_0_0j6 : SpanFeatureComponent (atomOwner ⟨6311,by decide⟩) 130 (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) (⟨460907387,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6311_0_0v (fun _ => activeSpan130) n6311_0_0t6
private theorem n6311_0_0j7 : SpanFeatureComponent (atomOwner ⟨6311,by decide⟩) 130 (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) (⟨460907387,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6311_0_0v (by simp) n6311_0_0t7
private theorem n6311_0_0j8 : SpanFeatureComponent (atomOwner ⟨6311,by decide⟩) 130 (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) (⟨460907387,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6311_0_0v (by simp) n6311_0_0t8
private theorem n6311_0_0j9 : SpanFeatureComponent (atomOwner ⟨6311,by decide⟩) 130 (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) (⟨460907387,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6311_0_0v (by simp) n6311_0_0t9
private theorem n6311_0_0j4 : SpanFeatureComponent (atomOwner ⟨6311,by decide⟩) 130 (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) (⟨460907387,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6311_valid endpointValue6312_valid endpointPass6311_4
private theorem n6311_0_0j10 : SpanFeatureComponent (atomOwner ⟨6311,by decide⟩) 130 (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) (⟨460907387,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6311_valid endpointValue6312_valid endpointPass6311_10
theorem atomReplay6311 : Numerics.SpanFeatureBounds (atomOwner ⟨6311,by decide⟩) (atomSpan ⟨6311,by decide⟩) (atomLeft ⟨6311,by decide⟩) (atomRight ⟨6311,by decide⟩) := by
  have hs : atomSpan ⟨6311,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6311,by decide⟩ = (⟨1092507023,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6311,by decide⟩ = (⟨460907387,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6311_0_0j0
  · exact n6311_0_0j1
  · exact n6311_0_0j2
  · exact n6311_0_0j3
  · exact n6311_0_0j4
  · exact n6311_0_0j5
  · exact n6311_0_0j6
  · exact n6311_0_0j7
  · exact n6311_0_0j8
  · exact n6311_0_0j9
  · exact n6311_0_0j10
private theorem n6312_0_0j0 : SpanFeatureComponent (atomOwner ⟨6312,by decide⟩) 130 (⟨460907387,707788800,by decide,by decide⟩ : ℚ) (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6312_0_0v (by simp) n6312_0_0t0
private theorem n6312_0_0j1 : SpanFeatureComponent (atomOwner ⟨6312,by decide⟩) 130 (⟨460907387,707788800,by decide,by decide⟩ : ℚ) (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6312_0_0v (by simp) n6312_0_0t1
private theorem n6312_0_0j2 : SpanFeatureComponent (atomOwner ⟨6312,by decide⟩) 130 (⟨460907387,707788800,by decide,by decide⟩ : ℚ) (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6312_0_0v (by simp) n6312_0_0t2
private theorem n6312_0_0j3 : SpanFeatureComponent (atomOwner ⟨6312,by decide⟩) 130 (⟨460907387,707788800,by decide,by decide⟩ : ℚ) (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6312_0_0v (by simp) n6312_0_0t3
private theorem n6312_0_0j5 : SpanFeatureComponent (atomOwner ⟨6312,by decide⟩) 130 (⟨460907387,707788800,by decide,by decide⟩ : ℚ) (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6312_0_0v (by simp) n6312_0_0t5
private theorem n6312_0_0j6 : SpanFeatureComponent (atomOwner ⟨6312,by decide⟩) 130 (⟨460907387,707788800,by decide,by decide⟩ : ℚ) (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6312_0_0v (fun _ => activeSpan130) n6312_0_0t6
private theorem n6312_0_0j7 : SpanFeatureComponent (atomOwner ⟨6312,by decide⟩) 130 (⟨460907387,707788800,by decide,by decide⟩ : ℚ) (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6312_0_0v (by simp) n6312_0_0t7
private theorem n6312_0_0j8 : SpanFeatureComponent (atomOwner ⟨6312,by decide⟩) 130 (⟨460907387,707788800,by decide,by decide⟩ : ℚ) (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6312_0_0v (by simp) n6312_0_0t8
private theorem n6312_0_0j9 : SpanFeatureComponent (atomOwner ⟨6312,by decide⟩) 130 (⟨460907387,707788800,by decide,by decide⟩ : ℚ) (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6312_0_0v (by simp) n6312_0_0t9
private theorem n6312_0_0j4 : SpanFeatureComponent (atomOwner ⟨6312,by decide⟩) 130 (⟨460907387,707788800,by decide,by decide⟩ : ℚ) (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6312_valid endpointValue6313_valid endpointPass6312_4
private theorem n6312_0_0j10 : SpanFeatureComponent (atomOwner ⟨6312,by decide⟩) 130 (⟨460907387,707788800,by decide,by decide⟩ : ℚ) (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6312_valid endpointValue6313_valid endpointPass6312_10
theorem atomReplay6312 : Numerics.SpanFeatureBounds (atomOwner ⟨6312,by decide⟩) (atomSpan ⟨6312,by decide⟩) (atomLeft ⟨6312,by decide⟩) (atomRight ⟨6312,by decide⟩) := by
  have hs : atomSpan ⟨6312,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6312,by decide⟩ = (⟨460907387,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6312,by decide⟩ = (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6312_0_0j0
  · exact n6312_0_0j1
  · exact n6312_0_0j2
  · exact n6312_0_0j3
  · exact n6312_0_0j4
  · exact n6312_0_0j5
  · exact n6312_0_0j6
  · exact n6312_0_0j7
  · exact n6312_0_0j8
  · exact n6312_0_0j9
  · exact n6312_0_0j10
private theorem n6313_0_0j0 : SpanFeatureComponent (atomOwner ⟨6313,by decide⟩) 130 (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) (⟨136568711,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6313_0_0v (by simp) n6313_0_0t0
private theorem n6313_0_0j1 : SpanFeatureComponent (atomOwner ⟨6313,by decide⟩) 130 (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) (⟨136568711,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6313_0_0v (by simp) n6313_0_0t1
private theorem n6313_0_0j2 : SpanFeatureComponent (atomOwner ⟨6313,by decide⟩) 130 (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) (⟨136568711,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6313_0_0v (by simp) n6313_0_0t2
private theorem n6313_0_0j3 : SpanFeatureComponent (atomOwner ⟨6313,by decide⟩) 130 (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) (⟨136568711,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6313_0_0v (by simp) n6313_0_0t3
private theorem n6313_0_0j5 : SpanFeatureComponent (atomOwner ⟨6313,by decide⟩) 130 (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) (⟨136568711,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6313_0_0v (by simp) n6313_0_0t5
private theorem n6313_0_0j6 : SpanFeatureComponent (atomOwner ⟨6313,by decide⟩) 130 (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) (⟨136568711,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6313_0_0v (fun _ => activeSpan130) n6313_0_0t6
private theorem n6313_0_0j7 : SpanFeatureComponent (atomOwner ⟨6313,by decide⟩) 130 (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) (⟨136568711,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6313_0_0v (by simp) n6313_0_0t7
private theorem n6313_0_0j8 : SpanFeatureComponent (atomOwner ⟨6313,by decide⟩) 130 (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) (⟨136568711,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6313_0_0v (by simp) n6313_0_0t8
private theorem n6313_0_0j9 : SpanFeatureComponent (atomOwner ⟨6313,by decide⟩) 130 (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) (⟨136568711,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6313_0_0v (by simp) n6313_0_0t9
private theorem n6313_0_0j4 : SpanFeatureComponent (atomOwner ⟨6313,by decide⟩) 130 (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) (⟨136568711,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6313_valid endpointValue6314_valid endpointPass6313_4
private theorem n6313_0_0j10 : SpanFeatureComponent (atomOwner ⟨6313,by decide⟩) 130 (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) (⟨136568711,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6313_valid endpointValue6314_valid endpointPass6313_10
theorem atomReplay6313 : Numerics.SpanFeatureBounds (atomOwner ⟨6313,by decide⟩) (atomSpan ⟨6313,by decide⟩) (atomLeft ⟨6313,by decide⟩) (atomRight ⟨6313,by decide⟩) := by
  have hs : atomSpan ⟨6313,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6313,by decide⟩ = (⟨5899691351,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6313,by decide⟩ = (⟨136568711,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6313_0_0j0
  · exact n6313_0_0j1
  · exact n6313_0_0j2
  · exact n6313_0_0j3
  · exact n6313_0_0j4
  · exact n6313_0_0j5
  · exact n6313_0_0j6
  · exact n6313_0_0j7
  · exact n6313_0_0j8
  · exact n6313_0_0j9
  · exact n6313_0_0j10
private theorem n6314_0_0j0 : SpanFeatureComponent (atomOwner ⟨6314,by decide⟩) 130 (⟨136568711,209715200,by decide,by decide⟩ : ℚ) (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6314_0_0v (by simp) n6314_0_0t0
private theorem n6314_0_0j1 : SpanFeatureComponent (atomOwner ⟨6314,by decide⟩) 130 (⟨136568711,209715200,by decide,by decide⟩ : ℚ) (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6314_0_0v (by simp) n6314_0_0t1
private theorem n6314_0_0j2 : SpanFeatureComponent (atomOwner ⟨6314,by decide⟩) 130 (⟨136568711,209715200,by decide,by decide⟩ : ℚ) (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6314_0_0v (by simp) n6314_0_0t2
private theorem n6314_0_0j3 : SpanFeatureComponent (atomOwner ⟨6314,by decide⟩) 130 (⟨136568711,209715200,by decide,by decide⟩ : ℚ) (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6314_0_0v (by simp) n6314_0_0t3
private theorem n6314_0_0j5 : SpanFeatureComponent (atomOwner ⟨6314,by decide⟩) 130 (⟨136568711,209715200,by decide,by decide⟩ : ℚ) (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6314_0_0v (by simp) n6314_0_0t5
private theorem n6314_0_0j6 : SpanFeatureComponent (atomOwner ⟨6314,by decide⟩) 130 (⟨136568711,209715200,by decide,by decide⟩ : ℚ) (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6314_0_0v (fun _ => activeSpan130) n6314_0_0t6
private theorem n6314_0_0j7 : SpanFeatureComponent (atomOwner ⟨6314,by decide⟩) 130 (⟨136568711,209715200,by decide,by decide⟩ : ℚ) (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6314_0_0v (by simp) n6314_0_0t7
private theorem n6314_0_0j8 : SpanFeatureComponent (atomOwner ⟨6314,by decide⟩) 130 (⟨136568711,209715200,by decide,by decide⟩ : ℚ) (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6314_0_0v (by simp) n6314_0_0t8
private theorem n6314_0_0j9 : SpanFeatureComponent (atomOwner ⟨6314,by decide⟩) 130 (⟨136568711,209715200,by decide,by decide⟩ : ℚ) (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6314_0_0v (by simp) n6314_0_0t9
private theorem n6314_0_0j4 : SpanFeatureComponent (atomOwner ⟨6314,by decide⟩) 130 (⟨136568711,209715200,by decide,by decide⟩ : ℚ) (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6314_valid endpointValue6315_valid endpointPass6314_4
private theorem n6314_0_0j10 : SpanFeatureComponent (atomOwner ⟨6314,by decide⟩) 130 (⟨136568711,209715200,by decide,by decide⟩ : ℚ) (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6314_valid endpointValue6315_valid endpointPass6314_10
theorem atomReplay6314 : Numerics.SpanFeatureBounds (atomOwner ⟨6314,by decide⟩) (atomSpan ⟨6314,by decide⟩) (atomLeft ⟨6314,by decide⟩) (atomRight ⟨6314,by decide⟩) := by
  have hs : atomSpan ⟨6314,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6314,by decide⟩ = (⟨136568711,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6314,by decide⟩ = (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6314_0_0j0
  · exact n6314_0_0j1
  · exact n6314_0_0j2
  · exact n6314_0_0j3
  · exact n6314_0_0j4
  · exact n6314_0_0j5
  · exact n6314_0_0j6
  · exact n6314_0_0j7
  · exact n6314_0_0j8
  · exact n6314_0_0j9
  · exact n6314_0_0j10
private theorem n6315_0_0j0 : SpanFeatureComponent (atomOwner ⟨6315,by decide⟩) 130 (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) (⟨57616433,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6315_0_0v (by simp) n6315_0_0t0
private theorem n6315_0_0j1 : SpanFeatureComponent (atomOwner ⟨6315,by decide⟩) 130 (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) (⟨57616433,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6315_0_0v (by simp) n6315_0_0t1
private theorem n6315_0_0j2 : SpanFeatureComponent (atomOwner ⟨6315,by decide⟩) 130 (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) (⟨57616433,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6315_0_0v (by simp) n6315_0_0t2
private theorem n6315_0_0j3 : SpanFeatureComponent (atomOwner ⟨6315,by decide⟩) 130 (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) (⟨57616433,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6315_0_0v (by simp) n6315_0_0t3
private theorem n6315_0_0j5 : SpanFeatureComponent (atomOwner ⟨6315,by decide⟩) 130 (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) (⟨57616433,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6315_0_0v (by simp) n6315_0_0t5
private theorem n6315_0_0j6 : SpanFeatureComponent (atomOwner ⟨6315,by decide⟩) 130 (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) (⟨57616433,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6315_0_0v (fun _ => activeSpan130) n6315_0_0t6
private theorem n6315_0_0j7 : SpanFeatureComponent (atomOwner ⟨6315,by decide⟩) 130 (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) (⟨57616433,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6315_0_0v (by simp) n6315_0_0t7
private theorem n6315_0_0j8 : SpanFeatureComponent (atomOwner ⟨6315,by decide⟩) 130 (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) (⟨57616433,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6315_0_0v (by simp) n6315_0_0t8
private theorem n6315_0_0j9 : SpanFeatureComponent (atomOwner ⟨6315,by decide⟩) 130 (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) (⟨57616433,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6315_0_0v (by simp) n6315_0_0t9
private theorem n6315_0_0j4 : SpanFeatureComponent (atomOwner ⟨6315,by decide⟩) 130 (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) (⟨57616433,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6315_valid endpointValue6316_valid endpointPass6315_4
private theorem n6315_0_0j10 : SpanFeatureComponent (atomOwner ⟨6315,by decide⟩) 130 (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) (⟨57616433,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6315_valid endpointValue6316_valid endpointPass6315_10
theorem atomReplay6315 : Numerics.SpanFeatureBounds (atomOwner ⟨6315,by decide⟩) (atomSpan ⟨6315,by decide⟩) (atomLeft ⟨6315,by decide⟩) (atomRight ⟨6315,by decide⟩) := by
  have hs : atomSpan ⟨6315,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6315,by decide⟩ = (⟨1179969089,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6315,by decide⟩ = (⟨57616433,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6315_0_0j0
  · exact n6315_0_0j1
  · exact n6315_0_0j2
  · exact n6315_0_0j3
  · exact n6315_0_0j4
  · exact n6315_0_0j5
  · exact n6315_0_0j6
  · exact n6315_0_0j7
  · exact n6315_0_0j8
  · exact n6315_0_0j9
  · exact n6315_0_0j10
private theorem n6316_0_0j0 : SpanFeatureComponent (atomOwner ⟨6316,by decide⟩) 130 (⟨57616433,88473600,by decide,by decide⟩ : ℚ) (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6316_0_0v (by simp) n6316_0_0t0
private theorem n6316_0_0j1 : SpanFeatureComponent (atomOwner ⟨6316,by decide⟩) 130 (⟨57616433,88473600,by decide,by decide⟩ : ℚ) (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6316_0_0v (by simp) n6316_0_0t1
private theorem n6316_0_0j2 : SpanFeatureComponent (atomOwner ⟨6316,by decide⟩) 130 (⟨57616433,88473600,by decide,by decide⟩ : ℚ) (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6316_0_0v (by simp) n6316_0_0t2
private theorem n6316_0_0j3 : SpanFeatureComponent (atomOwner ⟨6316,by decide⟩) 130 (⟨57616433,88473600,by decide,by decide⟩ : ℚ) (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6316_0_0v (by simp) n6316_0_0t3
private theorem n6316_0_0j5 : SpanFeatureComponent (atomOwner ⟨6316,by decide⟩) 130 (⟨57616433,88473600,by decide,by decide⟩ : ℚ) (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6316_0_0v (by simp) n6316_0_0t5
private theorem n6316_0_0j6 : SpanFeatureComponent (atomOwner ⟨6316,by decide⟩) 130 (⟨57616433,88473600,by decide,by decide⟩ : ℚ) (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6316_0_0v (fun _ => activeSpan130) n6316_0_0t6
private theorem n6316_0_0j7 : SpanFeatureComponent (atomOwner ⟨6316,by decide⟩) 130 (⟨57616433,88473600,by decide,by decide⟩ : ℚ) (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6316_0_0v (by simp) n6316_0_0t7
private theorem n6316_0_0j8 : SpanFeatureComponent (atomOwner ⟨6316,by decide⟩) 130 (⟨57616433,88473600,by decide,by decide⟩ : ℚ) (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6316_0_0v (by simp) n6316_0_0t8
private theorem n6316_0_0j9 : SpanFeatureComponent (atomOwner ⟨6316,by decide⟩) 130 (⟨57616433,88473600,by decide,by decide⟩ : ℚ) (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6316_0_0v (by simp) n6316_0_0t9
private theorem n6316_0_0j4 : SpanFeatureComponent (atomOwner ⟨6316,by decide⟩) 130 (⟨57616433,88473600,by decide,by decide⟩ : ℚ) (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6316_valid endpointValue6317_valid endpointPass6316_4
private theorem n6316_0_0j10 : SpanFeatureComponent (atomOwner ⟨6316,by decide⟩) 130 (⟨57616433,88473600,by decide,by decide⟩ : ℚ) (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6316_valid endpointValue6317_valid endpointPass6316_10
theorem atomReplay6316 : Numerics.SpanFeatureBounds (atomOwner ⟨6316,by decide⟩) (atomSpan ⟨6316,by decide⟩) (atomLeft ⟨6316,by decide⟩) (atomRight ⟨6316,by decide⟩) := by
  have hs : atomSpan ⟨6316,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6316,by decide⟩ = (⟨57616433,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6316,by decide⟩ = (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6316_0_0j0
  · exact n6316_0_0j1
  · exact n6316_0_0j2
  · exact n6316_0_0j3
  · exact n6316_0_0j4
  · exact n6316_0_0j5
  · exact n6316_0_0j6
  · exact n6316_0_0j7
  · exact n6316_0_0j8
  · exact n6316_0_0j9
  · exact n6316_0_0j10
private theorem n6317_0_0j0 : SpanFeatureComponent (atomOwner ⟨6317,by decide⟩) 130 (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6317_0_0v (by simp) n6317_0_0t0
private theorem n6317_0_0j1 : SpanFeatureComponent (atomOwner ⟨6317,by decide⟩) 130 (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6317_0_0v (by simp) n6317_0_0t1
private theorem n6317_0_0j2 : SpanFeatureComponent (atomOwner ⟨6317,by decide⟩) 130 (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6317_0_0v (by simp) n6317_0_0t2
private theorem n6317_0_0j3 : SpanFeatureComponent (atomOwner ⟨6317,by decide⟩) 130 (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6317_0_0v (by simp) n6317_0_0t3
private theorem n6317_0_0j5 : SpanFeatureComponent (atomOwner ⟨6317,by decide⟩) 130 (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6317_0_0v (by simp) n6317_0_0t5
private theorem n6317_0_0j6 : SpanFeatureComponent (atomOwner ⟨6317,by decide⟩) 130 (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6317_0_0v (fun _ => activeSpan130) n6317_0_0t6
private theorem n6317_0_0j7 : SpanFeatureComponent (atomOwner ⟨6317,by decide⟩) 130 (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6317_0_0v (by simp) n6317_0_0t7
private theorem n6317_0_0j8 : SpanFeatureComponent (atomOwner ⟨6317,by decide⟩) 130 (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6317_0_0v (by simp) n6317_0_0t8
private theorem n6317_0_0j9 : SpanFeatureComponent (atomOwner ⟨6317,by decide⟩) 130 (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6317_0_0v (by simp) n6317_0_0t9
private theorem n6317_0_0j4 : SpanFeatureComponent (atomOwner ⟨6317,by decide⟩) 130 (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6317_valid endpointValue6318_valid endpointPass6317_4
private theorem n6317_0_0j10 : SpanFeatureComponent (atomOwner ⟨6317,by decide⟩) 130 (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6317_valid endpointValue6318_valid endpointPass6317_10
theorem atomReplay6317 : Numerics.SpanFeatureBounds (atomOwner ⟨6317,by decide⟩) (atomSpan ⟨6317,by decide⟩) (atomLeft ⟨6317,by decide⟩) (atomRight ⟨6317,by decide⟩) := by
  have hs : atomSpan ⟨6317,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6317,by decide⟩ = (⟨1092592629,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6317,by decide⟩ = (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6317_0_0j0
  · exact n6317_0_0j1
  · exact n6317_0_0j2
  · exact n6317_0_0j3
  · exact n6317_0_0j4
  · exact n6317_0_0j5
  · exact n6317_0_0j6
  · exact n6317_0_0j7
  · exact n6317_0_0j8
  · exact n6317_0_0j9
  · exact n6317_0_0j10
private theorem n6318_0_0j0 : SpanFeatureComponent (atomOwner ⟨6318,by decide⟩) 130 (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6318_0_0v (by simp) n6318_0_0t0
private theorem n6318_0_0j1 : SpanFeatureComponent (atomOwner ⟨6318,by decide⟩) 130 (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6318_0_0v (by simp) n6318_0_0t1
private theorem n6318_0_0j2 : SpanFeatureComponent (atomOwner ⟨6318,by decide⟩) 130 (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6318_0_0v (by simp) n6318_0_0t2
private theorem n6318_0_0j3 : SpanFeatureComponent (atomOwner ⟨6318,by decide⟩) 130 (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6318_0_0v (by simp) n6318_0_0t3
private theorem n6318_0_0j5 : SpanFeatureComponent (atomOwner ⟨6318,by decide⟩) 130 (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6318_0_0v (by simp) n6318_0_0t5
private theorem n6318_0_0j6 : SpanFeatureComponent (atomOwner ⟨6318,by decide⟩) 130 (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6318_0_0v (fun _ => activeSpan130) n6318_0_0t6
private theorem n6318_0_0j7 : SpanFeatureComponent (atomOwner ⟨6318,by decide⟩) 130 (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6318_0_0v (by simp) n6318_0_0t7
private theorem n6318_0_0j8 : SpanFeatureComponent (atomOwner ⟨6318,by decide⟩) 130 (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6318_0_0v (by simp) n6318_0_0t8
private theorem n6318_0_0j9 : SpanFeatureComponent (atomOwner ⟨6318,by decide⟩) 130 (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6318_0_0v (by simp) n6318_0_0t9
private theorem n6318_0_0j4 : SpanFeatureComponent (atomOwner ⟨6318,by decide⟩) 130 (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6318_valid endpointValue6319_valid endpointPass6318_4
private theorem n6318_0_0j10 : SpanFeatureComponent (atomOwner ⟨6318,by decide⟩) 130 (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6318_valid endpointValue6319_valid endpointPass6318_10
theorem atomReplay6318 : Numerics.SpanFeatureBounds (atomOwner ⟨6318,by decide⟩) (atomSpan ⟨6318,by decide⟩) (atomLeft ⟨6318,by decide⟩) (atomRight ⟨6318,by decide⟩) := by
  have hs : atomSpan ⟨6318,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6318,by decide⟩ = (⟨737509727,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6318,by decide⟩ = (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6318_0_0j0
  · exact n6318_0_0j1
  · exact n6318_0_0j2
  · exact n6318_0_0j3
  · exact n6318_0_0j4
  · exact n6318_0_0j5
  · exact n6318_0_0j6
  · exact n6318_0_0j7
  · exact n6318_0_0j8
  · exact n6318_0_0j9
  · exact n6318_0_0j10
private theorem n6319_0_0j0 : SpanFeatureComponent (atomOwner ⟨6319,by decide⟩) 130 (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) (⟨3414487,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6319_0_0v (by simp) n6319_0_0t0
private theorem n6319_0_0j1 : SpanFeatureComponent (atomOwner ⟨6319,by decide⟩) 130 (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) (⟨3414487,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6319_0_0v (by simp) n6319_0_0t1
private theorem n6319_0_0j2 : SpanFeatureComponent (atomOwner ⟨6319,by decide⟩) 130 (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) (⟨3414487,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6319_0_0v (by simp) n6319_0_0t2
private theorem n6319_0_0j3 : SpanFeatureComponent (atomOwner ⟨6319,by decide⟩) 130 (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) (⟨3414487,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6319_0_0v (by simp) n6319_0_0t3
private theorem n6319_0_0j5 : SpanFeatureComponent (atomOwner ⟨6319,by decide⟩) 130 (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) (⟨3414487,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6319_0_0v (by simp) n6319_0_0t5
private theorem n6319_0_0j6 : SpanFeatureComponent (atomOwner ⟨6319,by decide⟩) 130 (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) (⟨3414487,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6319_0_0v (fun _ => activeSpan130) n6319_0_0t6
private theorem n6319_0_0j7 : SpanFeatureComponent (atomOwner ⟨6319,by decide⟩) 130 (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) (⟨3414487,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6319_0_0v (by simp) n6319_0_0t7
private theorem n6319_0_0j8 : SpanFeatureComponent (atomOwner ⟨6319,by decide⟩) 130 (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) (⟨3414487,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6319_0_0v (by simp) n6319_0_0t8
private theorem n6319_0_0j9 : SpanFeatureComponent (atomOwner ⟨6319,by decide⟩) 130 (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) (⟨3414487,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6319_0_0v (by simp) n6319_0_0t9
private theorem n6319_0_0j4 : SpanFeatureComponent (atomOwner ⟨6319,by decide⟩) 130 (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) (⟨3414487,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6319_valid endpointValue6320_valid endpointPass6319_4
private theorem n6319_0_0j10 : SpanFeatureComponent (atomOwner ⟨6319,by decide⟩) 130 (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) (⟨3414487,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6319_valid endpointValue6320_valid endpointPass6319_10
theorem atomReplay6319 : Numerics.SpanFeatureBounds (atomOwner ⟨6319,by decide⟩) (atomSpan ⟨6319,by decide⟩) (atomLeft ⟨6319,by decide⟩) (atomRight ⟨6319,by decide⟩) := by
  have hs : atomSpan ⟨6319,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6319,by decide⟩ = (⟨29500777981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6319,by decide⟩ = (⟨3414487,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6319_0_0j0
  · exact n6319_0_0j1
  · exact n6319_0_0j2
  · exact n6319_0_0j3
  · exact n6319_0_0j4
  · exact n6319_0_0j5
  · exact n6319_0_0j6
  · exact n6319_0_0j7
  · exact n6319_0_0j8
  · exact n6319_0_0j9
  · exact n6319_0_0j10
private theorem n6320_0_0j0 : SpanFeatureComponent (atomOwner ⟨6320,by decide⟩) 130 (⟨3414487,5242880,by decide,by decide⟩ : ℚ) (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6320_0_0v (by simp) n6320_0_0t0
private theorem n6320_0_0j1 : SpanFeatureComponent (atomOwner ⟨6320,by decide⟩) 130 (⟨3414487,5242880,by decide,by decide⟩ : ℚ) (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6320_0_0v (by simp) n6320_0_0t1
private theorem n6320_0_0j2 : SpanFeatureComponent (atomOwner ⟨6320,by decide⟩) 130 (⟨3414487,5242880,by decide,by decide⟩ : ℚ) (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6320_0_0v (by simp) n6320_0_0t2
private theorem n6320_0_0j3 : SpanFeatureComponent (atomOwner ⟨6320,by decide⟩) 130 (⟨3414487,5242880,by decide,by decide⟩ : ℚ) (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6320_0_0v (by simp) n6320_0_0t3
private theorem n6320_0_0j5 : SpanFeatureComponent (atomOwner ⟨6320,by decide⟩) 130 (⟨3414487,5242880,by decide,by decide⟩ : ℚ) (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6320_0_0v (by simp) n6320_0_0t5
private theorem n6320_0_0j6 : SpanFeatureComponent (atomOwner ⟨6320,by decide⟩) 130 (⟨3414487,5242880,by decide,by decide⟩ : ℚ) (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6320_0_0v (fun _ => activeSpan130) n6320_0_0t6
private theorem n6320_0_0j7 : SpanFeatureComponent (atomOwner ⟨6320,by decide⟩) 130 (⟨3414487,5242880,by decide,by decide⟩ : ℚ) (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6320_0_0v (by simp) n6320_0_0t7
private theorem n6320_0_0j8 : SpanFeatureComponent (atomOwner ⟨6320,by decide⟩) 130 (⟨3414487,5242880,by decide,by decide⟩ : ℚ) (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6320_0_0v (by simp) n6320_0_0t8
private theorem n6320_0_0j9 : SpanFeatureComponent (atomOwner ⟨6320,by decide⟩) 130 (⟨3414487,5242880,by decide,by decide⟩ : ℚ) (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6320_0_0v (by simp) n6320_0_0t9
private theorem n6320_0_0j4 : SpanFeatureComponent (atomOwner ⟨6320,by decide⟩) 130 (⟨3414487,5242880,by decide,by decide⟩ : ℚ) (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6320_valid endpointValue6321_valid endpointPass6320_4
private theorem n6320_0_0j10 : SpanFeatureComponent (atomOwner ⟨6320,by decide⟩) 130 (⟨3414487,5242880,by decide,by decide⟩ : ℚ) (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6320_valid endpointValue6321_valid endpointPass6320_10
theorem atomReplay6320 : Numerics.SpanFeatureBounds (atomOwner ⟨6320,by decide⟩) (atomSpan ⟨6320,by decide⟩) (atomLeft ⟨6320,by decide⟩) (atomRight ⟨6320,by decide⟩) := by
  have hs : atomSpan ⟨6320,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6320,by decide⟩ = (⟨3414487,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6320,by decide⟩ = (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6320_0_0j0
  · exact n6320_0_0j1
  · exact n6320_0_0j2
  · exact n6320_0_0j3
  · exact n6320_0_0j4
  · exact n6320_0_0j5
  · exact n6320_0_0j6
  · exact n6320_0_0j7
  · exact n6320_0_0j8
  · exact n6320_0_0j9
  · exact n6320_0_0j10
private theorem n6321_0_0j0 : SpanFeatureComponent (atomOwner ⟨6321,by decide⟩) 130 (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6321_0_0v (by simp) n6321_0_0t0
private theorem n6321_0_0j1 : SpanFeatureComponent (atomOwner ⟨6321,by decide⟩) 130 (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6321_0_0v (by simp) n6321_0_0t1
private theorem n6321_0_0j2 : SpanFeatureComponent (atomOwner ⟨6321,by decide⟩) 130 (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6321_0_0v (by simp) n6321_0_0t2
private theorem n6321_0_0j3 : SpanFeatureComponent (atomOwner ⟨6321,by decide⟩) 130 (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6321_0_0v (by simp) n6321_0_0t3
private theorem n6321_0_0j5 : SpanFeatureComponent (atomOwner ⟨6321,by decide⟩) 130 (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6321_0_0v (by simp) n6321_0_0t5
private theorem n6321_0_0j6 : SpanFeatureComponent (atomOwner ⟨6321,by decide⟩) 130 (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6321_0_0v (fun _ => activeSpan130) n6321_0_0t6
private theorem n6321_0_0j7 : SpanFeatureComponent (atomOwner ⟨6321,by decide⟩) 130 (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6321_0_0v (by simp) n6321_0_0t7
private theorem n6321_0_0j8 : SpanFeatureComponent (atomOwner ⟨6321,by decide⟩) 130 (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6321_0_0v (by simp) n6321_0_0t8
private theorem n6321_0_0j9 : SpanFeatureComponent (atomOwner ⟨6321,by decide⟩) 130 (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6321_0_0v (by simp) n6321_0_0t9
private theorem n6321_0_0j4 : SpanFeatureComponent (atomOwner ⟨6321,by decide⟩) 130 (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6321_valid endpointValue6322_valid endpointPass6321_4
private theorem n6321_0_0j10 : SpanFeatureComponent (atomOwner ⟨6321,by decide⟩) 130 (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6321_valid endpointValue6322_valid endpointPass6321_10
theorem atomReplay6321 : Numerics.SpanFeatureBounds (atomOwner ⟨6321,by decide⟩) (atomSpan ⟨6321,by decide⟩) (atomLeft ⟨6321,by decide⟩) (atomRight ⟨6321,by decide⟩) := by
  have hs : atomSpan ⟨6321,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6321,by decide⟩ = (⟨29501558171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6321,by decide⟩ = (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6321_0_0j0
  · exact n6321_0_0j1
  · exact n6321_0_0j2
  · exact n6321_0_0j3
  · exact n6321_0_0j4
  · exact n6321_0_0j5
  · exact n6321_0_0j6
  · exact n6321_0_0j7
  · exact n6321_0_0j8
  · exact n6321_0_0j9
  · exact n6321_0_0j10
private theorem n6322_0_0j0 : SpanFeatureComponent (atomOwner ⟨6322,by decide⟩) 130 (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) (⟨218535863,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6322_0_0v (by simp) n6322_0_0t0
private theorem n6322_0_0j1 : SpanFeatureComponent (atomOwner ⟨6322,by decide⟩) 130 (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) (⟨218535863,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6322_0_0v (by simp) n6322_0_0t1
private theorem n6322_0_0j2 : SpanFeatureComponent (atomOwner ⟨6322,by decide⟩) 130 (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) (⟨218535863,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6322_0_0v (by simp) n6322_0_0t2
private theorem n6322_0_0j3 : SpanFeatureComponent (atomOwner ⟨6322,by decide⟩) 130 (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) (⟨218535863,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6322_0_0v (by simp) n6322_0_0t3
private theorem n6322_0_0j5 : SpanFeatureComponent (atomOwner ⟨6322,by decide⟩) 130 (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) (⟨218535863,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6322_0_0v (by simp) n6322_0_0t5
private theorem n6322_0_0j6 : SpanFeatureComponent (atomOwner ⟨6322,by decide⟩) 130 (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) (⟨218535863,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6322_0_0v (fun _ => activeSpan130) n6322_0_0t6
private theorem n6322_0_0j7 : SpanFeatureComponent (atomOwner ⟨6322,by decide⟩) 130 (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) (⟨218535863,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6322_0_0v (by simp) n6322_0_0t7
private theorem n6322_0_0j8 : SpanFeatureComponent (atomOwner ⟨6322,by decide⟩) 130 (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) (⟨218535863,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6322_0_0v (by simp) n6322_0_0t8
private theorem n6322_0_0j9 : SpanFeatureComponent (atomOwner ⟨6322,by decide⟩) 130 (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) (⟨218535863,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6322_0_0v (by simp) n6322_0_0t9
private theorem n6322_0_0j4 : SpanFeatureComponent (atomOwner ⟨6322,by decide⟩) 130 (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) (⟨218535863,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6322_valid endpointValue6323_valid endpointPass6322_4
private theorem n6322_0_0j10 : SpanFeatureComponent (atomOwner ⟨6322,by decide⟩) 130 (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) (⟨218535863,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6322_valid endpointValue6323_valid endpointPass6322_10
theorem atomReplay6322 : Numerics.SpanFeatureBounds (atomOwner ⟨6322,by decide⟩) (atomSpan ⟨6322,by decide⟩) (atomLeft ⟨6322,by decide⟩) (atomRight ⟨6322,by decide⟩) := by
  have hs : atomSpan ⟨6322,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6322,by decide⟩ = (⟨3687743681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6322,by decide⟩ = (⟨218535863,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6322_0_0j0
  · exact n6322_0_0j1
  · exact n6322_0_0j2
  · exact n6322_0_0j3
  · exact n6322_0_0j4
  · exact n6322_0_0j5
  · exact n6322_0_0j6
  · exact n6322_0_0j7
  · exact n6322_0_0j8
  · exact n6322_0_0j9
  · exact n6322_0_0j10
private theorem n6323_0_0j0 : SpanFeatureComponent (atomOwner ⟨6323,by decide⟩) 130 (⟨218535863,335544320,by decide,by decide⟩ : ℚ) (⟨3517,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6323_0_0v (by simp) n6323_0_0t0
private theorem n6323_0_0j1 : SpanFeatureComponent (atomOwner ⟨6323,by decide⟩) 130 (⟨218535863,335544320,by decide,by decide⟩ : ℚ) (⟨3517,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6323_0_0v (by simp) n6323_0_0t1
private theorem n6323_0_0j2 : SpanFeatureComponent (atomOwner ⟨6323,by decide⟩) 130 (⟨218535863,335544320,by decide,by decide⟩ : ℚ) (⟨3517,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6323_0_0v (by simp) n6323_0_0t2
private theorem n6323_0_0j3 : SpanFeatureComponent (atomOwner ⟨6323,by decide⟩) 130 (⟨218535863,335544320,by decide,by decide⟩ : ℚ) (⟨3517,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6323_0_0v (by simp) n6323_0_0t3
private theorem n6323_0_0j5 : SpanFeatureComponent (atomOwner ⟨6323,by decide⟩) 130 (⟨218535863,335544320,by decide,by decide⟩ : ℚ) (⟨3517,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6323_0_0v (by simp) n6323_0_0t5
private theorem n6323_0_0j6 : SpanFeatureComponent (atomOwner ⟨6323,by decide⟩) 130 (⟨218535863,335544320,by decide,by decide⟩ : ℚ) (⟨3517,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6323_0_0v (fun _ => activeSpan130) n6323_0_0t6
private theorem n6323_0_0j7 : SpanFeatureComponent (atomOwner ⟨6323,by decide⟩) 130 (⟨218535863,335544320,by decide,by decide⟩ : ℚ) (⟨3517,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6323_0_0v (by simp) n6323_0_0t7
private theorem n6323_0_0j8 : SpanFeatureComponent (atomOwner ⟨6323,by decide⟩) 130 (⟨218535863,335544320,by decide,by decide⟩ : ℚ) (⟨3517,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6323_0_0v (by simp) n6323_0_0t8
private theorem n6323_0_0j9 : SpanFeatureComponent (atomOwner ⟨6323,by decide⟩) 130 (⟨218535863,335544320,by decide,by decide⟩ : ℚ) (⟨3517,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6323_0_0v (by simp) n6323_0_0t9
private theorem n6323_0_0j4 : SpanFeatureComponent (atomOwner ⟨6323,by decide⟩) 130 (⟨218535863,335544320,by decide,by decide⟩ : ℚ) (⟨3517,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6323_valid endpointValue6324_valid endpointPass6323_4
private theorem n6323_0_0j10 : SpanFeatureComponent (atomOwner ⟨6323,by decide⟩) 130 (⟨218535863,335544320,by decide,by decide⟩ : ℚ) (⟨3517,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6323_valid endpointValue6324_valid endpointPass6323_10
theorem atomReplay6323 : Numerics.SpanFeatureBounds (atomOwner ⟨6323,by decide⟩) (atomSpan ⟨6323,by decide⟩) (atomLeft ⟨6323,by decide⟩) (atomRight ⟨6323,by decide⟩) := by
  have hs : atomSpan ⟨6323,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6323,by decide⟩ = (⟨218535863,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6323,by decide⟩ = (⟨3517,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6323_0_0j0
  · exact n6323_0_0j1
  · exact n6323_0_0j2
  · exact n6323_0_0j3
  · exact n6323_0_0j4
  · exact n6323_0_0j5
  · exact n6323_0_0j6
  · exact n6323_0_0j7
  · exact n6323_0_0j8
  · exact n6323_0_0j9
  · exact n6323_0_0j10
private theorem n6324_0_0j0 : SpanFeatureComponent (atomOwner ⟨6324,by decide⟩) 130 (⟨3517,5400,by decide,by decide⟩ : ℚ) (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6324_0_0v (by simp) n6324_0_0t0
private theorem n6324_0_0j1 : SpanFeatureComponent (atomOwner ⟨6324,by decide⟩) 130 (⟨3517,5400,by decide,by decide⟩ : ℚ) (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6324_0_0v (by simp) n6324_0_0t1
private theorem n6324_0_0j2 : SpanFeatureComponent (atomOwner ⟨6324,by decide⟩) 130 (⟨3517,5400,by decide,by decide⟩ : ℚ) (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6324_0_0v (by simp) n6324_0_0t2
private theorem n6324_0_0j3 : SpanFeatureComponent (atomOwner ⟨6324,by decide⟩) 130 (⟨3517,5400,by decide,by decide⟩ : ℚ) (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6324_0_0v (by simp) n6324_0_0t3
private theorem n6324_0_0j5 : SpanFeatureComponent (atomOwner ⟨6324,by decide⟩) 130 (⟨3517,5400,by decide,by decide⟩ : ℚ) (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6324_0_0v (by simp) n6324_0_0t5
private theorem n6324_0_0j6 : SpanFeatureComponent (atomOwner ⟨6324,by decide⟩) 130 (⟨3517,5400,by decide,by decide⟩ : ℚ) (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6324_0_0v (fun _ => activeSpan130) n6324_0_0t6
private theorem n6324_0_0j7 : SpanFeatureComponent (atomOwner ⟨6324,by decide⟩) 130 (⟨3517,5400,by decide,by decide⟩ : ℚ) (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6324_0_0v (by simp) n6324_0_0t7
private theorem n6324_0_0j8 : SpanFeatureComponent (atomOwner ⟨6324,by decide⟩) 130 (⟨3517,5400,by decide,by decide⟩ : ℚ) (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6324_0_0v (by simp) n6324_0_0t8
private theorem n6324_0_0j9 : SpanFeatureComponent (atomOwner ⟨6324,by decide⟩) 130 (⟨3517,5400,by decide,by decide⟩ : ℚ) (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6324_0_0v (by simp) n6324_0_0t9
private theorem n6324_0_0j4 : SpanFeatureComponent (atomOwner ⟨6324,by decide⟩) 130 (⟨3517,5400,by decide,by decide⟩ : ℚ) (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6324_valid endpointValue6325_valid endpointPass6324_4
private theorem n6324_0_0j10 : SpanFeatureComponent (atomOwner ⟨6324,by decide⟩) 130 (⟨3517,5400,by decide,by decide⟩ : ℚ) (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6324_valid endpointValue6325_valid endpointPass6324_10
theorem atomReplay6324 : Numerics.SpanFeatureBounds (atomOwner ⟨6324,by decide⟩) (atomSpan ⟨6324,by decide⟩) (atomLeft ⟨6324,by decide⟩) (atomRight ⟨6324,by decide⟩) := by
  have hs : atomSpan ⟨6324,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6324,by decide⟩ = (⟨3517,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6324,by decide⟩ = (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6324_0_0j0
  · exact n6324_0_0j1
  · exact n6324_0_0j2
  · exact n6324_0_0j3
  · exact n6324_0_0j4
  · exact n6324_0_0j5
  · exact n6324_0_0j6
  · exact n6324_0_0j7
  · exact n6324_0_0j8
  · exact n6324_0_0j9
  · exact n6324_0_0j10
private theorem n6325_0_0j0 : SpanFeatureComponent (atomOwner ⟨6325,by decide⟩) 130 (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) (⟨136590381,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6325_0_0v (by simp) n6325_0_0t0
private theorem n6325_0_0j1 : SpanFeatureComponent (atomOwner ⟨6325,by decide⟩) 130 (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) (⟨136590381,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6325_0_0v (by simp) n6325_0_0t1
private theorem n6325_0_0j2 : SpanFeatureComponent (atomOwner ⟨6325,by decide⟩) 130 (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) (⟨136590381,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6325_0_0v (by simp) n6325_0_0t2
private theorem n6325_0_0j3 : SpanFeatureComponent (atomOwner ⟨6325,by decide⟩) 130 (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) (⟨136590381,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6325_0_0v (by simp) n6325_0_0t3
private theorem n6325_0_0j5 : SpanFeatureComponent (atomOwner ⟨6325,by decide⟩) 130 (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) (⟨136590381,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6325_0_0v (by simp) n6325_0_0t5
private theorem n6325_0_0j6 : SpanFeatureComponent (atomOwner ⟨6325,by decide⟩) 130 (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) (⟨136590381,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6325_0_0v (fun _ => activeSpan130) n6325_0_0t6
private theorem n6325_0_0j7 : SpanFeatureComponent (atomOwner ⟨6325,by decide⟩) 130 (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) (⟨136590381,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6325_0_0v (by simp) n6325_0_0t7
private theorem n6325_0_0j8 : SpanFeatureComponent (atomOwner ⟨6325,by decide⟩) 130 (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) (⟨136590381,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6325_0_0v (by simp) n6325_0_0t8
private theorem n6325_0_0j9 : SpanFeatureComponent (atomOwner ⟨6325,by decide⟩) 130 (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) (⟨136590381,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6325_0_0v (by simp) n6325_0_0t9
private theorem n6325_0_0j4 : SpanFeatureComponent (atomOwner ⟨6325,by decide⟩) 130 (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) (⟨136590381,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6325_valid endpointValue6326_valid endpointPass6325_4
private theorem n6325_0_0j10 : SpanFeatureComponent (atomOwner ⟨6325,by decide⟩) 130 (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) (⟨136590381,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6325_valid endpointValue6326_valid endpointPass6325_10
theorem atomReplay6325 : Numerics.SpanFeatureBounds (atomOwner ⟨6325,by decide⟩) (atomSpan ⟨6325,by decide⟩) (atomLeft ⟨6325,by decide⟩) (atomRight ⟨6325,by decide⟩) := by
  have hs : atomSpan ⟨6325,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6325,by decide⟩ = (⟨5900625587,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6325,by decide⟩ = (⟨136590381,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6325_0_0j0
  · exact n6325_0_0j1
  · exact n6325_0_0j2
  · exact n6325_0_0j3
  · exact n6325_0_0j4
  · exact n6325_0_0j5
  · exact n6325_0_0j6
  · exact n6325_0_0j7
  · exact n6325_0_0j8
  · exact n6325_0_0j9
  · exact n6325_0_0j10
private theorem n6326_0_0j0 : SpanFeatureComponent (atomOwner ⟨6326,by decide⟩) 130 (⟨136590381,209715200,by decide,by decide⟩ : ℚ) (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6326_0_0v (by simp) n6326_0_0t0
private theorem n6326_0_0j1 : SpanFeatureComponent (atomOwner ⟨6326,by decide⟩) 130 (⟨136590381,209715200,by decide,by decide⟩ : ℚ) (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6326_0_0v (by simp) n6326_0_0t1
private theorem n6326_0_0j2 : SpanFeatureComponent (atomOwner ⟨6326,by decide⟩) 130 (⟨136590381,209715200,by decide,by decide⟩ : ℚ) (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6326_0_0v (by simp) n6326_0_0t2
private theorem n6326_0_0j3 : SpanFeatureComponent (atomOwner ⟨6326,by decide⟩) 130 (⟨136590381,209715200,by decide,by decide⟩ : ℚ) (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6326_0_0v (by simp) n6326_0_0t3
private theorem n6326_0_0j5 : SpanFeatureComponent (atomOwner ⟨6326,by decide⟩) 130 (⟨136590381,209715200,by decide,by decide⟩ : ℚ) (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6326_0_0v (by simp) n6326_0_0t5
private theorem n6326_0_0j6 : SpanFeatureComponent (atomOwner ⟨6326,by decide⟩) 130 (⟨136590381,209715200,by decide,by decide⟩ : ℚ) (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6326_0_0v (fun _ => activeSpan130) n6326_0_0t6
private theorem n6326_0_0j7 : SpanFeatureComponent (atomOwner ⟨6326,by decide⟩) 130 (⟨136590381,209715200,by decide,by decide⟩ : ℚ) (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6326_0_0v (by simp) n6326_0_0t7
private theorem n6326_0_0j8 : SpanFeatureComponent (atomOwner ⟨6326,by decide⟩) 130 (⟨136590381,209715200,by decide,by decide⟩ : ℚ) (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6326_0_0v (by simp) n6326_0_0t8
private theorem n6326_0_0j9 : SpanFeatureComponent (atomOwner ⟨6326,by decide⟩) 130 (⟨136590381,209715200,by decide,by decide⟩ : ℚ) (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6326_0_0v (by simp) n6326_0_0t9
private theorem n6326_0_0j4 : SpanFeatureComponent (atomOwner ⟨6326,by decide⟩) 130 (⟨136590381,209715200,by decide,by decide⟩ : ℚ) (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6326_valid endpointValue6327_valid endpointPass6326_4
private theorem n6326_0_0j10 : SpanFeatureComponent (atomOwner ⟨6326,by decide⟩) 130 (⟨136590381,209715200,by decide,by decide⟩ : ℚ) (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6326_valid endpointValue6327_valid endpointPass6326_10
theorem atomReplay6326 : Numerics.SpanFeatureBounds (atomOwner ⟨6326,by decide⟩) (atomSpan ⟨6326,by decide⟩) (atomLeft ⟨6326,by decide⟩) (atomRight ⟨6326,by decide⟩) := by
  have hs : atomSpan ⟨6326,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6326,by decide⟩ = (⟨136590381,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6326,by decide⟩ = (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6326_0_0j0
  · exact n6326_0_0j1
  · exact n6326_0_0j2
  · exact n6326_0_0j3
  · exact n6326_0_0j4
  · exact n6326_0_0j5
  · exact n6326_0_0j6
  · exact n6326_0_0j7
  · exact n6326_0_0j8
  · exact n6326_0_0j9
  · exact n6326_0_0j10
private theorem n6327_0_0j0 : SpanFeatureComponent (atomOwner ⟨6327,by decide⟩) 130 (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) (⟨92200979,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6327_0_0v (by simp) n6327_0_0t0
private theorem n6327_0_0j1 : SpanFeatureComponent (atomOwner ⟨6327,by decide⟩) 130 (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) (⟨92200979,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6327_0_0v (by simp) n6327_0_0t1
private theorem n6327_0_0j2 : SpanFeatureComponent (atomOwner ⟨6327,by decide⟩) 130 (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) (⟨92200979,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6327_0_0v (by simp) n6327_0_0t2
private theorem n6327_0_0j3 : SpanFeatureComponent (atomOwner ⟨6327,by decide⟩) 130 (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) (⟨92200979,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6327_0_0v (by simp) n6327_0_0t3
private theorem n6327_0_0j5 : SpanFeatureComponent (atomOwner ⟨6327,by decide⟩) 130 (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) (⟨92200979,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6327_0_0v (by simp) n6327_0_0t5
private theorem n6327_0_0j6 : SpanFeatureComponent (atomOwner ⟨6327,by decide⟩) 130 (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) (⟨92200979,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6327_0_0v (fun _ => activeSpan130) n6327_0_0t6
private theorem n6327_0_0j7 : SpanFeatureComponent (atomOwner ⟨6327,by decide⟩) 130 (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) (⟨92200979,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6327_0_0v (by simp) n6327_0_0t7
private theorem n6327_0_0j8 : SpanFeatureComponent (atomOwner ⟨6327,by decide⟩) 130 (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) (⟨92200979,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6327_0_0v (by simp) n6327_0_0t8
private theorem n6327_0_0j9 : SpanFeatureComponent (atomOwner ⟨6327,by decide⟩) 130 (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) (⟨92200979,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6327_0_0v (by simp) n6327_0_0t9
private theorem n6327_0_0j4 : SpanFeatureComponent (atomOwner ⟨6327,by decide⟩) 130 (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) (⟨92200979,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6327_valid endpointValue6328_valid endpointPass6327_4
private theorem n6327_0_0j10 : SpanFeatureComponent (atomOwner ⟨6327,by decide⟩) 130 (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) (⟨92200979,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6327_valid endpointValue6328_valid endpointPass6327_10
theorem atomReplay6327 : Numerics.SpanFeatureBounds (atomOwner ⟨6327,by decide⟩) (atomSpan ⟨6327,by decide⟩) (atomLeft ⟨6327,by decide⟩) (atomRight ⟨6327,by decide⟩) := by
  have hs : atomSpan ⟨6327,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6327,by decide⟩ = (⟨29503917413,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6327,by decide⟩ = (⟨92200979,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6327_0_0j0
  · exact n6327_0_0j1
  · exact n6327_0_0j2
  · exact n6327_0_0j3
  · exact n6327_0_0j4
  · exact n6327_0_0j5
  · exact n6327_0_0j6
  · exact n6327_0_0j7
  · exact n6327_0_0j8
  · exact n6327_0_0j9
  · exact n6327_0_0j10
private theorem n6328_0_0j0 : SpanFeatureComponent (atomOwner ⟨6328,by decide⟩) 130 (⟨92200979,141557760,by decide,by decide⟩ : ℚ) (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6328_0_0v (by simp) n6328_0_0t0
private theorem n6328_0_0j1 : SpanFeatureComponent (atomOwner ⟨6328,by decide⟩) 130 (⟨92200979,141557760,by decide,by decide⟩ : ℚ) (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6328_0_0v (by simp) n6328_0_0t1
private theorem n6328_0_0j2 : SpanFeatureComponent (atomOwner ⟨6328,by decide⟩) 130 (⟨92200979,141557760,by decide,by decide⟩ : ℚ) (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6328_0_0v (by simp) n6328_0_0t2
private theorem n6328_0_0j3 : SpanFeatureComponent (atomOwner ⟨6328,by decide⟩) 130 (⟨92200979,141557760,by decide,by decide⟩ : ℚ) (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6328_0_0v (by simp) n6328_0_0t3
private theorem n6328_0_0j5 : SpanFeatureComponent (atomOwner ⟨6328,by decide⟩) 130 (⟨92200979,141557760,by decide,by decide⟩ : ℚ) (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6328_0_0v (by simp) n6328_0_0t5
private theorem n6328_0_0j6 : SpanFeatureComponent (atomOwner ⟨6328,by decide⟩) 130 (⟨92200979,141557760,by decide,by decide⟩ : ℚ) (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6328_0_0v (fun _ => activeSpan130) n6328_0_0t6
private theorem n6328_0_0j7 : SpanFeatureComponent (atomOwner ⟨6328,by decide⟩) 130 (⟨92200979,141557760,by decide,by decide⟩ : ℚ) (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6328_0_0v (by simp) n6328_0_0t7
private theorem n6328_0_0j8 : SpanFeatureComponent (atomOwner ⟨6328,by decide⟩) 130 (⟨92200979,141557760,by decide,by decide⟩ : ℚ) (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6328_0_0v (by simp) n6328_0_0t8
private theorem n6328_0_0j9 : SpanFeatureComponent (atomOwner ⟨6328,by decide⟩) 130 (⟨92200979,141557760,by decide,by decide⟩ : ℚ) (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6328_0_0v (by simp) n6328_0_0t9
private theorem n6328_0_0j4 : SpanFeatureComponent (atomOwner ⟨6328,by decide⟩) 130 (⟨92200979,141557760,by decide,by decide⟩ : ℚ) (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6328_valid endpointValue6329_valid endpointPass6328_4
private theorem n6328_0_0j10 : SpanFeatureComponent (atomOwner ⟨6328,by decide⟩) 130 (⟨92200979,141557760,by decide,by decide⟩ : ℚ) (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6328_valid endpointValue6329_valid endpointPass6328_10
theorem atomReplay6328 : Numerics.SpanFeatureBounds (atomOwner ⟨6328,by decide⟩) (atomSpan ⟨6328,by decide⟩) (atomLeft ⟨6328,by decide⟩) (atomRight ⟨6328,by decide⟩) := by
  have hs : atomSpan ⟨6328,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6328,by decide⟩ = (⟨92200979,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6328,by decide⟩ = (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6328_0_0j0
  · exact n6328_0_0j1
  · exact n6328_0_0j2
  · exact n6328_0_0j3
  · exact n6328_0_0j4
  · exact n6328_0_0j5
  · exact n6328_0_0j6
  · exact n6328_0_0j7
  · exact n6328_0_0j8
  · exact n6328_0_0j9
  · exact n6328_0_0j10
private theorem n6329_0_0j0 : SpanFeatureComponent (atomOwner ⟨6329,by decide⟩) 130 (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6329_0_0v (by simp) n6329_0_0t0
private theorem n6329_0_0j1 : SpanFeatureComponent (atomOwner ⟨6329,by decide⟩) 130 (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6329_0_0v (by simp) n6329_0_0t1
private theorem n6329_0_0j2 : SpanFeatureComponent (atomOwner ⟨6329,by decide⟩) 130 (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6329_0_0v (by simp) n6329_0_0t2
private theorem n6329_0_0j3 : SpanFeatureComponent (atomOwner ⟨6329,by decide⟩) 130 (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6329_0_0v (by simp) n6329_0_0t3
private theorem n6329_0_0j5 : SpanFeatureComponent (atomOwner ⟨6329,by decide⟩) 130 (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6329_0_0v (by simp) n6329_0_0t5
private theorem n6329_0_0j6 : SpanFeatureComponent (atomOwner ⟨6329,by decide⟩) 130 (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6329_0_0v (fun _ => activeSpan130) n6329_0_0t6
private theorem n6329_0_0j7 : SpanFeatureComponent (atomOwner ⟨6329,by decide⟩) 130 (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6329_0_0v (by simp) n6329_0_0t7
private theorem n6329_0_0j8 : SpanFeatureComponent (atomOwner ⟨6329,by decide⟩) 130 (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6329_0_0v (by simp) n6329_0_0t8
private theorem n6329_0_0j9 : SpanFeatureComponent (atomOwner ⟨6329,by decide⟩) 130 (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6329_0_0v (by simp) n6329_0_0t9
private theorem n6329_0_0j4 : SpanFeatureComponent (atomOwner ⟨6329,by decide⟩) 130 (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6329_valid endpointValue6330_valid endpointPass6329_4
private theorem n6329_0_0j10 : SpanFeatureComponent (atomOwner ⟨6329,by decide⟩) 130 (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6329_valid endpointValue6330_valid endpointPass6329_10
theorem atomReplay6329 : Numerics.SpanFeatureBounds (atomOwner ⟨6329,by decide⟩) (atomSpan ⟨6329,by decide⟩) (atomLeft ⟨6329,by decide⟩) (atomRight ⟨6329,by decide⟩) := by
  have hs : atomSpan ⟨6329,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6329,by decide⟩ = (⟨1092767033,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6329,by decide⟩ = (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6329_0_0j0
  · exact n6329_0_0j1
  · exact n6329_0_0j2
  · exact n6329_0_0j3
  · exact n6329_0_0j4
  · exact n6329_0_0j5
  · exact n6329_0_0j6
  · exact n6329_0_0j7
  · exact n6329_0_0j8
  · exact n6329_0_0j9
  · exact n6329_0_0j10
private theorem n6330_0_0j0 : SpanFeatureComponent (atomOwner ⟨6330,by decide⟩) 130 (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6330_0_0v (by simp) n6330_0_0t0
private theorem n6330_0_0j1 : SpanFeatureComponent (atomOwner ⟨6330,by decide⟩) 130 (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6330_0_0v (by simp) n6330_0_0t1
private theorem n6330_0_0j2 : SpanFeatureComponent (atomOwner ⟨6330,by decide⟩) 130 (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6330_0_0v (by simp) n6330_0_0t2
private theorem n6330_0_0j3 : SpanFeatureComponent (atomOwner ⟨6330,by decide⟩) 130 (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6330_0_0v (by simp) n6330_0_0t3
private theorem n6330_0_0j5 : SpanFeatureComponent (atomOwner ⟨6330,by decide⟩) 130 (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6330_0_0v (by simp) n6330_0_0t5
private theorem n6330_0_0j6 : SpanFeatureComponent (atomOwner ⟨6330,by decide⟩) 130 (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6330_0_0v (fun _ => activeSpan130) n6330_0_0t6
private theorem n6330_0_0j7 : SpanFeatureComponent (atomOwner ⟨6330,by decide⟩) 130 (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6330_0_0v (by simp) n6330_0_0t7
private theorem n6330_0_0j8 : SpanFeatureComponent (atomOwner ⟨6330,by decide⟩) 130 (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6330_0_0v (by simp) n6330_0_0t8
private theorem n6330_0_0j9 : SpanFeatureComponent (atomOwner ⟨6330,by decide⟩) 130 (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6330_0_0v (by simp) n6330_0_0t9
private theorem n6330_0_0j4 : SpanFeatureComponent (atomOwner ⟨6330,by decide⟩) 130 (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6330_valid endpointValue6331_valid endpointPass6330_4
private theorem n6330_0_0j10 : SpanFeatureComponent (atomOwner ⟨6330,by decide⟩) 130 (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6330_valid endpointValue6331_valid endpointPass6330_10
theorem atomReplay6330 : Numerics.SpanFeatureBounds (atomOwner ⟨6330,by decide⟩) (atomSpan ⟨6330,by decide⟩) (atomLeft ⟨6330,by decide⟩) (atomRight ⟨6330,by decide⟩) := by
  have hs : atomSpan ⟨6330,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6330,by decide⟩ = (⟨737627681,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6330,by decide⟩ = (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6330_0_0j0
  · exact n6330_0_0j1
  · exact n6330_0_0j2
  · exact n6330_0_0j3
  · exact n6330_0_0j4
  · exact n6330_0_0j5
  · exact n6330_0_0j6
  · exact n6330_0_0j7
  · exact n6330_0_0j8
  · exact n6330_0_0j9
  · exact n6330_0_0j10
private theorem n6331_0_0j0 : SpanFeatureComponent (atomOwner ⟨6331,by decide⟩) 130 (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) (⟨2134397,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6331_0_0v (by simp) n6331_0_0t0
private theorem n6331_0_0j1 : SpanFeatureComponent (atomOwner ⟨6331,by decide⟩) 130 (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) (⟨2134397,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6331_0_0v (by simp) n6331_0_0t1
private theorem n6331_0_0j2 : SpanFeatureComponent (atomOwner ⟨6331,by decide⟩) 130 (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) (⟨2134397,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6331_0_0v (by simp) n6331_0_0t2
private theorem n6331_0_0j3 : SpanFeatureComponent (atomOwner ⟨6331,by decide⟩) 130 (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) (⟨2134397,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6331_0_0v (by simp) n6331_0_0t3
private theorem n6331_0_0j5 : SpanFeatureComponent (atomOwner ⟨6331,by decide⟩) 130 (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) (⟨2134397,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6331_0_0v (by simp) n6331_0_0t5
private theorem n6331_0_0j6 : SpanFeatureComponent (atomOwner ⟨6331,by decide⟩) 130 (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) (⟨2134397,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6331_0_0v (fun _ => activeSpan130) n6331_0_0t6
private theorem n6331_0_0j7 : SpanFeatureComponent (atomOwner ⟨6331,by decide⟩) 130 (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) (⟨2134397,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6331_0_0v (by simp) n6331_0_0t7
private theorem n6331_0_0j8 : SpanFeatureComponent (atomOwner ⟨6331,by decide⟩) 130 (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) (⟨2134397,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6331_0_0v (by simp) n6331_0_0t8
private theorem n6331_0_0j9 : SpanFeatureComponent (atomOwner ⟨6331,by decide⟩) 130 (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) (⟨2134397,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6331_0_0v (by simp) n6331_0_0t9
private theorem n6331_0_0j4 : SpanFeatureComponent (atomOwner ⟨6331,by decide⟩) 130 (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) (⟨2134397,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6331_valid endpointValue6332_valid endpointPass6331_4
private theorem n6331_0_0j10 : SpanFeatureComponent (atomOwner ⟨6331,by decide⟩) 130 (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) (⟨2134397,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6331_valid endpointValue6332_valid endpointPass6331_10
theorem atomReplay6331 : Numerics.SpanFeatureBounds (atomOwner ⟨6331,by decide⟩) (atomSpan ⟨6331,by decide⟩) (atomLeft ⟨6331,by decide⟩) (atomRight ⟨6331,by decide⟩) := by
  have hs : atomSpan ⟨6331,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6331,by decide⟩ = (⟨29505505321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6331,by decide⟩ = (⟨2134397,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6331_0_0j0
  · exact n6331_0_0j1
  · exact n6331_0_0j2
  · exact n6331_0_0j3
  · exact n6331_0_0j4
  · exact n6331_0_0j5
  · exact n6331_0_0j6
  · exact n6331_0_0j7
  · exact n6331_0_0j8
  · exact n6331_0_0j9
  · exact n6331_0_0j10
private theorem n6332_0_0j0 : SpanFeatureComponent (atomOwner ⟨6332,by decide⟩) 130 (⟨2134397,3276800,by decide,by decide⟩ : ℚ) (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6332_0_0v (by simp) n6332_0_0t0
private theorem n6332_0_0j1 : SpanFeatureComponent (atomOwner ⟨6332,by decide⟩) 130 (⟨2134397,3276800,by decide,by decide⟩ : ℚ) (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6332_0_0v (by simp) n6332_0_0t1
private theorem n6332_0_0j2 : SpanFeatureComponent (atomOwner ⟨6332,by decide⟩) 130 (⟨2134397,3276800,by decide,by decide⟩ : ℚ) (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6332_0_0v (by simp) n6332_0_0t2
private theorem n6332_0_0j3 : SpanFeatureComponent (atomOwner ⟨6332,by decide⟩) 130 (⟨2134397,3276800,by decide,by decide⟩ : ℚ) (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6332_0_0v (by simp) n6332_0_0t3
private theorem n6332_0_0j5 : SpanFeatureComponent (atomOwner ⟨6332,by decide⟩) 130 (⟨2134397,3276800,by decide,by decide⟩ : ℚ) (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6332_0_0v (by simp) n6332_0_0t5
private theorem n6332_0_0j6 : SpanFeatureComponent (atomOwner ⟨6332,by decide⟩) 130 (⟨2134397,3276800,by decide,by decide⟩ : ℚ) (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6332_0_0v (fun _ => activeSpan130) n6332_0_0t6
private theorem n6332_0_0j7 : SpanFeatureComponent (atomOwner ⟨6332,by decide⟩) 130 (⟨2134397,3276800,by decide,by decide⟩ : ℚ) (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6332_0_0v (by simp) n6332_0_0t7
private theorem n6332_0_0j8 : SpanFeatureComponent (atomOwner ⟨6332,by decide⟩) 130 (⟨2134397,3276800,by decide,by decide⟩ : ℚ) (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6332_0_0v (by simp) n6332_0_0t8
private theorem n6332_0_0j9 : SpanFeatureComponent (atomOwner ⟨6332,by decide⟩) 130 (⟨2134397,3276800,by decide,by decide⟩ : ℚ) (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6332_0_0v (by simp) n6332_0_0t9
private theorem n6332_0_0j4 : SpanFeatureComponent (atomOwner ⟨6332,by decide⟩) 130 (⟨2134397,3276800,by decide,by decide⟩ : ℚ) (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6332_valid endpointValue6333_valid endpointPass6332_4
private theorem n6332_0_0j10 : SpanFeatureComponent (atomOwner ⟨6332,by decide⟩) 130 (⟨2134397,3276800,by decide,by decide⟩ : ℚ) (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6332_valid endpointValue6333_valid endpointPass6332_10
theorem atomReplay6332 : Numerics.SpanFeatureBounds (atomOwner ⟨6332,by decide⟩) (atomSpan ⟨6332,by decide⟩) (atomLeft ⟨6332,by decide⟩) (atomRight ⟨6332,by decide⟩) := by
  have hs : atomSpan ⟨6332,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6332,by decide⟩ = (⟨2134397,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6332,by decide⟩ = (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6332_0_0j0
  · exact n6332_0_0j1
  · exact n6332_0_0j2
  · exact n6332_0_0j3
  · exact n6332_0_0j4
  · exact n6332_0_0j5
  · exact n6332_0_0j6
  · exact n6332_0_0j7
  · exact n6332_0_0j8
  · exact n6332_0_0j9
  · exact n6332_0_0j10
private theorem n6333_0_0j0 : SpanFeatureComponent (atomOwner ⟨6333,by decide⟩) 130 (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6333_0_0v (by simp) n6333_0_0t0
private theorem n6333_0_0j1 : SpanFeatureComponent (atomOwner ⟨6333,by decide⟩) 130 (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6333_0_0v (by simp) n6333_0_0t1
private theorem n6333_0_0j2 : SpanFeatureComponent (atomOwner ⟨6333,by decide⟩) 130 (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6333_0_0v (by simp) n6333_0_0t2
private theorem n6333_0_0j3 : SpanFeatureComponent (atomOwner ⟨6333,by decide⟩) 130 (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6333_0_0v (by simp) n6333_0_0t3
private theorem n6333_0_0j5 : SpanFeatureComponent (atomOwner ⟨6333,by decide⟩) 130 (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6333_0_0v (by simp) n6333_0_0t5
private theorem n6333_0_0j6 : SpanFeatureComponent (atomOwner ⟨6333,by decide⟩) 130 (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6333_0_0v (fun _ => activeSpan130) n6333_0_0t6
private theorem n6333_0_0j7 : SpanFeatureComponent (atomOwner ⟨6333,by decide⟩) 130 (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6333_0_0v (by simp) n6333_0_0t7
private theorem n6333_0_0j8 : SpanFeatureComponent (atomOwner ⟨6333,by decide⟩) 130 (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6333_0_0v (by simp) n6333_0_0t8
private theorem n6333_0_0j9 : SpanFeatureComponent (atomOwner ⟨6333,by decide⟩) 130 (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6333_0_0v (by simp) n6333_0_0t9
private theorem n6333_0_0j4 : SpanFeatureComponent (atomOwner ⟨6333,by decide⟩) 130 (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6333_valid endpointValue6334_valid endpointPass6333_4
private theorem n6333_0_0j10 : SpanFeatureComponent (atomOwner ⟨6333,by decide⟩) 130 (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6333_valid endpointValue6334_valid endpointPass6333_10
theorem atomReplay6333 : Numerics.SpanFeatureBounds (atomOwner ⟨6333,by decide⟩) (atomSpan ⟨6333,by decide⟩) (atomLeft ⟨6333,by decide⟩) (atomRight ⟨6333,by decide⟩) := by
  have hs : atomSpan ⟨6333,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6333,by decide⟩ = (⟨5901260731,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6333,by decide⟩ = (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6333_0_0j0
  · exact n6333_0_0j1
  · exact n6333_0_0j2
  · exact n6333_0_0j3
  · exact n6333_0_0j4
  · exact n6333_0_0j5
  · exact n6333_0_0j6
  · exact n6333_0_0j7
  · exact n6333_0_0j8
  · exact n6333_0_0j9
  · exact n6333_0_0j10
private theorem n6334_0_0j0 : SpanFeatureComponent (atomOwner ⟨6334,by decide⟩) 130 (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) (⟨218571147,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6334_0_0v (by simp) n6334_0_0t0
private theorem n6334_0_0j1 : SpanFeatureComponent (atomOwner ⟨6334,by decide⟩) 130 (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) (⟨218571147,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6334_0_0v (by simp) n6334_0_0t1
private theorem n6334_0_0j2 : SpanFeatureComponent (atomOwner ⟨6334,by decide⟩) 130 (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) (⟨218571147,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6334_0_0v (by simp) n6334_0_0t2
private theorem n6334_0_0j3 : SpanFeatureComponent (atomOwner ⟨6334,by decide⟩) 130 (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) (⟨218571147,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6334_0_0v (by simp) n6334_0_0t3
private theorem n6334_0_0j5 : SpanFeatureComponent (atomOwner ⟨6334,by decide⟩) 130 (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) (⟨218571147,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6334_0_0v (by simp) n6334_0_0t5
private theorem n6334_0_0j6 : SpanFeatureComponent (atomOwner ⟨6334,by decide⟩) 130 (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) (⟨218571147,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6334_0_0v (fun _ => activeSpan130) n6334_0_0t6
private theorem n6334_0_0j7 : SpanFeatureComponent (atomOwner ⟨6334,by decide⟩) 130 (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) (⟨218571147,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6334_0_0v (by simp) n6334_0_0t7
private theorem n6334_0_0j8 : SpanFeatureComponent (atomOwner ⟨6334,by decide⟩) 130 (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) (⟨218571147,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6334_0_0v (by simp) n6334_0_0t8
private theorem n6334_0_0j9 : SpanFeatureComponent (atomOwner ⟨6334,by decide⟩) 130 (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) (⟨218571147,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6334_0_0v (by simp) n6334_0_0t9
private theorem n6334_0_0j4 : SpanFeatureComponent (atomOwner ⟨6334,by decide⟩) 130 (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) (⟨218571147,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6334_valid endpointValue6335_valid endpointPass6334_4
private theorem n6334_0_0j10 : SpanFeatureComponent (atomOwner ⟨6334,by decide⟩) 130 (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) (⟨218571147,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6334_valid endpointValue6335_valid endpointPass6334_10
theorem atomReplay6334 : Numerics.SpanFeatureBounds (atomOwner ⟨6334,by decide⟩) (atomSpan ⟨6334,by decide⟩) (atomLeft ⟨6334,by decide⟩) (atomRight ⟨6334,by decide⟩) := by
  have hs : atomSpan ⟨6334,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6334,by decide⟩ = (⟨3688337987,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6334,by decide⟩ = (⟨218571147,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6334_0_0j0
  · exact n6334_0_0j1
  · exact n6334_0_0j2
  · exact n6334_0_0j3
  · exact n6334_0_0j4
  · exact n6334_0_0j5
  · exact n6334_0_0j6
  · exact n6334_0_0j7
  · exact n6334_0_0j8
  · exact n6334_0_0j9
  · exact n6334_0_0j10
private theorem n6335_0_0j0 : SpanFeatureComponent (atomOwner ⟨6335,by decide⟩) 130 (⟨218571147,335544320,by decide,by decide⟩ : ℚ) (⟨461054789,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6335_0_0v (by simp) n6335_0_0t0
private theorem n6335_0_0j1 : SpanFeatureComponent (atomOwner ⟨6335,by decide⟩) 130 (⟨218571147,335544320,by decide,by decide⟩ : ℚ) (⟨461054789,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6335_0_0v (by simp) n6335_0_0t1
private theorem n6335_0_0j2 : SpanFeatureComponent (atomOwner ⟨6335,by decide⟩) 130 (⟨218571147,335544320,by decide,by decide⟩ : ℚ) (⟨461054789,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6335_0_0v (by simp) n6335_0_0t2
private theorem n6335_0_0j3 : SpanFeatureComponent (atomOwner ⟨6335,by decide⟩) 130 (⟨218571147,335544320,by decide,by decide⟩ : ℚ) (⟨461054789,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6335_0_0v (by simp) n6335_0_0t3
private theorem n6335_0_0j5 : SpanFeatureComponent (atomOwner ⟨6335,by decide⟩) 130 (⟨218571147,335544320,by decide,by decide⟩ : ℚ) (⟨461054789,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6335_0_0v (by simp) n6335_0_0t5
private theorem n6335_0_0j6 : SpanFeatureComponent (atomOwner ⟨6335,by decide⟩) 130 (⟨218571147,335544320,by decide,by decide⟩ : ℚ) (⟨461054789,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6335_0_0v (fun _ => activeSpan130) n6335_0_0t6
private theorem n6335_0_0j7 : SpanFeatureComponent (atomOwner ⟨6335,by decide⟩) 130 (⟨218571147,335544320,by decide,by decide⟩ : ℚ) (⟨461054789,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6335_0_0v (by simp) n6335_0_0t7
private theorem n6335_0_0j8 : SpanFeatureComponent (atomOwner ⟨6335,by decide⟩) 130 (⟨218571147,335544320,by decide,by decide⟩ : ℚ) (⟨461054789,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6335_0_0v (by simp) n6335_0_0t8
private theorem n6335_0_0j9 : SpanFeatureComponent (atomOwner ⟨6335,by decide⟩) 130 (⟨218571147,335544320,by decide,by decide⟩ : ℚ) (⟨461054789,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6335_0_0v (by simp) n6335_0_0t9
private theorem n6335_0_0j4 : SpanFeatureComponent (atomOwner ⟨6335,by decide⟩) 130 (⟨218571147,335544320,by decide,by decide⟩ : ℚ) (⟨461054789,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6335_valid endpointValue6336_valid endpointPass6335_4
private theorem n6335_0_0j10 : SpanFeatureComponent (atomOwner ⟨6335,by decide⟩) 130 (⟨218571147,335544320,by decide,by decide⟩ : ℚ) (⟨461054789,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6335_valid endpointValue6336_valid endpointPass6335_10
theorem atomReplay6335 : Numerics.SpanFeatureBounds (atomOwner ⟨6335,by decide⟩) (atomSpan ⟨6335,by decide⟩) (atomLeft ⟨6335,by decide⟩) (atomRight ⟨6335,by decide⟩) := by
  have hs : atomSpan ⟨6335,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6335,by decide⟩ = (⟨218571147,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6335,by decide⟩ = (⟨461054789,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6335_0_0j0
  · exact n6335_0_0j1
  · exact n6335_0_0j2
  · exact n6335_0_0j3
  · exact n6335_0_0j4
  · exact n6335_0_0j5
  · exact n6335_0_0j6
  · exact n6335_0_0j7
  · exact n6335_0_0j8
  · exact n6335_0_0j9
  · exact n6335_0_0j10

theorem replayPart197 : CoversIndices AtomReplayed 6304 6336 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6304 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6304
  · intro h
    exact atomReplay6305
  · intro h
    exact atomReplay6306
  · intro h
    exact atomReplay6307
  · intro h
    exact atomReplay6308
  · intro h
    exact atomReplay6309
  · intro h
    exact atomReplay6310
  · intro h
    exact atomReplay6311
  · intro h
    exact atomReplay6312
  · intro h
    exact atomReplay6313
  · intro h
    exact atomReplay6314
  · intro h
    exact atomReplay6315
  · intro h
    exact atomReplay6316
  · intro h
    exact atomReplay6317
  · intro h
    exact atomReplay6318
  · intro h
    exact atomReplay6319
  · intro h
    exact atomReplay6320
  · intro h
    exact atomReplay6321
  · intro h
    exact atomReplay6322
  · intro h
    exact atomReplay6323
  · intro h
    exact atomReplay6324
  · intro h
    exact atomReplay6325
  · intro h
    exact atomReplay6326
  · intro h
    exact atomReplay6327
  · intro h
    exact atomReplay6328
  · intro h
    exact atomReplay6329
  · intro h
    exact atomReplay6330
  · intro h
    exact atomReplay6331
  · intro h
    exact atomReplay6332
  · intro h
    exact atomReplay6333
  · intro h
    exact atomReplay6334
  · intro h
    exact atomReplay6335
end Frankl.CertificateFeature
