import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part205
import Frankl.CertificateFeatureReplay.Part203
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6560_0_0j0 : SpanFeatureComponent (atomOwner ⟨6560,by decide⟩) 130 (⟨3426363,5242880,by decide,by decide⟩ : ℚ) (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6560_0_0v (by simp) n6560_0_0t0
private theorem n6560_0_0j1 : SpanFeatureComponent (atomOwner ⟨6560,by decide⟩) 130 (⟨3426363,5242880,by decide,by decide⟩ : ℚ) (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6560_0_0v (by simp) n6560_0_0t1
private theorem n6560_0_0j2 : SpanFeatureComponent (atomOwner ⟨6560,by decide⟩) 130 (⟨3426363,5242880,by decide,by decide⟩ : ℚ) (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6560_0_0v (by simp) n6560_0_0t2
private theorem n6560_0_0j3 : SpanFeatureComponent (atomOwner ⟨6560,by decide⟩) 130 (⟨3426363,5242880,by decide,by decide⟩ : ℚ) (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6560_0_0v (by simp) n6560_0_0t3
private theorem n6560_0_0j5 : SpanFeatureComponent (atomOwner ⟨6560,by decide⟩) 130 (⟨3426363,5242880,by decide,by decide⟩ : ℚ) (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6560_0_0v (by simp) n6560_0_0t5
private theorem n6560_0_0j6 : SpanFeatureComponent (atomOwner ⟨6560,by decide⟩) 130 (⟨3426363,5242880,by decide,by decide⟩ : ℚ) (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6560_0_0v (fun _ => activeSpan130) n6560_0_0t6
private theorem n6560_0_0j7 : SpanFeatureComponent (atomOwner ⟨6560,by decide⟩) 130 (⟨3426363,5242880,by decide,by decide⟩ : ℚ) (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6560_0_0v (by simp) n6560_0_0t7
private theorem n6560_0_0j8 : SpanFeatureComponent (atomOwner ⟨6560,by decide⟩) 130 (⟨3426363,5242880,by decide,by decide⟩ : ℚ) (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6560_0_0v (by simp) n6560_0_0t8
private theorem n6560_0_0j9 : SpanFeatureComponent (atomOwner ⟨6560,by decide⟩) 130 (⟨3426363,5242880,by decide,by decide⟩ : ℚ) (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6560_0_0v (by simp) n6560_0_0t9
private theorem n6560_0_0j4 : SpanFeatureComponent (atomOwner ⟨6560,by decide⟩) 130 (⟨3426363,5242880,by decide,by decide⟩ : ℚ) (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6560_valid endpointValue6561_valid endpointPass6560_4
private theorem n6560_0_0j10 : SpanFeatureComponent (atomOwner ⟨6560,by decide⟩) 130 (⟨3426363,5242880,by decide,by decide⟩ : ℚ) (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6560_valid endpointValue6561_valid endpointPass6560_10
theorem atomReplay6560 : Numerics.SpanFeatureBounds (atomOwner ⟨6560,by decide⟩) (atomSpan ⟨6560,by decide⟩) (atomLeft ⟨6560,by decide⟩) (atomRight ⟨6560,by decide⟩) := by
  have hs : atomSpan ⟨6560,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6560,by decide⟩ = (⟨3426363,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6560,by decide⟩ = (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6560_0_0j0
  · exact n6560_0_0j1
  · exact n6560_0_0j2
  · exact n6560_0_0j3
  · exact n6560_0_0j4
  · exact n6560_0_0j5
  · exact n6560_0_0j6
  · exact n6560_0_0j7
  · exact n6560_0_0j8
  · exact n6560_0_0j9
  · exact n6560_0_0j10
private theorem n6561_0_0j0 : SpanFeatureComponent (atomOwner ⟨6561,by decide⟩) 130 (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6561_0_0v (by simp) n6561_0_0t0
private theorem n6561_0_0j1 : SpanFeatureComponent (atomOwner ⟨6561,by decide⟩) 130 (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6561_0_0v (by simp) n6561_0_0t1
private theorem n6561_0_0j2 : SpanFeatureComponent (atomOwner ⟨6561,by decide⟩) 130 (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6561_0_0v (by simp) n6561_0_0t2
private theorem n6561_0_0j3 : SpanFeatureComponent (atomOwner ⟨6561,by decide⟩) 130 (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6561_0_0v (by simp) n6561_0_0t3
private theorem n6561_0_0j5 : SpanFeatureComponent (atomOwner ⟨6561,by decide⟩) 130 (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6561_0_0v (by simp) n6561_0_0t5
private theorem n6561_0_0j6 : SpanFeatureComponent (atomOwner ⟨6561,by decide⟩) 130 (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6561_0_0v (fun _ => activeSpan130) n6561_0_0t6
private theorem n6561_0_0j7 : SpanFeatureComponent (atomOwner ⟨6561,by decide⟩) 130 (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6561_0_0v (by simp) n6561_0_0t7
private theorem n6561_0_0j8 : SpanFeatureComponent (atomOwner ⟨6561,by decide⟩) 130 (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6561_0_0v (by simp) n6561_0_0t8
private theorem n6561_0_0j9 : SpanFeatureComponent (atomOwner ⟨6561,by decide⟩) 130 (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6561_0_0v (by simp) n6561_0_0t9
private theorem n6561_0_0j4 : SpanFeatureComponent (atomOwner ⟨6561,by decide⟩) 130 (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6561_valid endpointValue6562_valid endpointPass6561_4
private theorem n6561_0_0j10 : SpanFeatureComponent (atomOwner ⟨6561,by decide⟩) 130 (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6561_valid endpointValue6562_valid endpointPass6561_10
theorem atomReplay6561 : Numerics.SpanFeatureBounds (atomOwner ⟨6561,by decide⟩) (atomSpan ⟨6561,by decide⟩) (atomLeft ⟨6561,by decide⟩) (atomRight ⟨6561,by decide⟩) := by
  have hs : atomSpan ⟨6561,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6561,by decide⟩ = (⟨29604183371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6561,by decide⟩ = (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6561_0_0j0
  · exact n6561_0_0j1
  · exact n6561_0_0j2
  · exact n6561_0_0j3
  · exact n6561_0_0j4
  · exact n6561_0_0j5
  · exact n6561_0_0j6
  · exact n6561_0_0j7
  · exact n6561_0_0j8
  · exact n6561_0_0j9
  · exact n6561_0_0j10
private theorem n6562_0_0j0 : SpanFeatureComponent (atomOwner ⟨6562,by decide⟩) 130 (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) (⟨219296263,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6562_0_0v (by simp) n6562_0_0t0
private theorem n6562_0_0j1 : SpanFeatureComponent (atomOwner ⟨6562,by decide⟩) 130 (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) (⟨219296263,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6562_0_0v (by simp) n6562_0_0t1
private theorem n6562_0_0j2 : SpanFeatureComponent (atomOwner ⟨6562,by decide⟩) 130 (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) (⟨219296263,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6562_0_0v (by simp) n6562_0_0t2
private theorem n6562_0_0j3 : SpanFeatureComponent (atomOwner ⟨6562,by decide⟩) 130 (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) (⟨219296263,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6562_0_0v (by simp) n6562_0_0t3
private theorem n6562_0_0j5 : SpanFeatureComponent (atomOwner ⟨6562,by decide⟩) 130 (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) (⟨219296263,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6562_0_0v (by simp) n6562_0_0t5
private theorem n6562_0_0j6 : SpanFeatureComponent (atomOwner ⟨6562,by decide⟩) 130 (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) (⟨219296263,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6562_0_0v (fun _ => activeSpan130) n6562_0_0t6
private theorem n6562_0_0j7 : SpanFeatureComponent (atomOwner ⟨6562,by decide⟩) 130 (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) (⟨219296263,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6562_0_0v (by simp) n6562_0_0t7
private theorem n6562_0_0j8 : SpanFeatureComponent (atomOwner ⟨6562,by decide⟩) 130 (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) (⟨219296263,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6562_0_0v (by simp) n6562_0_0t8
private theorem n6562_0_0j9 : SpanFeatureComponent (atomOwner ⟨6562,by decide⟩) 130 (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) (⟨219296263,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6562_0_0v (by simp) n6562_0_0t9
private theorem n6562_0_0j4 : SpanFeatureComponent (atomOwner ⟨6562,by decide⟩) 130 (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) (⟨219296263,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6562_valid endpointValue6563_valid endpointPass6562_4
private theorem n6562_0_0j10 : SpanFeatureComponent (atomOwner ⟨6562,by decide⟩) 130 (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) (⟨219296263,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6562_valid endpointValue6563_valid endpointPass6562_10
theorem atomReplay6562 : Numerics.SpanFeatureBounds (atomOwner ⟨6562,by decide⟩) (atomSpan ⟨6562,by decide⟩) (atomLeft ⟨6562,by decide⟩) (atomRight ⟨6562,by decide⟩) := by
  have hs : atomSpan ⟨6562,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6562,by decide⟩ = (⟨3700573721,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6562,by decide⟩ = (⟨219296263,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6562_0_0j0
  · exact n6562_0_0j1
  · exact n6562_0_0j2
  · exact n6562_0_0j3
  · exact n6562_0_0j4
  · exact n6562_0_0j5
  · exact n6562_0_0j6
  · exact n6562_0_0j7
  · exact n6562_0_0j8
  · exact n6562_0_0j9
  · exact n6562_0_0j10
private theorem n6563_0_0j0 : SpanFeatureComponent (atomOwner ⟨6563,by decide⟩) 130 (⟨219296263,335544320,by decide,by decide⟩ : ℚ) (⟨7227881,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6563_0_0v (by simp) n6563_0_0t0
private theorem n6563_0_0j1 : SpanFeatureComponent (atomOwner ⟨6563,by decide⟩) 130 (⟨219296263,335544320,by decide,by decide⟩ : ℚ) (⟨7227881,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6563_0_0v (by simp) n6563_0_0t1
private theorem n6563_0_0j2 : SpanFeatureComponent (atomOwner ⟨6563,by decide⟩) 130 (⟨219296263,335544320,by decide,by decide⟩ : ℚ) (⟨7227881,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6563_0_0v (by simp) n6563_0_0t2
private theorem n6563_0_0j3 : SpanFeatureComponent (atomOwner ⟨6563,by decide⟩) 130 (⟨219296263,335544320,by decide,by decide⟩ : ℚ) (⟨7227881,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6563_0_0v (by simp) n6563_0_0t3
private theorem n6563_0_0j5 : SpanFeatureComponent (atomOwner ⟨6563,by decide⟩) 130 (⟨219296263,335544320,by decide,by decide⟩ : ℚ) (⟨7227881,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6563_0_0v (by simp) n6563_0_0t5
private theorem n6563_0_0j6 : SpanFeatureComponent (atomOwner ⟨6563,by decide⟩) 130 (⟨219296263,335544320,by decide,by decide⟩ : ℚ) (⟨7227881,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6563_0_0v (fun _ => activeSpan130) n6563_0_0t6
private theorem n6563_0_0j7 : SpanFeatureComponent (atomOwner ⟨6563,by decide⟩) 130 (⟨219296263,335544320,by decide,by decide⟩ : ℚ) (⟨7227881,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6563_0_0v (by simp) n6563_0_0t7
private theorem n6563_0_0j8 : SpanFeatureComponent (atomOwner ⟨6563,by decide⟩) 130 (⟨219296263,335544320,by decide,by decide⟩ : ℚ) (⟨7227881,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6563_0_0v (by simp) n6563_0_0t8
private theorem n6563_0_0j9 : SpanFeatureComponent (atomOwner ⟨6563,by decide⟩) 130 (⟨219296263,335544320,by decide,by decide⟩ : ℚ) (⟨7227881,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6563_0_0v (by simp) n6563_0_0t9
private theorem n6563_0_0j4 : SpanFeatureComponent (atomOwner ⟨6563,by decide⟩) 130 (⟨219296263,335544320,by decide,by decide⟩ : ℚ) (⟨7227881,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6563_valid endpointValue6564_valid endpointPass6563_4
private theorem n6563_0_0j10 : SpanFeatureComponent (atomOwner ⟨6563,by decide⟩) 130 (⟨219296263,335544320,by decide,by decide⟩ : ℚ) (⟨7227881,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6563_valid endpointValue6564_valid endpointPass6563_10
theorem atomReplay6563 : Numerics.SpanFeatureBounds (atomOwner ⟨6563,by decide⟩) (atomSpan ⟨6563,by decide⟩) (atomLeft ⟨6563,by decide⟩) (atomRight ⟨6563,by decide⟩) := by
  have hs : atomSpan ⟨6563,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6563,by decide⟩ = (⟨219296263,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6563,by decide⟩ = (⟨7227881,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6563_0_0j0
  · exact n6563_0_0j1
  · exact n6563_0_0j2
  · exact n6563_0_0j3
  · exact n6563_0_0j4
  · exact n6563_0_0j5
  · exact n6563_0_0j6
  · exact n6563_0_0j7
  · exact n6563_0_0j8
  · exact n6563_0_0j9
  · exact n6563_0_0j10
private theorem n6564_0_0j0 : SpanFeatureComponent (atomOwner ⟨6564,by decide⟩) 130 (⟨7227881,11059200,by decide,by decide⟩ : ℚ) (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6564_0_0v (by simp) n6564_0_0t0
private theorem n6564_0_0j1 : SpanFeatureComponent (atomOwner ⟨6564,by decide⟩) 130 (⟨7227881,11059200,by decide,by decide⟩ : ℚ) (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6564_0_0v (by simp) n6564_0_0t1
private theorem n6564_0_0j2 : SpanFeatureComponent (atomOwner ⟨6564,by decide⟩) 130 (⟨7227881,11059200,by decide,by decide⟩ : ℚ) (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6564_0_0v (by simp) n6564_0_0t2
private theorem n6564_0_0j3 : SpanFeatureComponent (atomOwner ⟨6564,by decide⟩) 130 (⟨7227881,11059200,by decide,by decide⟩ : ℚ) (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6564_0_0v (by simp) n6564_0_0t3
private theorem n6564_0_0j5 : SpanFeatureComponent (atomOwner ⟨6564,by decide⟩) 130 (⟨7227881,11059200,by decide,by decide⟩ : ℚ) (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6564_0_0v (by simp) n6564_0_0t5
private theorem n6564_0_0j6 : SpanFeatureComponent (atomOwner ⟨6564,by decide⟩) 130 (⟨7227881,11059200,by decide,by decide⟩ : ℚ) (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6564_0_0v (fun _ => activeSpan130) n6564_0_0t6
private theorem n6564_0_0j7 : SpanFeatureComponent (atomOwner ⟨6564,by decide⟩) 130 (⟨7227881,11059200,by decide,by decide⟩ : ℚ) (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6564_0_0v (by simp) n6564_0_0t7
private theorem n6564_0_0j8 : SpanFeatureComponent (atomOwner ⟨6564,by decide⟩) 130 (⟨7227881,11059200,by decide,by decide⟩ : ℚ) (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6564_0_0v (by simp) n6564_0_0t8
private theorem n6564_0_0j9 : SpanFeatureComponent (atomOwner ⟨6564,by decide⟩) 130 (⟨7227881,11059200,by decide,by decide⟩ : ℚ) (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6564_0_0v (by simp) n6564_0_0t9
private theorem n6564_0_0j4 : SpanFeatureComponent (atomOwner ⟨6564,by decide⟩) 130 (⟨7227881,11059200,by decide,by decide⟩ : ℚ) (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6564_valid endpointValue6565_valid endpointPass6564_4
private theorem n6564_0_0j10 : SpanFeatureComponent (atomOwner ⟨6564,by decide⟩) 130 (⟨7227881,11059200,by decide,by decide⟩ : ℚ) (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6564_valid endpointValue6565_valid endpointPass6564_10
theorem atomReplay6564 : Numerics.SpanFeatureBounds (atomOwner ⟨6564,by decide⟩) (atomSpan ⟨6564,by decide⟩) (atomLeft ⟨6564,by decide⟩) (atomRight ⟨6564,by decide⟩) := by
  have hs : atomSpan ⟨6564,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6564,by decide⟩ = (⟨7227881,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6564,by decide⟩ = (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6564_0_0j0
  · exact n6564_0_0j1
  · exact n6564_0_0j2
  · exact n6564_0_0j3
  · exact n6564_0_0j4
  · exact n6564_0_0j5
  · exact n6564_0_0j6
  · exact n6564_0_0j7
  · exact n6564_0_0j8
  · exact n6564_0_0j9
  · exact n6564_0_0j10
private theorem n6565_0_0j0 : SpanFeatureComponent (atomOwner ⟨6565,by decide⟩) 130 (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) (⟨137065781,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6565_0_0v (by simp) n6565_0_0t0
private theorem n6565_0_0j1 : SpanFeatureComponent (atomOwner ⟨6565,by decide⟩) 130 (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) (⟨137065781,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6565_0_0v (by simp) n6565_0_0t1
private theorem n6565_0_0j2 : SpanFeatureComponent (atomOwner ⟨6565,by decide⟩) 130 (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) (⟨137065781,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6565_0_0v (by simp) n6565_0_0t2
private theorem n6565_0_0j3 : SpanFeatureComponent (atomOwner ⟨6565,by decide⟩) 130 (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) (⟨137065781,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6565_0_0v (by simp) n6565_0_0t3
private theorem n6565_0_0j5 : SpanFeatureComponent (atomOwner ⟨6565,by decide⟩) 130 (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) (⟨137065781,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6565_0_0v (by simp) n6565_0_0t5
private theorem n6565_0_0j6 : SpanFeatureComponent (atomOwner ⟨6565,by decide⟩) 130 (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) (⟨137065781,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6565_0_0v (fun _ => activeSpan130) n6565_0_0t6
private theorem n6565_0_0j7 : SpanFeatureComponent (atomOwner ⟨6565,by decide⟩) 130 (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) (⟨137065781,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6565_0_0v (by simp) n6565_0_0t7
private theorem n6565_0_0j8 : SpanFeatureComponent (atomOwner ⟨6565,by decide⟩) 130 (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) (⟨137065781,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6565_0_0v (by simp) n6565_0_0t8
private theorem n6565_0_0j9 : SpanFeatureComponent (atomOwner ⟨6565,by decide⟩) 130 (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) (⟨137065781,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6565_0_0v (by simp) n6565_0_0t9
private theorem n6565_0_0j4 : SpanFeatureComponent (atomOwner ⟨6565,by decide⟩) 130 (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) (⟨137065781,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6565_valid endpointValue6566_valid endpointPass6565_4
private theorem n6565_0_0j10 : SpanFeatureComponent (atomOwner ⟨6565,by decide⟩) 130 (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) (⟨137065781,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6565_valid endpointValue6566_valid endpointPass6565_10
theorem atomReplay6565 : Numerics.SpanFeatureBounds (atomOwner ⟨6565,by decide⟩) (atomSpan ⟨6565,by decide⟩) (atomLeft ⟨6565,by decide⟩) (atomRight ⟨6565,by decide⟩) := by
  have hs : atomSpan ⟨6565,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6565,by decide⟩ = (⟨1184232199,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6565,by decide⟩ = (⟨137065781,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6565_0_0j0
  · exact n6565_0_0j1
  · exact n6565_0_0j2
  · exact n6565_0_0j3
  · exact n6565_0_0j4
  · exact n6565_0_0j5
  · exact n6565_0_0j6
  · exact n6565_0_0j7
  · exact n6565_0_0j8
  · exact n6565_0_0j9
  · exact n6565_0_0j10
private theorem n6566_0_0j0 : SpanFeatureComponent (atomOwner ⟨6566,by decide⟩) 130 (⟨137065781,209715200,by decide,by decide⟩ : ℚ) (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6566_0_0v (by simp) n6566_0_0t0
private theorem n6566_0_0j1 : SpanFeatureComponent (atomOwner ⟨6566,by decide⟩) 130 (⟨137065781,209715200,by decide,by decide⟩ : ℚ) (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6566_0_0v (by simp) n6566_0_0t1
private theorem n6566_0_0j2 : SpanFeatureComponent (atomOwner ⟨6566,by decide⟩) 130 (⟨137065781,209715200,by decide,by decide⟩ : ℚ) (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6566_0_0v (by simp) n6566_0_0t2
private theorem n6566_0_0j3 : SpanFeatureComponent (atomOwner ⟨6566,by decide⟩) 130 (⟨137065781,209715200,by decide,by decide⟩ : ℚ) (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6566_0_0v (by simp) n6566_0_0t3
private theorem n6566_0_0j5 : SpanFeatureComponent (atomOwner ⟨6566,by decide⟩) 130 (⟨137065781,209715200,by decide,by decide⟩ : ℚ) (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6566_0_0v (by simp) n6566_0_0t5
private theorem n6566_0_0j6 : SpanFeatureComponent (atomOwner ⟨6566,by decide⟩) 130 (⟨137065781,209715200,by decide,by decide⟩ : ℚ) (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6566_0_0v (fun _ => activeSpan130) n6566_0_0t6
private theorem n6566_0_0j7 : SpanFeatureComponent (atomOwner ⟨6566,by decide⟩) 130 (⟨137065781,209715200,by decide,by decide⟩ : ℚ) (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6566_0_0v (by simp) n6566_0_0t7
private theorem n6566_0_0j8 : SpanFeatureComponent (atomOwner ⟨6566,by decide⟩) 130 (⟨137065781,209715200,by decide,by decide⟩ : ℚ) (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6566_0_0v (by simp) n6566_0_0t8
private theorem n6566_0_0j9 : SpanFeatureComponent (atomOwner ⟨6566,by decide⟩) 130 (⟨137065781,209715200,by decide,by decide⟩ : ℚ) (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6566_0_0v (by simp) n6566_0_0t9
private theorem n6566_0_0j4 : SpanFeatureComponent (atomOwner ⟨6566,by decide⟩) 130 (⟨137065781,209715200,by decide,by decide⟩ : ℚ) (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6566_valid endpointValue6567_valid endpointPass6566_4
private theorem n6566_0_0j10 : SpanFeatureComponent (atomOwner ⟨6566,by decide⟩) 130 (⟨137065781,209715200,by decide,by decide⟩ : ℚ) (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6566_valid endpointValue6567_valid endpointPass6566_10
theorem atomReplay6566 : Numerics.SpanFeatureBounds (atomOwner ⟨6566,by decide⟩) (atomSpan ⟨6566,by decide⟩) (atomLeft ⟨6566,by decide⟩) (atomRight ⟨6566,by decide⟩) := by
  have hs : atomSpan ⟨6566,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6566,by decide⟩ = (⟨137065781,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6566,by decide⟩ = (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6566_0_0j0
  · exact n6566_0_0j1
  · exact n6566_0_0j2
  · exact n6566_0_0j3
  · exact n6566_0_0j4
  · exact n6566_0_0j5
  · exact n6566_0_0j6
  · exact n6566_0_0j7
  · exact n6566_0_0j8
  · exact n6566_0_0j9
  · exact n6566_0_0j10
private theorem n6567_0_0j0 : SpanFeatureComponent (atomOwner ⟨6567,by decide⟩) 130 (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) (⟨92521919,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6567_0_0v (by simp) n6567_0_0t0
private theorem n6567_0_0j1 : SpanFeatureComponent (atomOwner ⟨6567,by decide⟩) 130 (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) (⟨92521919,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6567_0_0v (by simp) n6567_0_0t1
private theorem n6567_0_0j2 : SpanFeatureComponent (atomOwner ⟨6567,by decide⟩) 130 (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) (⟨92521919,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6567_0_0v (by simp) n6567_0_0t2
private theorem n6567_0_0j3 : SpanFeatureComponent (atomOwner ⟨6567,by decide⟩) 130 (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) (⟨92521919,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6567_0_0v (by simp) n6567_0_0t3
private theorem n6567_0_0j5 : SpanFeatureComponent (atomOwner ⟨6567,by decide⟩) 130 (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) (⟨92521919,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6567_0_0v (by simp) n6567_0_0t5
private theorem n6567_0_0j6 : SpanFeatureComponent (atomOwner ⟨6567,by decide⟩) 130 (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) (⟨92521919,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6567_0_0v (fun _ => activeSpan130) n6567_0_0t6
private theorem n6567_0_0j7 : SpanFeatureComponent (atomOwner ⟨6567,by decide⟩) 130 (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) (⟨92521919,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6567_0_0v (by simp) n6567_0_0t7
private theorem n6567_0_0j8 : SpanFeatureComponent (atomOwner ⟨6567,by decide⟩) 130 (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) (⟨92521919,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6567_0_0v (by simp) n6567_0_0t8
private theorem n6567_0_0j9 : SpanFeatureComponent (atomOwner ⟨6567,by decide⟩) 130 (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) (⟨92521919,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6567_0_0v (by simp) n6567_0_0t9
private theorem n6567_0_0j4 : SpanFeatureComponent (atomOwner ⟨6567,by decide⟩) 130 (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) (⟨92521919,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6567_valid endpointValue6568_valid endpointPass6567_4
private theorem n6567_0_0j10 : SpanFeatureComponent (atomOwner ⟨6567,by decide⟩) 130 (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) (⟨92521919,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6567_valid endpointValue6568_valid endpointPass6567_10
theorem atomReplay6567 : Numerics.SpanFeatureBounds (atomOwner ⟨6567,by decide⟩) (atomSpan ⟨6567,by decide⟩) (atomLeft ⟨6567,by decide⟩) (atomRight ⟨6567,by decide⟩) := by
  have hs : atomSpan ⟨6567,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6567,by decide⟩ = (⟨29606611733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6567,by decide⟩ = (⟨92521919,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6567_0_0j0
  · exact n6567_0_0j1
  · exact n6567_0_0j2
  · exact n6567_0_0j3
  · exact n6567_0_0j4
  · exact n6567_0_0j5
  · exact n6567_0_0j6
  · exact n6567_0_0j7
  · exact n6567_0_0j8
  · exact n6567_0_0j9
  · exact n6567_0_0j10
private theorem n6568_0_0j0 : SpanFeatureComponent (atomOwner ⟨6568,by decide⟩) 130 (⟨92521919,141557760,by decide,by decide⟩ : ℚ) (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6568_0_0v (by simp) n6568_0_0t0
private theorem n6568_0_0j1 : SpanFeatureComponent (atomOwner ⟨6568,by decide⟩) 130 (⟨92521919,141557760,by decide,by decide⟩ : ℚ) (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6568_0_0v (by simp) n6568_0_0t1
private theorem n6568_0_0j2 : SpanFeatureComponent (atomOwner ⟨6568,by decide⟩) 130 (⟨92521919,141557760,by decide,by decide⟩ : ℚ) (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6568_0_0v (by simp) n6568_0_0t2
private theorem n6568_0_0j3 : SpanFeatureComponent (atomOwner ⟨6568,by decide⟩) 130 (⟨92521919,141557760,by decide,by decide⟩ : ℚ) (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6568_0_0v (by simp) n6568_0_0t3
private theorem n6568_0_0j5 : SpanFeatureComponent (atomOwner ⟨6568,by decide⟩) 130 (⟨92521919,141557760,by decide,by decide⟩ : ℚ) (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6568_0_0v (by simp) n6568_0_0t5
private theorem n6568_0_0j6 : SpanFeatureComponent (atomOwner ⟨6568,by decide⟩) 130 (⟨92521919,141557760,by decide,by decide⟩ : ℚ) (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6568_0_0v (fun _ => activeSpan130) n6568_0_0t6
private theorem n6568_0_0j7 : SpanFeatureComponent (atomOwner ⟨6568,by decide⟩) 130 (⟨92521919,141557760,by decide,by decide⟩ : ℚ) (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6568_0_0v (by simp) n6568_0_0t7
private theorem n6568_0_0j8 : SpanFeatureComponent (atomOwner ⟨6568,by decide⟩) 130 (⟨92521919,141557760,by decide,by decide⟩ : ℚ) (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6568_0_0v (by simp) n6568_0_0t8
private theorem n6568_0_0j9 : SpanFeatureComponent (atomOwner ⟨6568,by decide⟩) 130 (⟨92521919,141557760,by decide,by decide⟩ : ℚ) (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6568_0_0v (by simp) n6568_0_0t9
private theorem n6568_0_0j4 : SpanFeatureComponent (atomOwner ⟨6568,by decide⟩) 130 (⟨92521919,141557760,by decide,by decide⟩ : ℚ) (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6568_valid endpointValue6569_valid endpointPass6568_4
private theorem n6568_0_0j10 : SpanFeatureComponent (atomOwner ⟨6568,by decide⟩) 130 (⟨92521919,141557760,by decide,by decide⟩ : ℚ) (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6568_valid endpointValue6569_valid endpointPass6568_10
theorem atomReplay6568 : Numerics.SpanFeatureBounds (atomOwner ⟨6568,by decide⟩) (atomSpan ⟨6568,by decide⟩) (atomLeft ⟨6568,by decide⟩) (atomRight ⟨6568,by decide⟩) := by
  have hs : atomSpan ⟨6568,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6568,by decide⟩ = (⟨92521919,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6568,by decide⟩ = (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6568_0_0j0
  · exact n6568_0_0j1
  · exact n6568_0_0j2
  · exact n6568_0_0j3
  · exact n6568_0_0j4
  · exact n6568_0_0j5
  · exact n6568_0_0j6
  · exact n6568_0_0j7
  · exact n6568_0_0j8
  · exact n6568_0_0j9
  · exact n6568_0_0j10
private theorem n6569_0_0j0 : SpanFeatureComponent (atomOwner ⟨6569,by decide⟩) 130 (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6569_0_0v (by simp) n6569_0_0t0
private theorem n6569_0_0j1 : SpanFeatureComponent (atomOwner ⟨6569,by decide⟩) 130 (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6569_0_0v (by simp) n6569_0_0t1
private theorem n6569_0_0j2 : SpanFeatureComponent (atomOwner ⟨6569,by decide⟩) 130 (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6569_0_0v (by simp) n6569_0_0t2
private theorem n6569_0_0j3 : SpanFeatureComponent (atomOwner ⟨6569,by decide⟩) 130 (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6569_0_0v (by simp) n6569_0_0t3
private theorem n6569_0_0j5 : SpanFeatureComponent (atomOwner ⟨6569,by decide⟩) 130 (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6569_0_0v (by simp) n6569_0_0t5
private theorem n6569_0_0j6 : SpanFeatureComponent (atomOwner ⟨6569,by decide⟩) 130 (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6569_0_0v (fun _ => activeSpan130) n6569_0_0t6
private theorem n6569_0_0j7 : SpanFeatureComponent (atomOwner ⟨6569,by decide⟩) 130 (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6569_0_0v (by simp) n6569_0_0t7
private theorem n6569_0_0j8 : SpanFeatureComponent (atomOwner ⟨6569,by decide⟩) 130 (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6569_0_0v (by simp) n6569_0_0t8
private theorem n6569_0_0j9 : SpanFeatureComponent (atomOwner ⟨6569,by decide⟩) 130 (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6569_0_0v (by simp) n6569_0_0t9
private theorem n6569_0_0j4 : SpanFeatureComponent (atomOwner ⟨6569,by decide⟩) 130 (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6569_valid endpointValue6570_valid endpointPass6569_4
private theorem n6569_0_0j10 : SpanFeatureComponent (atomOwner ⟨6569,by decide⟩) 130 (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6569_valid endpointValue6570_valid endpointPass6569_10
theorem atomReplay6569 : Numerics.SpanFeatureBounds (atomOwner ⟨6569,by decide⟩) (atomSpan ⟨6569,by decide⟩) (atomLeft ⟨6569,by decide⟩) (atomRight ⟨6569,by decide⟩) := by
  have hs : atomSpan ⟨6569,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6569,by decide⟩ = (⟨1096570953,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6569,by decide⟩ = (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6569_0_0j0
  · exact n6569_0_0j1
  · exact n6569_0_0j2
  · exact n6569_0_0j3
  · exact n6569_0_0j4
  · exact n6569_0_0j5
  · exact n6569_0_0j6
  · exact n6569_0_0j7
  · exact n6569_0_0j8
  · exact n6569_0_0j9
  · exact n6569_0_0j10
private theorem n6570_0_0j0 : SpanFeatureComponent (atomOwner ⟨6570,by decide⟩) 130 (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6570_0_0v (by simp) n6570_0_0t0
private theorem n6570_0_0j1 : SpanFeatureComponent (atomOwner ⟨6570,by decide⟩) 130 (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6570_0_0v (by simp) n6570_0_0t1
private theorem n6570_0_0j2 : SpanFeatureComponent (atomOwner ⟨6570,by decide⟩) 130 (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6570_0_0v (by simp) n6570_0_0t2
private theorem n6570_0_0j3 : SpanFeatureComponent (atomOwner ⟨6570,by decide⟩) 130 (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6570_0_0v (by simp) n6570_0_0t3
private theorem n6570_0_0j5 : SpanFeatureComponent (atomOwner ⟨6570,by decide⟩) 130 (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6570_0_0v (by simp) n6570_0_0t5
private theorem n6570_0_0j6 : SpanFeatureComponent (atomOwner ⟨6570,by decide⟩) 130 (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6570_0_0v (fun _ => activeSpan130) n6570_0_0t6
private theorem n6570_0_0j7 : SpanFeatureComponent (atomOwner ⟨6570,by decide⟩) 130 (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6570_0_0v (by simp) n6570_0_0t7
private theorem n6570_0_0j8 : SpanFeatureComponent (atomOwner ⟨6570,by decide⟩) 130 (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6570_0_0v (by simp) n6570_0_0t8
private theorem n6570_0_0j9 : SpanFeatureComponent (atomOwner ⟨6570,by decide⟩) 130 (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6570_0_0v (by simp) n6570_0_0t9
private theorem n6570_0_0j4 : SpanFeatureComponent (atomOwner ⟨6570,by decide⟩) 130 (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6570_valid endpointValue6571_valid endpointPass6570_4
private theorem n6570_0_0j10 : SpanFeatureComponent (atomOwner ⟨6570,by decide⟩) 130 (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6570_valid endpointValue6571_valid endpointPass6570_10
theorem atomReplay6570 : Numerics.SpanFeatureBounds (atomOwner ⟨6570,by decide⟩) (atomSpan ⟨6570,by decide⟩) (atomLeft ⟨6570,by decide⟩) (atomRight ⟨6570,by decide⟩) := by
  have hs : atomSpan ⟨6570,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6570,by decide⟩ = (⟨740195417,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6570,by decide⟩ = (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6570_0_0j0
  · exact n6570_0_0j1
  · exact n6570_0_0j2
  · exact n6570_0_0j3
  · exact n6570_0_0j4
  · exact n6570_0_0j5
  · exact n6570_0_0j6
  · exact n6570_0_0j7
  · exact n6570_0_0j8
  · exact n6570_0_0j9
  · exact n6570_0_0j10
private theorem n6571_0_0j0 : SpanFeatureComponent (atomOwner ⟨6571,by decide⟩) 130 (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) (⟨2141827,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6571_0_0v (by simp) n6571_0_0t0
private theorem n6571_0_0j1 : SpanFeatureComponent (atomOwner ⟨6571,by decide⟩) 130 (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) (⟨2141827,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6571_0_0v (by simp) n6571_0_0t1
private theorem n6571_0_0j2 : SpanFeatureComponent (atomOwner ⟨6571,by decide⟩) 130 (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) (⟨2141827,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6571_0_0v (by simp) n6571_0_0t2
private theorem n6571_0_0j3 : SpanFeatureComponent (atomOwner ⟨6571,by decide⟩) 130 (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) (⟨2141827,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6571_0_0v (by simp) n6571_0_0t3
private theorem n6571_0_0j5 : SpanFeatureComponent (atomOwner ⟨6571,by decide⟩) 130 (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) (⟨2141827,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6571_0_0v (by simp) n6571_0_0t5
private theorem n6571_0_0j6 : SpanFeatureComponent (atomOwner ⟨6571,by decide⟩) 130 (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) (⟨2141827,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6571_0_0v (fun _ => activeSpan130) n6571_0_0t6
private theorem n6571_0_0j7 : SpanFeatureComponent (atomOwner ⟨6571,by decide⟩) 130 (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) (⟨2141827,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6571_0_0v (by simp) n6571_0_0t7
private theorem n6571_0_0j8 : SpanFeatureComponent (atomOwner ⟨6571,by decide⟩) 130 (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) (⟨2141827,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6571_0_0v (by simp) n6571_0_0t8
private theorem n6571_0_0j9 : SpanFeatureComponent (atomOwner ⟨6571,by decide⟩) 130 (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) (⟨2141827,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6571_0_0v (by simp) n6571_0_0t9
private theorem n6571_0_0j4 : SpanFeatureComponent (atomOwner ⟨6571,by decide⟩) 130 (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) (⟨2141827,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6571_valid endpointValue6572_valid endpointPass6571_4
private theorem n6571_0_0j10 : SpanFeatureComponent (atomOwner ⟨6571,by decide⟩) 130 (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) (⟨2141827,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6571_valid endpointValue6572_valid endpointPass6571_10
theorem atomReplay6571 : Numerics.SpanFeatureBounds (atomOwner ⟨6571,by decide⟩) (atomSpan ⟨6571,by decide⟩) (atomLeft ⟨6571,by decide⟩) (atomRight ⟨6571,by decide⟩) := by
  have hs : atomSpan ⟨6571,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6571,by decide⟩ = (⟨29608216921,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6571,by decide⟩ = (⟨2141827,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6571_0_0j0
  · exact n6571_0_0j1
  · exact n6571_0_0j2
  · exact n6571_0_0j3
  · exact n6571_0_0j4
  · exact n6571_0_0j5
  · exact n6571_0_0j6
  · exact n6571_0_0j7
  · exact n6571_0_0j8
  · exact n6571_0_0j9
  · exact n6571_0_0j10
private theorem n6572_0_0j0 : SpanFeatureComponent (atomOwner ⟨6572,by decide⟩) 130 (⟨2141827,3276800,by decide,by decide⟩ : ℚ) (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6572_0_0v (by simp) n6572_0_0t0
private theorem n6572_0_0j1 : SpanFeatureComponent (atomOwner ⟨6572,by decide⟩) 130 (⟨2141827,3276800,by decide,by decide⟩ : ℚ) (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6572_0_0v (by simp) n6572_0_0t1
private theorem n6572_0_0j2 : SpanFeatureComponent (atomOwner ⟨6572,by decide⟩) 130 (⟨2141827,3276800,by decide,by decide⟩ : ℚ) (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6572_0_0v (by simp) n6572_0_0t2
private theorem n6572_0_0j3 : SpanFeatureComponent (atomOwner ⟨6572,by decide⟩) 130 (⟨2141827,3276800,by decide,by decide⟩ : ℚ) (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6572_0_0v (by simp) n6572_0_0t3
private theorem n6572_0_0j5 : SpanFeatureComponent (atomOwner ⟨6572,by decide⟩) 130 (⟨2141827,3276800,by decide,by decide⟩ : ℚ) (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6572_0_0v (by simp) n6572_0_0t5
private theorem n6572_0_0j6 : SpanFeatureComponent (atomOwner ⟨6572,by decide⟩) 130 (⟨2141827,3276800,by decide,by decide⟩ : ℚ) (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6572_0_0v (fun _ => activeSpan130) n6572_0_0t6
private theorem n6572_0_0j7 : SpanFeatureComponent (atomOwner ⟨6572,by decide⟩) 130 (⟨2141827,3276800,by decide,by decide⟩ : ℚ) (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6572_0_0v (by simp) n6572_0_0t7
private theorem n6572_0_0j8 : SpanFeatureComponent (atomOwner ⟨6572,by decide⟩) 130 (⟨2141827,3276800,by decide,by decide⟩ : ℚ) (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6572_0_0v (by simp) n6572_0_0t8
private theorem n6572_0_0j9 : SpanFeatureComponent (atomOwner ⟨6572,by decide⟩) 130 (⟨2141827,3276800,by decide,by decide⟩ : ℚ) (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6572_0_0v (by simp) n6572_0_0t9
private theorem n6572_0_0j4 : SpanFeatureComponent (atomOwner ⟨6572,by decide⟩) 130 (⟨2141827,3276800,by decide,by decide⟩ : ℚ) (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6572_valid endpointValue6573_valid endpointPass6572_4
private theorem n6572_0_0j10 : SpanFeatureComponent (atomOwner ⟨6572,by decide⟩) 130 (⟨2141827,3276800,by decide,by decide⟩ : ℚ) (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6572_valid endpointValue6573_valid endpointPass6572_10
theorem atomReplay6572 : Numerics.SpanFeatureBounds (atomOwner ⟨6572,by decide⟩) (atomSpan ⟨6572,by decide⟩) (atomLeft ⟨6572,by decide⟩) (atomRight ⟨6572,by decide⟩) := by
  have hs : atomSpan ⟨6572,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6572,by decide⟩ = (⟨2141827,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6572,by decide⟩ = (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6572_0_0j0
  · exact n6572_0_0j1
  · exact n6572_0_0j2
  · exact n6572_0_0j3
  · exact n6572_0_0j4
  · exact n6572_0_0j5
  · exact n6572_0_0j6
  · exact n6572_0_0j7
  · exact n6572_0_0j8
  · exact n6572_0_0j9
  · exact n6572_0_0j10
private theorem n6573_0_0j0 : SpanFeatureComponent (atomOwner ⟨6573,by decide⟩) 130 (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6573_0_0v (by simp) n6573_0_0t0
private theorem n6573_0_0j1 : SpanFeatureComponent (atomOwner ⟨6573,by decide⟩) 130 (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6573_0_0v (by simp) n6573_0_0t1
private theorem n6573_0_0j2 : SpanFeatureComponent (atomOwner ⟨6573,by decide⟩) 130 (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6573_0_0v (by simp) n6573_0_0t2
private theorem n6573_0_0j3 : SpanFeatureComponent (atomOwner ⟨6573,by decide⟩) 130 (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6573_0_0v (by simp) n6573_0_0t3
private theorem n6573_0_0j5 : SpanFeatureComponent (atomOwner ⟨6573,by decide⟩) 130 (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6573_0_0v (by simp) n6573_0_0t5
private theorem n6573_0_0j6 : SpanFeatureComponent (atomOwner ⟨6573,by decide⟩) 130 (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6573_0_0v (fun _ => activeSpan130) n6573_0_0t6
private theorem n6573_0_0j7 : SpanFeatureComponent (atomOwner ⟨6573,by decide⟩) 130 (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6573_0_0v (by simp) n6573_0_0t7
private theorem n6573_0_0j8 : SpanFeatureComponent (atomOwner ⟨6573,by decide⟩) 130 (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6573_0_0v (by simp) n6573_0_0t8
private theorem n6573_0_0j9 : SpanFeatureComponent (atomOwner ⟨6573,by decide⟩) 130 (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6573_0_0v (by simp) n6573_0_0t9
private theorem n6573_0_0j4 : SpanFeatureComponent (atomOwner ⟨6573,by decide⟩) 130 (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6573_valid endpointValue6574_valid endpointPass6573_4
private theorem n6573_0_0j10 : SpanFeatureComponent (atomOwner ⟨6573,by decide⟩) 130 (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6573_valid endpointValue6574_valid endpointPass6573_10
theorem atomReplay6573 : Numerics.SpanFeatureBounds (atomOwner ⟨6573,by decide⟩) (atomSpan ⟨6573,by decide⟩) (atomLeft ⟨6573,by decide⟩) (atomRight ⟨6573,by decide⟩) := by
  have hs : atomSpan ⟨6573,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6573,by decide⟩ = (⟨5921803051,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6573,by decide⟩ = (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6573_0_0j0
  · exact n6573_0_0j1
  · exact n6573_0_0j2
  · exact n6573_0_0j3
  · exact n6573_0_0j4
  · exact n6573_0_0j5
  · exact n6573_0_0j6
  · exact n6573_0_0j7
  · exact n6573_0_0j8
  · exact n6573_0_0j9
  · exact n6573_0_0j10
private theorem n6574_0_0j0 : SpanFeatureComponent (atomOwner ⟨6574,by decide⟩) 130 (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) (⟨219331931,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6574_0_0v (by simp) n6574_0_0t0
private theorem n6574_0_0j1 : SpanFeatureComponent (atomOwner ⟨6574,by decide⟩) 130 (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) (⟨219331931,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6574_0_0v (by simp) n6574_0_0t1
private theorem n6574_0_0j2 : SpanFeatureComponent (atomOwner ⟨6574,by decide⟩) 130 (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) (⟨219331931,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6574_0_0v (by simp) n6574_0_0t2
private theorem n6574_0_0j3 : SpanFeatureComponent (atomOwner ⟨6574,by decide⟩) 130 (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) (⟨219331931,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6574_0_0v (by simp) n6574_0_0t3
private theorem n6574_0_0j5 : SpanFeatureComponent (atomOwner ⟨6574,by decide⟩) 130 (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) (⟨219331931,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6574_0_0v (by simp) n6574_0_0t5
private theorem n6574_0_0j6 : SpanFeatureComponent (atomOwner ⟨6574,by decide⟩) 130 (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) (⟨219331931,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6574_0_0v (fun _ => activeSpan130) n6574_0_0t6
private theorem n6574_0_0j7 : SpanFeatureComponent (atomOwner ⟨6574,by decide⟩) 130 (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) (⟨219331931,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6574_0_0v (by simp) n6574_0_0t7
private theorem n6574_0_0j8 : SpanFeatureComponent (atomOwner ⟨6574,by decide⟩) 130 (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) (⟨219331931,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6574_0_0v (by simp) n6574_0_0t8
private theorem n6574_0_0j9 : SpanFeatureComponent (atomOwner ⟨6574,by decide⟩) 130 (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) (⟨219331931,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6574_0_0v (by simp) n6574_0_0t9
private theorem n6574_0_0j4 : SpanFeatureComponent (atomOwner ⟨6574,by decide⟩) 130 (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) (⟨219331931,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6574_valid endpointValue6575_valid endpointPass6574_4
private theorem n6574_0_0j10 : SpanFeatureComponent (atomOwner ⟨6574,by decide⟩) 130 (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) (⟨219331931,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6574_valid endpointValue6575_valid endpointPass6574_10
theorem atomReplay6574 : Numerics.SpanFeatureBounds (atomOwner ⟨6574,by decide⟩) (atomSpan ⟨6574,by decide⟩) (atomLeft ⟨6574,by decide⟩) (atomRight ⟨6574,by decide⟩) := by
  have hs : atomSpan ⟨6574,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6574,by decide⟩ = (⟨3701176667,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6574,by decide⟩ = (⟨219331931,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6574_0_0j0
  · exact n6574_0_0j1
  · exact n6574_0_0j2
  · exact n6574_0_0j3
  · exact n6574_0_0j4
  · exact n6574_0_0j5
  · exact n6574_0_0j6
  · exact n6574_0_0j7
  · exact n6574_0_0j8
  · exact n6574_0_0j9
  · exact n6574_0_0j10
private theorem n6575_0_0j0 : SpanFeatureComponent (atomOwner ⟨6575,by decide⟩) 130 (⟨219331931,335544320,by decide,by decide⟩ : ℚ) (⟨462659489,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6575_0_0v (by simp) n6575_0_0t0
private theorem n6575_0_0j1 : SpanFeatureComponent (atomOwner ⟨6575,by decide⟩) 130 (⟨219331931,335544320,by decide,by decide⟩ : ℚ) (⟨462659489,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6575_0_0v (by simp) n6575_0_0t1
private theorem n6575_0_0j2 : SpanFeatureComponent (atomOwner ⟨6575,by decide⟩) 130 (⟨219331931,335544320,by decide,by decide⟩ : ℚ) (⟨462659489,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6575_0_0v (by simp) n6575_0_0t2
private theorem n6575_0_0j3 : SpanFeatureComponent (atomOwner ⟨6575,by decide⟩) 130 (⟨219331931,335544320,by decide,by decide⟩ : ℚ) (⟨462659489,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6575_0_0v (by simp) n6575_0_0t3
private theorem n6575_0_0j5 : SpanFeatureComponent (atomOwner ⟨6575,by decide⟩) 130 (⟨219331931,335544320,by decide,by decide⟩ : ℚ) (⟨462659489,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6575_0_0v (by simp) n6575_0_0t5
private theorem n6575_0_0j6 : SpanFeatureComponent (atomOwner ⟨6575,by decide⟩) 130 (⟨219331931,335544320,by decide,by decide⟩ : ℚ) (⟨462659489,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6575_0_0v (fun _ => activeSpan130) n6575_0_0t6
private theorem n6575_0_0j7 : SpanFeatureComponent (atomOwner ⟨6575,by decide⟩) 130 (⟨219331931,335544320,by decide,by decide⟩ : ℚ) (⟨462659489,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6575_0_0v (by simp) n6575_0_0t7
private theorem n6575_0_0j8 : SpanFeatureComponent (atomOwner ⟨6575,by decide⟩) 130 (⟨219331931,335544320,by decide,by decide⟩ : ℚ) (⟨462659489,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6575_0_0v (by simp) n6575_0_0t8
private theorem n6575_0_0j9 : SpanFeatureComponent (atomOwner ⟨6575,by decide⟩) 130 (⟨219331931,335544320,by decide,by decide⟩ : ℚ) (⟨462659489,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6575_0_0v (by simp) n6575_0_0t9
private theorem n6575_0_0j4 : SpanFeatureComponent (atomOwner ⟨6575,by decide⟩) 130 (⟨219331931,335544320,by decide,by decide⟩ : ℚ) (⟨462659489,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6575_valid endpointValue6576_valid endpointPass6575_4
private theorem n6575_0_0j10 : SpanFeatureComponent (atomOwner ⟨6575,by decide⟩) 130 (⟨219331931,335544320,by decide,by decide⟩ : ℚ) (⟨462659489,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6575_valid endpointValue6576_valid endpointPass6575_10
theorem atomReplay6575 : Numerics.SpanFeatureBounds (atomOwner ⟨6575,by decide⟩) (atomSpan ⟨6575,by decide⟩) (atomLeft ⟨6575,by decide⟩) (atomRight ⟨6575,by decide⟩) := by
  have hs : atomSpan ⟨6575,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6575,by decide⟩ = (⟨219331931,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6575,by decide⟩ = (⟨462659489,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6575_0_0j0
  · exact n6575_0_0j1
  · exact n6575_0_0j2
  · exact n6575_0_0j3
  · exact n6575_0_0j4
  · exact n6575_0_0j5
  · exact n6575_0_0j6
  · exact n6575_0_0j7
  · exact n6575_0_0j8
  · exact n6575_0_0j9
  · exact n6575_0_0j10
private theorem n6576_0_0j0 : SpanFeatureComponent (atomOwner ⟨6576,by decide⟩) 130 (⟨462659489,707788800,by decide,by decide⟩ : ℚ) (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6576_0_0v (by simp) n6576_0_0t0
private theorem n6576_0_0j1 : SpanFeatureComponent (atomOwner ⟨6576,by decide⟩) 130 (⟨462659489,707788800,by decide,by decide⟩ : ℚ) (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6576_0_0v (by simp) n6576_0_0t1
private theorem n6576_0_0j2 : SpanFeatureComponent (atomOwner ⟨6576,by decide⟩) 130 (⟨462659489,707788800,by decide,by decide⟩ : ℚ) (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6576_0_0v (by simp) n6576_0_0t2
private theorem n6576_0_0j3 : SpanFeatureComponent (atomOwner ⟨6576,by decide⟩) 130 (⟨462659489,707788800,by decide,by decide⟩ : ℚ) (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6576_0_0v (by simp) n6576_0_0t3
private theorem n6576_0_0j5 : SpanFeatureComponent (atomOwner ⟨6576,by decide⟩) 130 (⟨462659489,707788800,by decide,by decide⟩ : ℚ) (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6576_0_0v (by simp) n6576_0_0t5
private theorem n6576_0_0j6 : SpanFeatureComponent (atomOwner ⟨6576,by decide⟩) 130 (⟨462659489,707788800,by decide,by decide⟩ : ℚ) (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6576_0_0v (fun _ => activeSpan130) n6576_0_0t6
private theorem n6576_0_0j7 : SpanFeatureComponent (atomOwner ⟨6576,by decide⟩) 130 (⟨462659489,707788800,by decide,by decide⟩ : ℚ) (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6576_0_0v (by simp) n6576_0_0t7
private theorem n6576_0_0j8 : SpanFeatureComponent (atomOwner ⟨6576,by decide⟩) 130 (⟨462659489,707788800,by decide,by decide⟩ : ℚ) (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6576_0_0v (by simp) n6576_0_0t8
private theorem n6576_0_0j9 : SpanFeatureComponent (atomOwner ⟨6576,by decide⟩) 130 (⟨462659489,707788800,by decide,by decide⟩ : ℚ) (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6576_0_0v (by simp) n6576_0_0t9
private theorem n6576_0_0j4 : SpanFeatureComponent (atomOwner ⟨6576,by decide⟩) 130 (⟨462659489,707788800,by decide,by decide⟩ : ℚ) (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6576_valid endpointValue6577_valid endpointPass6576_4
private theorem n6576_0_0j10 : SpanFeatureComponent (atomOwner ⟨6576,by decide⟩) 130 (⟨462659489,707788800,by decide,by decide⟩ : ℚ) (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6576_valid endpointValue6577_valid endpointPass6576_10
theorem atomReplay6576 : Numerics.SpanFeatureBounds (atomOwner ⟨6576,by decide⟩) (atomSpan ⟨6576,by decide⟩) (atomLeft ⟨6576,by decide⟩) (atomRight ⟨6576,by decide⟩) := by
  have hs : atomSpan ⟨6576,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6576,by decide⟩ = (⟨462659489,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6576,by decide⟩ = (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6576_0_0j0
  · exact n6576_0_0j1
  · exact n6576_0_0j2
  · exact n6576_0_0j3
  · exact n6576_0_0j4
  · exact n6576_0_0j5
  · exact n6576_0_0j6
  · exact n6576_0_0j7
  · exact n6576_0_0j8
  · exact n6576_0_0j9
  · exact n6576_0_0j10
private theorem n6577_0_0j0 : SpanFeatureComponent (atomOwner ⟨6577,by decide⟩) 130 (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) (⟨27417591,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6577_0_0v (by simp) n6577_0_0t0
private theorem n6577_0_0j1 : SpanFeatureComponent (atomOwner ⟨6577,by decide⟩) 130 (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) (⟨27417591,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6577_0_0v (by simp) n6577_0_0t1
private theorem n6577_0_0j2 : SpanFeatureComponent (atomOwner ⟨6577,by decide⟩) 130 (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) (⟨27417591,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6577_0_0v (by simp) n6577_0_0t2
private theorem n6577_0_0j3 : SpanFeatureComponent (atomOwner ⟨6577,by decide⟩) 130 (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) (⟨27417591,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6577_0_0v (by simp) n6577_0_0t3
private theorem n6577_0_0j5 : SpanFeatureComponent (atomOwner ⟨6577,by decide⟩) 130 (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) (⟨27417591,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6577_0_0v (by simp) n6577_0_0t5
private theorem n6577_0_0j6 : SpanFeatureComponent (atomOwner ⟨6577,by decide⟩) 130 (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) (⟨27417591,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6577_0_0v (fun _ => activeSpan130) n6577_0_0t6
private theorem n6577_0_0j7 : SpanFeatureComponent (atomOwner ⟨6577,by decide⟩) 130 (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) (⟨27417591,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6577_0_0v (by simp) n6577_0_0t7
private theorem n6577_0_0j8 : SpanFeatureComponent (atomOwner ⟨6577,by decide⟩) 130 (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) (⟨27417591,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6577_0_0v (by simp) n6577_0_0t8
private theorem n6577_0_0j9 : SpanFeatureComponent (atomOwner ⟨6577,by decide⟩) 130 (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) (⟨27417591,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6577_0_0v (by simp) n6577_0_0t9
private theorem n6577_0_0j4 : SpanFeatureComponent (atomOwner ⟨6577,by decide⟩) 130 (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) (⟨27417591,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6577_valid endpointValue6578_valid endpointPass6577_4
private theorem n6577_0_0j10 : SpanFeatureComponent (atomOwner ⟨6577,by decide⟩) 130 (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) (⟨27417591,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6577_valid endpointValue6578_valid endpointPass6577_10
theorem atomReplay6577 : Numerics.SpanFeatureBounds (atomOwner ⟨6577,by decide⟩) (atomSpan ⟨6577,by decide⟩) (atomLeft ⟨6577,by decide⟩) (atomRight ⟨6577,by decide⟩) := by
  have hs : atomSpan ⟨6577,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6577,by decide⟩ = (⟨29610603163,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6577,by decide⟩ = (⟨27417591,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6577_0_0j0
  · exact n6577_0_0j1
  · exact n6577_0_0j2
  · exact n6577_0_0j3
  · exact n6577_0_0j4
  · exact n6577_0_0j5
  · exact n6577_0_0j6
  · exact n6577_0_0j7
  · exact n6577_0_0j8
  · exact n6577_0_0j9
  · exact n6577_0_0j10
private theorem n6578_0_0j0 : SpanFeatureComponent (atomOwner ⟨6578,by decide⟩) 130 (⟨27417591,41943040,by decide,by decide⟩ : ℚ) (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6578_0_0v (by simp) n6578_0_0t0
private theorem n6578_0_0j1 : SpanFeatureComponent (atomOwner ⟨6578,by decide⟩) 130 (⟨27417591,41943040,by decide,by decide⟩ : ℚ) (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6578_0_0v (by simp) n6578_0_0t1
private theorem n6578_0_0j2 : SpanFeatureComponent (atomOwner ⟨6578,by decide⟩) 130 (⟨27417591,41943040,by decide,by decide⟩ : ℚ) (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6578_0_0v (by simp) n6578_0_0t2
private theorem n6578_0_0j3 : SpanFeatureComponent (atomOwner ⟨6578,by decide⟩) 130 (⟨27417591,41943040,by decide,by decide⟩ : ℚ) (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6578_0_0v (by simp) n6578_0_0t3
private theorem n6578_0_0j5 : SpanFeatureComponent (atomOwner ⟨6578,by decide⟩) 130 (⟨27417591,41943040,by decide,by decide⟩ : ℚ) (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6578_0_0v (by simp) n6578_0_0t5
private theorem n6578_0_0j6 : SpanFeatureComponent (atomOwner ⟨6578,by decide⟩) 130 (⟨27417591,41943040,by decide,by decide⟩ : ℚ) (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6578_0_0v (fun _ => activeSpan130) n6578_0_0t6
private theorem n6578_0_0j7 : SpanFeatureComponent (atomOwner ⟨6578,by decide⟩) 130 (⟨27417591,41943040,by decide,by decide⟩ : ℚ) (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6578_0_0v (by simp) n6578_0_0t7
private theorem n6578_0_0j8 : SpanFeatureComponent (atomOwner ⟨6578,by decide⟩) 130 (⟨27417591,41943040,by decide,by decide⟩ : ℚ) (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6578_0_0v (by simp) n6578_0_0t8
private theorem n6578_0_0j9 : SpanFeatureComponent (atomOwner ⟨6578,by decide⟩) 130 (⟨27417591,41943040,by decide,by decide⟩ : ℚ) (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6578_0_0v (by simp) n6578_0_0t9
private theorem n6578_0_0j4 : SpanFeatureComponent (atomOwner ⟨6578,by decide⟩) 130 (⟨27417591,41943040,by decide,by decide⟩ : ℚ) (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6578_valid endpointValue6579_valid endpointPass6578_4
private theorem n6578_0_0j10 : SpanFeatureComponent (atomOwner ⟨6578,by decide⟩) 130 (⟨27417591,41943040,by decide,by decide⟩ : ℚ) (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6578_valid endpointValue6579_valid endpointPass6578_10
theorem atomReplay6578 : Numerics.SpanFeatureBounds (atomOwner ⟨6578,by decide⟩) (atomSpan ⟨6578,by decide⟩) (atomLeft ⟨6578,by decide⟩) (atomRight ⟨6578,by decide⟩) := by
  have hs : atomSpan ⟨6578,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6578,by decide⟩ = (⟨27417591,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6578,by decide⟩ = (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6578_0_0j0
  · exact n6578_0_0j1
  · exact n6578_0_0j2
  · exact n6578_0_0j3
  · exact n6578_0_0j4
  · exact n6578_0_0j5
  · exact n6578_0_0j6
  · exact n6578_0_0j7
  · exact n6578_0_0j8
  · exact n6578_0_0j9
  · exact n6578_0_0j10
private theorem n6579_0_0j0 : SpanFeatureComponent (atomOwner ⟨6579,by decide⟩) 130 (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) (⟨353,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6579_0_0v (by simp) n6579_0_0t0
private theorem n6579_0_0j1 : SpanFeatureComponent (atomOwner ⟨6579,by decide⟩) 130 (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) (⟨353,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6579_0_0v (by simp) n6579_0_0t1
private theorem n6579_0_0j2 : SpanFeatureComponent (atomOwner ⟨6579,by decide⟩) 130 (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) (⟨353,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6579_0_0v (by simp) n6579_0_0t2
private theorem n6579_0_0j3 : SpanFeatureComponent (atomOwner ⟨6579,by decide⟩) 130 (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) (⟨353,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6579_0_0v (by simp) n6579_0_0t3
private theorem n6579_0_0j5 : SpanFeatureComponent (atomOwner ⟨6579,by decide⟩) 130 (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) (⟨353,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6579_0_0v (by simp) n6579_0_0t5
private theorem n6579_0_0j6 : SpanFeatureComponent (atomOwner ⟨6579,by decide⟩) 130 (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) (⟨353,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6579_0_0v (fun _ => activeSpan130) n6579_0_0t6
private theorem n6579_0_0j7 : SpanFeatureComponent (atomOwner ⟨6579,by decide⟩) 130 (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) (⟨353,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6579_0_0v (by simp) n6579_0_0t7
private theorem n6579_0_0j8 : SpanFeatureComponent (atomOwner ⟨6579,by decide⟩) 130 (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) (⟨353,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6579_0_0v (by simp) n6579_0_0t8
private theorem n6579_0_0j9 : SpanFeatureComponent (atomOwner ⟨6579,by decide⟩) 130 (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) (⟨353,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6579_0_0v (by simp) n6579_0_0t9
private theorem n6579_0_0j4 : SpanFeatureComponent (atomOwner ⟨6579,by decide⟩) 130 (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) (⟨353,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6579_valid endpointValue6580_valid endpointPass6579_4
private theorem n6579_0_0j10 : SpanFeatureComponent (atomOwner ⟨6579,by decide⟩) 130 (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) (⟨353,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6579_valid endpointValue6580_valid endpointPass6579_10
theorem atomReplay6579 : Numerics.SpanFeatureBounds (atomOwner ⟨6579,by decide⟩) (atomSpan ⟨6579,by decide⟩) (atomLeft ⟨6579,by decide⟩) (atomRight ⟨6579,by decide⟩) := by
  have hs : atomSpan ⟨6579,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6579,by decide⟩ = (⟨29611392641,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6579,by decide⟩ = (⟨353,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6579_0_0j0
  · exact n6579_0_0j1
  · exact n6579_0_0j2
  · exact n6579_0_0j3
  · exact n6579_0_0j4
  · exact n6579_0_0j5
  · exact n6579_0_0j6
  · exact n6579_0_0j7
  · exact n6579_0_0j8
  · exact n6579_0_0j9
  · exact n6579_0_0j10
private theorem n6580_0_0j0 : SpanFeatureComponent (atomOwner ⟨6580,by decide⟩) 130 (⟨353,540,by decide,by decide⟩ : ℚ) (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6580_0_0v (by simp) n6580_0_0t0
private theorem n6580_0_0j1 : SpanFeatureComponent (atomOwner ⟨6580,by decide⟩) 130 (⟨353,540,by decide,by decide⟩ : ℚ) (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6580_0_0v (by simp) n6580_0_0t1
private theorem n6580_0_0j2 : SpanFeatureComponent (atomOwner ⟨6580,by decide⟩) 130 (⟨353,540,by decide,by decide⟩ : ℚ) (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6580_0_0v (by simp) n6580_0_0t2
private theorem n6580_0_0j3 : SpanFeatureComponent (atomOwner ⟨6580,by decide⟩) 130 (⟨353,540,by decide,by decide⟩ : ℚ) (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6580_0_0v (by simp) n6580_0_0t3
private theorem n6580_0_0j5 : SpanFeatureComponent (atomOwner ⟨6580,by decide⟩) 130 (⟨353,540,by decide,by decide⟩ : ℚ) (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6580_0_0v (by simp) n6580_0_0t5
private theorem n6580_0_0j6 : SpanFeatureComponent (atomOwner ⟨6580,by decide⟩) 130 (⟨353,540,by decide,by decide⟩ : ℚ) (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6580_0_0v (fun _ => activeSpan130) n6580_0_0t6
private theorem n6580_0_0j7 : SpanFeatureComponent (atomOwner ⟨6580,by decide⟩) 130 (⟨353,540,by decide,by decide⟩ : ℚ) (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6580_0_0v (by simp) n6580_0_0t7
private theorem n6580_0_0j8 : SpanFeatureComponent (atomOwner ⟨6580,by decide⟩) 130 (⟨353,540,by decide,by decide⟩ : ℚ) (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6580_0_0v (by simp) n6580_0_0t8
private theorem n6580_0_0j9 : SpanFeatureComponent (atomOwner ⟨6580,by decide⟩) 130 (⟨353,540,by decide,by decide⟩ : ℚ) (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6580_0_0v (by simp) n6580_0_0t9
private theorem n6580_0_0j4 : SpanFeatureComponent (atomOwner ⟨6580,by decide⟩) 130 (⟨353,540,by decide,by decide⟩ : ℚ) (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6580_valid endpointValue6581_valid endpointPass6580_4
private theorem n6580_0_0j10 : SpanFeatureComponent (atomOwner ⟨6580,by decide⟩) 130 (⟨353,540,by decide,by decide⟩ : ℚ) (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6580_valid endpointValue6581_valid endpointPass6580_10
theorem atomReplay6580 : Numerics.SpanFeatureBounds (atomOwner ⟨6580,by decide⟩) (atomSpan ⟨6580,by decide⟩) (atomLeft ⟨6580,by decide⟩) (atomRight ⟨6580,by decide⟩) := by
  have hs : atomSpan ⟨6580,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6580,by decide⟩ = (⟨353,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6580,by decide⟩ = (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6580_0_0j0
  · exact n6580_0_0j1
  · exact n6580_0_0j2
  · exact n6580_0_0j3
  · exact n6580_0_0j4
  · exact n6580_0_0j5
  · exact n6580_0_0j6
  · exact n6580_0_0j7
  · exact n6580_0_0j8
  · exact n6580_0_0j9
  · exact n6580_0_0j10
private theorem n6581_0_0j0 : SpanFeatureComponent (atomOwner ⟨6581,by decide⟩) 130 (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6581_0_0v (by simp) n6581_0_0t0
private theorem n6581_0_0j1 : SpanFeatureComponent (atomOwner ⟨6581,by decide⟩) 130 (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6581_0_0v (by simp) n6581_0_0t1
private theorem n6581_0_0j2 : SpanFeatureComponent (atomOwner ⟨6581,by decide⟩) 130 (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6581_0_0v (by simp) n6581_0_0t2
private theorem n6581_0_0j3 : SpanFeatureComponent (atomOwner ⟨6581,by decide⟩) 130 (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6581_0_0v (by simp) n6581_0_0t3
private theorem n6581_0_0j5 : SpanFeatureComponent (atomOwner ⟨6581,by decide⟩) 130 (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6581_0_0v (by simp) n6581_0_0t5
private theorem n6581_0_0j6 : SpanFeatureComponent (atomOwner ⟨6581,by decide⟩) 130 (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6581_0_0v (fun _ => activeSpan130) n6581_0_0t6
private theorem n6581_0_0j7 : SpanFeatureComponent (atomOwner ⟨6581,by decide⟩) 130 (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6581_0_0v (by simp) n6581_0_0t7
private theorem n6581_0_0j8 : SpanFeatureComponent (atomOwner ⟨6581,by decide⟩) 130 (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6581_0_0v (by simp) n6581_0_0t8
private theorem n6581_0_0j9 : SpanFeatureComponent (atomOwner ⟨6581,by decide⟩) 130 (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6581_0_0v (by simp) n6581_0_0t9
private theorem n6581_0_0j4 : SpanFeatureComponent (atomOwner ⟨6581,by decide⟩) 130 (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6581_valid endpointValue6582_valid endpointPass6581_4
private theorem n6581_0_0j10 : SpanFeatureComponent (atomOwner ⟨6581,by decide⟩) 130 (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6581_valid endpointValue6582_valid endpointPass6581_10
theorem atomReplay6581 : Numerics.SpanFeatureBounds (atomOwner ⟨6581,by decide⟩) (atomSpan ⟨6581,by decide⟩) (atomLeft ⟨6581,by decide⟩) (atomRight ⟨6581,by decide⟩) := by
  have hs : atomSpan ⟨6581,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6581,by decide⟩ = (⟨1096747373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6581,by decide⟩ = (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6581_0_0j0
  · exact n6581_0_0j1
  · exact n6581_0_0j2
  · exact n6581_0_0j3
  · exact n6581_0_0j4
  · exact n6581_0_0j5
  · exact n6581_0_0j6
  · exact n6581_0_0j7
  · exact n6581_0_0j8
  · exact n6581_0_0j9
  · exact n6581_0_0j10
private theorem n6582_0_0j0 : SpanFeatureComponent (atomOwner ⟨6582,by decide⟩) 130 (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6582_0_0v (by simp) n6582_0_0t0
private theorem n6582_0_0j1 : SpanFeatureComponent (atomOwner ⟨6582,by decide⟩) 130 (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6582_0_0v (by simp) n6582_0_0t1
private theorem n6582_0_0j2 : SpanFeatureComponent (atomOwner ⟨6582,by decide⟩) 130 (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6582_0_0v (by simp) n6582_0_0t2
private theorem n6582_0_0j3 : SpanFeatureComponent (atomOwner ⟨6582,by decide⟩) 130 (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6582_0_0v (by simp) n6582_0_0t3
private theorem n6582_0_0j5 : SpanFeatureComponent (atomOwner ⟨6582,by decide⟩) 130 (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6582_0_0v (by simp) n6582_0_0t5
private theorem n6582_0_0j6 : SpanFeatureComponent (atomOwner ⟨6582,by decide⟩) 130 (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6582_0_0v (fun _ => activeSpan130) n6582_0_0t6
private theorem n6582_0_0j7 : SpanFeatureComponent (atomOwner ⟨6582,by decide⟩) 130 (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6582_0_0v (by simp) n6582_0_0t7
private theorem n6582_0_0j8 : SpanFeatureComponent (atomOwner ⟨6582,by decide⟩) 130 (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6582_0_0v (by simp) n6582_0_0t8
private theorem n6582_0_0j9 : SpanFeatureComponent (atomOwner ⟨6582,by decide⟩) 130 (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6582_0_0v (by simp) n6582_0_0t9
private theorem n6582_0_0j4 : SpanFeatureComponent (atomOwner ⟨6582,by decide⟩) 130 (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6582_valid endpointValue6583_valid endpointPass6582_4
private theorem n6582_0_0j10 : SpanFeatureComponent (atomOwner ⟨6582,by decide⟩) 130 (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6582_valid endpointValue6583_valid endpointPass6582_10
theorem atomReplay6582 : Numerics.SpanFeatureBounds (atomOwner ⟨6582,by decide⟩) (atomSpan ⟨6582,by decide⟩) (atomLeft ⟨6582,by decide⟩) (atomRight ⟨6582,by decide⟩) := by
  have hs : atomSpan ⟨6582,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6582,by decide⟩ = (⟨3701571391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6582,by decide⟩ = (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6582_0_0j0
  · exact n6582_0_0j1
  · exact n6582_0_0j2
  · exact n6582_0_0j3
  · exact n6582_0_0j4
  · exact n6582_0_0j5
  · exact n6582_0_0j6
  · exact n6582_0_0j7
  · exact n6582_0_0j8
  · exact n6582_0_0j9
  · exact n6582_0_0j10
private theorem n6583_0_0j0 : SpanFeatureComponent (atomOwner ⟨6583,by decide⟩) 130 (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) (⟨17137357,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6583_0_0v (by simp) n6583_0_0t0
private theorem n6583_0_0j1 : SpanFeatureComponent (atomOwner ⟨6583,by decide⟩) 130 (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) (⟨17137357,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6583_0_0v (by simp) n6583_0_0t1
private theorem n6583_0_0j2 : SpanFeatureComponent (atomOwner ⟨6583,by decide⟩) 130 (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) (⟨17137357,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6583_0_0v (by simp) n6583_0_0t2
private theorem n6583_0_0j3 : SpanFeatureComponent (atomOwner ⟨6583,by decide⟩) 130 (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) (⟨17137357,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6583_0_0v (by simp) n6583_0_0t3
private theorem n6583_0_0j5 : SpanFeatureComponent (atomOwner ⟨6583,by decide⟩) 130 (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) (⟨17137357,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6583_0_0v (by simp) n6583_0_0t5
private theorem n6583_0_0j6 : SpanFeatureComponent (atomOwner ⟨6583,by decide⟩) 130 (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) (⟨17137357,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6583_0_0v (fun _ => activeSpan130) n6583_0_0t6
private theorem n6583_0_0j7 : SpanFeatureComponent (atomOwner ⟨6583,by decide⟩) 130 (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) (⟨17137357,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6583_0_0v (by simp) n6583_0_0t7
private theorem n6583_0_0j8 : SpanFeatureComponent (atomOwner ⟨6583,by decide⟩) 130 (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) (⟨17137357,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6583_0_0v (by simp) n6583_0_0t8
private theorem n6583_0_0j9 : SpanFeatureComponent (atomOwner ⟨6583,by decide⟩) 130 (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) (⟨17137357,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6583_0_0v (by simp) n6583_0_0t9
private theorem n6583_0_0j4 : SpanFeatureComponent (atomOwner ⟨6583,by decide⟩) 130 (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) (⟨17137357,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6583_valid endpointValue6584_valid endpointPass6583_4
private theorem n6583_0_0j10 : SpanFeatureComponent (atomOwner ⟨6583,by decide⟩) 130 (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) (⟨17137357,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6583_valid endpointValue6584_valid endpointPass6583_10
theorem atomReplay6583 : Numerics.SpanFeatureBounds (atomOwner ⟨6583,by decide⟩) (atomSpan ⟨6583,by decide⟩) (atomLeft ⟨6583,by decide⟩) (atomRight ⟨6583,by decide⟩) := by
  have hs : atomSpan ⟨6583,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6583,by decide⟩ = (⟨5922592481,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6583,by decide⟩ = (⟨17137357,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6583_0_0j0
  · exact n6583_0_0j1
  · exact n6583_0_0j2
  · exact n6583_0_0j3
  · exact n6583_0_0j4
  · exact n6583_0_0j5
  · exact n6583_0_0j6
  · exact n6583_0_0j7
  · exact n6583_0_0j8
  · exact n6583_0_0j9
  · exact n6583_0_0j10
private theorem n6584_0_0j0 : SpanFeatureComponent (atomOwner ⟨6584,by decide⟩) 130 (⟨17137357,26214400,by decide,by decide⟩ : ℚ) (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6584_0_0v (by simp) n6584_0_0t0
private theorem n6584_0_0j1 : SpanFeatureComponent (atomOwner ⟨6584,by decide⟩) 130 (⟨17137357,26214400,by decide,by decide⟩ : ℚ) (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6584_0_0v (by simp) n6584_0_0t1
private theorem n6584_0_0j2 : SpanFeatureComponent (atomOwner ⟨6584,by decide⟩) 130 (⟨17137357,26214400,by decide,by decide⟩ : ℚ) (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6584_0_0v (by simp) n6584_0_0t2
private theorem n6584_0_0j3 : SpanFeatureComponent (atomOwner ⟨6584,by decide⟩) 130 (⟨17137357,26214400,by decide,by decide⟩ : ℚ) (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6584_0_0v (by simp) n6584_0_0t3
private theorem n6584_0_0j5 : SpanFeatureComponent (atomOwner ⟨6584,by decide⟩) 130 (⟨17137357,26214400,by decide,by decide⟩ : ℚ) (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6584_0_0v (by simp) n6584_0_0t5
private theorem n6584_0_0j6 : SpanFeatureComponent (atomOwner ⟨6584,by decide⟩) 130 (⟨17137357,26214400,by decide,by decide⟩ : ℚ) (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6584_0_0v (fun _ => activeSpan130) n6584_0_0t6
private theorem n6584_0_0j7 : SpanFeatureComponent (atomOwner ⟨6584,by decide⟩) 130 (⟨17137357,26214400,by decide,by decide⟩ : ℚ) (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6584_0_0v (by simp) n6584_0_0t7
private theorem n6584_0_0j8 : SpanFeatureComponent (atomOwner ⟨6584,by decide⟩) 130 (⟨17137357,26214400,by decide,by decide⟩ : ℚ) (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6584_0_0v (by simp) n6584_0_0t8
private theorem n6584_0_0j9 : SpanFeatureComponent (atomOwner ⟨6584,by decide⟩) 130 (⟨17137357,26214400,by decide,by decide⟩ : ℚ) (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6584_0_0v (by simp) n6584_0_0t9
private theorem n6584_0_0j4 : SpanFeatureComponent (atomOwner ⟨6584,by decide⟩) 130 (⟨17137357,26214400,by decide,by decide⟩ : ℚ) (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6584_valid endpointValue6585_valid endpointPass6584_4
private theorem n6584_0_0j10 : SpanFeatureComponent (atomOwner ⟨6584,by decide⟩) 130 (⟨17137357,26214400,by decide,by decide⟩ : ℚ) (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6584_valid endpointValue6585_valid endpointPass6584_10
theorem atomReplay6584 : Numerics.SpanFeatureBounds (atomOwner ⟨6584,by decide⟩) (atomSpan ⟨6584,by decide⟩) (atomLeft ⟨6584,by decide⟩) (atomRight ⟨6584,by decide⟩) := by
  have hs : atomSpan ⟨6584,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6584,by decide⟩ = (⟨17137357,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6584,by decide⟩ = (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6584_0_0j0
  · exact n6584_0_0j1
  · exact n6584_0_0j2
  · exact n6584_0_0j3
  · exact n6584_0_0j4
  · exact n6584_0_0j5
  · exact n6584_0_0j6
  · exact n6584_0_0j7
  · exact n6584_0_0j8
  · exact n6584_0_0j9
  · exact n6584_0_0j10
private theorem n6585_0_0j0 : SpanFeatureComponent (atomOwner ⟨6585,by decide⟩) 130 (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6585_0_0v (by simp) n6585_0_0t0
private theorem n6585_0_0j1 : SpanFeatureComponent (atomOwner ⟨6585,by decide⟩) 130 (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6585_0_0v (by simp) n6585_0_0t1
private theorem n6585_0_0j2 : SpanFeatureComponent (atomOwner ⟨6585,by decide⟩) 130 (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6585_0_0v (by simp) n6585_0_0t2
private theorem n6585_0_0j3 : SpanFeatureComponent (atomOwner ⟨6585,by decide⟩) 130 (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6585_0_0v (by simp) n6585_0_0t3
private theorem n6585_0_0j5 : SpanFeatureComponent (atomOwner ⟨6585,by decide⟩) 130 (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6585_0_0v (by simp) n6585_0_0t5
private theorem n6585_0_0j6 : SpanFeatureComponent (atomOwner ⟨6585,by decide⟩) 130 (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6585_0_0v (fun _ => activeSpan130) n6585_0_0t6
private theorem n6585_0_0j7 : SpanFeatureComponent (atomOwner ⟨6585,by decide⟩) 130 (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6585_0_0v (by simp) n6585_0_0t7
private theorem n6585_0_0j8 : SpanFeatureComponent (atomOwner ⟨6585,by decide⟩) 130 (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6585_0_0v (by simp) n6585_0_0t8
private theorem n6585_0_0j9 : SpanFeatureComponent (atomOwner ⟨6585,by decide⟩) 130 (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6585_0_0v (by simp) n6585_0_0t9
private theorem n6585_0_0j4 : SpanFeatureComponent (atomOwner ⟨6585,by decide⟩) 130 (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6585_valid endpointValue6586_valid endpointPass6585_4
private theorem n6585_0_0j10 : SpanFeatureComponent (atomOwner ⟨6585,by decide⟩) 130 (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6585_valid endpointValue6586_valid endpointPass6585_10
theorem atomReplay6585 : Numerics.SpanFeatureBounds (atomOwner ⟨6585,by decide⟩) (atomSpan ⟨6585,by decide⟩) (atomLeft ⟨6585,by decide⟩) (atomRight ⟨6585,by decide⟩) := by
  have hs : atomSpan ⟨6585,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6585,by decide⟩ = (⟨5922748519,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6585,by decide⟩ = (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6585_0_0j0
  · exact n6585_0_0j1
  · exact n6585_0_0j2
  · exact n6585_0_0j3
  · exact n6585_0_0j4
  · exact n6585_0_0j5
  · exact n6585_0_0j6
  · exact n6585_0_0j7
  · exact n6585_0_0j8
  · exact n6585_0_0j9
  · exact n6585_0_0j10
private theorem n6586_0_0j0 : SpanFeatureComponent (atomOwner ⟨6586,by decide⟩) 130 (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6586_0_0v (by simp) n6586_0_0t0
private theorem n6586_0_0j1 : SpanFeatureComponent (atomOwner ⟨6586,by decide⟩) 130 (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6586_0_0v (by simp) n6586_0_0t1
private theorem n6586_0_0j2 : SpanFeatureComponent (atomOwner ⟨6586,by decide⟩) 130 (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6586_0_0v (by simp) n6586_0_0t2
private theorem n6586_0_0j3 : SpanFeatureComponent (atomOwner ⟨6586,by decide⟩) 130 (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6586_0_0v (by simp) n6586_0_0t3
private theorem n6586_0_0j5 : SpanFeatureComponent (atomOwner ⟨6586,by decide⟩) 130 (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6586_0_0v (by simp) n6586_0_0t5
private theorem n6586_0_0j6 : SpanFeatureComponent (atomOwner ⟨6586,by decide⟩) 130 (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6586_0_0v (fun _ => activeSpan130) n6586_0_0t6
private theorem n6586_0_0j7 : SpanFeatureComponent (atomOwner ⟨6586,by decide⟩) 130 (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6586_0_0v (by simp) n6586_0_0t7
private theorem n6586_0_0j8 : SpanFeatureComponent (atomOwner ⟨6586,by decide⟩) 130 (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6586_0_0v (by simp) n6586_0_0t8
private theorem n6586_0_0j9 : SpanFeatureComponent (atomOwner ⟨6586,by decide⟩) 130 (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6586_0_0v (by simp) n6586_0_0t9
private theorem n6586_0_0j4 : SpanFeatureComponent (atomOwner ⟨6586,by decide⟩) 130 (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6586_valid endpointValue6587_valid endpointPass6586_4
private theorem n6586_0_0j10 : SpanFeatureComponent (atomOwner ⟨6586,by decide⟩) 130 (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6586_valid endpointValue6587_valid endpointPass6586_10
theorem atomReplay6586 : Numerics.SpanFeatureBounds (atomOwner ⟨6586,by decide⟩) (atomSpan ⟨6586,by decide⟩) (atomLeft ⟨6586,by decide⟩) (atomRight ⟨6586,by decide⟩) := by
  have hs : atomSpan ⟨6586,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6586,by decide⟩ = (⟨3701766437,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6586,by decide⟩ = (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6586_0_0j0
  · exact n6586_0_0j1
  · exact n6586_0_0j2
  · exact n6586_0_0j3
  · exact n6586_0_0j4
  · exact n6586_0_0j5
  · exact n6586_0_0j6
  · exact n6586_0_0j7
  · exact n6586_0_0j8
  · exact n6586_0_0j9
  · exact n6586_0_0j10
private theorem n6587_0_0j0 : SpanFeatureComponent (atomOwner ⟨6587,by decide⟩) 130 (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) (⟨11568323,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6587_0_0v (by simp) n6587_0_0t0
private theorem n6587_0_0j1 : SpanFeatureComponent (atomOwner ⟨6587,by decide⟩) 130 (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) (⟨11568323,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6587_0_0v (by simp) n6587_0_0t1
private theorem n6587_0_0j2 : SpanFeatureComponent (atomOwner ⟨6587,by decide⟩) 130 (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) (⟨11568323,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6587_0_0v (by simp) n6587_0_0t2
private theorem n6587_0_0j3 : SpanFeatureComponent (atomOwner ⟨6587,by decide⟩) 130 (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) (⟨11568323,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6587_0_0v (by simp) n6587_0_0t3
private theorem n6587_0_0j5 : SpanFeatureComponent (atomOwner ⟨6587,by decide⟩) 130 (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) (⟨11568323,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6587_0_0v (by simp) n6587_0_0t5
private theorem n6587_0_0j6 : SpanFeatureComponent (atomOwner ⟨6587,by decide⟩) 130 (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) (⟨11568323,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6587_0_0v (fun _ => activeSpan130) n6587_0_0t6
private theorem n6587_0_0j7 : SpanFeatureComponent (atomOwner ⟨6587,by decide⟩) 130 (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) (⟨11568323,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6587_0_0v (by simp) n6587_0_0t7
private theorem n6587_0_0j8 : SpanFeatureComponent (atomOwner ⟨6587,by decide⟩) 130 (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) (⟨11568323,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6587_0_0v (by simp) n6587_0_0t8
private theorem n6587_0_0j9 : SpanFeatureComponent (atomOwner ⟨6587,by decide⟩) 130 (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) (⟨11568323,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6587_0_0v (by simp) n6587_0_0t9
private theorem n6587_0_0j4 : SpanFeatureComponent (atomOwner ⟨6587,by decide⟩) 130 (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) (⟨11568323,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6587_valid endpointValue6588_valid endpointPass6587_4
private theorem n6587_0_0j10 : SpanFeatureComponent (atomOwner ⟨6587,by decide⟩) 130 (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) (⟨11568323,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6587_valid endpointValue6588_valid endpointPass6587_10
theorem atomReplay6587 : Numerics.SpanFeatureBounds (atomOwner ⟨6587,by decide⟩) (atomSpan ⟨6587,by decide⟩) (atomLeft ⟨6587,by decide⟩) (atomRight ⟨6587,by decide⟩) := by
  have hs : atomSpan ⟨6587,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6587,by decide⟩ = (⟨1096834059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6587,by decide⟩ = (⟨11568323,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6587_0_0j0
  · exact n6587_0_0j1
  · exact n6587_0_0j2
  · exact n6587_0_0j3
  · exact n6587_0_0j4
  · exact n6587_0_0j5
  · exact n6587_0_0j6
  · exact n6587_0_0j7
  · exact n6587_0_0j8
  · exact n6587_0_0j9
  · exact n6587_0_0j10
private theorem n6588_0_0j0 : SpanFeatureComponent (atomOwner ⟨6588,by decide⟩) 130 (⟨11568323,17694720,by decide,by decide⟩ : ℚ) (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6588_0_0v (by simp) n6588_0_0t0
private theorem n6588_0_0j1 : SpanFeatureComponent (atomOwner ⟨6588,by decide⟩) 130 (⟨11568323,17694720,by decide,by decide⟩ : ℚ) (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6588_0_0v (by simp) n6588_0_0t1
private theorem n6588_0_0j2 : SpanFeatureComponent (atomOwner ⟨6588,by decide⟩) 130 (⟨11568323,17694720,by decide,by decide⟩ : ℚ) (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6588_0_0v (by simp) n6588_0_0t2
private theorem n6588_0_0j3 : SpanFeatureComponent (atomOwner ⟨6588,by decide⟩) 130 (⟨11568323,17694720,by decide,by decide⟩ : ℚ) (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6588_0_0v (by simp) n6588_0_0t3
private theorem n6588_0_0j5 : SpanFeatureComponent (atomOwner ⟨6588,by decide⟩) 130 (⟨11568323,17694720,by decide,by decide⟩ : ℚ) (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6588_0_0v (by simp) n6588_0_0t5
private theorem n6588_0_0j6 : SpanFeatureComponent (atomOwner ⟨6588,by decide⟩) 130 (⟨11568323,17694720,by decide,by decide⟩ : ℚ) (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6588_0_0v (fun _ => activeSpan130) n6588_0_0t6
private theorem n6588_0_0j7 : SpanFeatureComponent (atomOwner ⟨6588,by decide⟩) 130 (⟨11568323,17694720,by decide,by decide⟩ : ℚ) (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6588_0_0v (by simp) n6588_0_0t7
private theorem n6588_0_0j8 : SpanFeatureComponent (atomOwner ⟨6588,by decide⟩) 130 (⟨11568323,17694720,by decide,by decide⟩ : ℚ) (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6588_0_0v (by simp) n6588_0_0t8
private theorem n6588_0_0j9 : SpanFeatureComponent (atomOwner ⟨6588,by decide⟩) 130 (⟨11568323,17694720,by decide,by decide⟩ : ℚ) (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6588_0_0v (by simp) n6588_0_0t9
private theorem n6588_0_0j4 : SpanFeatureComponent (atomOwner ⟨6588,by decide⟩) 130 (⟨11568323,17694720,by decide,by decide⟩ : ℚ) (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6588_valid endpointValue6589_valid endpointPass6588_4
private theorem n6588_0_0j10 : SpanFeatureComponent (atomOwner ⟨6588,by decide⟩) 130 (⟨11568323,17694720,by decide,by decide⟩ : ℚ) (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6588_valid endpointValue6589_valid endpointPass6588_10
theorem atomReplay6588 : Numerics.SpanFeatureBounds (atomOwner ⟨6588,by decide⟩) (atomSpan ⟨6588,by decide⟩) (atomLeft ⟨6588,by decide⟩) (atomRight ⟨6588,by decide⟩) := by
  have hs : atomSpan ⟨6588,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6588,by decide⟩ = (⟨11568323,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6588,by decide⟩ = (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6588_0_0j0
  · exact n6588_0_0j1
  · exact n6588_0_0j2
  · exact n6588_0_0j3
  · exact n6588_0_0j4
  · exact n6588_0_0j5
  · exact n6588_0_0j6
  · exact n6588_0_0j7
  · exact n6588_0_0j8
  · exact n6588_0_0j9
  · exact n6588_0_0j10
private theorem n6589_0_0j0 : SpanFeatureComponent (atomOwner ⟨6589,by decide⟩) 130 (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) (⟨5484385,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6589_0_0v (by simp) n6589_0_0t0
private theorem n6589_0_0j1 : SpanFeatureComponent (atomOwner ⟨6589,by decide⟩) 130 (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) (⟨5484385,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6589_0_0v (by simp) n6589_0_0t1
private theorem n6589_0_0j2 : SpanFeatureComponent (atomOwner ⟨6589,by decide⟩) 130 (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) (⟨5484385,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6589_0_0v (by simp) n6589_0_0t2
private theorem n6589_0_0j3 : SpanFeatureComponent (atomOwner ⟨6589,by decide⟩) 130 (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) (⟨5484385,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6589_0_0v (by simp) n6589_0_0t3
private theorem n6589_0_0j5 : SpanFeatureComponent (atomOwner ⟨6589,by decide⟩) 130 (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) (⟨5484385,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6589_0_0v (by simp) n6589_0_0t5
private theorem n6589_0_0j6 : SpanFeatureComponent (atomOwner ⟨6589,by decide⟩) 130 (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) (⟨5484385,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6589_0_0v (fun _ => activeSpan130) n6589_0_0t6
private theorem n6589_0_0j7 : SpanFeatureComponent (atomOwner ⟨6589,by decide⟩) 130 (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) (⟨5484385,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6589_0_0v (by simp) n6589_0_0t7
private theorem n6589_0_0j8 : SpanFeatureComponent (atomOwner ⟨6589,by decide⟩) 130 (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) (⟨5484385,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6589_0_0v (by simp) n6589_0_0t8
private theorem n6589_0_0j9 : SpanFeatureComponent (atomOwner ⟨6589,by decide⟩) 130 (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) (⟨5484385,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6589_0_0v (by simp) n6589_0_0t9
private theorem n6589_0_0j4 : SpanFeatureComponent (atomOwner ⟨6589,by decide⟩) 130 (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) (⟨5484385,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6589_valid endpointValue6590_valid endpointPass6589_4
private theorem n6589_0_0j10 : SpanFeatureComponent (atomOwner ⟨6589,by decide⟩) 130 (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) (⟨5484385,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6589_valid endpointValue6590_valid endpointPass6589_10
theorem atomReplay6589 : Numerics.SpanFeatureBounds (atomOwner ⟨6589,by decide⟩) (atomSpan ⟨6589,by decide⟩) (atomLeft ⟨6589,by decide⟩) (atomRight ⟨6589,by decide⟩) := by
  have hs : atomSpan ⟨6589,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6589,by decide⟩ = (⟨29615293351,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6589,by decide⟩ = (⟨5484385,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6589_0_0j0
  · exact n6589_0_0j1
  · exact n6589_0_0j2
  · exact n6589_0_0j3
  · exact n6589_0_0j4
  · exact n6589_0_0j5
  · exact n6589_0_0j6
  · exact n6589_0_0j7
  · exact n6589_0_0j8
  · exact n6589_0_0j9
  · exact n6589_0_0j10
private theorem n6590_0_0j0 : SpanFeatureComponent (atomOwner ⟨6590,by decide⟩) 130 (⟨5484385,8388608,by decide,by decide⟩ : ℚ) (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6590_0_0v (by simp) n6590_0_0t0
private theorem n6590_0_0j1 : SpanFeatureComponent (atomOwner ⟨6590,by decide⟩) 130 (⟨5484385,8388608,by decide,by decide⟩ : ℚ) (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6590_0_0v (by simp) n6590_0_0t1
private theorem n6590_0_0j2 : SpanFeatureComponent (atomOwner ⟨6590,by decide⟩) 130 (⟨5484385,8388608,by decide,by decide⟩ : ℚ) (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6590_0_0v (by simp) n6590_0_0t2
private theorem n6590_0_0j3 : SpanFeatureComponent (atomOwner ⟨6590,by decide⟩) 130 (⟨5484385,8388608,by decide,by decide⟩ : ℚ) (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6590_0_0v (by simp) n6590_0_0t3
private theorem n6590_0_0j5 : SpanFeatureComponent (atomOwner ⟨6590,by decide⟩) 130 (⟨5484385,8388608,by decide,by decide⟩ : ℚ) (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6590_0_0v (by simp) n6590_0_0t5
private theorem n6590_0_0j6 : SpanFeatureComponent (atomOwner ⟨6590,by decide⟩) 130 (⟨5484385,8388608,by decide,by decide⟩ : ℚ) (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6590_0_0v (fun _ => activeSpan130) n6590_0_0t6
private theorem n6590_0_0j7 : SpanFeatureComponent (atomOwner ⟨6590,by decide⟩) 130 (⟨5484385,8388608,by decide,by decide⟩ : ℚ) (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6590_0_0v (by simp) n6590_0_0t7
private theorem n6590_0_0j8 : SpanFeatureComponent (atomOwner ⟨6590,by decide⟩) 130 (⟨5484385,8388608,by decide,by decide⟩ : ℚ) (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6590_0_0v (by simp) n6590_0_0t8
private theorem n6590_0_0j9 : SpanFeatureComponent (atomOwner ⟨6590,by decide⟩) 130 (⟨5484385,8388608,by decide,by decide⟩ : ℚ) (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6590_0_0v (by simp) n6590_0_0t9
private theorem n6590_0_0j4 : SpanFeatureComponent (atomOwner ⟨6590,by decide⟩) 130 (⟨5484385,8388608,by decide,by decide⟩ : ℚ) (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6590_valid endpointValue6591_valid endpointPass6590_4
private theorem n6590_0_0j10 : SpanFeatureComponent (atomOwner ⟨6590,by decide⟩) 130 (⟨5484385,8388608,by decide,by decide⟩ : ℚ) (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6590_valid endpointValue6591_valid endpointPass6590_10
theorem atomReplay6590 : Numerics.SpanFeatureBounds (atomOwner ⟨6590,by decide⟩) (atomSpan ⟨6590,by decide⟩) (atomLeft ⟨6590,by decide⟩) (atomRight ⟨6590,by decide⟩) := by
  have hs : atomSpan ⟨6590,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6590,by decide⟩ = (⟨5484385,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6590,by decide⟩ = (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6590_0_0j0
  · exact n6590_0_0j1
  · exact n6590_0_0j2
  · exact n6590_0_0j3
  · exact n6590_0_0j4
  · exact n6590_0_0j5
  · exact n6590_0_0j6
  · exact n6590_0_0j7
  · exact n6590_0_0j8
  · exact n6590_0_0j9
  · exact n6590_0_0j10
private theorem n6591_0_0j0 : SpanFeatureComponent (atomOwner ⟨6591,by decide⟩) 130 (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) (⟨462756997,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6591_0_0v (by simp) n6591_0_0t0
private theorem n6591_0_0j1 : SpanFeatureComponent (atomOwner ⟨6591,by decide⟩) 130 (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) (⟨462756997,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6591_0_0v (by simp) n6591_0_0t1
private theorem n6591_0_0j2 : SpanFeatureComponent (atomOwner ⟨6591,by decide⟩) 130 (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) (⟨462756997,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6591_0_0v (by simp) n6591_0_0t2
private theorem n6591_0_0j3 : SpanFeatureComponent (atomOwner ⟨6591,by decide⟩) 130 (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) (⟨462756997,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6591_0_0v (by simp) n6591_0_0t3
private theorem n6591_0_0j5 : SpanFeatureComponent (atomOwner ⟨6591,by decide⟩) 130 (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) (⟨462756997,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6591_0_0v (by simp) n6591_0_0t5
private theorem n6591_0_0j6 : SpanFeatureComponent (atomOwner ⟨6591,by decide⟩) 130 (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) (⟨462756997,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6591_0_0v (fun _ => activeSpan130) n6591_0_0t6
private theorem n6591_0_0j7 : SpanFeatureComponent (atomOwner ⟨6591,by decide⟩) 130 (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) (⟨462756997,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6591_0_0v (by simp) n6591_0_0t7
private theorem n6591_0_0j8 : SpanFeatureComponent (atomOwner ⟨6591,by decide⟩) 130 (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) (⟨462756997,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6591_0_0v (by simp) n6591_0_0t8
private theorem n6591_0_0j9 : SpanFeatureComponent (atomOwner ⟨6591,by decide⟩) 130 (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) (⟨462756997,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6591_0_0v (by simp) n6591_0_0t9
private theorem n6591_0_0j4 : SpanFeatureComponent (atomOwner ⟨6591,by decide⟩) 130 (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) (⟨462756997,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6591_valid endpointValue6592_valid endpointPass6591_4
private theorem n6591_0_0j10 : SpanFeatureComponent (atomOwner ⟨6591,by decide⟩) 130 (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) (⟨462756997,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6591_valid endpointValue6592_valid endpointPass6591_10
theorem atomReplay6591 : Numerics.SpanFeatureBounds (atomOwner ⟨6591,by decide⟩) (atomSpan ⟨6591,by decide⟩) (atomLeft ⟨6591,by decide⟩) (atomRight ⟨6591,by decide⟩) := by
  have hs : atomSpan ⟨6591,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6591,by decide⟩ = (⟨29616063821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6591,by decide⟩ = (⟨462756997,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6591_0_0j0
  · exact n6591_0_0j1
  · exact n6591_0_0j2
  · exact n6591_0_0j3
  · exact n6591_0_0j4
  · exact n6591_0_0j5
  · exact n6591_0_0j6
  · exact n6591_0_0j7
  · exact n6591_0_0j8
  · exact n6591_0_0j9
  · exact n6591_0_0j10

theorem replayPart205 : CoversIndices AtomReplayed 6560 6592 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6560 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6560
  · intro h
    exact atomReplay6561
  · intro h
    exact atomReplay6562
  · intro h
    exact atomReplay6563
  · intro h
    exact atomReplay6564
  · intro h
    exact atomReplay6565
  · intro h
    exact atomReplay6566
  · intro h
    exact atomReplay6567
  · intro h
    exact atomReplay6568
  · intro h
    exact atomReplay6569
  · intro h
    exact atomReplay6570
  · intro h
    exact atomReplay6571
  · intro h
    exact atomReplay6572
  · intro h
    exact atomReplay6573
  · intro h
    exact atomReplay6574
  · intro h
    exact atomReplay6575
  · intro h
    exact atomReplay6576
  · intro h
    exact atomReplay6577
  · intro h
    exact atomReplay6578
  · intro h
    exact atomReplay6579
  · intro h
    exact atomReplay6580
  · intro h
    exact atomReplay6581
  · intro h
    exact atomReplay6582
  · intro h
    exact atomReplay6583
  · intro h
    exact atomReplay6584
  · intro h
    exact atomReplay6585
  · intro h
    exact atomReplay6586
  · intro h
    exact atomReplay6587
  · intro h
    exact atomReplay6588
  · intro h
    exact atomReplay6589
  · intro h
    exact atomReplay6590
  · intro h
    exact atomReplay6591
end Frankl.CertificateFeature
