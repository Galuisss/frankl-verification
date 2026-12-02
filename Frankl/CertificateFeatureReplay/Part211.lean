import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part211
import Frankl.CertificateFeatureReplay.Part209
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6752_0_0j0 : SpanFeatureComponent (atomOwner ⟨6752,by decide⟩) 130 (⟨113167,172800,by decide,by decide⟩ : ℚ) (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6752_0_0v (by simp) n6752_0_0t0
private theorem n6752_0_0j1 : SpanFeatureComponent (atomOwner ⟨6752,by decide⟩) 130 (⟨113167,172800,by decide,by decide⟩ : ℚ) (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6752_0_0v (by simp) n6752_0_0t1
private theorem n6752_0_0j2 : SpanFeatureComponent (atomOwner ⟨6752,by decide⟩) 130 (⟨113167,172800,by decide,by decide⟩ : ℚ) (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6752_0_0v (by simp) n6752_0_0t2
private theorem n6752_0_0j3 : SpanFeatureComponent (atomOwner ⟨6752,by decide⟩) 130 (⟨113167,172800,by decide,by decide⟩ : ℚ) (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6752_0_0v (by simp) n6752_0_0t3
private theorem n6752_0_0j5 : SpanFeatureComponent (atomOwner ⟨6752,by decide⟩) 130 (⟨113167,172800,by decide,by decide⟩ : ℚ) (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6752_0_0v (by simp) n6752_0_0t5
private theorem n6752_0_0j6 : SpanFeatureComponent (atomOwner ⟨6752,by decide⟩) 130 (⟨113167,172800,by decide,by decide⟩ : ℚ) (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6752_0_0v (fun _ => activeSpan130) n6752_0_0t6
private theorem n6752_0_0j7 : SpanFeatureComponent (atomOwner ⟨6752,by decide⟩) 130 (⟨113167,172800,by decide,by decide⟩ : ℚ) (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6752_0_0v (by simp) n6752_0_0t7
private theorem n6752_0_0j8 : SpanFeatureComponent (atomOwner ⟨6752,by decide⟩) 130 (⟨113167,172800,by decide,by decide⟩ : ℚ) (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6752_0_0v (by simp) n6752_0_0t8
private theorem n6752_0_0j9 : SpanFeatureComponent (atomOwner ⟨6752,by decide⟩) 130 (⟨113167,172800,by decide,by decide⟩ : ℚ) (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6752_0_0v (by simp) n6752_0_0t9
private theorem n6752_0_0j4 : SpanFeatureComponent (atomOwner ⟨6752,by decide⟩) 130 (⟨113167,172800,by decide,by decide⟩ : ℚ) (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6752_valid endpointValue6753_valid endpointPass6752_4
private theorem n6752_0_0j10 : SpanFeatureComponent (atomOwner ⟨6752,by decide⟩) 130 (⟨113167,172800,by decide,by decide⟩ : ℚ) (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6752_valid endpointValue6753_valid endpointPass6752_10
theorem atomReplay6752 : Numerics.SpanFeatureBounds (atomOwner ⟨6752,by decide⟩) (atomSpan ⟨6752,by decide⟩) (atomLeft ⟨6752,by decide⟩) (atomRight ⟨6752,by decide⟩) := by
  have hs : atomSpan ⟨6752,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6752,by decide⟩ = (⟨113167,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6752,by decide⟩ = (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6752_0_0j0
  · exact n6752_0_0j1
  · exact n6752_0_0j2
  · exact n6752_0_0j3
  · exact n6752_0_0j4
  · exact n6752_0_0j5
  · exact n6752_0_0j6
  · exact n6752_0_0j7
  · exact n6752_0_0j8
  · exact n6752_0_0j9
  · exact n6752_0_0j10
private theorem n6753_0_0j0 : SpanFeatureComponent (atomOwner ⟨6753,by decide⟩) 130 (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) (⟨17168157,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6753_0_0v (by simp) n6753_0_0t0
private theorem n6753_0_0j1 : SpanFeatureComponent (atomOwner ⟨6753,by decide⟩) 130 (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) (⟨17168157,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6753_0_0v (by simp) n6753_0_0t1
private theorem n6753_0_0j2 : SpanFeatureComponent (atomOwner ⟨6753,by decide⟩) 130 (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) (⟨17168157,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6753_0_0v (by simp) n6753_0_0t2
private theorem n6753_0_0j3 : SpanFeatureComponent (atomOwner ⟨6753,by decide⟩) 130 (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) (⟨17168157,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6753_0_0v (by simp) n6753_0_0t3
private theorem n6753_0_0j5 : SpanFeatureComponent (atomOwner ⟨6753,by decide⟩) 130 (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) (⟨17168157,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6753_0_0v (by simp) n6753_0_0t5
private theorem n6753_0_0j6 : SpanFeatureComponent (atomOwner ⟨6753,by decide⟩) 130 (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) (⟨17168157,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6753_0_0v (fun _ => activeSpan130) n6753_0_0t6
private theorem n6753_0_0j7 : SpanFeatureComponent (atomOwner ⟨6753,by decide⟩) 130 (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) (⟨17168157,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6753_0_0v (by simp) n6753_0_0t7
private theorem n6753_0_0j8 : SpanFeatureComponent (atomOwner ⟨6753,by decide⟩) 130 (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) (⟨17168157,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6753_0_0v (by simp) n6753_0_0t8
private theorem n6753_0_0j9 : SpanFeatureComponent (atomOwner ⟨6753,by decide⟩) 130 (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) (⟨17168157,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6753_0_0v (by simp) n6753_0_0t9
private theorem n6753_0_0j4 : SpanFeatureComponent (atomOwner ⟨6753,by decide⟩) 130 (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) (⟨17168157,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6753_valid endpointValue6754_valid endpointPass6753_4
private theorem n6753_0_0j10 : SpanFeatureComponent (atomOwner ⟨6753,by decide⟩) 130 (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) (⟨17168157,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6753_valid endpointValue6754_valid endpointPass6753_10
theorem atomReplay6753 : Numerics.SpanFeatureBounds (atomOwner ⟨6753,by decide⟩) (atomSpan ⟨6753,by decide⟩) (atomLeft ⟨6753,by decide⟩) (atomRight ⟨6753,by decide⟩) := by
  have hs : atomSpan ⟨6753,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6753,by decide⟩ = (⟨3708289567,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6753,by decide⟩ = (⟨17168157,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6753_0_0j0
  · exact n6753_0_0j1
  · exact n6753_0_0j2
  · exact n6753_0_0j3
  · exact n6753_0_0j4
  · exact n6753_0_0j5
  · exact n6753_0_0j6
  · exact n6753_0_0j7
  · exact n6753_0_0j8
  · exact n6753_0_0j9
  · exact n6753_0_0j10
private theorem n6754_0_0j0 : SpanFeatureComponent (atomOwner ⟨6754,by decide⟩) 130 (⟨17168157,26214400,by decide,by decide⟩ : ℚ) (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6754_0_0v (by simp) n6754_0_0t0
private theorem n6754_0_0j1 : SpanFeatureComponent (atomOwner ⟨6754,by decide⟩) 130 (⟨17168157,26214400,by decide,by decide⟩ : ℚ) (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6754_0_0v (by simp) n6754_0_0t1
private theorem n6754_0_0j2 : SpanFeatureComponent (atomOwner ⟨6754,by decide⟩) 130 (⟨17168157,26214400,by decide,by decide⟩ : ℚ) (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6754_0_0v (by simp) n6754_0_0t2
private theorem n6754_0_0j3 : SpanFeatureComponent (atomOwner ⟨6754,by decide⟩) 130 (⟨17168157,26214400,by decide,by decide⟩ : ℚ) (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6754_0_0v (by simp) n6754_0_0t3
private theorem n6754_0_0j5 : SpanFeatureComponent (atomOwner ⟨6754,by decide⟩) 130 (⟨17168157,26214400,by decide,by decide⟩ : ℚ) (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6754_0_0v (by simp) n6754_0_0t5
private theorem n6754_0_0j6 : SpanFeatureComponent (atomOwner ⟨6754,by decide⟩) 130 (⟨17168157,26214400,by decide,by decide⟩ : ℚ) (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6754_0_0v (fun _ => activeSpan130) n6754_0_0t6
private theorem n6754_0_0j7 : SpanFeatureComponent (atomOwner ⟨6754,by decide⟩) 130 (⟨17168157,26214400,by decide,by decide⟩ : ℚ) (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6754_0_0v (by simp) n6754_0_0t7
private theorem n6754_0_0j8 : SpanFeatureComponent (atomOwner ⟨6754,by decide⟩) 130 (⟨17168157,26214400,by decide,by decide⟩ : ℚ) (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6754_0_0v (by simp) n6754_0_0t8
private theorem n6754_0_0j9 : SpanFeatureComponent (atomOwner ⟨6754,by decide⟩) 130 (⟨17168157,26214400,by decide,by decide⟩ : ℚ) (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6754_0_0v (by simp) n6754_0_0t9
private theorem n6754_0_0j4 : SpanFeatureComponent (atomOwner ⟨6754,by decide⟩) 130 (⟨17168157,26214400,by decide,by decide⟩ : ℚ) (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6754_valid endpointValue6755_valid endpointPass6754_4
private theorem n6754_0_0j10 : SpanFeatureComponent (atomOwner ⟨6754,by decide⟩) 130 (⟨17168157,26214400,by decide,by decide⟩ : ℚ) (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6754_valid endpointValue6755_valid endpointPass6754_10
theorem atomReplay6754 : Numerics.SpanFeatureBounds (atomOwner ⟨6754,by decide⟩) (atomSpan ⟨6754,by decide⟩) (atomLeft ⟨6754,by decide⟩) (atomRight ⟨6754,by decide⟩) := by
  have hs : atomSpan ⟨6754,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6754,by decide⟩ = (⟨17168157,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6754,by decide⟩ = (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6754_0_0j0
  · exact n6754_0_0j1
  · exact n6754_0_0j2
  · exact n6754_0_0j3
  · exact n6754_0_0j4
  · exact n6754_0_0j5
  · exact n6754_0_0j6
  · exact n6754_0_0j7
  · exact n6754_0_0j8
  · exact n6754_0_0j9
  · exact n6754_0_0j10
private theorem n6755_0_0j0 : SpanFeatureComponent (atomOwner ⟨6755,by decide⟩) 130 (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) (⟨11588699,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6755_0_0v (by simp) n6755_0_0t0
private theorem n6755_0_0j1 : SpanFeatureComponent (atomOwner ⟨6755,by decide⟩) 130 (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) (⟨11588699,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6755_0_0v (by simp) n6755_0_0t1
private theorem n6755_0_0j2 : SpanFeatureComponent (atomOwner ⟨6755,by decide⟩) 130 (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) (⟨11588699,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6755_0_0v (by simp) n6755_0_0t2
private theorem n6755_0_0j3 : SpanFeatureComponent (atomOwner ⟨6755,by decide⟩) 130 (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) (⟨11588699,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6755_0_0v (by simp) n6755_0_0t3
private theorem n6755_0_0j5 : SpanFeatureComponent (atomOwner ⟨6755,by decide⟩) 130 (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) (⟨11588699,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6755_0_0v (by simp) n6755_0_0t5
private theorem n6755_0_0j6 : SpanFeatureComponent (atomOwner ⟨6755,by decide⟩) 130 (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) (⟨11588699,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6755_0_0v (fun _ => activeSpan130) n6755_0_0t6
private theorem n6755_0_0j7 : SpanFeatureComponent (atomOwner ⟨6755,by decide⟩) 130 (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) (⟨11588699,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6755_0_0v (by simp) n6755_0_0t7
private theorem n6755_0_0j8 : SpanFeatureComponent (atomOwner ⟨6755,by decide⟩) 130 (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) (⟨11588699,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6755_0_0v (by simp) n6755_0_0t8
private theorem n6755_0_0j9 : SpanFeatureComponent (atomOwner ⟨6755,by decide⟩) 130 (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) (⟨11588699,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6755_0_0v (by simp) n6755_0_0t9
private theorem n6755_0_0j4 : SpanFeatureComponent (atomOwner ⟨6755,by decide⟩) 130 (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) (⟨11588699,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6755_valid endpointValue6756_valid endpointPass6755_4
private theorem n6755_0_0j10 : SpanFeatureComponent (atomOwner ⟨6755,by decide⟩) 130 (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) (⟨11588699,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6755_valid endpointValue6756_valid endpointPass6755_10
theorem atomReplay6755 : Numerics.SpanFeatureBounds (atomOwner ⟨6755,by decide⟩) (atomSpan ⟨6755,by decide⟩) (atomLeft ⟨6755,by decide⟩) (atomRight ⟨6755,by decide⟩) := by
  have hs : atomSpan ⟨6755,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6755,by decide⟩ = (⟨741670657,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6755,by decide⟩ = (⟨11588699,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6755_0_0j0
  · exact n6755_0_0j1
  · exact n6755_0_0j2
  · exact n6755_0_0j3
  · exact n6755_0_0j4
  · exact n6755_0_0j5
  · exact n6755_0_0j6
  · exact n6755_0_0j7
  · exact n6755_0_0j8
  · exact n6755_0_0j9
  · exact n6755_0_0j10
private theorem n6756_0_0j0 : SpanFeatureComponent (atomOwner ⟨6756,by decide⟩) 130 (⟨11588699,17694720,by decide,by decide⟩ : ℚ) (⟨137348633,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6756_0_0v (by simp) n6756_0_0t0
private theorem n6756_0_0j1 : SpanFeatureComponent (atomOwner ⟨6756,by decide⟩) 130 (⟨11588699,17694720,by decide,by decide⟩ : ℚ) (⟨137348633,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6756_0_0v (by simp) n6756_0_0t1
private theorem n6756_0_0j2 : SpanFeatureComponent (atomOwner ⟨6756,by decide⟩) 130 (⟨11588699,17694720,by decide,by decide⟩ : ℚ) (⟨137348633,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6756_0_0v (by simp) n6756_0_0t2
private theorem n6756_0_0j3 : SpanFeatureComponent (atomOwner ⟨6756,by decide⟩) 130 (⟨11588699,17694720,by decide,by decide⟩ : ℚ) (⟨137348633,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6756_0_0v (by simp) n6756_0_0t3
private theorem n6756_0_0j5 : SpanFeatureComponent (atomOwner ⟨6756,by decide⟩) 130 (⟨11588699,17694720,by decide,by decide⟩ : ℚ) (⟨137348633,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6756_0_0v (by simp) n6756_0_0t5
private theorem n6756_0_0j6 : SpanFeatureComponent (atomOwner ⟨6756,by decide⟩) 130 (⟨11588699,17694720,by decide,by decide⟩ : ℚ) (⟨137348633,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6756_0_0v (fun _ => activeSpan130) n6756_0_0t6
private theorem n6756_0_0j7 : SpanFeatureComponent (atomOwner ⟨6756,by decide⟩) 130 (⟨11588699,17694720,by decide,by decide⟩ : ℚ) (⟨137348633,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6756_0_0v (by simp) n6756_0_0t7
private theorem n6756_0_0j8 : SpanFeatureComponent (atomOwner ⟨6756,by decide⟩) 130 (⟨11588699,17694720,by decide,by decide⟩ : ℚ) (⟨137348633,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6756_0_0v (by simp) n6756_0_0t8
private theorem n6756_0_0j9 : SpanFeatureComponent (atomOwner ⟨6756,by decide⟩) 130 (⟨11588699,17694720,by decide,by decide⟩ : ℚ) (⟨137348633,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6756_0_0v (by simp) n6756_0_0t9
private theorem n6756_0_0j4 : SpanFeatureComponent (atomOwner ⟨6756,by decide⟩) 130 (⟨11588699,17694720,by decide,by decide⟩ : ℚ) (⟨137348633,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6756_valid endpointValue6757_valid endpointPass6756_4
private theorem n6756_0_0j10 : SpanFeatureComponent (atomOwner ⟨6756,by decide⟩) 130 (⟨11588699,17694720,by decide,by decide⟩ : ℚ) (⟨137348633,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6756_valid endpointValue6757_valid endpointPass6756_10
theorem atomReplay6756 : Numerics.SpanFeatureBounds (atomOwner ⟨6756,by decide⟩) (atomSpan ⟨6756,by decide⟩) (atomLeft ⟨6756,by decide⟩) (atomRight ⟨6756,by decide⟩) := by
  have hs : atomSpan ⟨6756,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6756,by decide⟩ = (⟨11588699,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6756,by decide⟩ = (⟨137348633,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6756_0_0j0
  · exact n6756_0_0j1
  · exact n6756_0_0j2
  · exact n6756_0_0j3
  · exact n6756_0_0j4
  · exact n6756_0_0j5
  · exact n6756_0_0j6
  · exact n6756_0_0j7
  · exact n6756_0_0j8
  · exact n6756_0_0j9
  · exact n6756_0_0j10
private theorem n6757_0_0j0 : SpanFeatureComponent (atomOwner ⟨6757,by decide⟩) 130 (⟨137348633,209715200,by decide,by decide⟩ : ℚ) (⟨463555189,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6757_0_0v (by simp) n6757_0_0t0
private theorem n6757_0_0j1 : SpanFeatureComponent (atomOwner ⟨6757,by decide⟩) 130 (⟨137348633,209715200,by decide,by decide⟩ : ℚ) (⟨463555189,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6757_0_0v (by simp) n6757_0_0t1
private theorem n6757_0_0j2 : SpanFeatureComponent (atomOwner ⟨6757,by decide⟩) 130 (⟨137348633,209715200,by decide,by decide⟩ : ℚ) (⟨463555189,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6757_0_0v (by simp) n6757_0_0t2
private theorem n6757_0_0j3 : SpanFeatureComponent (atomOwner ⟨6757,by decide⟩) 130 (⟨137348633,209715200,by decide,by decide⟩ : ℚ) (⟨463555189,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6757_0_0v (by simp) n6757_0_0t3
private theorem n6757_0_0j5 : SpanFeatureComponent (atomOwner ⟨6757,by decide⟩) 130 (⟨137348633,209715200,by decide,by decide⟩ : ℚ) (⟨463555189,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6757_0_0v (by simp) n6757_0_0t5
private theorem n6757_0_0j6 : SpanFeatureComponent (atomOwner ⟨6757,by decide⟩) 130 (⟨137348633,209715200,by decide,by decide⟩ : ℚ) (⟨463555189,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6757_0_0v (fun _ => activeSpan130) n6757_0_0t6
private theorem n6757_0_0j7 : SpanFeatureComponent (atomOwner ⟨6757,by decide⟩) 130 (⟨137348633,209715200,by decide,by decide⟩ : ℚ) (⟨463555189,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6757_0_0v (by simp) n6757_0_0t7
private theorem n6757_0_0j8 : SpanFeatureComponent (atomOwner ⟨6757,by decide⟩) 130 (⟨137348633,209715200,by decide,by decide⟩ : ℚ) (⟨463555189,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6757_0_0v (by simp) n6757_0_0t8
private theorem n6757_0_0j9 : SpanFeatureComponent (atomOwner ⟨6757,by decide⟩) 130 (⟨137348633,209715200,by decide,by decide⟩ : ℚ) (⟨463555189,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6757_0_0v (by simp) n6757_0_0t9
private theorem n6757_0_0j4 : SpanFeatureComponent (atomOwner ⟨6757,by decide⟩) 130 (⟨137348633,209715200,by decide,by decide⟩ : ℚ) (⟨463555189,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6757_valid endpointValue6758_valid endpointPass6757_4
private theorem n6757_0_0j10 : SpanFeatureComponent (atomOwner ⟨6757,by decide⟩) 130 (⟨137348633,209715200,by decide,by decide⟩ : ℚ) (⟨463555189,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6757_valid endpointValue6758_valid endpointPass6757_10
theorem atomReplay6757 : Numerics.SpanFeatureBounds (atomOwner ⟨6757,by decide⟩) (atomSpan ⟨6757,by decide⟩) (atomLeft ⟨6757,by decide⟩) (atomRight ⟨6757,by decide⟩) := by
  have hs : atomSpan ⟨6757,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6757,by decide⟩ = (⟨137348633,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6757,by decide⟩ = (⟨463555189,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6757_0_0j0
  · exact n6757_0_0j1
  · exact n6757_0_0j2
  · exact n6757_0_0j3
  · exact n6757_0_0j4
  · exact n6757_0_0j5
  · exact n6757_0_0j6
  · exact n6757_0_0j7
  · exact n6757_0_0j8
  · exact n6757_0_0j9
  · exact n6757_0_0j10
private theorem n6758_0_0j0 : SpanFeatureComponent (atomOwner ⟨6758,by decide⟩) 130 (⟨463555189,707788800,by decide,by decide⟩ : ℚ) (⟨53653,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6758_0_0v (by simp) n6758_0_0t0
private theorem n6758_0_0j1 : SpanFeatureComponent (atomOwner ⟨6758,by decide⟩) 130 (⟨463555189,707788800,by decide,by decide⟩ : ℚ) (⟨53653,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6758_0_0v (by simp) n6758_0_0t1
private theorem n6758_0_0j2 : SpanFeatureComponent (atomOwner ⟨6758,by decide⟩) 130 (⟨463555189,707788800,by decide,by decide⟩ : ℚ) (⟨53653,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6758_0_0v (by simp) n6758_0_0t2
private theorem n6758_0_0j3 : SpanFeatureComponent (atomOwner ⟨6758,by decide⟩) 130 (⟨463555189,707788800,by decide,by decide⟩ : ℚ) (⟨53653,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6758_0_0v (by simp) n6758_0_0t3
private theorem n6758_0_0j5 : SpanFeatureComponent (atomOwner ⟨6758,by decide⟩) 130 (⟨463555189,707788800,by decide,by decide⟩ : ℚ) (⟨53653,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6758_0_0v (by simp) n6758_0_0t5
private theorem n6758_0_0j6 : SpanFeatureComponent (atomOwner ⟨6758,by decide⟩) 130 (⟨463555189,707788800,by decide,by decide⟩ : ℚ) (⟨53653,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6758_0_0v (fun _ => activeSpan130) n6758_0_0t6
private theorem n6758_0_0j7 : SpanFeatureComponent (atomOwner ⟨6758,by decide⟩) 130 (⟨463555189,707788800,by decide,by decide⟩ : ℚ) (⟨53653,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6758_0_0v (by simp) n6758_0_0t7
private theorem n6758_0_0j8 : SpanFeatureComponent (atomOwner ⟨6758,by decide⟩) 130 (⟨463555189,707788800,by decide,by decide⟩ : ℚ) (⟨53653,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6758_0_0v (by simp) n6758_0_0t8
private theorem n6758_0_0j9 : SpanFeatureComponent (atomOwner ⟨6758,by decide⟩) 130 (⟨463555189,707788800,by decide,by decide⟩ : ℚ) (⟨53653,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6758_0_0v (by simp) n6758_0_0t9
private theorem n6758_0_0j4 : SpanFeatureComponent (atomOwner ⟨6758,by decide⟩) 130 (⟨463555189,707788800,by decide,by decide⟩ : ℚ) (⟨53653,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6758_valid endpointValue6759_valid endpointPass6758_4
private theorem n6758_0_0j10 : SpanFeatureComponent (atomOwner ⟨6758,by decide⟩) 130 (⟨463555189,707788800,by decide,by decide⟩ : ℚ) (⟨53653,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6758_valid endpointValue6759_valid endpointPass6758_10
theorem atomReplay6758 : Numerics.SpanFeatureBounds (atomOwner ⟨6758,by decide⟩) (atomSpan ⟨6758,by decide⟩) (atomLeft ⟨6758,by decide⟩) (atomRight ⟨6758,by decide⟩) := by
  have hs : atomSpan ⟨6758,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6758,by decide⟩ = (⟨463555189,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6758,by decide⟩ = (⟨53653,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6758_0_0j0
  · exact n6758_0_0j1
  · exact n6758_0_0j2
  · exact n6758_0_0j3
  · exact n6758_0_0j4
  · exact n6758_0_0j5
  · exact n6758_0_0j6
  · exact n6758_0_0j7
  · exact n6758_0_0j8
  · exact n6758_0_0j9
  · exact n6758_0_0j10
private theorem n6759_0_0j0 : SpanFeatureComponent (atomOwner ⟨6759,by decide⟩) 130 (⟨53653,81920,by decide,by decide⟩ : ℚ) (⟨463568147,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6759_0_0v (by simp) n6759_0_0t0
private theorem n6759_0_0j1 : SpanFeatureComponent (atomOwner ⟨6759,by decide⟩) 130 (⟨53653,81920,by decide,by decide⟩ : ℚ) (⟨463568147,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6759_0_0v (by simp) n6759_0_0t1
private theorem n6759_0_0j2 : SpanFeatureComponent (atomOwner ⟨6759,by decide⟩) 130 (⟨53653,81920,by decide,by decide⟩ : ℚ) (⟨463568147,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6759_0_0v (by simp) n6759_0_0t2
private theorem n6759_0_0j3 : SpanFeatureComponent (atomOwner ⟨6759,by decide⟩) 130 (⟨53653,81920,by decide,by decide⟩ : ℚ) (⟨463568147,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6759_0_0v (by simp) n6759_0_0t3
private theorem n6759_0_0j5 : SpanFeatureComponent (atomOwner ⟨6759,by decide⟩) 130 (⟨53653,81920,by decide,by decide⟩ : ℚ) (⟨463568147,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6759_0_0v (by simp) n6759_0_0t5
private theorem n6759_0_0j6 : SpanFeatureComponent (atomOwner ⟨6759,by decide⟩) 130 (⟨53653,81920,by decide,by decide⟩ : ℚ) (⟨463568147,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6759_0_0v (fun _ => activeSpan130) n6759_0_0t6
private theorem n6759_0_0j7 : SpanFeatureComponent (atomOwner ⟨6759,by decide⟩) 130 (⟨53653,81920,by decide,by decide⟩ : ℚ) (⟨463568147,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6759_0_0v (by simp) n6759_0_0t7
private theorem n6759_0_0j8 : SpanFeatureComponent (atomOwner ⟨6759,by decide⟩) 130 (⟨53653,81920,by decide,by decide⟩ : ℚ) (⟨463568147,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6759_0_0v (by simp) n6759_0_0t8
private theorem n6759_0_0j9 : SpanFeatureComponent (atomOwner ⟨6759,by decide⟩) 130 (⟨53653,81920,by decide,by decide⟩ : ℚ) (⟨463568147,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6759_0_0v (by simp) n6759_0_0t9
private theorem n6759_0_0j4 : SpanFeatureComponent (atomOwner ⟨6759,by decide⟩) 130 (⟨53653,81920,by decide,by decide⟩ : ℚ) (⟨463568147,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6759_valid endpointValue6760_valid endpointPass6759_4
private theorem n6759_0_0j10 : SpanFeatureComponent (atomOwner ⟨6759,by decide⟩) 130 (⟨53653,81920,by decide,by decide⟩ : ℚ) (⟨463568147,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6759_valid endpointValue6760_valid endpointPass6759_10
theorem atomReplay6759 : Numerics.SpanFeatureBounds (atomOwner ⟨6759,by decide⟩) (atomSpan ⟨6759,by decide⟩) (atomLeft ⟨6759,by decide⟩) (atomRight ⟨6759,by decide⟩) := by
  have hs : atomSpan ⟨6759,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6759,by decide⟩ = (⟨53653,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6759,by decide⟩ = (⟨463568147,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6759_0_0j0
  · exact n6759_0_0j1
  · exact n6759_0_0j2
  · exact n6759_0_0j3
  · exact n6759_0_0j4
  · exact n6759_0_0j5
  · exact n6759_0_0j6
  · exact n6759_0_0j7
  · exact n6759_0_0j8
  · exact n6759_0_0j9
  · exact n6759_0_0j10
private theorem n6760_0_0j0 : SpanFeatureComponent (atomOwner ⟨6760,by decide⟩) 130 (⟨463568147,707788800,by decide,by decide⟩ : ℚ) (⟨57946733,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6760_0_0v (by simp) n6760_0_0t0
private theorem n6760_0_0j1 : SpanFeatureComponent (atomOwner ⟨6760,by decide⟩) 130 (⟨463568147,707788800,by decide,by decide⟩ : ℚ) (⟨57946733,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6760_0_0v (by simp) n6760_0_0t1
private theorem n6760_0_0j2 : SpanFeatureComponent (atomOwner ⟨6760,by decide⟩) 130 (⟨463568147,707788800,by decide,by decide⟩ : ℚ) (⟨57946733,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6760_0_0v (by simp) n6760_0_0t2
private theorem n6760_0_0j3 : SpanFeatureComponent (atomOwner ⟨6760,by decide⟩) 130 (⟨463568147,707788800,by decide,by decide⟩ : ℚ) (⟨57946733,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6760_0_0v (by simp) n6760_0_0t3
private theorem n6760_0_0j5 : SpanFeatureComponent (atomOwner ⟨6760,by decide⟩) 130 (⟨463568147,707788800,by decide,by decide⟩ : ℚ) (⟨57946733,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6760_0_0v (by simp) n6760_0_0t5
private theorem n6760_0_0j6 : SpanFeatureComponent (atomOwner ⟨6760,by decide⟩) 130 (⟨463568147,707788800,by decide,by decide⟩ : ℚ) (⟨57946733,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6760_0_0v (fun _ => activeSpan130) n6760_0_0t6
private theorem n6760_0_0j7 : SpanFeatureComponent (atomOwner ⟨6760,by decide⟩) 130 (⟨463568147,707788800,by decide,by decide⟩ : ℚ) (⟨57946733,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6760_0_0v (by simp) n6760_0_0t7
private theorem n6760_0_0j8 : SpanFeatureComponent (atomOwner ⟨6760,by decide⟩) 130 (⟨463568147,707788800,by decide,by decide⟩ : ℚ) (⟨57946733,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6760_0_0v (by simp) n6760_0_0t8
private theorem n6760_0_0j9 : SpanFeatureComponent (atomOwner ⟨6760,by decide⟩) 130 (⟨463568147,707788800,by decide,by decide⟩ : ℚ) (⟨57946733,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6760_0_0v (by simp) n6760_0_0t9
private theorem n6760_0_0j4 : SpanFeatureComponent (atomOwner ⟨6760,by decide⟩) 130 (⟨463568147,707788800,by decide,by decide⟩ : ℚ) (⟨57946733,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6760_valid endpointValue6761_valid endpointPass6760_4
private theorem n6760_0_0j10 : SpanFeatureComponent (atomOwner ⟨6760,by decide⟩) 130 (⟨463568147,707788800,by decide,by decide⟩ : ℚ) (⟨57946733,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6760_valid endpointValue6761_valid endpointPass6760_10
theorem atomReplay6760 : Numerics.SpanFeatureBounds (atomOwner ⟨6760,by decide⟩) (atomSpan ⟨6760,by decide⟩) (atomLeft ⟨6760,by decide⟩) (atomRight ⟨6760,by decide⟩) := by
  have hs : atomSpan ⟨6760,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6760,by decide⟩ = (⟨463568147,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6760,by decide⟩ = (⟨57946733,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6760_0_0j0
  · exact n6760_0_0j1
  · exact n6760_0_0j2
  · exact n6760_0_0j3
  · exact n6760_0_0j4
  · exact n6760_0_0j5
  · exact n6760_0_0j6
  · exact n6760_0_0j7
  · exact n6760_0_0j8
  · exact n6760_0_0j9
  · exact n6760_0_0j10
private theorem n6761_0_0j0 : SpanFeatureComponent (atomOwner ⟨6761,by decide⟩) 130 (⟨57946733,88473600,by decide,by decide⟩ : ℚ) (⟨3433919,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6761_0_0v (by simp) n6761_0_0t0
private theorem n6761_0_0j1 : SpanFeatureComponent (atomOwner ⟨6761,by decide⟩) 130 (⟨57946733,88473600,by decide,by decide⟩ : ℚ) (⟨3433919,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6761_0_0v (by simp) n6761_0_0t1
private theorem n6761_0_0j2 : SpanFeatureComponent (atomOwner ⟨6761,by decide⟩) 130 (⟨57946733,88473600,by decide,by decide⟩ : ℚ) (⟨3433919,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6761_0_0v (by simp) n6761_0_0t2
private theorem n6761_0_0j3 : SpanFeatureComponent (atomOwner ⟨6761,by decide⟩) 130 (⟨57946733,88473600,by decide,by decide⟩ : ℚ) (⟨3433919,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6761_0_0v (by simp) n6761_0_0t3
private theorem n6761_0_0j5 : SpanFeatureComponent (atomOwner ⟨6761,by decide⟩) 130 (⟨57946733,88473600,by decide,by decide⟩ : ℚ) (⟨3433919,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6761_0_0v (by simp) n6761_0_0t5
private theorem n6761_0_0j6 : SpanFeatureComponent (atomOwner ⟨6761,by decide⟩) 130 (⟨57946733,88473600,by decide,by decide⟩ : ℚ) (⟨3433919,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6761_0_0v (fun _ => activeSpan130) n6761_0_0t6
private theorem n6761_0_0j7 : SpanFeatureComponent (atomOwner ⟨6761,by decide⟩) 130 (⟨57946733,88473600,by decide,by decide⟩ : ℚ) (⟨3433919,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6761_0_0v (by simp) n6761_0_0t7
private theorem n6761_0_0j8 : SpanFeatureComponent (atomOwner ⟨6761,by decide⟩) 130 (⟨57946733,88473600,by decide,by decide⟩ : ℚ) (⟨3433919,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6761_0_0v (by simp) n6761_0_0t8
private theorem n6761_0_0j9 : SpanFeatureComponent (atomOwner ⟨6761,by decide⟩) 130 (⟨57946733,88473600,by decide,by decide⟩ : ℚ) (⟨3433919,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6761_0_0v (by simp) n6761_0_0t9
private theorem n6761_0_0j4 : SpanFeatureComponent (atomOwner ⟨6761,by decide⟩) 130 (⟨57946733,88473600,by decide,by decide⟩ : ℚ) (⟨3433919,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6761_valid endpointValue6762_valid endpointPass6761_4
private theorem n6761_0_0j10 : SpanFeatureComponent (atomOwner ⟨6761,by decide⟩) 130 (⟨57946733,88473600,by decide,by decide⟩ : ℚ) (⟨3433919,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6761_valid endpointValue6762_valid endpointPass6761_10
theorem atomReplay6761 : Numerics.SpanFeatureBounds (atomOwner ⟨6761,by decide⟩) (atomSpan ⟨6761,by decide⟩) (atomLeft ⟨6761,by decide⟩) (atomRight ⟨6761,by decide⟩) := by
  have hs : atomSpan ⟨6761,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6761,by decide⟩ = (⟨57946733,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6761,by decide⟩ = (⟨3433919,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6761_0_0j0
  · exact n6761_0_0j1
  · exact n6761_0_0j2
  · exact n6761_0_0j3
  · exact n6761_0_0j4
  · exact n6761_0_0j5
  · exact n6761_0_0j6
  · exact n6761_0_0j7
  · exact n6761_0_0j8
  · exact n6761_0_0j9
  · exact n6761_0_0j10
private theorem n6762_0_0j0 : SpanFeatureComponent (atomOwner ⟨6762,by decide⟩) 130 (⟨3433919,5242880,by decide,by decide⟩ : ℚ) (⟨905437,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6762_0_0v (by simp) n6762_0_0t0
private theorem n6762_0_0j1 : SpanFeatureComponent (atomOwner ⟨6762,by decide⟩) 130 (⟨3433919,5242880,by decide,by decide⟩ : ℚ) (⟨905437,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6762_0_0v (by simp) n6762_0_0t1
private theorem n6762_0_0j2 : SpanFeatureComponent (atomOwner ⟨6762,by decide⟩) 130 (⟨3433919,5242880,by decide,by decide⟩ : ℚ) (⟨905437,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6762_0_0v (by simp) n6762_0_0t2
private theorem n6762_0_0j3 : SpanFeatureComponent (atomOwner ⟨6762,by decide⟩) 130 (⟨3433919,5242880,by decide,by decide⟩ : ℚ) (⟨905437,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6762_0_0v (by simp) n6762_0_0t3
private theorem n6762_0_0j5 : SpanFeatureComponent (atomOwner ⟨6762,by decide⟩) 130 (⟨3433919,5242880,by decide,by decide⟩ : ℚ) (⟨905437,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6762_0_0v (by simp) n6762_0_0t5
private theorem n6762_0_0j6 : SpanFeatureComponent (atomOwner ⟨6762,by decide⟩) 130 (⟨3433919,5242880,by decide,by decide⟩ : ℚ) (⟨905437,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6762_0_0v (fun _ => activeSpan130) n6762_0_0t6
private theorem n6762_0_0j7 : SpanFeatureComponent (atomOwner ⟨6762,by decide⟩) 130 (⟨3433919,5242880,by decide,by decide⟩ : ℚ) (⟨905437,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6762_0_0v (by simp) n6762_0_0t7
private theorem n6762_0_0j8 : SpanFeatureComponent (atomOwner ⟨6762,by decide⟩) 130 (⟨3433919,5242880,by decide,by decide⟩ : ℚ) (⟨905437,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6762_0_0v (by simp) n6762_0_0t8
private theorem n6762_0_0j9 : SpanFeatureComponent (atomOwner ⟨6762,by decide⟩) 130 (⟨3433919,5242880,by decide,by decide⟩ : ℚ) (⟨905437,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6762_0_0v (by simp) n6762_0_0t9
private theorem n6762_0_0j4 : SpanFeatureComponent (atomOwner ⟨6762,by decide⟩) 130 (⟨3433919,5242880,by decide,by decide⟩ : ℚ) (⟨905437,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6762_valid endpointValue6763_valid endpointPass6762_4
private theorem n6762_0_0j10 : SpanFeatureComponent (atomOwner ⟨6762,by decide⟩) 130 (⟨3433919,5242880,by decide,by decide⟩ : ℚ) (⟨905437,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6762_valid endpointValue6763_valid endpointPass6762_10
theorem atomReplay6762 : Numerics.SpanFeatureBounds (atomOwner ⟨6762,by decide⟩) (atomSpan ⟨6762,by decide⟩) (atomLeft ⟨6762,by decide⟩) (atomRight ⟨6762,by decide⟩) := by
  have hs : atomSpan ⟨6762,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6762,by decide⟩ = (⟨3433919,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6762,by decide⟩ = (⟨905437,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6762_0_0j0
  · exact n6762_0_0j1
  · exact n6762_0_0j2
  · exact n6762_0_0j3
  · exact n6762_0_0j4
  · exact n6762_0_0j5
  · exact n6762_0_0j6
  · exact n6762_0_0j7
  · exact n6762_0_0j8
  · exact n6762_0_0j9
  · exact n6762_0_0j10
private theorem n6763_0_0j0 : SpanFeatureComponent (atomOwner ⟨6763,by decide⟩) 130 (⟨905437,1382400,by decide,by decide⟩ : ℚ) (⟨92717579,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6763_0_0v (by simp) n6763_0_0t0
private theorem n6763_0_0j1 : SpanFeatureComponent (atomOwner ⟨6763,by decide⟩) 130 (⟨905437,1382400,by decide,by decide⟩ : ℚ) (⟨92717579,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6763_0_0v (by simp) n6763_0_0t1
private theorem n6763_0_0j2 : SpanFeatureComponent (atomOwner ⟨6763,by decide⟩) 130 (⟨905437,1382400,by decide,by decide⟩ : ℚ) (⟨92717579,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6763_0_0v (by simp) n6763_0_0t2
private theorem n6763_0_0j3 : SpanFeatureComponent (atomOwner ⟨6763,by decide⟩) 130 (⟨905437,1382400,by decide,by decide⟩ : ℚ) (⟨92717579,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6763_0_0v (by simp) n6763_0_0t3
private theorem n6763_0_0j5 : SpanFeatureComponent (atomOwner ⟨6763,by decide⟩) 130 (⟨905437,1382400,by decide,by decide⟩ : ℚ) (⟨92717579,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6763_0_0v (by simp) n6763_0_0t5
private theorem n6763_0_0j6 : SpanFeatureComponent (atomOwner ⟨6763,by decide⟩) 130 (⟨905437,1382400,by decide,by decide⟩ : ℚ) (⟨92717579,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6763_0_0v (fun _ => activeSpan130) n6763_0_0t6
private theorem n6763_0_0j7 : SpanFeatureComponent (atomOwner ⟨6763,by decide⟩) 130 (⟨905437,1382400,by decide,by decide⟩ : ℚ) (⟨92717579,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6763_0_0v (by simp) n6763_0_0t7
private theorem n6763_0_0j8 : SpanFeatureComponent (atomOwner ⟨6763,by decide⟩) 130 (⟨905437,1382400,by decide,by decide⟩ : ℚ) (⟨92717579,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6763_0_0v (by simp) n6763_0_0t8
private theorem n6763_0_0j9 : SpanFeatureComponent (atomOwner ⟨6763,by decide⟩) 130 (⟨905437,1382400,by decide,by decide⟩ : ℚ) (⟨92717579,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6763_0_0v (by simp) n6763_0_0t9
private theorem n6763_0_0j4 : SpanFeatureComponent (atomOwner ⟨6763,by decide⟩) 130 (⟨905437,1382400,by decide,by decide⟩ : ℚ) (⟨92717579,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6763_valid endpointValue6764_valid endpointPass6763_4
private theorem n6763_0_0j10 : SpanFeatureComponent (atomOwner ⟨6763,by decide⟩) 130 (⟨905437,1382400,by decide,by decide⟩ : ℚ) (⟨92717579,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6763_valid endpointValue6764_valid endpointPass6763_10
theorem atomReplay6763 : Numerics.SpanFeatureBounds (atomOwner ⟨6763,by decide⟩) (atomSpan ⟨6763,by decide⟩) (atomLeft ⟨6763,by decide⟩) (atomRight ⟨6763,by decide⟩) := by
  have hs : atomSpan ⟨6763,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6763,by decide⟩ = (⟨905437,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6763,by decide⟩ = (⟨92717579,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6763_0_0j0
  · exact n6763_0_0j1
  · exact n6763_0_0j2
  · exact n6763_0_0j3
  · exact n6763_0_0j4
  · exact n6763_0_0j5
  · exact n6763_0_0j6
  · exact n6763_0_0j7
  · exact n6763_0_0j8
  · exact n6763_0_0j9
  · exact n6763_0_0j10
private theorem n6764_0_0j0 : SpanFeatureComponent (atomOwner ⟨6764,by decide⟩) 130 (⟨92717579,141557760,by decide,by decide⟩ : ℚ) (⟨2146257,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6764_0_0v (by simp) n6764_0_0t0
private theorem n6764_0_0j1 : SpanFeatureComponent (atomOwner ⟨6764,by decide⟩) 130 (⟨92717579,141557760,by decide,by decide⟩ : ℚ) (⟨2146257,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6764_0_0v (by simp) n6764_0_0t1
private theorem n6764_0_0j2 : SpanFeatureComponent (atomOwner ⟨6764,by decide⟩) 130 (⟨92717579,141557760,by decide,by decide⟩ : ℚ) (⟨2146257,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6764_0_0v (by simp) n6764_0_0t2
private theorem n6764_0_0j3 : SpanFeatureComponent (atomOwner ⟨6764,by decide⟩) 130 (⟨92717579,141557760,by decide,by decide⟩ : ℚ) (⟨2146257,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6764_0_0v (by simp) n6764_0_0t3
private theorem n6764_0_0j5 : SpanFeatureComponent (atomOwner ⟨6764,by decide⟩) 130 (⟨92717579,141557760,by decide,by decide⟩ : ℚ) (⟨2146257,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6764_0_0v (by simp) n6764_0_0t5
private theorem n6764_0_0j6 : SpanFeatureComponent (atomOwner ⟨6764,by decide⟩) 130 (⟨92717579,141557760,by decide,by decide⟩ : ℚ) (⟨2146257,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6764_0_0v (fun _ => activeSpan130) n6764_0_0t6
private theorem n6764_0_0j7 : SpanFeatureComponent (atomOwner ⟨6764,by decide⟩) 130 (⟨92717579,141557760,by decide,by decide⟩ : ℚ) (⟨2146257,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6764_0_0v (by simp) n6764_0_0t7
private theorem n6764_0_0j8 : SpanFeatureComponent (atomOwner ⟨6764,by decide⟩) 130 (⟨92717579,141557760,by decide,by decide⟩ : ℚ) (⟨2146257,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6764_0_0v (by simp) n6764_0_0t8
private theorem n6764_0_0j9 : SpanFeatureComponent (atomOwner ⟨6764,by decide⟩) 130 (⟨92717579,141557760,by decide,by decide⟩ : ℚ) (⟨2146257,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6764_0_0v (by simp) n6764_0_0t9
private theorem n6764_0_0j4 : SpanFeatureComponent (atomOwner ⟨6764,by decide⟩) 130 (⟨92717579,141557760,by decide,by decide⟩ : ℚ) (⟨2146257,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6764_valid endpointValue6765_valid endpointPass6764_4
private theorem n6764_0_0j10 : SpanFeatureComponent (atomOwner ⟨6764,by decide⟩) 130 (⟨92717579,141557760,by decide,by decide⟩ : ℚ) (⟨2146257,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6764_valid endpointValue6765_valid endpointPass6764_10
theorem atomReplay6764 : Numerics.SpanFeatureBounds (atomOwner ⟨6764,by decide⟩) (atomSpan ⟨6764,by decide⟩) (atomLeft ⟨6764,by decide⟩) (atomRight ⟨6764,by decide⟩) := by
  have hs : atomSpan ⟨6764,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6764,by decide⟩ = (⟨92717579,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6764,by decide⟩ = (⟨2146257,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6764_0_0j0
  · exact n6764_0_0j1
  · exact n6764_0_0j2
  · exact n6764_0_0j3
  · exact n6764_0_0j4
  · exact n6764_0_0j5
  · exact n6764_0_0j6
  · exact n6764_0_0j7
  · exact n6764_0_0j8
  · exact n6764_0_0j9
  · exact n6764_0_0j10
private theorem n6765_0_0j0 : SpanFeatureComponent (atomOwner ⟨6765,by decide⟩) 130 (⟨2146257,3276800,by decide,by decide⟩ : ℚ) (⟨1448741,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6765_0_0v (by simp) n6765_0_0t0
private theorem n6765_0_0j1 : SpanFeatureComponent (atomOwner ⟨6765,by decide⟩) 130 (⟨2146257,3276800,by decide,by decide⟩ : ℚ) (⟨1448741,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6765_0_0v (by simp) n6765_0_0t1
private theorem n6765_0_0j2 : SpanFeatureComponent (atomOwner ⟨6765,by decide⟩) 130 (⟨2146257,3276800,by decide,by decide⟩ : ℚ) (⟨1448741,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6765_0_0v (by simp) n6765_0_0t2
private theorem n6765_0_0j3 : SpanFeatureComponent (atomOwner ⟨6765,by decide⟩) 130 (⟨2146257,3276800,by decide,by decide⟩ : ℚ) (⟨1448741,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6765_0_0v (by simp) n6765_0_0t3
private theorem n6765_0_0j5 : SpanFeatureComponent (atomOwner ⟨6765,by decide⟩) 130 (⟨2146257,3276800,by decide,by decide⟩ : ℚ) (⟨1448741,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6765_0_0v (by simp) n6765_0_0t5
private theorem n6765_0_0j6 : SpanFeatureComponent (atomOwner ⟨6765,by decide⟩) 130 (⟨2146257,3276800,by decide,by decide⟩ : ℚ) (⟨1448741,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6765_0_0v (fun _ => activeSpan130) n6765_0_0t6
private theorem n6765_0_0j7 : SpanFeatureComponent (atomOwner ⟨6765,by decide⟩) 130 (⟨2146257,3276800,by decide,by decide⟩ : ℚ) (⟨1448741,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6765_0_0v (by simp) n6765_0_0t7
private theorem n6765_0_0j8 : SpanFeatureComponent (atomOwner ⟨6765,by decide⟩) 130 (⟨2146257,3276800,by decide,by decide⟩ : ℚ) (⟨1448741,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6765_0_0v (by simp) n6765_0_0t8
private theorem n6765_0_0j9 : SpanFeatureComponent (atomOwner ⟨6765,by decide⟩) 130 (⟨2146257,3276800,by decide,by decide⟩ : ℚ) (⟨1448741,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6765_0_0v (by simp) n6765_0_0t9
private theorem n6765_0_0j4 : SpanFeatureComponent (atomOwner ⟨6765,by decide⟩) 130 (⟨2146257,3276800,by decide,by decide⟩ : ℚ) (⟨1448741,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6765_valid endpointValue6766_valid endpointPass6765_4
private theorem n6765_0_0j10 : SpanFeatureComponent (atomOwner ⟨6765,by decide⟩) 130 (⟨2146257,3276800,by decide,by decide⟩ : ℚ) (⟨1448741,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6765_valid endpointValue6766_valid endpointPass6765_10
theorem atomReplay6765 : Numerics.SpanFeatureBounds (atomOwner ⟨6765,by decide⟩) (atomSpan ⟨6765,by decide⟩) (atomLeft ⟨6765,by decide⟩) (atomRight ⟨6765,by decide⟩) := by
  have hs : atomSpan ⟨6765,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6765,by decide⟩ = (⟨2146257,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6765,by decide⟩ = (⟨1448741,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6765_0_0j0
  · exact n6765_0_0j1
  · exact n6765_0_0j2
  · exact n6765_0_0j3
  · exact n6765_0_0j4
  · exact n6765_0_0j5
  · exact n6765_0_0j6
  · exact n6765_0_0j7
  · exact n6765_0_0j8
  · exact n6765_0_0j9
  · exact n6765_0_0j10
private theorem n6766_0_0j0 : SpanFeatureComponent (atomOwner ⟨6766,by decide⟩) 130 (⟨1448741,2211840,by decide,by decide⟩ : ℚ) (⟨131,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6766_0_0v (by simp) n6766_0_0t0
private theorem n6766_0_0j1 : SpanFeatureComponent (atomOwner ⟨6766,by decide⟩) 130 (⟨1448741,2211840,by decide,by decide⟩ : ℚ) (⟨131,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6766_0_0v (by simp) n6766_0_0t1
private theorem n6766_0_0j2 : SpanFeatureComponent (atomOwner ⟨6766,by decide⟩) 130 (⟨1448741,2211840,by decide,by decide⟩ : ℚ) (⟨131,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6766_0_0v (by simp) n6766_0_0t2
private theorem n6766_0_0j3 : SpanFeatureComponent (atomOwner ⟨6766,by decide⟩) 130 (⟨1448741,2211840,by decide,by decide⟩ : ℚ) (⟨131,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6766_0_0v (by simp) n6766_0_0t3
private theorem n6766_0_0j5 : SpanFeatureComponent (atomOwner ⟨6766,by decide⟩) 130 (⟨1448741,2211840,by decide,by decide⟩ : ℚ) (⟨131,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6766_0_0v (by simp) n6766_0_0t5
private theorem n6766_0_0j6 : SpanFeatureComponent (atomOwner ⟨6766,by decide⟩) 130 (⟨1448741,2211840,by decide,by decide⟩ : ℚ) (⟨131,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6766_0_0v (fun _ => activeSpan130) n6766_0_0t6
private theorem n6766_0_0j7 : SpanFeatureComponent (atomOwner ⟨6766,by decide⟩) 130 (⟨1448741,2211840,by decide,by decide⟩ : ℚ) (⟨131,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6766_0_0v (by simp) n6766_0_0t7
private theorem n6766_0_0j8 : SpanFeatureComponent (atomOwner ⟨6766,by decide⟩) 130 (⟨1448741,2211840,by decide,by decide⟩ : ℚ) (⟨131,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6766_0_0v (by simp) n6766_0_0t8
private theorem n6766_0_0j9 : SpanFeatureComponent (atomOwner ⟨6766,by decide⟩) 130 (⟨1448741,2211840,by decide,by decide⟩ : ℚ) (⟨131,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6766_0_0v (by simp) n6766_0_0t9
private theorem n6766_0_0j4 : SpanFeatureComponent (atomOwner ⟨6766,by decide⟩) 130 (⟨1448741,2211840,by decide,by decide⟩ : ℚ) (⟨131,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6766_valid endpointValue6767_valid endpointPass6766_4
private theorem n6766_0_0j10 : SpanFeatureComponent (atomOwner ⟨6766,by decide⟩) 130 (⟨1448741,2211840,by decide,by decide⟩ : ℚ) (⟨131,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6766_valid endpointValue6767_valid endpointPass6766_10
theorem atomReplay6766 : Numerics.SpanFeatureBounds (atomOwner ⟨6766,by decide⟩) (atomSpan ⟨6766,by decide⟩) (atomLeft ⟨6766,by decide⟩) (atomRight ⟨6766,by decide⟩) := by
  have hs : atomSpan ⟨6766,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6766,by decide⟩ = (⟨1448741,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6766,by decide⟩ = (⟨131,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6766_0_0j0
  · exact n6766_0_0j1
  · exact n6766_0_0j2
  · exact n6766_0_0j3
  · exact n6766_0_0j4
  · exact n6766_0_0j5
  · exact n6766_0_0j6
  · exact n6766_0_0j7
  · exact n6766_0_0j8
  · exact n6766_0_0j9
  · exact n6766_0_0j10
private theorem n6767_0_0j0 : SpanFeatureComponent (atomOwner ⟨6767,by decide⟩) 131 (⟨131,200,by decide,by decide⟩ : ℚ) (⟨7243847,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6767_0_0v (by simp) n6767_0_0t0
private theorem n6767_0_0j1 : SpanFeatureComponent (atomOwner ⟨6767,by decide⟩) 131 (⟨131,200,by decide,by decide⟩ : ℚ) (⟨7243847,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6767_0_0v (by simp) n6767_0_0t1
private theorem n6767_0_0j2 : SpanFeatureComponent (atomOwner ⟨6767,by decide⟩) 131 (⟨131,200,by decide,by decide⟩ : ℚ) (⟨7243847,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6767_0_0v (by simp) n6767_0_0t2
private theorem n6767_0_0j3 : SpanFeatureComponent (atomOwner ⟨6767,by decide⟩) 131 (⟨131,200,by decide,by decide⟩ : ℚ) (⟨7243847,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6767_0_0v (by simp) n6767_0_0t3
private theorem n6767_0_0j5 : SpanFeatureComponent (atomOwner ⟨6767,by decide⟩) 131 (⟨131,200,by decide,by decide⟩ : ℚ) (⟨7243847,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6767_0_0v (by simp) n6767_0_0t5
private theorem n6767_0_0j6 : SpanFeatureComponent (atomOwner ⟨6767,by decide⟩) 131 (⟨131,200,by decide,by decide⟩ : ℚ) (⟨7243847,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6767_0_0v (fun _ => activeSpan131) n6767_0_0t6
private theorem n6767_0_0j7 : SpanFeatureComponent (atomOwner ⟨6767,by decide⟩) 131 (⟨131,200,by decide,by decide⟩ : ℚ) (⟨7243847,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6767_0_0v (by simp) n6767_0_0t7
private theorem n6767_0_0j8 : SpanFeatureComponent (atomOwner ⟨6767,by decide⟩) 131 (⟨131,200,by decide,by decide⟩ : ℚ) (⟨7243847,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6767_0_0v (by simp) n6767_0_0t8
private theorem n6767_0_0j9 : SpanFeatureComponent (atomOwner ⟨6767,by decide⟩) 131 (⟨131,200,by decide,by decide⟩ : ℚ) (⟨7243847,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6767_0_0v (by simp) n6767_0_0t9
private theorem n6767_0_0j4 : SpanFeatureComponent (atomOwner ⟨6767,by decide⟩) 131 (⟨131,200,by decide,by decide⟩ : ℚ) (⟨7243847,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6767_valid endpointValue6768_valid endpointPass6767_4
private theorem n6767_0_0j10 : SpanFeatureComponent (atomOwner ⟨6767,by decide⟩) 131 (⟨131,200,by decide,by decide⟩ : ℚ) (⟨7243847,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6767_valid endpointValue6768_valid endpointPass6767_10
theorem atomReplay6767 : Numerics.SpanFeatureBounds (atomOwner ⟨6767,by decide⟩) (atomSpan ⟨6767,by decide⟩) (atomLeft ⟨6767,by decide⟩) (atomRight ⟨6767,by decide⟩) := by
  have hs : atomSpan ⟨6767,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6767,by decide⟩ = (⟨131,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6767,by decide⟩ = (⟨7243847,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6767_0_0j0
  · exact n6767_0_0j1
  · exact n6767_0_0j2
  · exact n6767_0_0j3
  · exact n6767_0_0j4
  · exact n6767_0_0j5
  · exact n6767_0_0j6
  · exact n6767_0_0j7
  · exact n6767_0_0j8
  · exact n6767_0_0j9
  · exact n6767_0_0j10
private theorem n6768_0_0j0 : SpanFeatureComponent (atomOwner ⟨6768,by decide⟩) 131 (⟨7243847,11059200,by decide,by decide⟩ : ℚ) (⟨2146351,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6768_0_0v (by simp) n6768_0_0t0
private theorem n6768_0_0j1 : SpanFeatureComponent (atomOwner ⟨6768,by decide⟩) 131 (⟨7243847,11059200,by decide,by decide⟩ : ℚ) (⟨2146351,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6768_0_0v (by simp) n6768_0_0t1
private theorem n6768_0_0j2 : SpanFeatureComponent (atomOwner ⟨6768,by decide⟩) 131 (⟨7243847,11059200,by decide,by decide⟩ : ℚ) (⟨2146351,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6768_0_0v (by simp) n6768_0_0t2
private theorem n6768_0_0j3 : SpanFeatureComponent (atomOwner ⟨6768,by decide⟩) 131 (⟨7243847,11059200,by decide,by decide⟩ : ℚ) (⟨2146351,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6768_0_0v (by simp) n6768_0_0t3
private theorem n6768_0_0j5 : SpanFeatureComponent (atomOwner ⟨6768,by decide⟩) 131 (⟨7243847,11059200,by decide,by decide⟩ : ℚ) (⟨2146351,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6768_0_0v (by simp) n6768_0_0t5
private theorem n6768_0_0j6 : SpanFeatureComponent (atomOwner ⟨6768,by decide⟩) 131 (⟨7243847,11059200,by decide,by decide⟩ : ℚ) (⟨2146351,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6768_0_0v (fun _ => activeSpan131) n6768_0_0t6
private theorem n6768_0_0j7 : SpanFeatureComponent (atomOwner ⟨6768,by decide⟩) 131 (⟨7243847,11059200,by decide,by decide⟩ : ℚ) (⟨2146351,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6768_0_0v (by simp) n6768_0_0t7
private theorem n6768_0_0j8 : SpanFeatureComponent (atomOwner ⟨6768,by decide⟩) 131 (⟨7243847,11059200,by decide,by decide⟩ : ℚ) (⟨2146351,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6768_0_0v (by simp) n6768_0_0t8
private theorem n6768_0_0j9 : SpanFeatureComponent (atomOwner ⟨6768,by decide⟩) 131 (⟨7243847,11059200,by decide,by decide⟩ : ℚ) (⟨2146351,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6768_0_0v (by simp) n6768_0_0t9
private theorem n6768_0_0j4 : SpanFeatureComponent (atomOwner ⟨6768,by decide⟩) 131 (⟨7243847,11059200,by decide,by decide⟩ : ℚ) (⟨2146351,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6768_valid endpointValue6769_valid endpointPass6768_4
private theorem n6768_0_0j10 : SpanFeatureComponent (atomOwner ⟨6768,by decide⟩) 131 (⟨7243847,11059200,by decide,by decide⟩ : ℚ) (⟨2146351,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6768_valid endpointValue6769_valid endpointPass6768_10
theorem atomReplay6768 : Numerics.SpanFeatureBounds (atomOwner ⟨6768,by decide⟩) (atomSpan ⟨6768,by decide⟩) (atomLeft ⟨6768,by decide⟩) (atomRight ⟨6768,by decide⟩) := by
  have hs : atomSpan ⟨6768,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6768,by decide⟩ = (⟨7243847,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6768,by decide⟩ = (⟨2146351,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6768_0_0j0
  · exact n6768_0_0j1
  · exact n6768_0_0j2
  · exact n6768_0_0j3
  · exact n6768_0_0j4
  · exact n6768_0_0j5
  · exact n6768_0_0j6
  · exact n6768_0_0j7
  · exact n6768_0_0j8
  · exact n6768_0_0j9
  · exact n6768_0_0j10
private theorem n6769_0_0j0 : SpanFeatureComponent (atomOwner ⟨6769,by decide⟩) 131 (⟨2146351,3276800,by decide,by decide⟩ : ℚ) (⟨463615433,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6769_0_0v (by simp) n6769_0_0t0
private theorem n6769_0_0j1 : SpanFeatureComponent (atomOwner ⟨6769,by decide⟩) 131 (⟨2146351,3276800,by decide,by decide⟩ : ℚ) (⟨463615433,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6769_0_0v (by simp) n6769_0_0t1
private theorem n6769_0_0j2 : SpanFeatureComponent (atomOwner ⟨6769,by decide⟩) 131 (⟨2146351,3276800,by decide,by decide⟩ : ℚ) (⟨463615433,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6769_0_0v (by simp) n6769_0_0t2
private theorem n6769_0_0j3 : SpanFeatureComponent (atomOwner ⟨6769,by decide⟩) 131 (⟨2146351,3276800,by decide,by decide⟩ : ℚ) (⟨463615433,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6769_0_0v (by simp) n6769_0_0t3
private theorem n6769_0_0j5 : SpanFeatureComponent (atomOwner ⟨6769,by decide⟩) 131 (⟨2146351,3276800,by decide,by decide⟩ : ℚ) (⟨463615433,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6769_0_0v (by simp) n6769_0_0t5
private theorem n6769_0_0j6 : SpanFeatureComponent (atomOwner ⟨6769,by decide⟩) 131 (⟨2146351,3276800,by decide,by decide⟩ : ℚ) (⟨463615433,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6769_0_0v (fun _ => activeSpan131) n6769_0_0t6
private theorem n6769_0_0j7 : SpanFeatureComponent (atomOwner ⟨6769,by decide⟩) 131 (⟨2146351,3276800,by decide,by decide⟩ : ℚ) (⟨463615433,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6769_0_0v (by simp) n6769_0_0t7
private theorem n6769_0_0j8 : SpanFeatureComponent (atomOwner ⟨6769,by decide⟩) 131 (⟨2146351,3276800,by decide,by decide⟩ : ℚ) (⟨463615433,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6769_0_0v (by simp) n6769_0_0t8
private theorem n6769_0_0j9 : SpanFeatureComponent (atomOwner ⟨6769,by decide⟩) 131 (⟨2146351,3276800,by decide,by decide⟩ : ℚ) (⟨463615433,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6769_0_0v (by simp) n6769_0_0t9
private theorem n6769_0_0j4 : SpanFeatureComponent (atomOwner ⟨6769,by decide⟩) 131 (⟨2146351,3276800,by decide,by decide⟩ : ℚ) (⟨463615433,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6769_valid endpointValue6770_valid endpointPass6769_4
private theorem n6769_0_0j10 : SpanFeatureComponent (atomOwner ⟨6769,by decide⟩) 131 (⟨2146351,3276800,by decide,by decide⟩ : ℚ) (⟨463615433,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6769_valid endpointValue6770_valid endpointPass6769_10
theorem atomReplay6769 : Numerics.SpanFeatureBounds (atomOwner ⟨6769,by decide⟩) (atomSpan ⟨6769,by decide⟩) (atomLeft ⟨6769,by decide⟩) (atomRight ⟨6769,by decide⟩) := by
  have hs : atomSpan ⟨6769,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6769,by decide⟩ = (⟨2146351,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6769,by decide⟩ = (⟨463615433,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6769_0_0j0
  · exact n6769_0_0j1
  · exact n6769_0_0j2
  · exact n6769_0_0j3
  · exact n6769_0_0j4
  · exact n6769_0_0j5
  · exact n6769_0_0j6
  · exact n6769_0_0j7
  · exact n6769_0_0j8
  · exact n6769_0_0j9
  · exact n6769_0_0j10
private theorem n6770_0_0j0 : SpanFeatureComponent (atomOwner ⟨6770,by decide⟩) 131 (⟨463615433,707788800,by decide,by decide⟩ : ℚ) (⟨905507,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6770_0_0v (by simp) n6770_0_0t0
private theorem n6770_0_0j1 : SpanFeatureComponent (atomOwner ⟨6770,by decide⟩) 131 (⟨463615433,707788800,by decide,by decide⟩ : ℚ) (⟨905507,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6770_0_0v (by simp) n6770_0_0t1
private theorem n6770_0_0j2 : SpanFeatureComponent (atomOwner ⟨6770,by decide⟩) 131 (⟨463615433,707788800,by decide,by decide⟩ : ℚ) (⟨905507,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6770_0_0v (by simp) n6770_0_0t2
private theorem n6770_0_0j3 : SpanFeatureComponent (atomOwner ⟨6770,by decide⟩) 131 (⟨463615433,707788800,by decide,by decide⟩ : ℚ) (⟨905507,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6770_0_0v (by simp) n6770_0_0t3
private theorem n6770_0_0j5 : SpanFeatureComponent (atomOwner ⟨6770,by decide⟩) 131 (⟨463615433,707788800,by decide,by decide⟩ : ℚ) (⟨905507,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6770_0_0v (by simp) n6770_0_0t5
private theorem n6770_0_0j6 : SpanFeatureComponent (atomOwner ⟨6770,by decide⟩) 131 (⟨463615433,707788800,by decide,by decide⟩ : ℚ) (⟨905507,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6770_0_0v (fun _ => activeSpan131) n6770_0_0t6
private theorem n6770_0_0j7 : SpanFeatureComponent (atomOwner ⟨6770,by decide⟩) 131 (⟨463615433,707788800,by decide,by decide⟩ : ℚ) (⟨905507,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6770_0_0v (by simp) n6770_0_0t7
private theorem n6770_0_0j8 : SpanFeatureComponent (atomOwner ⟨6770,by decide⟩) 131 (⟨463615433,707788800,by decide,by decide⟩ : ℚ) (⟨905507,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6770_0_0v (by simp) n6770_0_0t8
private theorem n6770_0_0j9 : SpanFeatureComponent (atomOwner ⟨6770,by decide⟩) 131 (⟨463615433,707788800,by decide,by decide⟩ : ℚ) (⟨905507,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6770_0_0v (by simp) n6770_0_0t9
private theorem n6770_0_0j4 : SpanFeatureComponent (atomOwner ⟨6770,by decide⟩) 131 (⟨463615433,707788800,by decide,by decide⟩ : ℚ) (⟨905507,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6770_valid endpointValue6771_valid endpointPass6770_4
private theorem n6770_0_0j10 : SpanFeatureComponent (atomOwner ⟨6770,by decide⟩) 131 (⟨463615433,707788800,by decide,by decide⟩ : ℚ) (⟨905507,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6770_valid endpointValue6771_valid endpointPass6770_10
theorem atomReplay6770 : Numerics.SpanFeatureBounds (atomOwner ⟨6770,by decide⟩) (atomSpan ⟨6770,by decide⟩) (atomLeft ⟨6770,by decide⟩) (atomRight ⟨6770,by decide⟩) := by
  have hs : atomSpan ⟨6770,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6770,by decide⟩ = (⟨463615433,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6770,by decide⟩ = (⟨905507,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6770_0_0j0
  · exact n6770_0_0j1
  · exact n6770_0_0j2
  · exact n6770_0_0j3
  · exact n6770_0_0j4
  · exact n6770_0_0j5
  · exact n6770_0_0j6
  · exact n6770_0_0j7
  · exact n6770_0_0j8
  · exact n6770_0_0j9
  · exact n6770_0_0j10
private theorem n6771_0_0j0 : SpanFeatureComponent (atomOwner ⟨6771,by decide⟩) 131 (⟨905507,1382400,by decide,by decide⟩ : ℚ) (⟨17171269,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6771_0_0v (by simp) n6771_0_0t0
private theorem n6771_0_0j1 : SpanFeatureComponent (atomOwner ⟨6771,by decide⟩) 131 (⟨905507,1382400,by decide,by decide⟩ : ℚ) (⟨17171269,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6771_0_0v (by simp) n6771_0_0t1
private theorem n6771_0_0j2 : SpanFeatureComponent (atomOwner ⟨6771,by decide⟩) 131 (⟨905507,1382400,by decide,by decide⟩ : ℚ) (⟨17171269,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6771_0_0v (by simp) n6771_0_0t2
private theorem n6771_0_0j3 : SpanFeatureComponent (atomOwner ⟨6771,by decide⟩) 131 (⟨905507,1382400,by decide,by decide⟩ : ℚ) (⟨17171269,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6771_0_0v (by simp) n6771_0_0t3
private theorem n6771_0_0j5 : SpanFeatureComponent (atomOwner ⟨6771,by decide⟩) 131 (⟨905507,1382400,by decide,by decide⟩ : ℚ) (⟨17171269,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6771_0_0v (by simp) n6771_0_0t5
private theorem n6771_0_0j6 : SpanFeatureComponent (atomOwner ⟨6771,by decide⟩) 131 (⟨905507,1382400,by decide,by decide⟩ : ℚ) (⟨17171269,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6771_0_0v (fun _ => activeSpan131) n6771_0_0t6
private theorem n6771_0_0j7 : SpanFeatureComponent (atomOwner ⟨6771,by decide⟩) 131 (⟨905507,1382400,by decide,by decide⟩ : ℚ) (⟨17171269,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6771_0_0v (by simp) n6771_0_0t7
private theorem n6771_0_0j8 : SpanFeatureComponent (atomOwner ⟨6771,by decide⟩) 131 (⟨905507,1382400,by decide,by decide⟩ : ℚ) (⟨17171269,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6771_0_0v (by simp) n6771_0_0t8
private theorem n6771_0_0j9 : SpanFeatureComponent (atomOwner ⟨6771,by decide⟩) 131 (⟨905507,1382400,by decide,by decide⟩ : ℚ) (⟨17171269,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6771_0_0v (by simp) n6771_0_0t9
private theorem n6771_0_0j4 : SpanFeatureComponent (atomOwner ⟨6771,by decide⟩) 131 (⟨905507,1382400,by decide,by decide⟩ : ℚ) (⟨17171269,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6771_valid endpointValue6772_valid endpointPass6771_4
private theorem n6771_0_0j10 : SpanFeatureComponent (atomOwner ⟨6771,by decide⟩) 131 (⟨905507,1382400,by decide,by decide⟩ : ℚ) (⟨17171269,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6771_valid endpointValue6772_valid endpointPass6771_10
theorem atomReplay6771 : Numerics.SpanFeatureBounds (atomOwner ⟨6771,by decide⟩) (atomSpan ⟨6771,by decide⟩) (atomLeft ⟨6771,by decide⟩) (atomRight ⟨6771,by decide⟩) := by
  have hs : atomSpan ⟨6771,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6771,by decide⟩ = (⟨905507,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6771,by decide⟩ = (⟨17171269,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6771_0_0j0
  · exact n6771_0_0j1
  · exact n6771_0_0j2
  · exact n6771_0_0j3
  · exact n6771_0_0j4
  · exact n6771_0_0j5
  · exact n6771_0_0j6
  · exact n6771_0_0j7
  · exact n6771_0_0j8
  · exact n6771_0_0j9
  · exact n6771_0_0j10
private theorem n6772_0_0j0 : SpanFeatureComponent (atomOwner ⟨6772,by decide⟩) 131 (⟨17171269,26214400,by decide,by decide⟩ : ℚ) (⟨57953683,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6772_0_0v (by simp) n6772_0_0t0
private theorem n6772_0_0j1 : SpanFeatureComponent (atomOwner ⟨6772,by decide⟩) 131 (⟨17171269,26214400,by decide,by decide⟩ : ℚ) (⟨57953683,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6772_0_0v (by simp) n6772_0_0t1
private theorem n6772_0_0j2 : SpanFeatureComponent (atomOwner ⟨6772,by decide⟩) 131 (⟨17171269,26214400,by decide,by decide⟩ : ℚ) (⟨57953683,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6772_0_0v (by simp) n6772_0_0t2
private theorem n6772_0_0j3 : SpanFeatureComponent (atomOwner ⟨6772,by decide⟩) 131 (⟨17171269,26214400,by decide,by decide⟩ : ℚ) (⟨57953683,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6772_0_0v (by simp) n6772_0_0t3
private theorem n6772_0_0j5 : SpanFeatureComponent (atomOwner ⟨6772,by decide⟩) 131 (⟨17171269,26214400,by decide,by decide⟩ : ℚ) (⟨57953683,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6772_0_0v (by simp) n6772_0_0t5
private theorem n6772_0_0j6 : SpanFeatureComponent (atomOwner ⟨6772,by decide⟩) 131 (⟨17171269,26214400,by decide,by decide⟩ : ℚ) (⟨57953683,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6772_0_0v (fun _ => activeSpan131) n6772_0_0t6
private theorem n6772_0_0j7 : SpanFeatureComponent (atomOwner ⟨6772,by decide⟩) 131 (⟨17171269,26214400,by decide,by decide⟩ : ℚ) (⟨57953683,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6772_0_0v (by simp) n6772_0_0t7
private theorem n6772_0_0j8 : SpanFeatureComponent (atomOwner ⟨6772,by decide⟩) 131 (⟨17171269,26214400,by decide,by decide⟩ : ℚ) (⟨57953683,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6772_0_0v (by simp) n6772_0_0t8
private theorem n6772_0_0j9 : SpanFeatureComponent (atomOwner ⟨6772,by decide⟩) 131 (⟨17171269,26214400,by decide,by decide⟩ : ℚ) (⟨57953683,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6772_0_0v (by simp) n6772_0_0t9
private theorem n6772_0_0j4 : SpanFeatureComponent (atomOwner ⟨6772,by decide⟩) 131 (⟨17171269,26214400,by decide,by decide⟩ : ℚ) (⟨57953683,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6772_valid endpointValue6773_valid endpointPass6772_4
private theorem n6772_0_0j10 : SpanFeatureComponent (atomOwner ⟨6772,by decide⟩) 131 (⟨17171269,26214400,by decide,by decide⟩ : ℚ) (⟨57953683,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6772_valid endpointValue6773_valid endpointPass6772_10
theorem atomReplay6772 : Numerics.SpanFeatureBounds (atomOwner ⟨6772,by decide⟩) (atomSpan ⟨6772,by decide⟩) (atomLeft ⟨6772,by decide⟩) (atomRight ⟨6772,by decide⟩) := by
  have hs : atomSpan ⟨6772,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6772,by decide⟩ = (⟨17171269,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6772,by decide⟩ = (⟨57953683,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6772_0_0j0
  · exact n6772_0_0j1
  · exact n6772_0_0j2
  · exact n6772_0_0j3
  · exact n6772_0_0j4
  · exact n6772_0_0j5
  · exact n6772_0_0j6
  · exact n6772_0_0j7
  · exact n6772_0_0j8
  · exact n6772_0_0j9
  · exact n6772_0_0j10
private theorem n6773_0_0j0 : SpanFeatureComponent (atomOwner ⟨6773,by decide⟩) 131 (⟨57953683,88473600,by decide,by decide⟩ : ℚ) (⟨463635181,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6773_0_0v (by simp) n6773_0_0t0
private theorem n6773_0_0j1 : SpanFeatureComponent (atomOwner ⟨6773,by decide⟩) 131 (⟨57953683,88473600,by decide,by decide⟩ : ℚ) (⟨463635181,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6773_0_0v (by simp) n6773_0_0t1
private theorem n6773_0_0j2 : SpanFeatureComponent (atomOwner ⟨6773,by decide⟩) 131 (⟨57953683,88473600,by decide,by decide⟩ : ℚ) (⟨463635181,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6773_0_0v (by simp) n6773_0_0t2
private theorem n6773_0_0j3 : SpanFeatureComponent (atomOwner ⟨6773,by decide⟩) 131 (⟨57953683,88473600,by decide,by decide⟩ : ℚ) (⟨463635181,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6773_0_0v (by simp) n6773_0_0t3
private theorem n6773_0_0j5 : SpanFeatureComponent (atomOwner ⟨6773,by decide⟩) 131 (⟨57953683,88473600,by decide,by decide⟩ : ℚ) (⟨463635181,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6773_0_0v (by simp) n6773_0_0t5
private theorem n6773_0_0j6 : SpanFeatureComponent (atomOwner ⟨6773,by decide⟩) 131 (⟨57953683,88473600,by decide,by decide⟩ : ℚ) (⟨463635181,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6773_0_0v (fun _ => activeSpan131) n6773_0_0t6
private theorem n6773_0_0j7 : SpanFeatureComponent (atomOwner ⟨6773,by decide⟩) 131 (⟨57953683,88473600,by decide,by decide⟩ : ℚ) (⟨463635181,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6773_0_0v (by simp) n6773_0_0t7
private theorem n6773_0_0j8 : SpanFeatureComponent (atomOwner ⟨6773,by decide⟩) 131 (⟨57953683,88473600,by decide,by decide⟩ : ℚ) (⟨463635181,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6773_0_0v (by simp) n6773_0_0t8
private theorem n6773_0_0j9 : SpanFeatureComponent (atomOwner ⟨6773,by decide⟩) 131 (⟨57953683,88473600,by decide,by decide⟩ : ℚ) (⟨463635181,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6773_0_0v (by simp) n6773_0_0t9
private theorem n6773_0_0j4 : SpanFeatureComponent (atomOwner ⟨6773,by decide⟩) 131 (⟨57953683,88473600,by decide,by decide⟩ : ℚ) (⟨463635181,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6773_valid endpointValue6774_valid endpointPass6773_4
private theorem n6773_0_0j10 : SpanFeatureComponent (atomOwner ⟨6773,by decide⟩) 131 (⟨57953683,88473600,by decide,by decide⟩ : ℚ) (⟨463635181,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6773_valid endpointValue6774_valid endpointPass6773_10
theorem atomReplay6773 : Numerics.SpanFeatureBounds (atomOwner ⟨6773,by decide⟩) (atomSpan ⟨6773,by decide⟩) (atomLeft ⟨6773,by decide⟩) (atomRight ⟨6773,by decide⟩) := by
  have hs : atomSpan ⟨6773,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6773,by decide⟩ = (⟨57953683,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6773,by decide⟩ = (⟨463635181,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6773_0_0j0
  · exact n6773_0_0j1
  · exact n6773_0_0j2
  · exact n6773_0_0j3
  · exact n6773_0_0j4
  · exact n6773_0_0j5
  · exact n6773_0_0j6
  · exact n6773_0_0j7
  · exact n6773_0_0j8
  · exact n6773_0_0j9
  · exact n6773_0_0j10
private theorem n6774_0_0j0 : SpanFeatureComponent (atomOwner ⟨6774,by decide⟩) 131 (⟨463635181,707788800,by decide,by decide⟩ : ℚ) (⟨268311,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6774_0_0v (by simp) n6774_0_0t0
private theorem n6774_0_0j1 : SpanFeatureComponent (atomOwner ⟨6774,by decide⟩) 131 (⟨463635181,707788800,by decide,by decide⟩ : ℚ) (⟨268311,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6774_0_0v (by simp) n6774_0_0t1
private theorem n6774_0_0j2 : SpanFeatureComponent (atomOwner ⟨6774,by decide⟩) 131 (⟨463635181,707788800,by decide,by decide⟩ : ℚ) (⟨268311,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6774_0_0v (by simp) n6774_0_0t2
private theorem n6774_0_0j3 : SpanFeatureComponent (atomOwner ⟨6774,by decide⟩) 131 (⟨463635181,707788800,by decide,by decide⟩ : ℚ) (⟨268311,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6774_0_0v (by simp) n6774_0_0t3
private theorem n6774_0_0j5 : SpanFeatureComponent (atomOwner ⟨6774,by decide⟩) 131 (⟨463635181,707788800,by decide,by decide⟩ : ℚ) (⟨268311,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6774_0_0v (by simp) n6774_0_0t5
private theorem n6774_0_0j6 : SpanFeatureComponent (atomOwner ⟨6774,by decide⟩) 131 (⟨463635181,707788800,by decide,by decide⟩ : ℚ) (⟨268311,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6774_0_0v (fun _ => activeSpan131) n6774_0_0t6
private theorem n6774_0_0j7 : SpanFeatureComponent (atomOwner ⟨6774,by decide⟩) 131 (⟨463635181,707788800,by decide,by decide⟩ : ℚ) (⟨268311,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6774_0_0v (by simp) n6774_0_0t7
private theorem n6774_0_0j8 : SpanFeatureComponent (atomOwner ⟨6774,by decide⟩) 131 (⟨463635181,707788800,by decide,by decide⟩ : ℚ) (⟨268311,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6774_0_0v (by simp) n6774_0_0t8
private theorem n6774_0_0j9 : SpanFeatureComponent (atomOwner ⟨6774,by decide⟩) 131 (⟨463635181,707788800,by decide,by decide⟩ : ℚ) (⟨268311,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6774_0_0v (by simp) n6774_0_0t9
private theorem n6774_0_0j4 : SpanFeatureComponent (atomOwner ⟨6774,by decide⟩) 131 (⟨463635181,707788800,by decide,by decide⟩ : ℚ) (⟨268311,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6774_valid endpointValue6775_valid endpointPass6774_4
private theorem n6774_0_0j10 : SpanFeatureComponent (atomOwner ⟨6774,by decide⟩) 131 (⟨463635181,707788800,by decide,by decide⟩ : ℚ) (⟨268311,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6774_valid endpointValue6775_valid endpointPass6774_10
theorem atomReplay6774 : Numerics.SpanFeatureBounds (atomOwner ⟨6774,by decide⟩) (atomSpan ⟨6774,by decide⟩) (atomLeft ⟨6774,by decide⟩) (atomRight ⟨6774,by decide⟩) := by
  have hs : atomSpan ⟨6774,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6774,by decide⟩ = (⟨463635181,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6774,by decide⟩ = (⟨268311,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6774_0_0j0
  · exact n6774_0_0j1
  · exact n6774_0_0j2
  · exact n6774_0_0j3
  · exact n6774_0_0j4
  · exact n6774_0_0j5
  · exact n6774_0_0j6
  · exact n6774_0_0j7
  · exact n6774_0_0j8
  · exact n6774_0_0j9
  · exact n6774_0_0j10
private theorem n6775_0_0j0 : SpanFeatureComponent (atomOwner ⟨6775,by decide⟩) 131 (⟨268311,409600,by decide,by decide⟩ : ℚ) (⟨463648139,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6775_0_0v (by simp) n6775_0_0t0
private theorem n6775_0_0j1 : SpanFeatureComponent (atomOwner ⟨6775,by decide⟩) 131 (⟨268311,409600,by decide,by decide⟩ : ℚ) (⟨463648139,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6775_0_0v (by simp) n6775_0_0t1
private theorem n6775_0_0j2 : SpanFeatureComponent (atomOwner ⟨6775,by decide⟩) 131 (⟨268311,409600,by decide,by decide⟩ : ℚ) (⟨463648139,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6775_0_0v (by simp) n6775_0_0t2
private theorem n6775_0_0j3 : SpanFeatureComponent (atomOwner ⟨6775,by decide⟩) 131 (⟨268311,409600,by decide,by decide⟩ : ℚ) (⟨463648139,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6775_0_0v (by simp) n6775_0_0t3
private theorem n6775_0_0j5 : SpanFeatureComponent (atomOwner ⟨6775,by decide⟩) 131 (⟨268311,409600,by decide,by decide⟩ : ℚ) (⟨463648139,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6775_0_0v (by simp) n6775_0_0t5
private theorem n6775_0_0j6 : SpanFeatureComponent (atomOwner ⟨6775,by decide⟩) 131 (⟨268311,409600,by decide,by decide⟩ : ℚ) (⟨463648139,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6775_0_0v (fun _ => activeSpan131) n6775_0_0t6
private theorem n6775_0_0j7 : SpanFeatureComponent (atomOwner ⟨6775,by decide⟩) 131 (⟨268311,409600,by decide,by decide⟩ : ℚ) (⟨463648139,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6775_0_0v (by simp) n6775_0_0t7
private theorem n6775_0_0j8 : SpanFeatureComponent (atomOwner ⟨6775,by decide⟩) 131 (⟨268311,409600,by decide,by decide⟩ : ℚ) (⟨463648139,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6775_0_0v (by simp) n6775_0_0t8
private theorem n6775_0_0j9 : SpanFeatureComponent (atomOwner ⟨6775,by decide⟩) 131 (⟨268311,409600,by decide,by decide⟩ : ℚ) (⟨463648139,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6775_0_0v (by simp) n6775_0_0t9
private theorem n6775_0_0j4 : SpanFeatureComponent (atomOwner ⟨6775,by decide⟩) 131 (⟨268311,409600,by decide,by decide⟩ : ℚ) (⟨463648139,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6775_valid endpointValue6776_valid endpointPass6775_4
private theorem n6775_0_0j10 : SpanFeatureComponent (atomOwner ⟨6775,by decide⟩) 131 (⟨268311,409600,by decide,by decide⟩ : ℚ) (⟨463648139,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6775_valid endpointValue6776_valid endpointPass6775_10
theorem atomReplay6775 : Numerics.SpanFeatureBounds (atomOwner ⟨6775,by decide⟩) (atomSpan ⟨6775,by decide⟩) (atomLeft ⟨6775,by decide⟩) (atomRight ⟨6775,by decide⟩) := by
  have hs : atomSpan ⟨6775,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6775,by decide⟩ = (⟨268311,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6775,by decide⟩ = (⟨463648139,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6775_0_0j0
  · exact n6775_0_0j1
  · exact n6775_0_0j2
  · exact n6775_0_0j3
  · exact n6775_0_0j4
  · exact n6775_0_0j5
  · exact n6775_0_0j6
  · exact n6775_0_0j7
  · exact n6775_0_0j8
  · exact n6775_0_0j9
  · exact n6775_0_0j10
private theorem n6776_0_0j0 : SpanFeatureComponent (atomOwner ⟨6776,by decide⟩) 131 (⟨463648139,707788800,by decide,by decide⟩ : ℚ) (⟨137378279,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6776_0_0v (by simp) n6776_0_0t0
private theorem n6776_0_0j1 : SpanFeatureComponent (atomOwner ⟨6776,by decide⟩) 131 (⟨463648139,707788800,by decide,by decide⟩ : ℚ) (⟨137378279,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6776_0_0v (by simp) n6776_0_0t1
private theorem n6776_0_0j2 : SpanFeatureComponent (atomOwner ⟨6776,by decide⟩) 131 (⟨463648139,707788800,by decide,by decide⟩ : ℚ) (⟨137378279,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6776_0_0v (by simp) n6776_0_0t2
private theorem n6776_0_0j3 : SpanFeatureComponent (atomOwner ⟨6776,by decide⟩) 131 (⟨463648139,707788800,by decide,by decide⟩ : ℚ) (⟨137378279,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6776_0_0v (by simp) n6776_0_0t3
private theorem n6776_0_0j5 : SpanFeatureComponent (atomOwner ⟨6776,by decide⟩) 131 (⟨463648139,707788800,by decide,by decide⟩ : ℚ) (⟨137378279,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6776_0_0v (by simp) n6776_0_0t5
private theorem n6776_0_0j6 : SpanFeatureComponent (atomOwner ⟨6776,by decide⟩) 131 (⟨463648139,707788800,by decide,by decide⟩ : ℚ) (⟨137378279,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6776_0_0v (fun _ => activeSpan131) n6776_0_0t6
private theorem n6776_0_0j7 : SpanFeatureComponent (atomOwner ⟨6776,by decide⟩) 131 (⟨463648139,707788800,by decide,by decide⟩ : ℚ) (⟨137378279,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6776_0_0v (by simp) n6776_0_0t7
private theorem n6776_0_0j8 : SpanFeatureComponent (atomOwner ⟨6776,by decide⟩) 131 (⟨463648139,707788800,by decide,by decide⟩ : ℚ) (⟨137378279,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6776_0_0v (by simp) n6776_0_0t8
private theorem n6776_0_0j9 : SpanFeatureComponent (atomOwner ⟨6776,by decide⟩) 131 (⟨463648139,707788800,by decide,by decide⟩ : ℚ) (⟨137378279,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6776_0_0v (by simp) n6776_0_0t9
private theorem n6776_0_0j4 : SpanFeatureComponent (atomOwner ⟨6776,by decide⟩) 131 (⟨463648139,707788800,by decide,by decide⟩ : ℚ) (⟨137378279,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6776_valid endpointValue6777_valid endpointPass6776_4
private theorem n6776_0_0j10 : SpanFeatureComponent (atomOwner ⟨6776,by decide⟩) 131 (⟨463648139,707788800,by decide,by decide⟩ : ℚ) (⟨137378279,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6776_valid endpointValue6777_valid endpointPass6776_10
theorem atomReplay6776 : Numerics.SpanFeatureBounds (atomOwner ⟨6776,by decide⟩) (atomSpan ⟨6776,by decide⟩) (atomLeft ⟨6776,by decide⟩) (atomRight ⟨6776,by decide⟩) := by
  have hs : atomSpan ⟨6776,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6776,by decide⟩ = (⟨463648139,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6776,by decide⟩ = (⟨137378279,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6776_0_0j0
  · exact n6776_0_0j1
  · exact n6776_0_0j2
  · exact n6776_0_0j3
  · exact n6776_0_0j4
  · exact n6776_0_0j5
  · exact n6776_0_0j6
  · exact n6776_0_0j7
  · exact n6776_0_0j8
  · exact n6776_0_0j9
  · exact n6776_0_0j10
private theorem n6777_0_0j0 : SpanFeatureComponent (atomOwner ⟨6777,by decide⟩) 131 (⟨137378279,209715200,by decide,by decide⟩ : ℚ) (⟨57956921,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6777_0_0v (by simp) n6777_0_0t0
private theorem n6777_0_0j1 : SpanFeatureComponent (atomOwner ⟨6777,by decide⟩) 131 (⟨137378279,209715200,by decide,by decide⟩ : ℚ) (⟨57956921,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6777_0_0v (by simp) n6777_0_0t1
private theorem n6777_0_0j2 : SpanFeatureComponent (atomOwner ⟨6777,by decide⟩) 131 (⟨137378279,209715200,by decide,by decide⟩ : ℚ) (⟨57956921,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6777_0_0v (by simp) n6777_0_0t2
private theorem n6777_0_0j3 : SpanFeatureComponent (atomOwner ⟨6777,by decide⟩) 131 (⟨137378279,209715200,by decide,by decide⟩ : ℚ) (⟨57956921,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6777_0_0v (by simp) n6777_0_0t3
private theorem n6777_0_0j5 : SpanFeatureComponent (atomOwner ⟨6777,by decide⟩) 131 (⟨137378279,209715200,by decide,by decide⟩ : ℚ) (⟨57956921,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6777_0_0v (by simp) n6777_0_0t5
private theorem n6777_0_0j6 : SpanFeatureComponent (atomOwner ⟨6777,by decide⟩) 131 (⟨137378279,209715200,by decide,by decide⟩ : ℚ) (⟨57956921,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6777_0_0v (fun _ => activeSpan131) n6777_0_0t6
private theorem n6777_0_0j7 : SpanFeatureComponent (atomOwner ⟨6777,by decide⟩) 131 (⟨137378279,209715200,by decide,by decide⟩ : ℚ) (⟨57956921,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6777_0_0v (by simp) n6777_0_0t7
private theorem n6777_0_0j8 : SpanFeatureComponent (atomOwner ⟨6777,by decide⟩) 131 (⟨137378279,209715200,by decide,by decide⟩ : ℚ) (⟨57956921,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6777_0_0v (by simp) n6777_0_0t8
private theorem n6777_0_0j9 : SpanFeatureComponent (atomOwner ⟨6777,by decide⟩) 131 (⟨137378279,209715200,by decide,by decide⟩ : ℚ) (⟨57956921,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6777_0_0v (by simp) n6777_0_0t9
private theorem n6777_0_0j4 : SpanFeatureComponent (atomOwner ⟨6777,by decide⟩) 131 (⟨137378279,209715200,by decide,by decide⟩ : ℚ) (⟨57956921,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6777_valid endpointValue6778_valid endpointPass6777_4
private theorem n6777_0_0j10 : SpanFeatureComponent (atomOwner ⟨6777,by decide⟩) 131 (⟨137378279,209715200,by decide,by decide⟩ : ℚ) (⟨57956921,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6777_valid endpointValue6778_valid endpointPass6777_10
theorem atomReplay6777 : Numerics.SpanFeatureBounds (atomOwner ⟨6777,by decide⟩) (atomSpan ⟨6777,by decide⟩) (atomLeft ⟨6777,by decide⟩) (atomRight ⟨6777,by decide⟩) := by
  have hs : atomSpan ⟨6777,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6777,by decide⟩ = (⟨137378279,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6777,by decide⟩ = (⟨57956921,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6777_0_0j0
  · exact n6777_0_0j1
  · exact n6777_0_0j2
  · exact n6777_0_0j3
  · exact n6777_0_0j4
  · exact n6777_0_0j5
  · exact n6777_0_0j6
  · exact n6777_0_0j7
  · exact n6777_0_0j8
  · exact n6777_0_0j9
  · exact n6777_0_0j10
private theorem n6778_0_0j0 : SpanFeatureComponent (atomOwner ⟨6778,by decide⟩) 131 (⟨57956921,88473600,by decide,by decide⟩ : ℚ) (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6778_0_0v (by simp) n6778_0_0t0
private theorem n6778_0_0j1 : SpanFeatureComponent (atomOwner ⟨6778,by decide⟩) 131 (⟨57956921,88473600,by decide,by decide⟩ : ℚ) (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6778_0_0v (by simp) n6778_0_0t1
private theorem n6778_0_0j2 : SpanFeatureComponent (atomOwner ⟨6778,by decide⟩) 131 (⟨57956921,88473600,by decide,by decide⟩ : ℚ) (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6778_0_0v (by simp) n6778_0_0t2
private theorem n6778_0_0j3 : SpanFeatureComponent (atomOwner ⟨6778,by decide⟩) 131 (⟨57956921,88473600,by decide,by decide⟩ : ℚ) (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6778_0_0v (by simp) n6778_0_0t3
private theorem n6778_0_0j5 : SpanFeatureComponent (atomOwner ⟨6778,by decide⟩) 131 (⟨57956921,88473600,by decide,by decide⟩ : ℚ) (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6778_0_0v (by simp) n6778_0_0t5
private theorem n6778_0_0j6 : SpanFeatureComponent (atomOwner ⟨6778,by decide⟩) 131 (⟨57956921,88473600,by decide,by decide⟩ : ℚ) (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6778_0_0v (fun _ => activeSpan131) n6778_0_0t6
private theorem n6778_0_0j7 : SpanFeatureComponent (atomOwner ⟨6778,by decide⟩) 131 (⟨57956921,88473600,by decide,by decide⟩ : ℚ) (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6778_0_0v (by simp) n6778_0_0t7
private theorem n6778_0_0j8 : SpanFeatureComponent (atomOwner ⟨6778,by decide⟩) 131 (⟨57956921,88473600,by decide,by decide⟩ : ℚ) (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6778_0_0v (by simp) n6778_0_0t8
private theorem n6778_0_0j9 : SpanFeatureComponent (atomOwner ⟨6778,by decide⟩) 131 (⟨57956921,88473600,by decide,by decide⟩ : ℚ) (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6778_0_0v (by simp) n6778_0_0t9
private theorem n6778_0_0j4 : SpanFeatureComponent (atomOwner ⟨6778,by decide⟩) 131 (⟨57956921,88473600,by decide,by decide⟩ : ℚ) (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6778_valid endpointValue6779_valid endpointPass6778_4
private theorem n6778_0_0j10 : SpanFeatureComponent (atomOwner ⟨6778,by decide⟩) 131 (⟨57956921,88473600,by decide,by decide⟩ : ℚ) (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6778_valid endpointValue6779_valid endpointPass6778_10
theorem atomReplay6778 : Numerics.SpanFeatureBounds (atomOwner ⟨6778,by decide⟩) (atomSpan ⟨6778,by decide⟩) (atomLeft ⟨6778,by decide⟩) (atomRight ⟨6778,by decide⟩) := by
  have hs : atomSpan ⟨6778,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6778,by decide⟩ = (⟨57956921,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6778,by decide⟩ = (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6778_0_0j0
  · exact n6778_0_0j1
  · exact n6778_0_0j2
  · exact n6778_0_0j3
  · exact n6778_0_0j4
  · exact n6778_0_0j5
  · exact n6778_0_0j6
  · exact n6778_0_0j7
  · exact n6778_0_0j8
  · exact n6778_0_0j9
  · exact n6778_0_0j10
private theorem n6779_0_0j0 : SpanFeatureComponent (atomOwner ⟨6779,by decide⟩) 131 (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) (⟨17172707,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6779_0_0v (by simp) n6779_0_0t0
private theorem n6779_0_0j1 : SpanFeatureComponent (atomOwner ⟨6779,by decide⟩) 131 (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) (⟨17172707,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6779_0_0v (by simp) n6779_0_0t1
private theorem n6779_0_0j2 : SpanFeatureComponent (atomOwner ⟨6779,by decide⟩) 131 (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) (⟨17172707,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6779_0_0v (by simp) n6779_0_0t2
private theorem n6779_0_0j3 : SpanFeatureComponent (atomOwner ⟨6779,by decide⟩) 131 (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) (⟨17172707,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6779_0_0v (by simp) n6779_0_0t3
private theorem n6779_0_0j5 : SpanFeatureComponent (atomOwner ⟨6779,by decide⟩) 131 (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) (⟨17172707,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6779_0_0v (by simp) n6779_0_0t5
private theorem n6779_0_0j6 : SpanFeatureComponent (atomOwner ⟨6779,by decide⟩) 131 (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) (⟨17172707,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6779_0_0v (fun _ => activeSpan131) n6779_0_0t6
private theorem n6779_0_0j7 : SpanFeatureComponent (atomOwner ⟨6779,by decide⟩) 131 (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) (⟨17172707,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6779_0_0v (by simp) n6779_0_0t7
private theorem n6779_0_0j8 : SpanFeatureComponent (atomOwner ⟨6779,by decide⟩) 131 (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) (⟨17172707,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6779_0_0v (by simp) n6779_0_0t8
private theorem n6779_0_0j9 : SpanFeatureComponent (atomOwner ⟨6779,by decide⟩) 131 (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) (⟨17172707,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6779_0_0v (by simp) n6779_0_0t9
private theorem n6779_0_0j4 : SpanFeatureComponent (atomOwner ⟨6779,by decide⟩) 131 (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) (⟨17172707,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6779_valid endpointValue6780_valid endpointPass6779_4
private theorem n6779_0_0j10 : SpanFeatureComponent (atomOwner ⟨6779,by decide⟩) 131 (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) (⟨17172707,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6779_valid endpointValue6780_valid endpointPass6779_10
theorem atomReplay6779 : Numerics.SpanFeatureBounds (atomOwner ⟨6779,by decide⟩) (atomSpan ⟨6779,by decide⟩) (atomLeft ⟨6779,by decide⟩) (atomRight ⟨6779,by decide⟩) := by
  have hs : atomSpan ⟨6779,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6779,by decide⟩ = (⟨3709273339,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6779,by decide⟩ = (⟨17172707,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6779_0_0j0
  · exact n6779_0_0j1
  · exact n6779_0_0j2
  · exact n6779_0_0j3
  · exact n6779_0_0j4
  · exact n6779_0_0j5
  · exact n6779_0_0j6
  · exact n6779_0_0j7
  · exact n6779_0_0j8
  · exact n6779_0_0j9
  · exact n6779_0_0j10
private theorem n6780_0_0j0 : SpanFeatureComponent (atomOwner ⟨6780,by decide⟩) 131 (⟨17172707,26214400,by decide,by decide⟩ : ℚ) (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6780_0_0v (by simp) n6780_0_0t0
private theorem n6780_0_0j1 : SpanFeatureComponent (atomOwner ⟨6780,by decide⟩) 131 (⟨17172707,26214400,by decide,by decide⟩ : ℚ) (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6780_0_0v (by simp) n6780_0_0t1
private theorem n6780_0_0j2 : SpanFeatureComponent (atomOwner ⟨6780,by decide⟩) 131 (⟨17172707,26214400,by decide,by decide⟩ : ℚ) (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6780_0_0v (by simp) n6780_0_0t2
private theorem n6780_0_0j3 : SpanFeatureComponent (atomOwner ⟨6780,by decide⟩) 131 (⟨17172707,26214400,by decide,by decide⟩ : ℚ) (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6780_0_0v (by simp) n6780_0_0t3
private theorem n6780_0_0j5 : SpanFeatureComponent (atomOwner ⟨6780,by decide⟩) 131 (⟨17172707,26214400,by decide,by decide⟩ : ℚ) (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6780_0_0v (by simp) n6780_0_0t5
private theorem n6780_0_0j6 : SpanFeatureComponent (atomOwner ⟨6780,by decide⟩) 131 (⟨17172707,26214400,by decide,by decide⟩ : ℚ) (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6780_0_0v (fun _ => activeSpan131) n6780_0_0t6
private theorem n6780_0_0j7 : SpanFeatureComponent (atomOwner ⟨6780,by decide⟩) 131 (⟨17172707,26214400,by decide,by decide⟩ : ℚ) (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6780_0_0v (by simp) n6780_0_0t7
private theorem n6780_0_0j8 : SpanFeatureComponent (atomOwner ⟨6780,by decide⟩) 131 (⟨17172707,26214400,by decide,by decide⟩ : ℚ) (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6780_0_0v (by simp) n6780_0_0t8
private theorem n6780_0_0j9 : SpanFeatureComponent (atomOwner ⟨6780,by decide⟩) 131 (⟨17172707,26214400,by decide,by decide⟩ : ℚ) (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6780_0_0v (by simp) n6780_0_0t9
private theorem n6780_0_0j4 : SpanFeatureComponent (atomOwner ⟨6780,by decide⟩) 131 (⟨17172707,26214400,by decide,by decide⟩ : ℚ) (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6780_valid endpointValue6781_valid endpointPass6780_4
private theorem n6780_0_0j10 : SpanFeatureComponent (atomOwner ⟨6780,by decide⟩) 131 (⟨17172707,26214400,by decide,by decide⟩ : ℚ) (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6780_valid endpointValue6781_valid endpointPass6780_10
theorem atomReplay6780 : Numerics.SpanFeatureBounds (atomOwner ⟨6780,by decide⟩) (atomSpan ⟨6780,by decide⟩) (atomLeft ⟨6780,by decide⟩) (atomRight ⟨6780,by decide⟩) := by
  have hs : atomSpan ⟨6780,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6780,by decide⟩ = (⟨17172707,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6780,by decide⟩ = (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6780_0_0j0
  · exact n6780_0_0j1
  · exact n6780_0_0j2
  · exact n6780_0_0j3
  · exact n6780_0_0j4
  · exact n6780_0_0j5
  · exact n6780_0_0j6
  · exact n6780_0_0j7
  · exact n6780_0_0j8
  · exact n6780_0_0j9
  · exact n6780_0_0j10
private theorem n6781_0_0j0 : SpanFeatureComponent (atomOwner ⟨6781,by decide⟩) 131 (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) (⟨113201,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6781_0_0v (by simp) n6781_0_0t0
private theorem n6781_0_0j1 : SpanFeatureComponent (atomOwner ⟨6781,by decide⟩) 131 (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) (⟨113201,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6781_0_0v (by simp) n6781_0_0t1
private theorem n6781_0_0j2 : SpanFeatureComponent (atomOwner ⟨6781,by decide⟩) 131 (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) (⟨113201,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6781_0_0v (by simp) n6781_0_0t2
private theorem n6781_0_0j3 : SpanFeatureComponent (atomOwner ⟨6781,by decide⟩) 131 (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) (⟨113201,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6781_0_0v (by simp) n6781_0_0t3
private theorem n6781_0_0j5 : SpanFeatureComponent (atomOwner ⟨6781,by decide⟩) 131 (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) (⟨113201,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6781_0_0v (by simp) n6781_0_0t5
private theorem n6781_0_0j6 : SpanFeatureComponent (atomOwner ⟨6781,by decide⟩) 131 (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) (⟨113201,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6781_0_0v (fun _ => activeSpan131) n6781_0_0t6
private theorem n6781_0_0j7 : SpanFeatureComponent (atomOwner ⟨6781,by decide⟩) 131 (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) (⟨113201,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6781_0_0v (by simp) n6781_0_0t7
private theorem n6781_0_0j8 : SpanFeatureComponent (atomOwner ⟨6781,by decide⟩) 131 (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) (⟨113201,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6781_0_0v (by simp) n6781_0_0t8
private theorem n6781_0_0j9 : SpanFeatureComponent (atomOwner ⟨6781,by decide⟩) 131 (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) (⟨113201,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6781_0_0v (by simp) n6781_0_0t9
private theorem n6781_0_0j4 : SpanFeatureComponent (atomOwner ⟨6781,by decide⟩) 131 (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) (⟨113201,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6781_valid endpointValue6782_valid endpointPass6781_4
private theorem n6781_0_0j10 : SpanFeatureComponent (atomOwner ⟨6781,by decide⟩) 131 (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) (⟨113201,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6781_valid endpointValue6782_valid endpointPass6781_10
theorem atomReplay6781 : Numerics.SpanFeatureBounds (atomOwner ⟨6781,by decide⟩) (atomSpan ⟨6781,by decide⟩) (atomLeft ⟨6781,by decide⟩) (atomRight ⟨6781,by decide⟩) := by
  have hs : atomSpan ⟨6781,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6781,by decide⟩ = (⟨3709337057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6781,by decide⟩ = (⟨113201,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6781_0_0j0
  · exact n6781_0_0j1
  · exact n6781_0_0j2
  · exact n6781_0_0j3
  · exact n6781_0_0j4
  · exact n6781_0_0j5
  · exact n6781_0_0j6
  · exact n6781_0_0j7
  · exact n6781_0_0j8
  · exact n6781_0_0j9
  · exact n6781_0_0j10
private theorem n6782_0_0j0 : SpanFeatureComponent (atomOwner ⟨6782,by decide⟩) 131 (⟨113201,172800,by decide,by decide⟩ : ℚ) (⟨137385357,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6782_0_0v (by simp) n6782_0_0t0
private theorem n6782_0_0j1 : SpanFeatureComponent (atomOwner ⟨6782,by decide⟩) 131 (⟨113201,172800,by decide,by decide⟩ : ℚ) (⟨137385357,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6782_0_0v (by simp) n6782_0_0t1
private theorem n6782_0_0j2 : SpanFeatureComponent (atomOwner ⟨6782,by decide⟩) 131 (⟨113201,172800,by decide,by decide⟩ : ℚ) (⟨137385357,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6782_0_0v (by simp) n6782_0_0t2
private theorem n6782_0_0j3 : SpanFeatureComponent (atomOwner ⟨6782,by decide⟩) 131 (⟨113201,172800,by decide,by decide⟩ : ℚ) (⟨137385357,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6782_0_0v (by simp) n6782_0_0t3
private theorem n6782_0_0j5 : SpanFeatureComponent (atomOwner ⟨6782,by decide⟩) 131 (⟨113201,172800,by decide,by decide⟩ : ℚ) (⟨137385357,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6782_0_0v (by simp) n6782_0_0t5
private theorem n6782_0_0j6 : SpanFeatureComponent (atomOwner ⟨6782,by decide⟩) 131 (⟨113201,172800,by decide,by decide⟩ : ℚ) (⟨137385357,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6782_0_0v (fun _ => activeSpan131) n6782_0_0t6
private theorem n6782_0_0j7 : SpanFeatureComponent (atomOwner ⟨6782,by decide⟩) 131 (⟨113201,172800,by decide,by decide⟩ : ℚ) (⟨137385357,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6782_0_0v (by simp) n6782_0_0t7
private theorem n6782_0_0j8 : SpanFeatureComponent (atomOwner ⟨6782,by decide⟩) 131 (⟨113201,172800,by decide,by decide⟩ : ℚ) (⟨137385357,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6782_0_0v (by simp) n6782_0_0t8
private theorem n6782_0_0j9 : SpanFeatureComponent (atomOwner ⟨6782,by decide⟩) 131 (⟨113201,172800,by decide,by decide⟩ : ℚ) (⟨137385357,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6782_0_0v (by simp) n6782_0_0t9
private theorem n6782_0_0j4 : SpanFeatureComponent (atomOwner ⟨6782,by decide⟩) 131 (⟨113201,172800,by decide,by decide⟩ : ℚ) (⟨137385357,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6782_valid endpointValue6783_valid endpointPass6782_4
private theorem n6782_0_0j10 : SpanFeatureComponent (atomOwner ⟨6782,by decide⟩) 131 (⟨113201,172800,by decide,by decide⟩ : ℚ) (⟨137385357,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6782_valid endpointValue6783_valid endpointPass6782_10
theorem atomReplay6782 : Numerics.SpanFeatureBounds (atomOwner ⟨6782,by decide⟩) (atomSpan ⟨6782,by decide⟩) (atomLeft ⟨6782,by decide⟩) (atomRight ⟨6782,by decide⟩) := by
  have hs : atomSpan ⟨6782,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6782,by decide⟩ = (⟨113201,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6782,by decide⟩ = (⟨137385357,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6782_0_0j0
  · exact n6782_0_0j1
  · exact n6782_0_0j2
  · exact n6782_0_0j3
  · exact n6782_0_0j4
  · exact n6782_0_0j5
  · exact n6782_0_0j6
  · exact n6782_0_0j7
  · exact n6782_0_0j8
  · exact n6782_0_0j9
  · exact n6782_0_0j10
private theorem n6783_0_0j0 : SpanFeatureComponent (atomOwner ⟨6783,by decide⟩) 131 (⟨137385357,209715200,by decide,by decide⟩ : ℚ) (⟨463679983,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6783_0_0v (by simp) n6783_0_0t0
private theorem n6783_0_0j1 : SpanFeatureComponent (atomOwner ⟨6783,by decide⟩) 131 (⟨137385357,209715200,by decide,by decide⟩ : ℚ) (⟨463679983,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6783_0_0v (by simp) n6783_0_0t1
private theorem n6783_0_0j2 : SpanFeatureComponent (atomOwner ⟨6783,by decide⟩) 131 (⟨137385357,209715200,by decide,by decide⟩ : ℚ) (⟨463679983,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6783_0_0v (by simp) n6783_0_0t2
private theorem n6783_0_0j3 : SpanFeatureComponent (atomOwner ⟨6783,by decide⟩) 131 (⟨137385357,209715200,by decide,by decide⟩ : ℚ) (⟨463679983,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6783_0_0v (by simp) n6783_0_0t3
private theorem n6783_0_0j5 : SpanFeatureComponent (atomOwner ⟨6783,by decide⟩) 131 (⟨137385357,209715200,by decide,by decide⟩ : ℚ) (⟨463679983,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6783_0_0v (by simp) n6783_0_0t5
private theorem n6783_0_0j6 : SpanFeatureComponent (atomOwner ⟨6783,by decide⟩) 131 (⟨137385357,209715200,by decide,by decide⟩ : ℚ) (⟨463679983,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6783_0_0v (fun _ => activeSpan131) n6783_0_0t6
private theorem n6783_0_0j7 : SpanFeatureComponent (atomOwner ⟨6783,by decide⟩) 131 (⟨137385357,209715200,by decide,by decide⟩ : ℚ) (⟨463679983,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6783_0_0v (by simp) n6783_0_0t7
private theorem n6783_0_0j8 : SpanFeatureComponent (atomOwner ⟨6783,by decide⟩) 131 (⟨137385357,209715200,by decide,by decide⟩ : ℚ) (⟨463679983,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6783_0_0v (by simp) n6783_0_0t8
private theorem n6783_0_0j9 : SpanFeatureComponent (atomOwner ⟨6783,by decide⟩) 131 (⟨137385357,209715200,by decide,by decide⟩ : ℚ) (⟨463679983,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6783_0_0v (by simp) n6783_0_0t9
private theorem n6783_0_0j4 : SpanFeatureComponent (atomOwner ⟨6783,by decide⟩) 131 (⟨137385357,209715200,by decide,by decide⟩ : ℚ) (⟨463679983,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6783_valid endpointValue6784_valid endpointPass6783_4
private theorem n6783_0_0j10 : SpanFeatureComponent (atomOwner ⟨6783,by decide⟩) 131 (⟨137385357,209715200,by decide,by decide⟩ : ℚ) (⟨463679983,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6783_valid endpointValue6784_valid endpointPass6783_10
theorem atomReplay6783 : Numerics.SpanFeatureBounds (atomOwner ⟨6783,by decide⟩) (atomSpan ⟨6783,by decide⟩) (atomLeft ⟨6783,by decide⟩) (atomRight ⟨6783,by decide⟩) := by
  have hs : atomSpan ⟨6783,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6783,by decide⟩ = (⟨137385357,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6783,by decide⟩ = (⟨463679983,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6783_0_0j0
  · exact n6783_0_0j1
  · exact n6783_0_0j2
  · exact n6783_0_0j3
  · exact n6783_0_0j4
  · exact n6783_0_0j5
  · exact n6783_0_0j6
  · exact n6783_0_0j7
  · exact n6783_0_0j8
  · exact n6783_0_0j9
  · exact n6783_0_0j10

theorem replayPart211 : CoversIndices AtomReplayed 6752 6784 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6752 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6752
  · intro h
    exact atomReplay6753
  · intro h
    exact atomReplay6754
  · intro h
    exact atomReplay6755
  · intro h
    exact atomReplay6756
  · intro h
    exact atomReplay6757
  · intro h
    exact atomReplay6758
  · intro h
    exact atomReplay6759
  · intro h
    exact atomReplay6760
  · intro h
    exact atomReplay6761
  · intro h
    exact atomReplay6762
  · intro h
    exact atomReplay6763
  · intro h
    exact atomReplay6764
  · intro h
    exact atomReplay6765
  · intro h
    exact atomReplay6766
  · intro h
    exact atomReplay6767
  · intro h
    exact atomReplay6768
  · intro h
    exact atomReplay6769
  · intro h
    exact atomReplay6770
  · intro h
    exact atomReplay6771
  · intro h
    exact atomReplay6772
  · intro h
    exact atomReplay6773
  · intro h
    exact atomReplay6774
  · intro h
    exact atomReplay6775
  · intro h
    exact atomReplay6776
  · intro h
    exact atomReplay6777
  · intro h
    exact atomReplay6778
  · intro h
    exact atomReplay6779
  · intro h
    exact atomReplay6780
  · intro h
    exact atomReplay6781
  · intro h
    exact atomReplay6782
  · intro h
    exact atomReplay6783
end Frankl.CertificateFeature
