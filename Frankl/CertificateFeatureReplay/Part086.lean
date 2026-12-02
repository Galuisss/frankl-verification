import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part086
import Frankl.CertificateFeatureReplay.Part084
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2752_0_0j0 : SpanFeatureComponent (atomOwner ⟨2752,by decide⟩) 124 (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) (⟨209156543,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2752_0_0v (by simp) n2752_0_0t0
private theorem n2752_0_0j1 : SpanFeatureComponent (atomOwner ⟨2752,by decide⟩) 124 (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) (⟨209156543,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2752_0_0v (by simp) n2752_0_0t1
private theorem n2752_0_0j2 : SpanFeatureComponent (atomOwner ⟨2752,by decide⟩) 124 (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) (⟨209156543,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2752_0_0v (by simp) n2752_0_0t2
private theorem n2752_0_0j3 : SpanFeatureComponent (atomOwner ⟨2752,by decide⟩) 124 (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) (⟨209156543,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2752_0_0v (by simp) n2752_0_0t3
private theorem n2752_0_0j5 : SpanFeatureComponent (atomOwner ⟨2752,by decide⟩) 124 (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) (⟨209156543,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2752_0_0v (by simp) n2752_0_0t5
private theorem n2752_0_0j6 : SpanFeatureComponent (atomOwner ⟨2752,by decide⟩) 124 (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) (⟨209156543,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2752_0_0v (fun _ => activeSpan124) n2752_0_0t6
private theorem n2752_0_0j7 : SpanFeatureComponent (atomOwner ⟨2752,by decide⟩) 124 (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) (⟨209156543,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2752_0_0v (by simp) n2752_0_0t7
private theorem n2752_0_0j8 : SpanFeatureComponent (atomOwner ⟨2752,by decide⟩) 124 (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) (⟨209156543,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2752_0_0v (by simp) n2752_0_0t8
private theorem n2752_0_0j9 : SpanFeatureComponent (atomOwner ⟨2752,by decide⟩) 124 (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) (⟨209156543,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2752_0_0v (by simp) n2752_0_0t9
private theorem n2752_0_0j4 : SpanFeatureComponent (atomOwner ⟨2752,by decide⟩) 124 (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) (⟨209156543,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2752_valid endpointValue2753_valid endpointPass2752_4
private theorem n2752_0_0j10 : SpanFeatureComponent (atomOwner ⟨2752,by decide⟩) 124 (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) (⟨209156543,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2752_valid endpointValue2753_valid endpointPass2752_10
theorem atomReplay2752 : Numerics.SpanFeatureBounds (atomOwner ⟨2752,by decide⟩) (atomSpan ⟨2752,by decide⟩) (atomLeft ⟨2752,by decide⟩) (atomRight ⟨2752,by decide⟩) := by
  have hs : atomSpan ⟨2752,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2752,by decide⟩ = (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2752,by decide⟩ = (⟨209156543,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2752_0_0j0
  · exact n2752_0_0j1
  · exact n2752_0_0j2
  · exact n2752_0_0j3
  · exact n2752_0_0j4
  · exact n2752_0_0j5
  · exact n2752_0_0j6
  · exact n2752_0_0j7
  · exact n2752_0_0j8
  · exact n2752_0_0j9
  · exact n2752_0_0j10
private theorem n2753_0_0j0 : SpanFeatureComponent (atomOwner ⟨2753,by decide⟩) 124 (⟨209156543,335544320,by decide,by decide⟩ : ℚ) (⟨55149517,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2753_0_0v (by simp) n2753_0_0t0
private theorem n2753_0_0j1 : SpanFeatureComponent (atomOwner ⟨2753,by decide⟩) 124 (⟨209156543,335544320,by decide,by decide⟩ : ℚ) (⟨55149517,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2753_0_0v (by simp) n2753_0_0t1
private theorem n2753_0_0j2 : SpanFeatureComponent (atomOwner ⟨2753,by decide⟩) 124 (⟨209156543,335544320,by decide,by decide⟩ : ℚ) (⟨55149517,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2753_0_0v (by simp) n2753_0_0t2
private theorem n2753_0_0j3 : SpanFeatureComponent (atomOwner ⟨2753,by decide⟩) 124 (⟨209156543,335544320,by decide,by decide⟩ : ℚ) (⟨55149517,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2753_0_0v (by simp) n2753_0_0t3
private theorem n2753_0_0j5 : SpanFeatureComponent (atomOwner ⟨2753,by decide⟩) 124 (⟨209156543,335544320,by decide,by decide⟩ : ℚ) (⟨55149517,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2753_0_0v (by simp) n2753_0_0t5
private theorem n2753_0_0j6 : SpanFeatureComponent (atomOwner ⟨2753,by decide⟩) 124 (⟨209156543,335544320,by decide,by decide⟩ : ℚ) (⟨55149517,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2753_0_0v (fun _ => activeSpan124) n2753_0_0t6
private theorem n2753_0_0j7 : SpanFeatureComponent (atomOwner ⟨2753,by decide⟩) 124 (⟨209156543,335544320,by decide,by decide⟩ : ℚ) (⟨55149517,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2753_0_0v (by simp) n2753_0_0t7
private theorem n2753_0_0j8 : SpanFeatureComponent (atomOwner ⟨2753,by decide⟩) 124 (⟨209156543,335544320,by decide,by decide⟩ : ℚ) (⟨55149517,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2753_0_0v (by simp) n2753_0_0t8
private theorem n2753_0_0j9 : SpanFeatureComponent (atomOwner ⟨2753,by decide⟩) 124 (⟨209156543,335544320,by decide,by decide⟩ : ℚ) (⟨55149517,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2753_0_0v (by simp) n2753_0_0t9
private theorem n2753_0_0j4 : SpanFeatureComponent (atomOwner ⟨2753,by decide⟩) 124 (⟨209156543,335544320,by decide,by decide⟩ : ℚ) (⟨55149517,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2753_valid endpointValue2754_valid endpointPass2753_4
private theorem n2753_0_0j10 : SpanFeatureComponent (atomOwner ⟨2753,by decide⟩) 124 (⟨209156543,335544320,by decide,by decide⟩ : ℚ) (⟨55149517,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2753_valid endpointValue2754_valid endpointPass2753_10
theorem atomReplay2753 : Numerics.SpanFeatureBounds (atomOwner ⟨2753,by decide⟩) (atomSpan ⟨2753,by decide⟩) (atomLeft ⟨2753,by decide⟩) (atomRight ⟨2753,by decide⟩) := by
  have hs : atomSpan ⟨2753,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2753,by decide⟩ = (⟨209156543,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2753,by decide⟩ = (⟨55149517,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2753_0_0j0
  · exact n2753_0_0j1
  · exact n2753_0_0j2
  · exact n2753_0_0j3
  · exact n2753_0_0j4
  · exact n2753_0_0j5
  · exact n2753_0_0j6
  · exact n2753_0_0j7
  · exact n2753_0_0j8
  · exact n2753_0_0j9
  · exact n2753_0_0j10
private theorem n2754_0_0j0 : SpanFeatureComponent (atomOwner ⟨2754,by decide⟩) 124 (⟨55149517,88473600,by decide,by decide⟩ : ℚ) (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2754_0_0v (by simp) n2754_0_0t0
private theorem n2754_0_0j1 : SpanFeatureComponent (atomOwner ⟨2754,by decide⟩) 124 (⟨55149517,88473600,by decide,by decide⟩ : ℚ) (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2754_0_0v (by simp) n2754_0_0t1
private theorem n2754_0_0j2 : SpanFeatureComponent (atomOwner ⟨2754,by decide⟩) 124 (⟨55149517,88473600,by decide,by decide⟩ : ℚ) (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2754_0_0v (by simp) n2754_0_0t2
private theorem n2754_0_0j3 : SpanFeatureComponent (atomOwner ⟨2754,by decide⟩) 124 (⟨55149517,88473600,by decide,by decide⟩ : ℚ) (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2754_0_0v (by simp) n2754_0_0t3
private theorem n2754_0_0j5 : SpanFeatureComponent (atomOwner ⟨2754,by decide⟩) 124 (⟨55149517,88473600,by decide,by decide⟩ : ℚ) (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2754_0_0v (by simp) n2754_0_0t5
private theorem n2754_0_0j6 : SpanFeatureComponent (atomOwner ⟨2754,by decide⟩) 124 (⟨55149517,88473600,by decide,by decide⟩ : ℚ) (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2754_0_0v (fun _ => activeSpan124) n2754_0_0t6
private theorem n2754_0_0j7 : SpanFeatureComponent (atomOwner ⟨2754,by decide⟩) 124 (⟨55149517,88473600,by decide,by decide⟩ : ℚ) (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2754_0_0v (by simp) n2754_0_0t7
private theorem n2754_0_0j8 : SpanFeatureComponent (atomOwner ⟨2754,by decide⟩) 124 (⟨55149517,88473600,by decide,by decide⟩ : ℚ) (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2754_0_0v (by simp) n2754_0_0t8
private theorem n2754_0_0j9 : SpanFeatureComponent (atomOwner ⟨2754,by decide⟩) 124 (⟨55149517,88473600,by decide,by decide⟩ : ℚ) (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2754_0_0v (by simp) n2754_0_0t9
private theorem n2754_0_0j4 : SpanFeatureComponent (atomOwner ⟨2754,by decide⟩) 124 (⟨55149517,88473600,by decide,by decide⟩ : ℚ) (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2754_valid endpointValue2755_valid endpointPass2754_4
private theorem n2754_0_0j10 : SpanFeatureComponent (atomOwner ⟨2754,by decide⟩) 124 (⟨55149517,88473600,by decide,by decide⟩ : ℚ) (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2754_valid endpointValue2755_valid endpointPass2754_10
theorem atomReplay2754 : Numerics.SpanFeatureBounds (atomOwner ⟨2754,by decide⟩) (atomSpan ⟨2754,by decide⟩) (atomLeft ⟨2754,by decide⟩) (atomRight ⟨2754,by decide⟩) := by
  have hs : atomSpan ⟨2754,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2754,by decide⟩ = (⟨55149517,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2754,by decide⟩ = (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2754_0_0j0
  · exact n2754_0_0j1
  · exact n2754_0_0j2
  · exact n2754_0_0j3
  · exact n2754_0_0j4
  · exact n2754_0_0j5
  · exact n2754_0_0j6
  · exact n2754_0_0j7
  · exact n2754_0_0j8
  · exact n2754_0_0j9
  · exact n2754_0_0j10
private theorem n2755_0_0j0 : SpanFeatureComponent (atomOwner ⟨2755,by decide⟩) 124 (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) (⟨130728657,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2755_0_0v (by simp) n2755_0_0t0
private theorem n2755_0_0j1 : SpanFeatureComponent (atomOwner ⟨2755,by decide⟩) 124 (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) (⟨130728657,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2755_0_0v (by simp) n2755_0_0t1
private theorem n2755_0_0j2 : SpanFeatureComponent (atomOwner ⟨2755,by decide⟩) 124 (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) (⟨130728657,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2755_0_0v (by simp) n2755_0_0t2
private theorem n2755_0_0j3 : SpanFeatureComponent (atomOwner ⟨2755,by decide⟩) 124 (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) (⟨130728657,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2755_0_0v (by simp) n2755_0_0t3
private theorem n2755_0_0j5 : SpanFeatureComponent (atomOwner ⟨2755,by decide⟩) 124 (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) (⟨130728657,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2755_0_0v (by simp) n2755_0_0t5
private theorem n2755_0_0j6 : SpanFeatureComponent (atomOwner ⟨2755,by decide⟩) 124 (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) (⟨130728657,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2755_0_0v (fun _ => activeSpan124) n2755_0_0t6
private theorem n2755_0_0j7 : SpanFeatureComponent (atomOwner ⟨2755,by decide⟩) 124 (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) (⟨130728657,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2755_0_0v (by simp) n2755_0_0t7
private theorem n2755_0_0j8 : SpanFeatureComponent (atomOwner ⟨2755,by decide⟩) 124 (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) (⟨130728657,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2755_0_0v (by simp) n2755_0_0t8
private theorem n2755_0_0j9 : SpanFeatureComponent (atomOwner ⟨2755,by decide⟩) 124 (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) (⟨130728657,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2755_0_0v (by simp) n2755_0_0t9
private theorem n2755_0_0j4 : SpanFeatureComponent (atomOwner ⟨2755,by decide⟩) 124 (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) (⟨130728657,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2755_valid endpointValue2756_valid endpointPass2755_4
private theorem n2755_0_0j10 : SpanFeatureComponent (atomOwner ⟨2755,by decide⟩) 124 (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) (⟨130728657,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2755_valid endpointValue2756_valid endpointPass2755_10
theorem atomReplay2755 : Numerics.SpanFeatureBounds (atomOwner ⟨2755,by decide⟩) (atomSpan ⟨2755,by decide⟩) (atomLeft ⟨2755,by decide⟩) (atomRight ⟨2755,by decide⟩) := by
  have hs : atomSpan ⟨2755,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2755,by decide⟩ = (⟨1129478863,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2755,by decide⟩ = (⟨130728657,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2755_0_0j0
  · exact n2755_0_0j1
  · exact n2755_0_0j2
  · exact n2755_0_0j3
  · exact n2755_0_0j4
  · exact n2755_0_0j5
  · exact n2755_0_0j6
  · exact n2755_0_0j7
  · exact n2755_0_0j8
  · exact n2755_0_0j9
  · exact n2755_0_0j10
private theorem n2756_0_0j0 : SpanFeatureComponent (atomOwner ⟨2756,by decide⟩) 124 (⟨130728657,209715200,by decide,by decide⟩ : ℚ) (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2756_0_0v (by simp) n2756_0_0t0
private theorem n2756_0_0j1 : SpanFeatureComponent (atomOwner ⟨2756,by decide⟩) 124 (⟨130728657,209715200,by decide,by decide⟩ : ℚ) (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2756_0_0v (by simp) n2756_0_0t1
private theorem n2756_0_0j2 : SpanFeatureComponent (atomOwner ⟨2756,by decide⟩) 124 (⟨130728657,209715200,by decide,by decide⟩ : ℚ) (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2756_0_0v (by simp) n2756_0_0t2
private theorem n2756_0_0j3 : SpanFeatureComponent (atomOwner ⟨2756,by decide⟩) 124 (⟨130728657,209715200,by decide,by decide⟩ : ℚ) (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2756_0_0v (by simp) n2756_0_0t3
private theorem n2756_0_0j5 : SpanFeatureComponent (atomOwner ⟨2756,by decide⟩) 124 (⟨130728657,209715200,by decide,by decide⟩ : ℚ) (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2756_0_0v (by simp) n2756_0_0t5
private theorem n2756_0_0j6 : SpanFeatureComponent (atomOwner ⟨2756,by decide⟩) 124 (⟨130728657,209715200,by decide,by decide⟩ : ℚ) (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2756_0_0v (fun _ => activeSpan124) n2756_0_0t6
private theorem n2756_0_0j7 : SpanFeatureComponent (atomOwner ⟨2756,by decide⟩) 124 (⟨130728657,209715200,by decide,by decide⟩ : ℚ) (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2756_0_0v (by simp) n2756_0_0t7
private theorem n2756_0_0j8 : SpanFeatureComponent (atomOwner ⟨2756,by decide⟩) 124 (⟨130728657,209715200,by decide,by decide⟩ : ℚ) (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2756_0_0v (by simp) n2756_0_0t8
private theorem n2756_0_0j9 : SpanFeatureComponent (atomOwner ⟨2756,by decide⟩) 124 (⟨130728657,209715200,by decide,by decide⟩ : ℚ) (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2756_0_0v (by simp) n2756_0_0t9
private theorem n2756_0_0j4 : SpanFeatureComponent (atomOwner ⟨2756,by decide⟩) 124 (⟨130728657,209715200,by decide,by decide⟩ : ℚ) (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2756_valid endpointValue2757_valid endpointPass2756_4
private theorem n2756_0_0j10 : SpanFeatureComponent (atomOwner ⟨2756,by decide⟩) 124 (⟨130728657,209715200,by decide,by decide⟩ : ℚ) (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2756_valid endpointValue2757_valid endpointPass2756_10
theorem atomReplay2756 : Numerics.SpanFeatureBounds (atomOwner ⟨2756,by decide⟩) (atomSpan ⟨2756,by decide⟩) (atomLeft ⟨2756,by decide⟩) (atomRight ⟨2756,by decide⟩) := by
  have hs : atomSpan ⟨2756,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2756,by decide⟩ = (⟨130728657,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2756,by decide⟩ = (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2756_0_0j0
  · exact n2756_0_0j1
  · exact n2756_0_0j2
  · exact n2756_0_0j3
  · exact n2756_0_0j4
  · exact n2756_0_0j5
  · exact n2756_0_0j6
  · exact n2756_0_0j7
  · exact n2756_0_0j8
  · exact n2756_0_0j9
  · exact n2756_0_0j10
private theorem n2757_0_0j0 : SpanFeatureComponent (atomOwner ⟨2757,by decide⟩) 124 (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) (⟨88244453,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2757_0_0v (by simp) n2757_0_0t0
private theorem n2757_0_0j1 : SpanFeatureComponent (atomOwner ⟨2757,by decide⟩) 124 (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) (⟨88244453,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2757_0_0v (by simp) n2757_0_0t1
private theorem n2757_0_0j2 : SpanFeatureComponent (atomOwner ⟨2757,by decide⟩) 124 (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) (⟨88244453,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2757_0_0v (by simp) n2757_0_0t2
private theorem n2757_0_0j3 : SpanFeatureComponent (atomOwner ⟨2757,by decide⟩) 124 (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) (⟨88244453,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2757_0_0v (by simp) n2757_0_0t3
private theorem n2757_0_0j5 : SpanFeatureComponent (atomOwner ⟨2757,by decide⟩) 124 (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) (⟨88244453,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2757_0_0v (by simp) n2757_0_0t5
private theorem n2757_0_0j6 : SpanFeatureComponent (atomOwner ⟨2757,by decide⟩) 124 (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) (⟨88244453,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2757_0_0v (fun _ => activeSpan124) n2757_0_0t6
private theorem n2757_0_0j7 : SpanFeatureComponent (atomOwner ⟨2757,by decide⟩) 124 (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) (⟨88244453,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2757_0_0v (by simp) n2757_0_0t7
private theorem n2757_0_0j8 : SpanFeatureComponent (atomOwner ⟨2757,by decide⟩) 124 (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) (⟨88244453,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2757_0_0v (by simp) n2757_0_0t8
private theorem n2757_0_0j9 : SpanFeatureComponent (atomOwner ⟨2757,by decide⟩) 124 (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) (⟨88244453,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2757_0_0v (by simp) n2757_0_0t9
private theorem n2757_0_0j4 : SpanFeatureComponent (atomOwner ⟨2757,by decide⟩) 124 (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) (⟨88244453,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2757_valid endpointValue2758_valid endpointPass2757_4
private theorem n2757_0_0j10 : SpanFeatureComponent (atomOwner ⟨2757,by decide⟩) 124 (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) (⟨88244453,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2757_valid endpointValue2758_valid endpointPass2757_10
theorem atomReplay2757 : Numerics.SpanFeatureBounds (atomOwner ⟨2757,by decide⟩) (atomSpan ⟨2757,by decide⟩) (atomLeft ⟨2757,by decide⟩) (atomRight ⟨2757,by decide⟩) := by
  have hs : atomSpan ⟨2757,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2757,by decide⟩ = (⟨28237807709,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2757,by decide⟩ = (⟨88244453,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2757_0_0j0
  · exact n2757_0_0j1
  · exact n2757_0_0j2
  · exact n2757_0_0j3
  · exact n2757_0_0j4
  · exact n2757_0_0j5
  · exact n2757_0_0j6
  · exact n2757_0_0j7
  · exact n2757_0_0j8
  · exact n2757_0_0j9
  · exact n2757_0_0j10
private theorem n2758_0_0j0 : SpanFeatureComponent (atomOwner ⟨2758,by decide⟩) 124 (⟨88244453,141557760,by decide,by decide⟩ : ℚ) (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2758_0_0v (by simp) n2758_0_0t0
private theorem n2758_0_0j1 : SpanFeatureComponent (atomOwner ⟨2758,by decide⟩) 124 (⟨88244453,141557760,by decide,by decide⟩ : ℚ) (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2758_0_0v (by simp) n2758_0_0t1
private theorem n2758_0_0j2 : SpanFeatureComponent (atomOwner ⟨2758,by decide⟩) 124 (⟨88244453,141557760,by decide,by decide⟩ : ℚ) (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2758_0_0v (by simp) n2758_0_0t2
private theorem n2758_0_0j3 : SpanFeatureComponent (atomOwner ⟨2758,by decide⟩) 124 (⟨88244453,141557760,by decide,by decide⟩ : ℚ) (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2758_0_0v (by simp) n2758_0_0t3
private theorem n2758_0_0j5 : SpanFeatureComponent (atomOwner ⟨2758,by decide⟩) 124 (⟨88244453,141557760,by decide,by decide⟩ : ℚ) (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2758_0_0v (by simp) n2758_0_0t5
private theorem n2758_0_0j6 : SpanFeatureComponent (atomOwner ⟨2758,by decide⟩) 124 (⟨88244453,141557760,by decide,by decide⟩ : ℚ) (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2758_0_0v (fun _ => activeSpan124) n2758_0_0t6
private theorem n2758_0_0j7 : SpanFeatureComponent (atomOwner ⟨2758,by decide⟩) 124 (⟨88244453,141557760,by decide,by decide⟩ : ℚ) (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2758_0_0v (by simp) n2758_0_0t7
private theorem n2758_0_0j8 : SpanFeatureComponent (atomOwner ⟨2758,by decide⟩) 124 (⟨88244453,141557760,by decide,by decide⟩ : ℚ) (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2758_0_0v (by simp) n2758_0_0t8
private theorem n2758_0_0j9 : SpanFeatureComponent (atomOwner ⟨2758,by decide⟩) 124 (⟨88244453,141557760,by decide,by decide⟩ : ℚ) (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2758_0_0v (by simp) n2758_0_0t9
private theorem n2758_0_0j4 : SpanFeatureComponent (atomOwner ⟨2758,by decide⟩) 124 (⟨88244453,141557760,by decide,by decide⟩ : ℚ) (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2758_valid endpointValue2759_valid endpointPass2758_4
private theorem n2758_0_0j10 : SpanFeatureComponent (atomOwner ⟨2758,by decide⟩) 124 (⟨88244453,141557760,by decide,by decide⟩ : ℚ) (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2758_valid endpointValue2759_valid endpointPass2758_10
theorem atomReplay2758 : Numerics.SpanFeatureBounds (atomOwner ⟨2758,by decide⟩) (atomSpan ⟨2758,by decide⟩) (atomLeft ⟨2758,by decide⟩) (atomRight ⟨2758,by decide⟩) := by
  have hs : atomSpan ⟨2758,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2758,by decide⟩ = (⟨88244453,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2758,by decide⟩ = (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2758_0_0j0
  · exact n2758_0_0j1
  · exact n2758_0_0j2
  · exact n2758_0_0j3
  · exact n2758_0_0j4
  · exact n2758_0_0j5
  · exact n2758_0_0j6
  · exact n2758_0_0j7
  · exact n2758_0_0j8
  · exact n2758_0_0j9
  · exact n2758_0_0j10
private theorem n2759_0_0j0 : SpanFeatureComponent (atomOwner ⟨2759,by decide⟩) 124 (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) (⟨141195289,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2759_0_0v (by simp) n2759_0_0t0
private theorem n2759_0_0j1 : SpanFeatureComponent (atomOwner ⟨2759,by decide⟩) 124 (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) (⟨141195289,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2759_0_0v (by simp) n2759_0_0t1
private theorem n2759_0_0j2 : SpanFeatureComponent (atomOwner ⟨2759,by decide⟩) 124 (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) (⟨141195289,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2759_0_0v (by simp) n2759_0_0t2
private theorem n2759_0_0j3 : SpanFeatureComponent (atomOwner ⟨2759,by decide⟩) 124 (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) (⟨141195289,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2759_0_0v (by simp) n2759_0_0t3
private theorem n2759_0_0j5 : SpanFeatureComponent (atomOwner ⟨2759,by decide⟩) 124 (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) (⟨141195289,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2759_0_0v (by simp) n2759_0_0t5
private theorem n2759_0_0j6 : SpanFeatureComponent (atomOwner ⟨2759,by decide⟩) 124 (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) (⟨141195289,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2759_0_0v (fun _ => activeSpan124) n2759_0_0t6
private theorem n2759_0_0j7 : SpanFeatureComponent (atomOwner ⟨2759,by decide⟩) 124 (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) (⟨141195289,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2759_0_0v (by simp) n2759_0_0t7
private theorem n2759_0_0j8 : SpanFeatureComponent (atomOwner ⟨2759,by decide⟩) 124 (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) (⟨141195289,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2759_0_0v (by simp) n2759_0_0t8
private theorem n2759_0_0j9 : SpanFeatureComponent (atomOwner ⟨2759,by decide⟩) 124 (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) (⟨141195289,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2759_0_0v (by simp) n2759_0_0t9
private theorem n2759_0_0j4 : SpanFeatureComponent (atomOwner ⟨2759,by decide⟩) 124 (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) (⟨141195289,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2759_valid endpointValue2760_valid endpointPass2759_4
private theorem n2759_0_0j10 : SpanFeatureComponent (atomOwner ⟨2759,by decide⟩) 124 (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) (⟨141195289,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2759_valid endpointValue2760_valid endpointPass2759_10
theorem atomReplay2759 : Numerics.SpanFeatureBounds (atomOwner ⟨2759,by decide⟩) (atomSpan ⟨2759,by decide⟩) (atomLeft ⟨2759,by decide⟩) (atomRight ⟨2759,by decide⟩) := by
  have hs : atomSpan ⟨2759,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2759,by decide⟩ = (⟨1045875617,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2759,by decide⟩ = (⟨141195289,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2759_0_0j0
  · exact n2759_0_0j1
  · exact n2759_0_0j2
  · exact n2759_0_0j3
  · exact n2759_0_0j4
  · exact n2759_0_0j5
  · exact n2759_0_0j6
  · exact n2759_0_0j7
  · exact n2759_0_0j8
  · exact n2759_0_0j9
  · exact n2759_0_0j10
private theorem n2760_0_0j0 : SpanFeatureComponent (atomOwner ⟨2760,by decide⟩) 124 (⟨141195289,226492416,by decide,by decide⟩ : ℚ) (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2760_0_0v (by simp) n2760_0_0t0
private theorem n2760_0_0j1 : SpanFeatureComponent (atomOwner ⟨2760,by decide⟩) 124 (⟨141195289,226492416,by decide,by decide⟩ : ℚ) (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2760_0_0v (by simp) n2760_0_0t1
private theorem n2760_0_0j2 : SpanFeatureComponent (atomOwner ⟨2760,by decide⟩) 124 (⟨141195289,226492416,by decide,by decide⟩ : ℚ) (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2760_0_0v (by simp) n2760_0_0t2
private theorem n2760_0_0j3 : SpanFeatureComponent (atomOwner ⟨2760,by decide⟩) 124 (⟨141195289,226492416,by decide,by decide⟩ : ℚ) (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2760_0_0v (by simp) n2760_0_0t3
private theorem n2760_0_0j5 : SpanFeatureComponent (atomOwner ⟨2760,by decide⟩) 124 (⟨141195289,226492416,by decide,by decide⟩ : ℚ) (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2760_0_0v (by simp) n2760_0_0t5
private theorem n2760_0_0j6 : SpanFeatureComponent (atomOwner ⟨2760,by decide⟩) 124 (⟨141195289,226492416,by decide,by decide⟩ : ℚ) (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2760_0_0v (fun _ => activeSpan124) n2760_0_0t6
private theorem n2760_0_0j7 : SpanFeatureComponent (atomOwner ⟨2760,by decide⟩) 124 (⟨141195289,226492416,by decide,by decide⟩ : ℚ) (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2760_0_0v (by simp) n2760_0_0t7
private theorem n2760_0_0j8 : SpanFeatureComponent (atomOwner ⟨2760,by decide⟩) 124 (⟨141195289,226492416,by decide,by decide⟩ : ℚ) (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2760_0_0v (by simp) n2760_0_0t8
private theorem n2760_0_0j9 : SpanFeatureComponent (atomOwner ⟨2760,by decide⟩) 124 (⟨141195289,226492416,by decide,by decide⟩ : ℚ) (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2760_0_0v (by simp) n2760_0_0t9
private theorem n2760_0_0j4 : SpanFeatureComponent (atomOwner ⟨2760,by decide⟩) 124 (⟨141195289,226492416,by decide,by decide⟩ : ℚ) (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2760_valid endpointValue2761_valid endpointPass2760_4
private theorem n2760_0_0j10 : SpanFeatureComponent (atomOwner ⟨2760,by decide⟩) 124 (⟨141195289,226492416,by decide,by decide⟩ : ℚ) (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2760_valid endpointValue2761_valid endpointPass2760_10
theorem atomReplay2760 : Numerics.SpanFeatureBounds (atomOwner ⟨2760,by decide⟩) (atomSpan ⟨2760,by decide⟩) (atomLeft ⟨2760,by decide⟩) (atomRight ⟨2760,by decide⟩) := by
  have hs : atomSpan ⟨2760,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2760,by decide⟩ = (⟨141195289,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2760,by decide⟩ = (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2760_0_0j0
  · exact n2760_0_0j1
  · exact n2760_0_0j2
  · exact n2760_0_0j3
  · exact n2760_0_0j4
  · exact n2760_0_0j5
  · exact n2760_0_0j6
  · exact n2760_0_0j7
  · exact n2760_0_0j8
  · exact n2760_0_0j9
  · exact n2760_0_0j10
private theorem n2761_0_0j0 : SpanFeatureComponent (atomOwner ⟨2761,by decide⟩) 124 (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) (⟨31919,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2761_0_0v (by simp) n2761_0_0t0
private theorem n2761_0_0j1 : SpanFeatureComponent (atomOwner ⟨2761,by decide⟩) 124 (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) (⟨31919,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2761_0_0v (by simp) n2761_0_0t1
private theorem n2761_0_0j2 : SpanFeatureComponent (atomOwner ⟨2761,by decide⟩) 124 (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) (⟨31919,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2761_0_0v (by simp) n2761_0_0t2
private theorem n2761_0_0j3 : SpanFeatureComponent (atomOwner ⟨2761,by decide⟩) 124 (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) (⟨31919,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2761_0_0v (by simp) n2761_0_0t3
private theorem n2761_0_0j5 : SpanFeatureComponent (atomOwner ⟨2761,by decide⟩) 124 (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) (⟨31919,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2761_0_0v (by simp) n2761_0_0t5
private theorem n2761_0_0j6 : SpanFeatureComponent (atomOwner ⟨2761,by decide⟩) 124 (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) (⟨31919,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2761_0_0v (fun _ => activeSpan124) n2761_0_0t6
private theorem n2761_0_0j7 : SpanFeatureComponent (atomOwner ⟨2761,by decide⟩) 124 (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) (⟨31919,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2761_0_0v (by simp) n2761_0_0t7
private theorem n2761_0_0j8 : SpanFeatureComponent (atomOwner ⟨2761,by decide⟩) 124 (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) (⟨31919,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2761_0_0v (by simp) n2761_0_0t8
private theorem n2761_0_0j9 : SpanFeatureComponent (atomOwner ⟨2761,by decide⟩) 124 (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) (⟨31919,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2761_0_0v (by simp) n2761_0_0t9
private theorem n2761_0_0j4 : SpanFeatureComponent (atomOwner ⟨2761,by decide⟩) 124 (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) (⟨31919,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2761_valid endpointValue2762_valid endpointPass2761_4
private theorem n2761_0_0j10 : SpanFeatureComponent (atomOwner ⟨2761,by decide⟩) 124 (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) (⟨31919,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2761_valid endpointValue2762_valid endpointPass2761_10
theorem atomReplay2761 : Numerics.SpanFeatureBounds (atomOwner ⟨2761,by decide⟩) (atomSpan ⟨2761,by decide⟩) (atomLeft ⟨2761,by decide⟩) (atomRight ⟨2761,by decide⟩) := by
  have hs : atomSpan ⟨2761,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2761,by decide⟩ = (⟨28239473377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2761,by decide⟩ = (⟨31919,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2761_0_0j0
  · exact n2761_0_0j1
  · exact n2761_0_0j2
  · exact n2761_0_0j3
  · exact n2761_0_0j4
  · exact n2761_0_0j5
  · exact n2761_0_0j6
  · exact n2761_0_0j7
  · exact n2761_0_0j8
  · exact n2761_0_0j9
  · exact n2761_0_0j10
private theorem n2762_0_0j0 : SpanFeatureComponent (atomOwner ⟨2762,by decide⟩) 124 (⟨31919,51200,by decide,by decide⟩ : ℚ) (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2762_0_0v (by simp) n2762_0_0t0
private theorem n2762_0_0j1 : SpanFeatureComponent (atomOwner ⟨2762,by decide⟩) 124 (⟨31919,51200,by decide,by decide⟩ : ℚ) (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2762_0_0v (by simp) n2762_0_0t1
private theorem n2762_0_0j2 : SpanFeatureComponent (atomOwner ⟨2762,by decide⟩) 124 (⟨31919,51200,by decide,by decide⟩ : ℚ) (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2762_0_0v (by simp) n2762_0_0t2
private theorem n2762_0_0j3 : SpanFeatureComponent (atomOwner ⟨2762,by decide⟩) 124 (⟨31919,51200,by decide,by decide⟩ : ℚ) (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2762_0_0v (by simp) n2762_0_0t3
private theorem n2762_0_0j5 : SpanFeatureComponent (atomOwner ⟨2762,by decide⟩) 124 (⟨31919,51200,by decide,by decide⟩ : ℚ) (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2762_0_0v (by simp) n2762_0_0t5
private theorem n2762_0_0j6 : SpanFeatureComponent (atomOwner ⟨2762,by decide⟩) 124 (⟨31919,51200,by decide,by decide⟩ : ℚ) (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2762_0_0v (fun _ => activeSpan124) n2762_0_0t6
private theorem n2762_0_0j7 : SpanFeatureComponent (atomOwner ⟨2762,by decide⟩) 124 (⟨31919,51200,by decide,by decide⟩ : ℚ) (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2762_0_0v (by simp) n2762_0_0t7
private theorem n2762_0_0j8 : SpanFeatureComponent (atomOwner ⟨2762,by decide⟩) 124 (⟨31919,51200,by decide,by decide⟩ : ℚ) (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2762_0_0v (by simp) n2762_0_0t8
private theorem n2762_0_0j9 : SpanFeatureComponent (atomOwner ⟨2762,by decide⟩) 124 (⟨31919,51200,by decide,by decide⟩ : ℚ) (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2762_0_0v (by simp) n2762_0_0t9
private theorem n2762_0_0j4 : SpanFeatureComponent (atomOwner ⟨2762,by decide⟩) 124 (⟨31919,51200,by decide,by decide⟩ : ℚ) (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2762_valid endpointValue2763_valid endpointPass2762_4
private theorem n2762_0_0j10 : SpanFeatureComponent (atomOwner ⟨2762,by decide⟩) 124 (⟨31919,51200,by decide,by decide⟩ : ℚ) (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2762_valid endpointValue2763_valid endpointPass2762_10
theorem atomReplay2762 : Numerics.SpanFeatureBounds (atomOwner ⟨2762,by decide⟩) (atomSpan ⟨2762,by decide⟩) (atomLeft ⟨2762,by decide⟩) (atomRight ⟨2762,by decide⟩) := by
  have hs : atomSpan ⟨2762,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2762,by decide⟩ = (⟨31919,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2762,by decide⟩ = (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2762_0_0j0
  · exact n2762_0_0j1
  · exact n2762_0_0j2
  · exact n2762_0_0j3
  · exact n2762_0_0j4
  · exact n2762_0_0j5
  · exact n2762_0_0j6
  · exact n2762_0_0j7
  · exact n2762_0_0j8
  · exact n2762_0_0j9
  · exact n2762_0_0j10
private theorem n2763_0_0j0 : SpanFeatureComponent (atomOwner ⟨2763,by decide⟩) 124 (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2763_0_0v (by simp) n2763_0_0t0
private theorem n2763_0_0j1 : SpanFeatureComponent (atomOwner ⟨2763,by decide⟩) 124 (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2763_0_0v (by simp) n2763_0_0t1
private theorem n2763_0_0j2 : SpanFeatureComponent (atomOwner ⟨2763,by decide⟩) 124 (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2763_0_0v (by simp) n2763_0_0t2
private theorem n2763_0_0j3 : SpanFeatureComponent (atomOwner ⟨2763,by decide⟩) 124 (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2763_0_0v (by simp) n2763_0_0t3
private theorem n2763_0_0j5 : SpanFeatureComponent (atomOwner ⟨2763,by decide⟩) 124 (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2763_0_0v (by simp) n2763_0_0t5
private theorem n2763_0_0j6 : SpanFeatureComponent (atomOwner ⟨2763,by decide⟩) 124 (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2763_0_0v (fun _ => activeSpan124) n2763_0_0t6
private theorem n2763_0_0j7 : SpanFeatureComponent (atomOwner ⟨2763,by decide⟩) 124 (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2763_0_0v (by simp) n2763_0_0t7
private theorem n2763_0_0j8 : SpanFeatureComponent (atomOwner ⟨2763,by decide⟩) 124 (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2763_0_0v (by simp) n2763_0_0t8
private theorem n2763_0_0j9 : SpanFeatureComponent (atomOwner ⟨2763,by decide⟩) 124 (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2763_0_0v (by simp) n2763_0_0t9
private theorem n2763_0_0j4 : SpanFeatureComponent (atomOwner ⟨2763,by decide⟩) 124 (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2763_valid endpointValue2764_valid endpointPass2763_4
private theorem n2763_0_0j10 : SpanFeatureComponent (atomOwner ⟨2763,by decide⟩) 124 (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2763_valid endpointValue2764_valid endpointPass2763_10
theorem atomReplay2763 : Numerics.SpanFeatureBounds (atomOwner ⟨2763,by decide⟩) (atomSpan ⟨2763,by decide⟩) (atomLeft ⟨2763,by decide⟩) (atomRight ⟨2763,by decide⟩) := by
  have hs : atomSpan ⟨2763,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2763,by decide⟩ = (⟨5648060563,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2763,by decide⟩ = (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2763_0_0j0
  · exact n2763_0_0j1
  · exact n2763_0_0j2
  · exact n2763_0_0j3
  · exact n2763_0_0j4
  · exact n2763_0_0j5
  · exact n2763_0_0j6
  · exact n2763_0_0j7
  · exact n2763_0_0j8
  · exact n2763_0_0j9
  · exact n2763_0_0j10
private theorem n2764_0_0j0 : SpanFeatureComponent (atomOwner ⟨2764,by decide⟩) 124 (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) (⟨41838711,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2764_0_0v (by simp) n2764_0_0t0
private theorem n2764_0_0j1 : SpanFeatureComponent (atomOwner ⟨2764,by decide⟩) 124 (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) (⟨41838711,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2764_0_0v (by simp) n2764_0_0t1
private theorem n2764_0_0j2 : SpanFeatureComponent (atomOwner ⟨2764,by decide⟩) 124 (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) (⟨41838711,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2764_0_0v (by simp) n2764_0_0t2
private theorem n2764_0_0j3 : SpanFeatureComponent (atomOwner ⟨2764,by decide⟩) 124 (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) (⟨41838711,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2764_0_0v (by simp) n2764_0_0t3
private theorem n2764_0_0j5 : SpanFeatureComponent (atomOwner ⟨2764,by decide⟩) 124 (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) (⟨41838711,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2764_0_0v (by simp) n2764_0_0t5
private theorem n2764_0_0j6 : SpanFeatureComponent (atomOwner ⟨2764,by decide⟩) 124 (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) (⟨41838711,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2764_0_0v (fun _ => activeSpan124) n2764_0_0t6
private theorem n2764_0_0j7 : SpanFeatureComponent (atomOwner ⟨2764,by decide⟩) 124 (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) (⟨41838711,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2764_0_0v (by simp) n2764_0_0t7
private theorem n2764_0_0j8 : SpanFeatureComponent (atomOwner ⟨2764,by decide⟩) 124 (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) (⟨41838711,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2764_0_0v (by simp) n2764_0_0t8
private theorem n2764_0_0j9 : SpanFeatureComponent (atomOwner ⟨2764,by decide⟩) 124 (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) (⟨41838711,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2764_0_0v (by simp) n2764_0_0t9
private theorem n2764_0_0j4 : SpanFeatureComponent (atomOwner ⟨2764,by decide⟩) 124 (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) (⟨41838711,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2764_valid endpointValue2765_valid endpointPass2764_4
private theorem n2764_0_0j10 : SpanFeatureComponent (atomOwner ⟨2764,by decide⟩) 124 (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) (⟨41838711,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2764_valid endpointValue2765_valid endpointPass2764_10
theorem atomReplay2764 : Numerics.SpanFeatureBounds (atomOwner ⟨2764,by decide⟩) (atomSpan ⟨2764,by decide⟩) (atomLeft ⟨2764,by decide⟩) (atomRight ⟨2764,by decide⟩) := by
  have hs : atomSpan ⟨2764,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2764,by decide⟩ = (⟨3530089583,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2764,by decide⟩ = (⟨41838711,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2764_0_0j0
  · exact n2764_0_0j1
  · exact n2764_0_0j2
  · exact n2764_0_0j3
  · exact n2764_0_0j4
  · exact n2764_0_0j5
  · exact n2764_0_0j6
  · exact n2764_0_0j7
  · exact n2764_0_0j8
  · exact n2764_0_0j9
  · exact n2764_0_0j10
private theorem n2765_0_0j0 : SpanFeatureComponent (atomOwner ⟨2765,by decide⟩) 124 (⟨41838711,67108864,by decide,by decide⟩ : ℚ) (⟨441274103,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2765_0_0v (by simp) n2765_0_0t0
private theorem n2765_0_0j1 : SpanFeatureComponent (atomOwner ⟨2765,by decide⟩) 124 (⟨41838711,67108864,by decide,by decide⟩ : ℚ) (⟨441274103,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2765_0_0v (by simp) n2765_0_0t1
private theorem n2765_0_0j2 : SpanFeatureComponent (atomOwner ⟨2765,by decide⟩) 124 (⟨41838711,67108864,by decide,by decide⟩ : ℚ) (⟨441274103,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2765_0_0v (by simp) n2765_0_0t2
private theorem n2765_0_0j3 : SpanFeatureComponent (atomOwner ⟨2765,by decide⟩) 124 (⟨41838711,67108864,by decide,by decide⟩ : ℚ) (⟨441274103,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2765_0_0v (by simp) n2765_0_0t3
private theorem n2765_0_0j5 : SpanFeatureComponent (atomOwner ⟨2765,by decide⟩) 124 (⟨41838711,67108864,by decide,by decide⟩ : ℚ) (⟨441274103,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2765_0_0v (by simp) n2765_0_0t5
private theorem n2765_0_0j6 : SpanFeatureComponent (atomOwner ⟨2765,by decide⟩) 124 (⟨41838711,67108864,by decide,by decide⟩ : ℚ) (⟨441274103,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2765_0_0v (fun _ => activeSpan124) n2765_0_0t6
private theorem n2765_0_0j7 : SpanFeatureComponent (atomOwner ⟨2765,by decide⟩) 124 (⟨41838711,67108864,by decide,by decide⟩ : ℚ) (⟨441274103,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2765_0_0v (by simp) n2765_0_0t7
private theorem n2765_0_0j8 : SpanFeatureComponent (atomOwner ⟨2765,by decide⟩) 124 (⟨41838711,67108864,by decide,by decide⟩ : ℚ) (⟨441274103,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2765_0_0v (by simp) n2765_0_0t8
private theorem n2765_0_0j9 : SpanFeatureComponent (atomOwner ⟨2765,by decide⟩) 124 (⟨41838711,67108864,by decide,by decide⟩ : ℚ) (⟨441274103,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2765_0_0v (by simp) n2765_0_0t9
private theorem n2765_0_0j4 : SpanFeatureComponent (atomOwner ⟨2765,by decide⟩) 124 (⟨41838711,67108864,by decide,by decide⟩ : ℚ) (⟨441274103,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2765_valid endpointValue2766_valid endpointPass2765_4
private theorem n2765_0_0j10 : SpanFeatureComponent (atomOwner ⟨2765,by decide⟩) 124 (⟨41838711,67108864,by decide,by decide⟩ : ℚ) (⟨441274103,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2765_valid endpointValue2766_valid endpointPass2765_10
theorem atomReplay2765 : Numerics.SpanFeatureBounds (atomOwner ⟨2765,by decide⟩) (atomSpan ⟨2765,by decide⟩) (atomLeft ⟨2765,by decide⟩) (atomRight ⟨2765,by decide⟩) := by
  have hs : atomSpan ⟨2765,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2765,by decide⟩ = (⟨41838711,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2765,by decide⟩ = (⟨441274103,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2765_0_0j0
  · exact n2765_0_0j1
  · exact n2765_0_0j2
  · exact n2765_0_0j3
  · exact n2765_0_0j4
  · exact n2765_0_0j5
  · exact n2765_0_0j6
  · exact n2765_0_0j7
  · exact n2765_0_0j8
  · exact n2765_0_0j9
  · exact n2765_0_0j10
private theorem n2766_0_0j0 : SpanFeatureComponent (atomOwner ⟨2766,by decide⟩) 124 (⟨441274103,707788800,by decide,by decide⟩ : ℚ) (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2766_0_0v (by simp) n2766_0_0t0
private theorem n2766_0_0j1 : SpanFeatureComponent (atomOwner ⟨2766,by decide⟩) 124 (⟨441274103,707788800,by decide,by decide⟩ : ℚ) (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2766_0_0v (by simp) n2766_0_0t1
private theorem n2766_0_0j2 : SpanFeatureComponent (atomOwner ⟨2766,by decide⟩) 124 (⟨441274103,707788800,by decide,by decide⟩ : ℚ) (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2766_0_0v (by simp) n2766_0_0t2
private theorem n2766_0_0j3 : SpanFeatureComponent (atomOwner ⟨2766,by decide⟩) 124 (⟨441274103,707788800,by decide,by decide⟩ : ℚ) (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2766_0_0v (by simp) n2766_0_0t3
private theorem n2766_0_0j5 : SpanFeatureComponent (atomOwner ⟨2766,by decide⟩) 124 (⟨441274103,707788800,by decide,by decide⟩ : ℚ) (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2766_0_0v (by simp) n2766_0_0t5
private theorem n2766_0_0j6 : SpanFeatureComponent (atomOwner ⟨2766,by decide⟩) 124 (⟨441274103,707788800,by decide,by decide⟩ : ℚ) (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2766_0_0v (fun _ => activeSpan124) n2766_0_0t6
private theorem n2766_0_0j7 : SpanFeatureComponent (atomOwner ⟨2766,by decide⟩) 124 (⟨441274103,707788800,by decide,by decide⟩ : ℚ) (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2766_0_0v (by simp) n2766_0_0t7
private theorem n2766_0_0j8 : SpanFeatureComponent (atomOwner ⟨2766,by decide⟩) 124 (⟨441274103,707788800,by decide,by decide⟩ : ℚ) (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2766_0_0v (by simp) n2766_0_0t8
private theorem n2766_0_0j9 : SpanFeatureComponent (atomOwner ⟨2766,by decide⟩) 124 (⟨441274103,707788800,by decide,by decide⟩ : ℚ) (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2766_0_0v (by simp) n2766_0_0t9
private theorem n2766_0_0j4 : SpanFeatureComponent (atomOwner ⟨2766,by decide⟩) 124 (⟨441274103,707788800,by decide,by decide⟩ : ℚ) (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2766_valid endpointValue2767_valid endpointPass2766_4
private theorem n2766_0_0j10 : SpanFeatureComponent (atomOwner ⟨2766,by decide⟩) 124 (⟨441274103,707788800,by decide,by decide⟩ : ℚ) (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2766_valid endpointValue2767_valid endpointPass2766_10
theorem atomReplay2766 : Numerics.SpanFeatureBounds (atomOwner ⟨2766,by decide⟩) (atomSpan ⟨2766,by decide⟩) (atomLeft ⟨2766,by decide⟩) (atomRight ⟨2766,by decide⟩) := by
  have hs : atomSpan ⟨2766,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2766,by decide⟩ = (⟨441274103,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2766,by decide⟩ = (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2766_0_0j0
  · exact n2766_0_0j1
  · exact n2766_0_0j2
  · exact n2766_0_0j3
  · exact n2766_0_0j4
  · exact n2766_0_0j5
  · exact n2766_0_0j6
  · exact n2766_0_0j7
  · exact n2766_0_0j8
  · exact n2766_0_0j9
  · exact n2766_0_0j10
private theorem n2767_0_0j0 : SpanFeatureComponent (atomOwner ⟨2767,by decide⟩) 124 (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) (⟨26150339,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2767_0_0v (by simp) n2767_0_0t0
private theorem n2767_0_0j1 : SpanFeatureComponent (atomOwner ⟨2767,by decide⟩) 124 (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) (⟨26150339,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2767_0_0v (by simp) n2767_0_0t1
private theorem n2767_0_0j2 : SpanFeatureComponent (atomOwner ⟨2767,by decide⟩) 124 (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) (⟨26150339,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2767_0_0v (by simp) n2767_0_0t2
private theorem n2767_0_0j3 : SpanFeatureComponent (atomOwner ⟨2767,by decide⟩) 124 (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) (⟨26150339,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2767_0_0v (by simp) n2767_0_0t3
private theorem n2767_0_0j5 : SpanFeatureComponent (atomOwner ⟨2767,by decide⟩) 124 (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) (⟨26150339,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2767_0_0v (by simp) n2767_0_0t5
private theorem n2767_0_0j6 : SpanFeatureComponent (atomOwner ⟨2767,by decide⟩) 124 (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) (⟨26150339,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2767_0_0v (fun _ => activeSpan124) n2767_0_0t6
private theorem n2767_0_0j7 : SpanFeatureComponent (atomOwner ⟨2767,by decide⟩) 124 (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) (⟨26150339,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2767_0_0v (by simp) n2767_0_0t7
private theorem n2767_0_0j8 : SpanFeatureComponent (atomOwner ⟨2767,by decide⟩) 124 (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) (⟨26150339,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2767_0_0v (by simp) n2767_0_0t8
private theorem n2767_0_0j9 : SpanFeatureComponent (atomOwner ⟨2767,by decide⟩) 124 (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) (⟨26150339,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2767_0_0v (by simp) n2767_0_0t9
private theorem n2767_0_0j4 : SpanFeatureComponent (atomOwner ⟨2767,by decide⟩) 124 (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) (⟨26150339,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2767_valid endpointValue2768_valid endpointPass2767_4
private theorem n2767_0_0j10 : SpanFeatureComponent (atomOwner ⟨2767,by decide⟩) 124 (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) (⟨26150339,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2767_valid endpointValue2768_valid endpointPass2767_10
theorem atomReplay2767 : Numerics.SpanFeatureBounds (atomOwner ⟨2767,by decide⟩) (atomSpan ⟨2767,by decide⟩) (atomLeft ⟨2767,by decide⟩) (atomRight ⟨2767,by decide⟩) := by
  have hs : atomSpan ⟨2767,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2767,by decide⟩ = (⟨28241954659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2767,by decide⟩ = (⟨26150339,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2767_0_0j0
  · exact n2767_0_0j1
  · exact n2767_0_0j2
  · exact n2767_0_0j3
  · exact n2767_0_0j4
  · exact n2767_0_0j5
  · exact n2767_0_0j6
  · exact n2767_0_0j7
  · exact n2767_0_0j8
  · exact n2767_0_0j9
  · exact n2767_0_0j10
private theorem n2768_0_0j0 : SpanFeatureComponent (atomOwner ⟨2768,by decide⟩) 124 (⟨26150339,41943040,by decide,by decide⟩ : ℚ) (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2768_0_0v (by simp) n2768_0_0t0
private theorem n2768_0_0j1 : SpanFeatureComponent (atomOwner ⟨2768,by decide⟩) 124 (⟨26150339,41943040,by decide,by decide⟩ : ℚ) (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2768_0_0v (by simp) n2768_0_0t1
private theorem n2768_0_0j2 : SpanFeatureComponent (atomOwner ⟨2768,by decide⟩) 124 (⟨26150339,41943040,by decide,by decide⟩ : ℚ) (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2768_0_0v (by simp) n2768_0_0t2
private theorem n2768_0_0j3 : SpanFeatureComponent (atomOwner ⟨2768,by decide⟩) 124 (⟨26150339,41943040,by decide,by decide⟩ : ℚ) (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2768_0_0v (by simp) n2768_0_0t3
private theorem n2768_0_0j5 : SpanFeatureComponent (atomOwner ⟨2768,by decide⟩) 124 (⟨26150339,41943040,by decide,by decide⟩ : ℚ) (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2768_0_0v (by simp) n2768_0_0t5
private theorem n2768_0_0j6 : SpanFeatureComponent (atomOwner ⟨2768,by decide⟩) 124 (⟨26150339,41943040,by decide,by decide⟩ : ℚ) (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2768_0_0v (fun _ => activeSpan124) n2768_0_0t6
private theorem n2768_0_0j7 : SpanFeatureComponent (atomOwner ⟨2768,by decide⟩) 124 (⟨26150339,41943040,by decide,by decide⟩ : ℚ) (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2768_0_0v (by simp) n2768_0_0t7
private theorem n2768_0_0j8 : SpanFeatureComponent (atomOwner ⟨2768,by decide⟩) 124 (⟨26150339,41943040,by decide,by decide⟩ : ℚ) (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2768_0_0v (by simp) n2768_0_0t8
private theorem n2768_0_0j9 : SpanFeatureComponent (atomOwner ⟨2768,by decide⟩) 124 (⟨26150339,41943040,by decide,by decide⟩ : ℚ) (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2768_0_0v (by simp) n2768_0_0t9
private theorem n2768_0_0j4 : SpanFeatureComponent (atomOwner ⟨2768,by decide⟩) 124 (⟨26150339,41943040,by decide,by decide⟩ : ℚ) (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2768_valid endpointValue2769_valid endpointPass2768_4
private theorem n2768_0_0j10 : SpanFeatureComponent (atomOwner ⟨2768,by decide⟩) 124 (⟨26150339,41943040,by decide,by decide⟩ : ℚ) (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2768_valid endpointValue2769_valid endpointPass2768_10
theorem atomReplay2768 : Numerics.SpanFeatureBounds (atomOwner ⟨2768,by decide⟩) (atomSpan ⟨2768,by decide⟩) (atomLeft ⟨2768,by decide⟩) (atomRight ⟨2768,by decide⟩) := by
  have hs : atomSpan ⟨2768,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2768,by decide⟩ = (⟨26150339,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2768,by decide⟩ = (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2768_0_0j0
  · exact n2768_0_0j1
  · exact n2768_0_0j2
  · exact n2768_0_0j3
  · exact n2768_0_0j4
  · exact n2768_0_0j5
  · exact n2768_0_0j6
  · exact n2768_0_0j7
  · exact n2768_0_0j8
  · exact n2768_0_0j9
  · exact n2768_0_0j10
private theorem n2769_0_0j0 : SpanFeatureComponent (atomOwner ⟨2769,by decide⟩) 124 (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) (⟨2206499,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2769_0_0v (by simp) n2769_0_0t0
private theorem n2769_0_0j1 : SpanFeatureComponent (atomOwner ⟨2769,by decide⟩) 124 (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) (⟨2206499,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2769_0_0v (by simp) n2769_0_0t1
private theorem n2769_0_0j2 : SpanFeatureComponent (atomOwner ⟨2769,by decide⟩) 124 (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) (⟨2206499,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2769_0_0v (by simp) n2769_0_0t2
private theorem n2769_0_0j3 : SpanFeatureComponent (atomOwner ⟨2769,by decide⟩) 124 (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) (⟨2206499,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2769_0_0v (by simp) n2769_0_0t3
private theorem n2769_0_0j5 : SpanFeatureComponent (atomOwner ⟨2769,by decide⟩) 124 (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) (⟨2206499,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2769_0_0v (by simp) n2769_0_0t5
private theorem n2769_0_0j6 : SpanFeatureComponent (atomOwner ⟨2769,by decide⟩) 124 (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) (⟨2206499,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2769_0_0v (fun _ => activeSpan124) n2769_0_0t6
private theorem n2769_0_0j7 : SpanFeatureComponent (atomOwner ⟨2769,by decide⟩) 124 (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) (⟨2206499,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2769_0_0v (by simp) n2769_0_0t7
private theorem n2769_0_0j8 : SpanFeatureComponent (atomOwner ⟨2769,by decide⟩) 124 (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) (⟨2206499,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2769_0_0v (by simp) n2769_0_0t8
private theorem n2769_0_0j9 : SpanFeatureComponent (atomOwner ⟨2769,by decide⟩) 124 (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) (⟨2206499,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2769_0_0v (by simp) n2769_0_0t9
private theorem n2769_0_0j4 : SpanFeatureComponent (atomOwner ⟨2769,by decide⟩) 124 (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) (⟨2206499,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2769_valid endpointValue2770_valid endpointPass2769_4
private theorem n2769_0_0j10 : SpanFeatureComponent (atomOwner ⟨2769,by decide⟩) 124 (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) (⟨2206499,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2769_valid endpointValue2770_valid endpointPass2769_10
theorem atomReplay2769 : Numerics.SpanFeatureBounds (atomOwner ⟨2769,by decide⟩) (atomSpan ⟨2769,by decide⟩) (atomLeft ⟨2769,by decide⟩) (atomRight ⟨2769,by decide⟩) := by
  have hs : atomSpan ⟨2769,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2769,by decide⟩ = (⟨28242776969,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2769,by decide⟩ = (⟨2206499,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2769_0_0j0
  · exact n2769_0_0j1
  · exact n2769_0_0j2
  · exact n2769_0_0j3
  · exact n2769_0_0j4
  · exact n2769_0_0j5
  · exact n2769_0_0j6
  · exact n2769_0_0j7
  · exact n2769_0_0j8
  · exact n2769_0_0j9
  · exact n2769_0_0j10
private theorem n2770_0_0j0 : SpanFeatureComponent (atomOwner ⟨2770,by decide⟩) 124 (⟨2206499,3538944,by decide,by decide⟩ : ℚ) (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2770_0_0v (by simp) n2770_0_0t0
private theorem n2770_0_0j1 : SpanFeatureComponent (atomOwner ⟨2770,by decide⟩) 124 (⟨2206499,3538944,by decide,by decide⟩ : ℚ) (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2770_0_0v (by simp) n2770_0_0t1
private theorem n2770_0_0j2 : SpanFeatureComponent (atomOwner ⟨2770,by decide⟩) 124 (⟨2206499,3538944,by decide,by decide⟩ : ℚ) (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2770_0_0v (by simp) n2770_0_0t2
private theorem n2770_0_0j3 : SpanFeatureComponent (atomOwner ⟨2770,by decide⟩) 124 (⟨2206499,3538944,by decide,by decide⟩ : ℚ) (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2770_0_0v (by simp) n2770_0_0t3
private theorem n2770_0_0j5 : SpanFeatureComponent (atomOwner ⟨2770,by decide⟩) 124 (⟨2206499,3538944,by decide,by decide⟩ : ℚ) (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2770_0_0v (by simp) n2770_0_0t5
private theorem n2770_0_0j6 : SpanFeatureComponent (atomOwner ⟨2770,by decide⟩) 124 (⟨2206499,3538944,by decide,by decide⟩ : ℚ) (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2770_0_0v (fun _ => activeSpan124) n2770_0_0t6
private theorem n2770_0_0j7 : SpanFeatureComponent (atomOwner ⟨2770,by decide⟩) 124 (⟨2206499,3538944,by decide,by decide⟩ : ℚ) (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2770_0_0v (by simp) n2770_0_0t7
private theorem n2770_0_0j8 : SpanFeatureComponent (atomOwner ⟨2770,by decide⟩) 124 (⟨2206499,3538944,by decide,by decide⟩ : ℚ) (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2770_0_0v (by simp) n2770_0_0t8
private theorem n2770_0_0j9 : SpanFeatureComponent (atomOwner ⟨2770,by decide⟩) 124 (⟨2206499,3538944,by decide,by decide⟩ : ℚ) (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2770_0_0v (by simp) n2770_0_0t9
private theorem n2770_0_0j4 : SpanFeatureComponent (atomOwner ⟨2770,by decide⟩) 124 (⟨2206499,3538944,by decide,by decide⟩ : ℚ) (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2770_valid endpointValue2771_valid endpointPass2770_4
private theorem n2770_0_0j10 : SpanFeatureComponent (atomOwner ⟨2770,by decide⟩) 124 (⟨2206499,3538944,by decide,by decide⟩ : ℚ) (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2770_valid endpointValue2771_valid endpointPass2770_10
theorem atomReplay2770 : Numerics.SpanFeatureBounds (atomOwner ⟨2770,by decide⟩) (atomSpan ⟨2770,by decide⟩) (atomLeft ⟨2770,by decide⟩) (atomRight ⟨2770,by decide⟩) := by
  have hs : atomSpan ⟨2770,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2770,by decide⟩ = (⟨2206499,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2770,by decide⟩ = (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2770_0_0j0
  · exact n2770_0_0j1
  · exact n2770_0_0j2
  · exact n2770_0_0j3
  · exact n2770_0_0j4
  · exact n2770_0_0j5
  · exact n2770_0_0j6
  · exact n2770_0_0j7
  · exact n2770_0_0j8
  · exact n2770_0_0j9
  · exact n2770_0_0j10
private theorem n2771_0_0j0 : SpanFeatureComponent (atomOwner ⟨2771,by decide⟩) 124 (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2771_0_0v (by simp) n2771_0_0t0
private theorem n2771_0_0j1 : SpanFeatureComponent (atomOwner ⟨2771,by decide⟩) 124 (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2771_0_0v (by simp) n2771_0_0t1
private theorem n2771_0_0j2 : SpanFeatureComponent (atomOwner ⟨2771,by decide⟩) 124 (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2771_0_0v (by simp) n2771_0_0t2
private theorem n2771_0_0j3 : SpanFeatureComponent (atomOwner ⟨2771,by decide⟩) 124 (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2771_0_0v (by simp) n2771_0_0t3
private theorem n2771_0_0j5 : SpanFeatureComponent (atomOwner ⟨2771,by decide⟩) 124 (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2771_0_0v (by simp) n2771_0_0t5
private theorem n2771_0_0j6 : SpanFeatureComponent (atomOwner ⟨2771,by decide⟩) 124 (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2771_0_0v (fun _ => activeSpan124) n2771_0_0t6
private theorem n2771_0_0j7 : SpanFeatureComponent (atomOwner ⟨2771,by decide⟩) 124 (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2771_0_0v (by simp) n2771_0_0t7
private theorem n2771_0_0j8 : SpanFeatureComponent (atomOwner ⟨2771,by decide⟩) 124 (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2771_0_0v (by simp) n2771_0_0t8
private theorem n2771_0_0j9 : SpanFeatureComponent (atomOwner ⟨2771,by decide⟩) 124 (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2771_0_0v (by simp) n2771_0_0t9
private theorem n2771_0_0j4 : SpanFeatureComponent (atomOwner ⟨2771,by decide⟩) 124 (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2771_valid endpointValue2772_valid endpointPass2771_4
private theorem n2771_0_0j10 : SpanFeatureComponent (atomOwner ⟨2771,by decide⟩) 124 (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2771_valid endpointValue2772_valid endpointPass2771_10
theorem atomReplay2771 : Numerics.SpanFeatureBounds (atomOwner ⟨2771,by decide⟩) (atomSpan ⟨2771,by decide⟩) (atomLeft ⟨2771,by decide⟩) (atomRight ⟨2771,by decide⟩) := by
  have hs : atomSpan ⟨2771,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2771,by decide⟩ = (⟨1046059141,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2771,by decide⟩ = (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2771_0_0j0
  · exact n2771_0_0j1
  · exact n2771_0_0j2
  · exact n2771_0_0j3
  · exact n2771_0_0j4
  · exact n2771_0_0j5
  · exact n2771_0_0j6
  · exact n2771_0_0j7
  · exact n2771_0_0j8
  · exact n2771_0_0j9
  · exact n2771_0_0j10
private theorem n2772_0_0j0 : SpanFeatureComponent (atomOwner ⟨2772,by decide⟩) 124 (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2772_0_0v (by simp) n2772_0_0t0
private theorem n2772_0_0j1 : SpanFeatureComponent (atomOwner ⟨2772,by decide⟩) 124 (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2772_0_0v (by simp) n2772_0_0t1
private theorem n2772_0_0j2 : SpanFeatureComponent (atomOwner ⟨2772,by decide⟩) 124 (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2772_0_0v (by simp) n2772_0_0t2
private theorem n2772_0_0j3 : SpanFeatureComponent (atomOwner ⟨2772,by decide⟩) 124 (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2772_0_0v (by simp) n2772_0_0t3
private theorem n2772_0_0j5 : SpanFeatureComponent (atomOwner ⟨2772,by decide⟩) 124 (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2772_0_0v (by simp) n2772_0_0t5
private theorem n2772_0_0j6 : SpanFeatureComponent (atomOwner ⟨2772,by decide⟩) 124 (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2772_0_0v (fun _ => activeSpan124) n2772_0_0t6
private theorem n2772_0_0j7 : SpanFeatureComponent (atomOwner ⟨2772,by decide⟩) 124 (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2772_0_0v (by simp) n2772_0_0t7
private theorem n2772_0_0j8 : SpanFeatureComponent (atomOwner ⟨2772,by decide⟩) 124 (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2772_0_0v (by simp) n2772_0_0t8
private theorem n2772_0_0j9 : SpanFeatureComponent (atomOwner ⟨2772,by decide⟩) 124 (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2772_0_0v (by simp) n2772_0_0t9
private theorem n2772_0_0j4 : SpanFeatureComponent (atomOwner ⟨2772,by decide⟩) 124 (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2772_valid endpointValue2773_valid endpointPass2772_4
private theorem n2772_0_0j10 : SpanFeatureComponent (atomOwner ⟨2772,by decide⟩) 124 (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2772_valid endpointValue2773_valid endpointPass2772_10
theorem atomReplay2772 : Numerics.SpanFeatureBounds (atomOwner ⟨2772,by decide⟩) (atomSpan ⟨2772,by decide⟩) (atomLeft ⟨2772,by decide⟩) (atomRight ⟨2772,by decide⟩) := by
  have hs : atomSpan ⟨2772,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2772,by decide⟩ = (⟨3530500723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2772,by decide⟩ = (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2772_0_0j0
  · exact n2772_0_0j1
  · exact n2772_0_0j2
  · exact n2772_0_0j3
  · exact n2772_0_0j4
  · exact n2772_0_0j5
  · exact n2772_0_0j6
  · exact n2772_0_0j7
  · exact n2772_0_0j8
  · exact n2772_0_0j9
  · exact n2772_0_0j10
private theorem n2773_0_0j0 : SpanFeatureComponent (atomOwner ⟨2773,by decide⟩) 124 (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) (⟨16345383,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2773_0_0v (by simp) n2773_0_0t0
private theorem n2773_0_0j1 : SpanFeatureComponent (atomOwner ⟨2773,by decide⟩) 124 (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) (⟨16345383,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2773_0_0v (by simp) n2773_0_0t1
private theorem n2773_0_0j2 : SpanFeatureComponent (atomOwner ⟨2773,by decide⟩) 124 (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) (⟨16345383,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2773_0_0v (by simp) n2773_0_0t2
private theorem n2773_0_0j3 : SpanFeatureComponent (atomOwner ⟨2773,by decide⟩) 124 (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) (⟨16345383,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2773_0_0v (by simp) n2773_0_0t3
private theorem n2773_0_0j5 : SpanFeatureComponent (atomOwner ⟨2773,by decide⟩) 124 (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) (⟨16345383,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2773_0_0v (by simp) n2773_0_0t5
private theorem n2773_0_0j6 : SpanFeatureComponent (atomOwner ⟨2773,by decide⟩) 124 (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) (⟨16345383,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2773_0_0v (fun _ => activeSpan124) n2773_0_0t6
private theorem n2773_0_0j7 : SpanFeatureComponent (atomOwner ⟨2773,by decide⟩) 124 (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) (⟨16345383,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2773_0_0v (by simp) n2773_0_0t7
private theorem n2773_0_0j8 : SpanFeatureComponent (atomOwner ⟨2773,by decide⟩) 124 (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) (⟨16345383,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2773_0_0v (by simp) n2773_0_0t8
private theorem n2773_0_0j9 : SpanFeatureComponent (atomOwner ⟨2773,by decide⟩) 124 (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) (⟨16345383,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2773_0_0v (by simp) n2773_0_0t9
private theorem n2773_0_0j4 : SpanFeatureComponent (atomOwner ⟨2773,by decide⟩) 124 (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) (⟨16345383,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2773_valid endpointValue2774_valid endpointPass2773_4
private theorem n2773_0_0j10 : SpanFeatureComponent (atomOwner ⟨2773,by decide⟩) 124 (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) (⟨16345383,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2773_valid endpointValue2774_valid endpointPass2773_10
theorem atomReplay2773 : Numerics.SpanFeatureBounds (atomOwner ⟨2773,by decide⟩) (atomSpan ⟨2773,by decide⟩) (atomLeft ⟨2773,by decide⟩) (atomRight ⟨2773,by decide⟩) := by
  have hs : atomSpan ⟨2773,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2773,by decide⟩ = (⟨1129776565,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2773,by decide⟩ = (⟨16345383,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2773_0_0j0
  · exact n2773_0_0j1
  · exact n2773_0_0j2
  · exact n2773_0_0j3
  · exact n2773_0_0j4
  · exact n2773_0_0j5
  · exact n2773_0_0j6
  · exact n2773_0_0j7
  · exact n2773_0_0j8
  · exact n2773_0_0j9
  · exact n2773_0_0j10
private theorem n2774_0_0j0 : SpanFeatureComponent (atomOwner ⟨2774,by decide⟩) 124 (⟨16345383,26214400,by decide,by decide⟩ : ℚ) (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2774_0_0v (by simp) n2774_0_0t0
private theorem n2774_0_0j1 : SpanFeatureComponent (atomOwner ⟨2774,by decide⟩) 124 (⟨16345383,26214400,by decide,by decide⟩ : ℚ) (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2774_0_0v (by simp) n2774_0_0t1
private theorem n2774_0_0j2 : SpanFeatureComponent (atomOwner ⟨2774,by decide⟩) 124 (⟨16345383,26214400,by decide,by decide⟩ : ℚ) (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2774_0_0v (by simp) n2774_0_0t2
private theorem n2774_0_0j3 : SpanFeatureComponent (atomOwner ⟨2774,by decide⟩) 124 (⟨16345383,26214400,by decide,by decide⟩ : ℚ) (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2774_0_0v (by simp) n2774_0_0t3
private theorem n2774_0_0j5 : SpanFeatureComponent (atomOwner ⟨2774,by decide⟩) 124 (⟨16345383,26214400,by decide,by decide⟩ : ℚ) (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2774_0_0v (by simp) n2774_0_0t5
private theorem n2774_0_0j6 : SpanFeatureComponent (atomOwner ⟨2774,by decide⟩) 124 (⟨16345383,26214400,by decide,by decide⟩ : ℚ) (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2774_0_0v (fun _ => activeSpan124) n2774_0_0t6
private theorem n2774_0_0j7 : SpanFeatureComponent (atomOwner ⟨2774,by decide⟩) 124 (⟨16345383,26214400,by decide,by decide⟩ : ℚ) (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2774_0_0v (by simp) n2774_0_0t7
private theorem n2774_0_0j8 : SpanFeatureComponent (atomOwner ⟨2774,by decide⟩) 124 (⟨16345383,26214400,by decide,by decide⟩ : ℚ) (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2774_0_0v (by simp) n2774_0_0t8
private theorem n2774_0_0j9 : SpanFeatureComponent (atomOwner ⟨2774,by decide⟩) 124 (⟨16345383,26214400,by decide,by decide⟩ : ℚ) (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2774_0_0v (by simp) n2774_0_0t9
private theorem n2774_0_0j4 : SpanFeatureComponent (atomOwner ⟨2774,by decide⟩) 124 (⟨16345383,26214400,by decide,by decide⟩ : ℚ) (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2774_valid endpointValue2775_valid endpointPass2774_4
private theorem n2774_0_0j10 : SpanFeatureComponent (atomOwner ⟨2774,by decide⟩) 124 (⟨16345383,26214400,by decide,by decide⟩ : ℚ) (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2774_valid endpointValue2775_valid endpointPass2774_10
theorem atomReplay2774 : Numerics.SpanFeatureBounds (atomOwner ⟨2774,by decide⟩) (atomSpan ⟨2774,by decide⟩) (atomLeft ⟨2774,by decide⟩) (atomRight ⟨2774,by decide⟩) := by
  have hs : atomSpan ⟨2774,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2774,by decide⟩ = (⟨16345383,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2774,by decide⟩ = (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2774_0_0j0
  · exact n2774_0_0j1
  · exact n2774_0_0j2
  · exact n2774_0_0j3
  · exact n2774_0_0j4
  · exact n2774_0_0j5
  · exact n2774_0_0j6
  · exact n2774_0_0j7
  · exact n2774_0_0j8
  · exact n2774_0_0j9
  · exact n2774_0_0j10
private theorem n2775_0_0j0 : SpanFeatureComponent (atomOwner ⟨2775,by decide⟩) 124 (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2775_0_0v (by simp) n2775_0_0t0
private theorem n2775_0_0j1 : SpanFeatureComponent (atomOwner ⟨2775,by decide⟩) 124 (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2775_0_0v (by simp) n2775_0_0t1
private theorem n2775_0_0j2 : SpanFeatureComponent (atomOwner ⟨2775,by decide⟩) 124 (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2775_0_0v (by simp) n2775_0_0t2
private theorem n2775_0_0j3 : SpanFeatureComponent (atomOwner ⟨2775,by decide⟩) 124 (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2775_0_0v (by simp) n2775_0_0t3
private theorem n2775_0_0j5 : SpanFeatureComponent (atomOwner ⟨2775,by decide⟩) 124 (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2775_0_0v (by simp) n2775_0_0t5
private theorem n2775_0_0j6 : SpanFeatureComponent (atomOwner ⟨2775,by decide⟩) 124 (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2775_0_0v (fun _ => activeSpan124) n2775_0_0t6
private theorem n2775_0_0j7 : SpanFeatureComponent (atomOwner ⟨2775,by decide⟩) 124 (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2775_0_0v (by simp) n2775_0_0t7
private theorem n2775_0_0j8 : SpanFeatureComponent (atomOwner ⟨2775,by decide⟩) 124 (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2775_0_0v (by simp) n2775_0_0t8
private theorem n2775_0_0j9 : SpanFeatureComponent (atomOwner ⟨2775,by decide⟩) 124 (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2775_0_0v (by simp) n2775_0_0t9
private theorem n2775_0_0j4 : SpanFeatureComponent (atomOwner ⟨2775,by decide⟩) 124 (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2775_valid endpointValue2776_valid endpointPass2775_4
private theorem n2775_0_0j10 : SpanFeatureComponent (atomOwner ⟨2775,by decide⟩) 124 (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2775_valid endpointValue2776_valid endpointPass2775_10
theorem atomReplay2775 : Numerics.SpanFeatureBounds (atomOwner ⟨2775,by decide⟩) (atomSpan ⟨2775,by decide⟩) (atomLeft ⟨2775,by decide⟩) (atomRight ⟨2775,by decide⟩) := by
  have hs : atomSpan ⟨2775,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2775,by decide⟩ = (⟨1129809155,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2775,by decide⟩ = (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2775_0_0j0
  · exact n2775_0_0j1
  · exact n2775_0_0j2
  · exact n2775_0_0j3
  · exact n2775_0_0j4
  · exact n2775_0_0j5
  · exact n2775_0_0j6
  · exact n2775_0_0j7
  · exact n2775_0_0j8
  · exact n2775_0_0j9
  · exact n2775_0_0j10
private theorem n2776_0_0j0 : SpanFeatureComponent (atomOwner ⟨2776,by decide⟩) 124 (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2776_0_0v (by simp) n2776_0_0t0
private theorem n2776_0_0j1 : SpanFeatureComponent (atomOwner ⟨2776,by decide⟩) 124 (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2776_0_0v (by simp) n2776_0_0t1
private theorem n2776_0_0j2 : SpanFeatureComponent (atomOwner ⟨2776,by decide⟩) 124 (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2776_0_0v (by simp) n2776_0_0t2
private theorem n2776_0_0j3 : SpanFeatureComponent (atomOwner ⟨2776,by decide⟩) 124 (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2776_0_0v (by simp) n2776_0_0t3
private theorem n2776_0_0j5 : SpanFeatureComponent (atomOwner ⟨2776,by decide⟩) 124 (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2776_0_0v (by simp) n2776_0_0t5
private theorem n2776_0_0j6 : SpanFeatureComponent (atomOwner ⟨2776,by decide⟩) 124 (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2776_0_0v (fun _ => activeSpan124) n2776_0_0t6
private theorem n2776_0_0j7 : SpanFeatureComponent (atomOwner ⟨2776,by decide⟩) 124 (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2776_0_0v (by simp) n2776_0_0t7
private theorem n2776_0_0j8 : SpanFeatureComponent (atomOwner ⟨2776,by decide⟩) 124 (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2776_0_0v (by simp) n2776_0_0t8
private theorem n2776_0_0j9 : SpanFeatureComponent (atomOwner ⟨2776,by decide⟩) 124 (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2776_0_0v (by simp) n2776_0_0t9
private theorem n2776_0_0j4 : SpanFeatureComponent (atomOwner ⟨2776,by decide⟩) 124 (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2776_valid endpointValue2777_valid endpointPass2776_4
private theorem n2776_0_0j10 : SpanFeatureComponent (atomOwner ⟨2776,by decide⟩) 124 (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2776_valid endpointValue2777_valid endpointPass2776_10
theorem atomReplay2776 : Numerics.SpanFeatureBounds (atomOwner ⟨2776,by decide⟩) (atomSpan ⟨2776,by decide⟩) (atomLeft ⟨2776,by decide⟩) (atomRight ⟨2776,by decide⟩) := by
  have hs : atomSpan ⟨2776,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2776,by decide⟩ = (⟨3530704409,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2776,by decide⟩ = (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2776_0_0j0
  · exact n2776_0_0j1
  · exact n2776_0_0j2
  · exact n2776_0_0j3
  · exact n2776_0_0j4
  · exact n2776_0_0j5
  · exact n2776_0_0j6
  · exact n2776_0_0j7
  · exact n2776_0_0j8
  · exact n2776_0_0j9
  · exact n2776_0_0j10
private theorem n2777_0_0j0 : SpanFeatureComponent (atomOwner ⟨2777,by decide⟩) 124 (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) (⟨1379221,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2777_0_0v (by simp) n2777_0_0t0
private theorem n2777_0_0j1 : SpanFeatureComponent (atomOwner ⟨2777,by decide⟩) 124 (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) (⟨1379221,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2777_0_0v (by simp) n2777_0_0t1
private theorem n2777_0_0j2 : SpanFeatureComponent (atomOwner ⟨2777,by decide⟩) 124 (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) (⟨1379221,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2777_0_0v (by simp) n2777_0_0t2
private theorem n2777_0_0j3 : SpanFeatureComponent (atomOwner ⟨2777,by decide⟩) 124 (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) (⟨1379221,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2777_0_0v (by simp) n2777_0_0t3
private theorem n2777_0_0j5 : SpanFeatureComponent (atomOwner ⟨2777,by decide⟩) 124 (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) (⟨1379221,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2777_0_0v (by simp) n2777_0_0t5
private theorem n2777_0_0j6 : SpanFeatureComponent (atomOwner ⟨2777,by decide⟩) 124 (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) (⟨1379221,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2777_0_0v (fun _ => activeSpan124) n2777_0_0t6
private theorem n2777_0_0j7 : SpanFeatureComponent (atomOwner ⟨2777,by decide⟩) 124 (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) (⟨1379221,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2777_0_0v (by simp) n2777_0_0t7
private theorem n2777_0_0j8 : SpanFeatureComponent (atomOwner ⟨2777,by decide⟩) 124 (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) (⟨1379221,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2777_0_0v (by simp) n2777_0_0t8
private theorem n2777_0_0j9 : SpanFeatureComponent (atomOwner ⟨2777,by decide⟩) 124 (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) (⟨1379221,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2777_0_0v (by simp) n2777_0_0t9
private theorem n2777_0_0j4 : SpanFeatureComponent (atomOwner ⟨2777,by decide⟩) 124 (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) (⟨1379221,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2777_valid endpointValue2778_valid endpointPass2777_4
private theorem n2777_0_0j10 : SpanFeatureComponent (atomOwner ⟨2777,by decide⟩) 124 (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) (⟨1379221,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2777_valid endpointValue2778_valid endpointPass2777_10
theorem atomReplay2777 : Numerics.SpanFeatureBounds (atomOwner ⟨2777,by decide⟩) (atomSpan ⟨2777,by decide⟩) (atomLeft ⟨2777,by decide⟩) (atomRight ⟨2777,by decide⟩) := by
  have hs : atomSpan ⟨2777,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2777,by decide⟩ = (⟨1046149667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2777,by decide⟩ = (⟨1379221,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2777_0_0j0
  · exact n2777_0_0j1
  · exact n2777_0_0j2
  · exact n2777_0_0j3
  · exact n2777_0_0j4
  · exact n2777_0_0j5
  · exact n2777_0_0j6
  · exact n2777_0_0j7
  · exact n2777_0_0j8
  · exact n2777_0_0j9
  · exact n2777_0_0j10
private theorem n2778_0_0j0 : SpanFeatureComponent (atomOwner ⟨2778,by decide⟩) 124 (⟨1379221,2211840,by decide,by decide⟩ : ℚ) (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2778_0_0v (by simp) n2778_0_0t0
private theorem n2778_0_0j1 : SpanFeatureComponent (atomOwner ⟨2778,by decide⟩) 124 (⟨1379221,2211840,by decide,by decide⟩ : ℚ) (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2778_0_0v (by simp) n2778_0_0t1
private theorem n2778_0_0j2 : SpanFeatureComponent (atomOwner ⟨2778,by decide⟩) 124 (⟨1379221,2211840,by decide,by decide⟩ : ℚ) (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2778_0_0v (by simp) n2778_0_0t2
private theorem n2778_0_0j3 : SpanFeatureComponent (atomOwner ⟨2778,by decide⟩) 124 (⟨1379221,2211840,by decide,by decide⟩ : ℚ) (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2778_0_0v (by simp) n2778_0_0t3
private theorem n2778_0_0j5 : SpanFeatureComponent (atomOwner ⟨2778,by decide⟩) 124 (⟨1379221,2211840,by decide,by decide⟩ : ℚ) (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2778_0_0v (by simp) n2778_0_0t5
private theorem n2778_0_0j6 : SpanFeatureComponent (atomOwner ⟨2778,by decide⟩) 124 (⟨1379221,2211840,by decide,by decide⟩ : ℚ) (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2778_0_0v (fun _ => activeSpan124) n2778_0_0t6
private theorem n2778_0_0j7 : SpanFeatureComponent (atomOwner ⟨2778,by decide⟩) 124 (⟨1379221,2211840,by decide,by decide⟩ : ℚ) (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2778_0_0v (by simp) n2778_0_0t7
private theorem n2778_0_0j8 : SpanFeatureComponent (atomOwner ⟨2778,by decide⟩) 124 (⟨1379221,2211840,by decide,by decide⟩ : ℚ) (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2778_0_0v (by simp) n2778_0_0t8
private theorem n2778_0_0j9 : SpanFeatureComponent (atomOwner ⟨2778,by decide⟩) 124 (⟨1379221,2211840,by decide,by decide⟩ : ℚ) (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2778_0_0v (by simp) n2778_0_0t9
private theorem n2778_0_0j4 : SpanFeatureComponent (atomOwner ⟨2778,by decide⟩) 124 (⟨1379221,2211840,by decide,by decide⟩ : ℚ) (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2778_valid endpointValue2779_valid endpointPass2778_4
private theorem n2778_0_0j10 : SpanFeatureComponent (atomOwner ⟨2778,by decide⟩) 124 (⟨1379221,2211840,by decide,by decide⟩ : ℚ) (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2778_valid endpointValue2779_valid endpointPass2778_10
theorem atomReplay2778 : Numerics.SpanFeatureBounds (atomOwner ⟨2778,by decide⟩) (atomSpan ⟨2778,by decide⟩) (atomLeft ⟨2778,by decide⟩) (atomRight ⟨2778,by decide⟩) := by
  have hs : atomSpan ⟨2778,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2778,by decide⟩ = (⟨1379221,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2778,by decide⟩ = (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2778_0_0j0
  · exact n2778_0_0j1
  · exact n2778_0_0j2
  · exact n2778_0_0j3
  · exact n2778_0_0j4
  · exact n2778_0_0j5
  · exact n2778_0_0j6
  · exact n2778_0_0j7
  · exact n2778_0_0j8
  · exact n2778_0_0j9
  · exact n2778_0_0j10
private theorem n2779_0_0j0 : SpanFeatureComponent (atomOwner ⟨2779,by decide⟩) 124 (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) (⟨5230973,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2779_0_0v (by simp) n2779_0_0t0
private theorem n2779_0_0j1 : SpanFeatureComponent (atomOwner ⟨2779,by decide⟩) 124 (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) (⟨5230973,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2779_0_0v (by simp) n2779_0_0t1
private theorem n2779_0_0j2 : SpanFeatureComponent (atomOwner ⟨2779,by decide⟩) 124 (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) (⟨5230973,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2779_0_0v (by simp) n2779_0_0t2
private theorem n2779_0_0j3 : SpanFeatureComponent (atomOwner ⟨2779,by decide⟩) 124 (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) (⟨5230973,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2779_0_0v (by simp) n2779_0_0t3
private theorem n2779_0_0j5 : SpanFeatureComponent (atomOwner ⟨2779,by decide⟩) 124 (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) (⟨5230973,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2779_0_0v (by simp) n2779_0_0t5
private theorem n2779_0_0j6 : SpanFeatureComponent (atomOwner ⟨2779,by decide⟩) 124 (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) (⟨5230973,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2779_0_0v (fun _ => activeSpan124) n2779_0_0t6
private theorem n2779_0_0j7 : SpanFeatureComponent (atomOwner ⟨2779,by decide⟩) 124 (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) (⟨5230973,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2779_0_0v (by simp) n2779_0_0t7
private theorem n2779_0_0j8 : SpanFeatureComponent (atomOwner ⟨2779,by decide⟩) 124 (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) (⟨5230973,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2779_0_0v (by simp) n2779_0_0t8
private theorem n2779_0_0j9 : SpanFeatureComponent (atomOwner ⟨2779,by decide⟩) 124 (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) (⟨5230973,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2779_0_0v (by simp) n2779_0_0t9
private theorem n2779_0_0j4 : SpanFeatureComponent (atomOwner ⟨2779,by decide⟩) 124 (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) (⟨5230973,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2779_valid endpointValue2780_valid endpointPass2779_4
private theorem n2779_0_0j10 : SpanFeatureComponent (atomOwner ⟨2779,by decide⟩) 124 (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) (⟨5230973,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2779_valid endpointValue2780_valid endpointPass2779_10
theorem atomReplay2779 : Numerics.SpanFeatureBounds (atomOwner ⟨2779,by decide⟩) (atomSpan ⟨2779,by decide⟩) (atomLeft ⟨2779,by decide⟩) (atomRight ⟨2779,by decide⟩) := by
  have hs : atomSpan ⟨2779,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2779,by decide⟩ = (⟨28246850479,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2779,by decide⟩ = (⟨5230973,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2779_0_0j0
  · exact n2779_0_0j1
  · exact n2779_0_0j2
  · exact n2779_0_0j3
  · exact n2779_0_0j4
  · exact n2779_0_0j5
  · exact n2779_0_0j6
  · exact n2779_0_0j7
  · exact n2779_0_0j8
  · exact n2779_0_0j9
  · exact n2779_0_0j10
private theorem n2780_0_0j0 : SpanFeatureComponent (atomOwner ⟨2780,by decide⟩) 124 (⟨5230973,8388608,by decide,by decide⟩ : ℚ) (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2780_0_0v (by simp) n2780_0_0t0
private theorem n2780_0_0j1 : SpanFeatureComponent (atomOwner ⟨2780,by decide⟩) 124 (⟨5230973,8388608,by decide,by decide⟩ : ℚ) (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2780_0_0v (by simp) n2780_0_0t1
private theorem n2780_0_0j2 : SpanFeatureComponent (atomOwner ⟨2780,by decide⟩) 124 (⟨5230973,8388608,by decide,by decide⟩ : ℚ) (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2780_0_0v (by simp) n2780_0_0t2
private theorem n2780_0_0j3 : SpanFeatureComponent (atomOwner ⟨2780,by decide⟩) 124 (⟨5230973,8388608,by decide,by decide⟩ : ℚ) (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2780_0_0v (by simp) n2780_0_0t3
private theorem n2780_0_0j5 : SpanFeatureComponent (atomOwner ⟨2780,by decide⟩) 124 (⟨5230973,8388608,by decide,by decide⟩ : ℚ) (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2780_0_0v (by simp) n2780_0_0t5
private theorem n2780_0_0j6 : SpanFeatureComponent (atomOwner ⟨2780,by decide⟩) 124 (⟨5230973,8388608,by decide,by decide⟩ : ℚ) (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2780_0_0v (fun _ => activeSpan124) n2780_0_0t6
private theorem n2780_0_0j7 : SpanFeatureComponent (atomOwner ⟨2780,by decide⟩) 124 (⟨5230973,8388608,by decide,by decide⟩ : ℚ) (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2780_0_0v (by simp) n2780_0_0t7
private theorem n2780_0_0j8 : SpanFeatureComponent (atomOwner ⟨2780,by decide⟩) 124 (⟨5230973,8388608,by decide,by decide⟩ : ℚ) (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2780_0_0v (by simp) n2780_0_0t8
private theorem n2780_0_0j9 : SpanFeatureComponent (atomOwner ⟨2780,by decide⟩) 124 (⟨5230973,8388608,by decide,by decide⟩ : ℚ) (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2780_0_0v (by simp) n2780_0_0t9
private theorem n2780_0_0j4 : SpanFeatureComponent (atomOwner ⟨2780,by decide⟩) 124 (⟨5230973,8388608,by decide,by decide⟩ : ℚ) (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2780_valid endpointValue2781_valid endpointPass2780_4
private theorem n2780_0_0j10 : SpanFeatureComponent (atomOwner ⟨2780,by decide⟩) 124 (⟨5230973,8388608,by decide,by decide⟩ : ℚ) (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2780_valid endpointValue2781_valid endpointPass2780_10
theorem atomReplay2780 : Numerics.SpanFeatureBounds (atomOwner ⟨2780,by decide⟩) (atomSpan ⟨2780,by decide⟩) (atomLeft ⟨2780,by decide⟩) (atomRight ⟨2780,by decide⟩) := by
  have hs : atomSpan ⟨2780,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2780,by decide⟩ = (⟨5230973,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2780,by decide⟩ = (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2780_0_0j0
  · exact n2780_0_0j1
  · exact n2780_0_0j2
  · exact n2780_0_0j3
  · exact n2780_0_0j4
  · exact n2780_0_0j5
  · exact n2780_0_0j6
  · exact n2780_0_0j7
  · exact n2780_0_0j8
  · exact n2780_0_0j9
  · exact n2780_0_0j10
private theorem n2781_0_0j0 : SpanFeatureComponent (atomOwner ⟨2781,by decide⟩) 124 (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) (⟨441375931,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2781_0_0v (by simp) n2781_0_0t0
private theorem n2781_0_0j1 : SpanFeatureComponent (atomOwner ⟨2781,by decide⟩) 124 (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) (⟨441375931,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2781_0_0v (by simp) n2781_0_0t1
private theorem n2781_0_0j2 : SpanFeatureComponent (atomOwner ⟨2781,by decide⟩) 124 (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) (⟨441375931,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2781_0_0v (by simp) n2781_0_0t2
private theorem n2781_0_0j3 : SpanFeatureComponent (atomOwner ⟨2781,by decide⟩) 124 (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) (⟨441375931,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2781_0_0v (by simp) n2781_0_0t3
private theorem n2781_0_0j5 : SpanFeatureComponent (atomOwner ⟨2781,by decide⟩) 124 (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) (⟨441375931,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2781_0_0v (by simp) n2781_0_0t5
private theorem n2781_0_0j6 : SpanFeatureComponent (atomOwner ⟨2781,by decide⟩) 124 (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) (⟨441375931,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2781_0_0v (fun _ => activeSpan124) n2781_0_0t6
private theorem n2781_0_0j7 : SpanFeatureComponent (atomOwner ⟨2781,by decide⟩) 124 (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) (⟨441375931,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2781_0_0v (by simp) n2781_0_0t7
private theorem n2781_0_0j8 : SpanFeatureComponent (atomOwner ⟨2781,by decide⟩) 124 (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) (⟨441375931,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2781_0_0v (by simp) n2781_0_0t8
private theorem n2781_0_0j9 : SpanFeatureComponent (atomOwner ⟨2781,by decide⟩) 124 (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) (⟨441375931,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2781_0_0v (by simp) n2781_0_0t9
private theorem n2781_0_0j4 : SpanFeatureComponent (atomOwner ⟨2781,by decide⟩) 124 (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) (⟨441375931,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2781_valid endpointValue2782_valid endpointPass2781_4
private theorem n2781_0_0j10 : SpanFeatureComponent (atomOwner ⟨2781,by decide⟩) 124 (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) (⟨441375931,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2781_valid endpointValue2782_valid endpointPass2781_10
theorem atomReplay2781 : Numerics.SpanFeatureBounds (atomOwner ⟨2781,by decide⟩) (atomSpan ⟨2781,by decide⟩) (atomLeft ⟨2781,by decide⟩) (atomRight ⟨2781,by decide⟩) := by
  have hs : atomSpan ⟨2781,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2781,by decide⟩ = (⟨28247657237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2781,by decide⟩ = (⟨441375931,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2781_0_0j0
  · exact n2781_0_0j1
  · exact n2781_0_0j2
  · exact n2781_0_0j3
  · exact n2781_0_0j4
  · exact n2781_0_0j5
  · exact n2781_0_0j6
  · exact n2781_0_0j7
  · exact n2781_0_0j8
  · exact n2781_0_0j9
  · exact n2781_0_0j10
private theorem n2782_0_0j0 : SpanFeatureComponent (atomOwner ⟨2782,by decide⟩) 124 (⟨441375931,707788800,by decide,by decide⟩ : ℚ) (⟨209247861,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2782_0_0v (by simp) n2782_0_0t0
private theorem n2782_0_0j1 : SpanFeatureComponent (atomOwner ⟨2782,by decide⟩) 124 (⟨441375931,707788800,by decide,by decide⟩ : ℚ) (⟨209247861,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2782_0_0v (by simp) n2782_0_0t1
private theorem n2782_0_0j2 : SpanFeatureComponent (atomOwner ⟨2782,by decide⟩) 124 (⟨441375931,707788800,by decide,by decide⟩ : ℚ) (⟨209247861,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2782_0_0v (by simp) n2782_0_0t2
private theorem n2782_0_0j3 : SpanFeatureComponent (atomOwner ⟨2782,by decide⟩) 124 (⟨441375931,707788800,by decide,by decide⟩ : ℚ) (⟨209247861,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2782_0_0v (by simp) n2782_0_0t3
private theorem n2782_0_0j5 : SpanFeatureComponent (atomOwner ⟨2782,by decide⟩) 124 (⟨441375931,707788800,by decide,by decide⟩ : ℚ) (⟨209247861,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2782_0_0v (by simp) n2782_0_0t5
private theorem n2782_0_0j6 : SpanFeatureComponent (atomOwner ⟨2782,by decide⟩) 124 (⟨441375931,707788800,by decide,by decide⟩ : ℚ) (⟨209247861,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2782_0_0v (fun _ => activeSpan124) n2782_0_0t6
private theorem n2782_0_0j7 : SpanFeatureComponent (atomOwner ⟨2782,by decide⟩) 124 (⟨441375931,707788800,by decide,by decide⟩ : ℚ) (⟨209247861,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2782_0_0v (by simp) n2782_0_0t7
private theorem n2782_0_0j8 : SpanFeatureComponent (atomOwner ⟨2782,by decide⟩) 124 (⟨441375931,707788800,by decide,by decide⟩ : ℚ) (⟨209247861,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2782_0_0v (by simp) n2782_0_0t8
private theorem n2782_0_0j9 : SpanFeatureComponent (atomOwner ⟨2782,by decide⟩) 124 (⟨441375931,707788800,by decide,by decide⟩ : ℚ) (⟨209247861,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2782_0_0v (by simp) n2782_0_0t9
private theorem n2782_0_0j4 : SpanFeatureComponent (atomOwner ⟨2782,by decide⟩) 124 (⟨441375931,707788800,by decide,by decide⟩ : ℚ) (⟨209247861,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2782_valid endpointValue2783_valid endpointPass2782_4
private theorem n2782_0_0j10 : SpanFeatureComponent (atomOwner ⟨2782,by decide⟩) 124 (⟨441375931,707788800,by decide,by decide⟩ : ℚ) (⟨209247861,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2782_valid endpointValue2783_valid endpointPass2782_10
theorem atomReplay2782 : Numerics.SpanFeatureBounds (atomOwner ⟨2782,by decide⟩) (atomSpan ⟨2782,by decide⟩) (atomLeft ⟨2782,by decide⟩) (atomRight ⟨2782,by decide⟩) := by
  have hs : atomSpan ⟨2782,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2782,by decide⟩ = (⟨441375931,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2782,by decide⟩ = (⟨209247861,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2782_0_0j0
  · exact n2782_0_0j1
  · exact n2782_0_0j2
  · exact n2782_0_0j3
  · exact n2782_0_0j4
  · exact n2782_0_0j5
  · exact n2782_0_0j6
  · exact n2782_0_0j7
  · exact n2782_0_0j8
  · exact n2782_0_0j9
  · exact n2782_0_0j10
private theorem n2783_0_0j0 : SpanFeatureComponent (atomOwner ⟨2783,by decide⟩) 124 (⟨209247861,335544320,by decide,by decide⟩ : ℚ) (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2783_0_0v (by simp) n2783_0_0t0
private theorem n2783_0_0j1 : SpanFeatureComponent (atomOwner ⟨2783,by decide⟩) 124 (⟨209247861,335544320,by decide,by decide⟩ : ℚ) (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2783_0_0v (by simp) n2783_0_0t1
private theorem n2783_0_0j2 : SpanFeatureComponent (atomOwner ⟨2783,by decide⟩) 124 (⟨209247861,335544320,by decide,by decide⟩ : ℚ) (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2783_0_0v (by simp) n2783_0_0t2
private theorem n2783_0_0j3 : SpanFeatureComponent (atomOwner ⟨2783,by decide⟩) 124 (⟨209247861,335544320,by decide,by decide⟩ : ℚ) (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2783_0_0v (by simp) n2783_0_0t3
private theorem n2783_0_0j5 : SpanFeatureComponent (atomOwner ⟨2783,by decide⟩) 124 (⟨209247861,335544320,by decide,by decide⟩ : ℚ) (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2783_0_0v (by simp) n2783_0_0t5
private theorem n2783_0_0j6 : SpanFeatureComponent (atomOwner ⟨2783,by decide⟩) 124 (⟨209247861,335544320,by decide,by decide⟩ : ℚ) (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2783_0_0v (fun _ => activeSpan124) n2783_0_0t6
private theorem n2783_0_0j7 : SpanFeatureComponent (atomOwner ⟨2783,by decide⟩) 124 (⟨209247861,335544320,by decide,by decide⟩ : ℚ) (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2783_0_0v (by simp) n2783_0_0t7
private theorem n2783_0_0j8 : SpanFeatureComponent (atomOwner ⟨2783,by decide⟩) 124 (⟨209247861,335544320,by decide,by decide⟩ : ℚ) (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2783_0_0v (by simp) n2783_0_0t8
private theorem n2783_0_0j9 : SpanFeatureComponent (atomOwner ⟨2783,by decide⟩) 124 (⟨209247861,335544320,by decide,by decide⟩ : ℚ) (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2783_0_0v (by simp) n2783_0_0t9
private theorem n2783_0_0j4 : SpanFeatureComponent (atomOwner ⟨2783,by decide⟩) 124 (⟨209247861,335544320,by decide,by decide⟩ : ℚ) (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2783_valid endpointValue2784_valid endpointPass2783_4
private theorem n2783_0_0j10 : SpanFeatureComponent (atomOwner ⟨2783,by decide⟩) 124 (⟨209247861,335544320,by decide,by decide⟩ : ℚ) (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2783_valid endpointValue2784_valid endpointPass2783_10
theorem atomReplay2783 : Numerics.SpanFeatureBounds (atomOwner ⟨2783,by decide⟩) (atomSpan ⟨2783,by decide⟩) (atomLeft ⟨2783,by decide⟩) (atomRight ⟨2783,by decide⟩) := by
  have hs : atomSpan ⟨2783,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2783,by decide⟩ = (⟨209247861,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2783,by decide⟩ = (⟨3531107773,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2783_0_0j0
  · exact n2783_0_0j1
  · exact n2783_0_0j2
  · exact n2783_0_0j3
  · exact n2783_0_0j4
  · exact n2783_0_0j5
  · exact n2783_0_0j6
  · exact n2783_0_0j7
  · exact n2783_0_0j8
  · exact n2783_0_0j9
  · exact n2783_0_0j10

theorem replayPart86 : CoversIndices AtomReplayed 2752 2784 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2752 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2752
  · intro h
    exact atomReplay2753
  · intro h
    exact atomReplay2754
  · intro h
    exact atomReplay2755
  · intro h
    exact atomReplay2756
  · intro h
    exact atomReplay2757
  · intro h
    exact atomReplay2758
  · intro h
    exact atomReplay2759
  · intro h
    exact atomReplay2760
  · intro h
    exact atomReplay2761
  · intro h
    exact atomReplay2762
  · intro h
    exact atomReplay2763
  · intro h
    exact atomReplay2764
  · intro h
    exact atomReplay2765
  · intro h
    exact atomReplay2766
  · intro h
    exact atomReplay2767
  · intro h
    exact atomReplay2768
  · intro h
    exact atomReplay2769
  · intro h
    exact atomReplay2770
  · intro h
    exact atomReplay2771
  · intro h
    exact atomReplay2772
  · intro h
    exact atomReplay2773
  · intro h
    exact atomReplay2774
  · intro h
    exact atomReplay2775
  · intro h
    exact atomReplay2776
  · intro h
    exact atomReplay2777
  · intro h
    exact atomReplay2778
  · intro h
    exact atomReplay2779
  · intro h
    exact atomReplay2780
  · intro h
    exact atomReplay2781
  · intro h
    exact atomReplay2782
  · intro h
    exact atomReplay2783
end Frankl.CertificateFeature
