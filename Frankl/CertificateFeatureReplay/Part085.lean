import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part085
import Frankl.CertificateFeatureReplay.Part083
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2720_0_0j0 : SpanFeatureComponent (atomOwner ⟨2720,by decide⟩) 124 (⟨5226303,8388608,by decide,by decide⟩ : ℚ) (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2720_0_0v (by simp) n2720_0_0t0
private theorem n2720_0_0j1 : SpanFeatureComponent (atomOwner ⟨2720,by decide⟩) 124 (⟨5226303,8388608,by decide,by decide⟩ : ℚ) (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2720_0_0v (by simp) n2720_0_0t1
private theorem n2720_0_0j2 : SpanFeatureComponent (atomOwner ⟨2720,by decide⟩) 124 (⟨5226303,8388608,by decide,by decide⟩ : ℚ) (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2720_0_0v (by simp) n2720_0_0t2
private theorem n2720_0_0j3 : SpanFeatureComponent (atomOwner ⟨2720,by decide⟩) 124 (⟨5226303,8388608,by decide,by decide⟩ : ℚ) (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2720_0_0v (by simp) n2720_0_0t3
private theorem n2720_0_0j5 : SpanFeatureComponent (atomOwner ⟨2720,by decide⟩) 124 (⟨5226303,8388608,by decide,by decide⟩ : ℚ) (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2720_0_0v (by simp) n2720_0_0t5
private theorem n2720_0_0j6 : SpanFeatureComponent (atomOwner ⟨2720,by decide⟩) 124 (⟨5226303,8388608,by decide,by decide⟩ : ℚ) (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2720_0_0v (fun _ => activeSpan124) n2720_0_0t6
private theorem n2720_0_0j7 : SpanFeatureComponent (atomOwner ⟨2720,by decide⟩) 124 (⟨5226303,8388608,by decide,by decide⟩ : ℚ) (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2720_0_0v (by simp) n2720_0_0t7
private theorem n2720_0_0j8 : SpanFeatureComponent (atomOwner ⟨2720,by decide⟩) 124 (⟨5226303,8388608,by decide,by decide⟩ : ℚ) (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2720_0_0v (by simp) n2720_0_0t8
private theorem n2720_0_0j9 : SpanFeatureComponent (atomOwner ⟨2720,by decide⟩) 124 (⟨5226303,8388608,by decide,by decide⟩ : ℚ) (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2720_0_0v (by simp) n2720_0_0t9
private theorem n2720_0_0j4 : SpanFeatureComponent (atomOwner ⟨2720,by decide⟩) 124 (⟨5226303,8388608,by decide,by decide⟩ : ℚ) (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2720_valid endpointValue2721_valid endpointPass2720_4
private theorem n2720_0_0j10 : SpanFeatureComponent (atomOwner ⟨2720,by decide⟩) 124 (⟨5226303,8388608,by decide,by decide⟩ : ℚ) (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2720_valid endpointValue2721_valid endpointPass2720_10
theorem atomReplay2720 : Numerics.SpanFeatureBounds (atomOwner ⟨2720,by decide⟩) (atomSpan ⟨2720,by decide⟩) (atomLeft ⟨2720,by decide⟩) (atomRight ⟨2720,by decide⟩) := by
  have hs : atomSpan ⟨2720,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2720,by decide⟩ = (⟨5226303,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2720,by decide⟩ = (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2720_0_0j0
  · exact n2720_0_0j1
  · exact n2720_0_0j2
  · exact n2720_0_0j3
  · exact n2720_0_0j4
  · exact n2720_0_0j5
  · exact n2720_0_0j6
  · exact n2720_0_0j7
  · exact n2720_0_0j8
  · exact n2720_0_0j9
  · exact n2720_0_0j10
private theorem n2721_0_0j0 : SpanFeatureComponent (atomOwner ⟨2721,by decide⟩) 124 (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) (⟨55122857,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2721_0_0v (by simp) n2721_0_0t0
private theorem n2721_0_0j1 : SpanFeatureComponent (atomOwner ⟨2721,by decide⟩) 124 (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) (⟨55122857,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2721_0_0v (by simp) n2721_0_0t1
private theorem n2721_0_0j2 : SpanFeatureComponent (atomOwner ⟨2721,by decide⟩) 124 (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) (⟨55122857,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2721_0_0v (by simp) n2721_0_0t2
private theorem n2721_0_0j3 : SpanFeatureComponent (atomOwner ⟨2721,by decide⟩) 124 (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) (⟨55122857,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2721_0_0v (by simp) n2721_0_0t3
private theorem n2721_0_0j5 : SpanFeatureComponent (atomOwner ⟨2721,by decide⟩) 124 (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) (⟨55122857,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2721_0_0v (by simp) n2721_0_0t5
private theorem n2721_0_0j6 : SpanFeatureComponent (atomOwner ⟨2721,by decide⟩) 124 (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) (⟨55122857,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2721_0_0v (fun _ => activeSpan124) n2721_0_0t6
private theorem n2721_0_0j7 : SpanFeatureComponent (atomOwner ⟨2721,by decide⟩) 124 (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) (⟨55122857,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2721_0_0v (by simp) n2721_0_0t7
private theorem n2721_0_0j8 : SpanFeatureComponent (atomOwner ⟨2721,by decide⟩) 124 (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) (⟨55122857,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2721_0_0v (by simp) n2721_0_0t8
private theorem n2721_0_0j9 : SpanFeatureComponent (atomOwner ⟨2721,by decide⟩) 124 (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) (⟨55122857,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2721_0_0v (by simp) n2721_0_0t9
private theorem n2721_0_0j4 : SpanFeatureComponent (atomOwner ⟨2721,by decide⟩) 124 (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) (⟨55122857,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2721_valid endpointValue2722_valid endpointPass2721_4
private theorem n2721_0_0j10 : SpanFeatureComponent (atomOwner ⟨2721,by decide⟩) 124 (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) (⟨55122857,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2721_valid endpointValue2722_valid endpointPass2721_10
theorem atomReplay2721 : Numerics.SpanFeatureBounds (atomOwner ⟨2721,by decide⟩) (atomSpan ⟨2721,by decide⟩) (atomLeft ⟨2721,by decide⟩) (atomRight ⟨2721,by decide⟩) := by
  have hs : atomSpan ⟨2721,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2721,by decide⟩ = (⟨28222469657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2721,by decide⟩ = (⟨55122857,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2721_0_0j0
  · exact n2721_0_0j1
  · exact n2721_0_0j2
  · exact n2721_0_0j3
  · exact n2721_0_0j4
  · exact n2721_0_0j5
  · exact n2721_0_0j6
  · exact n2721_0_0j7
  · exact n2721_0_0j8
  · exact n2721_0_0j9
  · exact n2721_0_0j10
private theorem n2722_0_0j0 : SpanFeatureComponent (atomOwner ⟨2722,by decide⟩) 124 (⟨55122857,88473600,by decide,by decide⟩ : ℚ) (⟨41812349,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2722_0_0v (by simp) n2722_0_0t0
private theorem n2722_0_0j1 : SpanFeatureComponent (atomOwner ⟨2722,by decide⟩) 124 (⟨55122857,88473600,by decide,by decide⟩ : ℚ) (⟨41812349,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2722_0_0v (by simp) n2722_0_0t1
private theorem n2722_0_0j2 : SpanFeatureComponent (atomOwner ⟨2722,by decide⟩) 124 (⟨55122857,88473600,by decide,by decide⟩ : ℚ) (⟨41812349,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2722_0_0v (by simp) n2722_0_0t2
private theorem n2722_0_0j3 : SpanFeatureComponent (atomOwner ⟨2722,by decide⟩) 124 (⟨55122857,88473600,by decide,by decide⟩ : ℚ) (⟨41812349,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2722_0_0v (by simp) n2722_0_0t3
private theorem n2722_0_0j5 : SpanFeatureComponent (atomOwner ⟨2722,by decide⟩) 124 (⟨55122857,88473600,by decide,by decide⟩ : ℚ) (⟨41812349,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2722_0_0v (by simp) n2722_0_0t5
private theorem n2722_0_0j6 : SpanFeatureComponent (atomOwner ⟨2722,by decide⟩) 124 (⟨55122857,88473600,by decide,by decide⟩ : ℚ) (⟨41812349,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2722_0_0v (fun _ => activeSpan124) n2722_0_0t6
private theorem n2722_0_0j7 : SpanFeatureComponent (atomOwner ⟨2722,by decide⟩) 124 (⟨55122857,88473600,by decide,by decide⟩ : ℚ) (⟨41812349,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2722_0_0v (by simp) n2722_0_0t7
private theorem n2722_0_0j8 : SpanFeatureComponent (atomOwner ⟨2722,by decide⟩) 124 (⟨55122857,88473600,by decide,by decide⟩ : ℚ) (⟨41812349,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2722_0_0v (by simp) n2722_0_0t8
private theorem n2722_0_0j9 : SpanFeatureComponent (atomOwner ⟨2722,by decide⟩) 124 (⟨55122857,88473600,by decide,by decide⟩ : ℚ) (⟨41812349,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2722_0_0v (by simp) n2722_0_0t9
private theorem n2722_0_0j4 : SpanFeatureComponent (atomOwner ⟨2722,by decide⟩) 124 (⟨55122857,88473600,by decide,by decide⟩ : ℚ) (⟨41812349,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2722_valid endpointValue2723_valid endpointPass2722_4
private theorem n2722_0_0j10 : SpanFeatureComponent (atomOwner ⟨2722,by decide⟩) 124 (⟨55122857,88473600,by decide,by decide⟩ : ℚ) (⟨41812349,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2722_valid endpointValue2723_valid endpointPass2722_10
theorem atomReplay2722 : Numerics.SpanFeatureBounds (atomOwner ⟨2722,by decide⟩) (atomSpan ⟨2722,by decide⟩) (atomLeft ⟨2722,by decide⟩) (atomRight ⟨2722,by decide⟩) := by
  have hs : atomSpan ⟨2722,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2722,by decide⟩ = (⟨55122857,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2722,by decide⟩ = (⟨41812349,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2722_0_0j0
  · exact n2722_0_0j1
  · exact n2722_0_0j2
  · exact n2722_0_0j3
  · exact n2722_0_0j4
  · exact n2722_0_0j5
  · exact n2722_0_0j6
  · exact n2722_0_0j7
  · exact n2722_0_0j8
  · exact n2722_0_0j9
  · exact n2722_0_0j10
private theorem n2723_0_0j0 : SpanFeatureComponent (atomOwner ⟨2723,by decide⟩) 124 (⟨41812349,67108864,by decide,by decide⟩ : ℚ) (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2723_0_0v (by simp) n2723_0_0t0
private theorem n2723_0_0j1 : SpanFeatureComponent (atomOwner ⟨2723,by decide⟩) 124 (⟨41812349,67108864,by decide,by decide⟩ : ℚ) (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2723_0_0v (by simp) n2723_0_0t1
private theorem n2723_0_0j2 : SpanFeatureComponent (atomOwner ⟨2723,by decide⟩) 124 (⟨41812349,67108864,by decide,by decide⟩ : ℚ) (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2723_0_0v (by simp) n2723_0_0t2
private theorem n2723_0_0j3 : SpanFeatureComponent (atomOwner ⟨2723,by decide⟩) 124 (⟨41812349,67108864,by decide,by decide⟩ : ℚ) (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2723_0_0v (by simp) n2723_0_0t3
private theorem n2723_0_0j5 : SpanFeatureComponent (atomOwner ⟨2723,by decide⟩) 124 (⟨41812349,67108864,by decide,by decide⟩ : ℚ) (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2723_0_0v (by simp) n2723_0_0t5
private theorem n2723_0_0j6 : SpanFeatureComponent (atomOwner ⟨2723,by decide⟩) 124 (⟨41812349,67108864,by decide,by decide⟩ : ℚ) (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2723_0_0v (fun _ => activeSpan124) n2723_0_0t6
private theorem n2723_0_0j7 : SpanFeatureComponent (atomOwner ⟨2723,by decide⟩) 124 (⟨41812349,67108864,by decide,by decide⟩ : ℚ) (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2723_0_0v (by simp) n2723_0_0t7
private theorem n2723_0_0j8 : SpanFeatureComponent (atomOwner ⟨2723,by decide⟩) 124 (⟨41812349,67108864,by decide,by decide⟩ : ℚ) (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2723_0_0v (by simp) n2723_0_0t8
private theorem n2723_0_0j9 : SpanFeatureComponent (atomOwner ⟨2723,by decide⟩) 124 (⟨41812349,67108864,by decide,by decide⟩ : ℚ) (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2723_0_0v (by simp) n2723_0_0t9
private theorem n2723_0_0j4 : SpanFeatureComponent (atomOwner ⟨2723,by decide⟩) 124 (⟨41812349,67108864,by decide,by decide⟩ : ℚ) (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2723_valid endpointValue2724_valid endpointPass2723_4
private theorem n2723_0_0j10 : SpanFeatureComponent (atomOwner ⟨2723,by decide⟩) 124 (⟨41812349,67108864,by decide,by decide⟩ : ℚ) (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2723_valid endpointValue2724_valid endpointPass2723_10
theorem atomReplay2723 : Numerics.SpanFeatureBounds (atomOwner ⟨2723,by decide⟩) (atomSpan ⟨2723,by decide⟩) (atomLeft ⟨2723,by decide⟩) (atomRight ⟨2723,by decide⟩) := by
  have hs : atomSpan ⟨2723,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2723,by decide⟩ = (⟨41812349,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2723,by decide⟩ = (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2723_0_0j0
  · exact n2723_0_0j1
  · exact n2723_0_0j2
  · exact n2723_0_0j3
  · exact n2723_0_0j4
  · exact n2723_0_0j5
  · exact n2723_0_0j6
  · exact n2723_0_0j7
  · exact n2723_0_0j8
  · exact n2723_0_0j9
  · exact n2723_0_0j10
private theorem n2724_0_0j0 : SpanFeatureComponent (atomOwner ⟨2724,by decide⟩) 124 (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2724_0_0v (by simp) n2724_0_0t0
private theorem n2724_0_0j1 : SpanFeatureComponent (atomOwner ⟨2724,by decide⟩) 124 (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2724_0_0v (by simp) n2724_0_0t1
private theorem n2724_0_0j2 : SpanFeatureComponent (atomOwner ⟨2724,by decide⟩) 124 (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2724_0_0v (by simp) n2724_0_0t2
private theorem n2724_0_0j3 : SpanFeatureComponent (atomOwner ⟨2724,by decide⟩) 124 (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2724_0_0v (by simp) n2724_0_0t3
private theorem n2724_0_0j5 : SpanFeatureComponent (atomOwner ⟨2724,by decide⟩) 124 (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2724_0_0v (by simp) n2724_0_0t5
private theorem n2724_0_0j6 : SpanFeatureComponent (atomOwner ⟨2724,by decide⟩) 124 (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2724_0_0v (fun _ => activeSpan124) n2724_0_0t6
private theorem n2724_0_0j7 : SpanFeatureComponent (atomOwner ⟨2724,by decide⟩) 124 (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2724_0_0v (by simp) n2724_0_0t7
private theorem n2724_0_0j8 : SpanFeatureComponent (atomOwner ⟨2724,by decide⟩) 124 (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2724_0_0v (by simp) n2724_0_0t8
private theorem n2724_0_0j9 : SpanFeatureComponent (atomOwner ⟨2724,by decide⟩) 124 (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2724_0_0v (by simp) n2724_0_0t9
private theorem n2724_0_0j4 : SpanFeatureComponent (atomOwner ⟨2724,by decide⟩) 124 (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2724_valid endpointValue2725_valid endpointPass2724_4
private theorem n2724_0_0j10 : SpanFeatureComponent (atomOwner ⟨2724,by decide⟩) 124 (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2724_valid endpointValue2725_valid endpointPass2724_10
theorem atomReplay2724 : Numerics.SpanFeatureBounds (atomOwner ⟨2724,by decide⟩) (atomSpan ⟨2724,by decide⟩) (atomLeft ⟨2724,by decide⟩) (atomRight ⟨2724,by decide⟩) := by
  have hs : atomSpan ⟨2724,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2724,by decide⟩ = (⟨3527971003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2724,by decide⟩ = (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2724_0_0j0
  · exact n2724_0_0j1
  · exact n2724_0_0j2
  · exact n2724_0_0j3
  · exact n2724_0_0j4
  · exact n2724_0_0j5
  · exact n2724_0_0j6
  · exact n2724_0_0j7
  · exact n2724_0_0j8
  · exact n2724_0_0j9
  · exact n2724_0_0j10
private theorem n2725_0_0j0 : SpanFeatureComponent (atomOwner ⟨2725,by decide⟩) 124 (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) (⟨16333699,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2725_0_0v (by simp) n2725_0_0t0
private theorem n2725_0_0j1 : SpanFeatureComponent (atomOwner ⟨2725,by decide⟩) 124 (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) (⟨16333699,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2725_0_0v (by simp) n2725_0_0t1
private theorem n2725_0_0j2 : SpanFeatureComponent (atomOwner ⟨2725,by decide⟩) 124 (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) (⟨16333699,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2725_0_0v (by simp) n2725_0_0t2
private theorem n2725_0_0j3 : SpanFeatureComponent (atomOwner ⟨2725,by decide⟩) 124 (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) (⟨16333699,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2725_0_0v (by simp) n2725_0_0t3
private theorem n2725_0_0j5 : SpanFeatureComponent (atomOwner ⟨2725,by decide⟩) 124 (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) (⟨16333699,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2725_0_0v (by simp) n2725_0_0t5
private theorem n2725_0_0j6 : SpanFeatureComponent (atomOwner ⟨2725,by decide⟩) 124 (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) (⟨16333699,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2725_0_0v (fun _ => activeSpan124) n2725_0_0t6
private theorem n2725_0_0j7 : SpanFeatureComponent (atomOwner ⟨2725,by decide⟩) 124 (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) (⟨16333699,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2725_0_0v (by simp) n2725_0_0t7
private theorem n2725_0_0j8 : SpanFeatureComponent (atomOwner ⟨2725,by decide⟩) 124 (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) (⟨16333699,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2725_0_0v (by simp) n2725_0_0t8
private theorem n2725_0_0j9 : SpanFeatureComponent (atomOwner ⟨2725,by decide⟩) 124 (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) (⟨16333699,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2725_0_0v (by simp) n2725_0_0t9
private theorem n2725_0_0j4 : SpanFeatureComponent (atomOwner ⟨2725,by decide⟩) 124 (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) (⟨16333699,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2725_valid endpointValue2726_valid endpointPass2725_4
private theorem n2725_0_0j10 : SpanFeatureComponent (atomOwner ⟨2725,by decide⟩) 124 (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) (⟨16333699,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2725_valid endpointValue2726_valid endpointPass2725_10
theorem atomReplay2725 : Numerics.SpanFeatureBounds (atomOwner ⟨2725,by decide⟩) (atomSpan ⟨2725,by decide⟩) (atomLeft ⟨2725,by decide⟩) (atomRight ⟨2725,by decide⟩) := by
  have hs : atomSpan ⟨2725,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2725,by decide⟩ = (⟨1128968005,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2725,by decide⟩ = (⟨16333699,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2725_0_0j0
  · exact n2725_0_0j1
  · exact n2725_0_0j2
  · exact n2725_0_0j3
  · exact n2725_0_0j4
  · exact n2725_0_0j5
  · exact n2725_0_0j6
  · exact n2725_0_0j7
  · exact n2725_0_0j8
  · exact n2725_0_0j9
  · exact n2725_0_0j10
private theorem n2726_0_0j0 : SpanFeatureComponent (atomOwner ⟨2726,by decide⟩) 124 (⟨16333699,26214400,by decide,by decide⟩ : ℚ) (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2726_0_0v (by simp) n2726_0_0t0
private theorem n2726_0_0j1 : SpanFeatureComponent (atomOwner ⟨2726,by decide⟩) 124 (⟨16333699,26214400,by decide,by decide⟩ : ℚ) (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2726_0_0v (by simp) n2726_0_0t1
private theorem n2726_0_0j2 : SpanFeatureComponent (atomOwner ⟨2726,by decide⟩) 124 (⟨16333699,26214400,by decide,by decide⟩ : ℚ) (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2726_0_0v (by simp) n2726_0_0t2
private theorem n2726_0_0j3 : SpanFeatureComponent (atomOwner ⟨2726,by decide⟩) 124 (⟨16333699,26214400,by decide,by decide⟩ : ℚ) (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2726_0_0v (by simp) n2726_0_0t3
private theorem n2726_0_0j5 : SpanFeatureComponent (atomOwner ⟨2726,by decide⟩) 124 (⟨16333699,26214400,by decide,by decide⟩ : ℚ) (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2726_0_0v (by simp) n2726_0_0t5
private theorem n2726_0_0j6 : SpanFeatureComponent (atomOwner ⟨2726,by decide⟩) 124 (⟨16333699,26214400,by decide,by decide⟩ : ℚ) (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2726_0_0v (fun _ => activeSpan124) n2726_0_0t6
private theorem n2726_0_0j7 : SpanFeatureComponent (atomOwner ⟨2726,by decide⟩) 124 (⟨16333699,26214400,by decide,by decide⟩ : ℚ) (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2726_0_0v (by simp) n2726_0_0t7
private theorem n2726_0_0j8 : SpanFeatureComponent (atomOwner ⟨2726,by decide⟩) 124 (⟨16333699,26214400,by decide,by decide⟩ : ℚ) (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2726_0_0v (by simp) n2726_0_0t8
private theorem n2726_0_0j9 : SpanFeatureComponent (atomOwner ⟨2726,by decide⟩) 124 (⟨16333699,26214400,by decide,by decide⟩ : ℚ) (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2726_0_0v (by simp) n2726_0_0t9
private theorem n2726_0_0j4 : SpanFeatureComponent (atomOwner ⟨2726,by decide⟩) 124 (⟨16333699,26214400,by decide,by decide⟩ : ℚ) (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2726_valid endpointValue2727_valid endpointPass2726_4
private theorem n2726_0_0j10 : SpanFeatureComponent (atomOwner ⟨2726,by decide⟩) 124 (⟨16333699,26214400,by decide,by decide⟩ : ℚ) (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2726_valid endpointValue2727_valid endpointPass2726_10
theorem atomReplay2726 : Numerics.SpanFeatureBounds (atomOwner ⟨2726,by decide⟩) (atomSpan ⟨2726,by decide⟩) (atomLeft ⟨2726,by decide⟩) (atomRight ⟨2726,by decide⟩) := by
  have hs : atomSpan ⟨2726,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2726,by decide⟩ = (⟨16333699,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2726,by decide⟩ = (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2726_0_0j0
  · exact n2726_0_0j1
  · exact n2726_0_0j2
  · exact n2726_0_0j3
  · exact n2726_0_0j4
  · exact n2726_0_0j5
  · exact n2726_0_0j6
  · exact n2726_0_0j7
  · exact n2726_0_0j8
  · exact n2726_0_0j9
  · exact n2726_0_0j10
private theorem n2727_0_0j0 : SpanFeatureComponent (atomOwner ⟨2727,by decide⟩) 124 (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2727_0_0v (by simp) n2727_0_0t0
private theorem n2727_0_0j1 : SpanFeatureComponent (atomOwner ⟨2727,by decide⟩) 124 (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2727_0_0v (by simp) n2727_0_0t1
private theorem n2727_0_0j2 : SpanFeatureComponent (atomOwner ⟨2727,by decide⟩) 124 (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2727_0_0v (by simp) n2727_0_0t2
private theorem n2727_0_0j3 : SpanFeatureComponent (atomOwner ⟨2727,by decide⟩) 124 (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2727_0_0v (by simp) n2727_0_0t3
private theorem n2727_0_0j5 : SpanFeatureComponent (atomOwner ⟨2727,by decide⟩) 124 (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2727_0_0v (by simp) n2727_0_0t5
private theorem n2727_0_0j6 : SpanFeatureComponent (atomOwner ⟨2727,by decide⟩) 124 (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2727_0_0v (fun _ => activeSpan124) n2727_0_0t6
private theorem n2727_0_0j7 : SpanFeatureComponent (atomOwner ⟨2727,by decide⟩) 124 (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2727_0_0v (by simp) n2727_0_0t7
private theorem n2727_0_0j8 : SpanFeatureComponent (atomOwner ⟨2727,by decide⟩) 124 (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2727_0_0v (by simp) n2727_0_0t8
private theorem n2727_0_0j9 : SpanFeatureComponent (atomOwner ⟨2727,by decide⟩) 124 (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2727_0_0v (by simp) n2727_0_0t9
private theorem n2727_0_0j4 : SpanFeatureComponent (atomOwner ⟨2727,by decide⟩) 124 (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2727_valid endpointValue2728_valid endpointPass2727_4
private theorem n2727_0_0j10 : SpanFeatureComponent (atomOwner ⟨2727,by decide⟩) 124 (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2727_valid endpointValue2728_valid endpointPass2727_10
theorem atomReplay2727 : Numerics.SpanFeatureBounds (atomOwner ⟨2727,by decide⟩) (atomSpan ⟨2727,by decide⟩) (atomLeft ⟨2727,by decide⟩) (atomRight ⟨2727,by decide⟩) := by
  have hs : atomSpan ⟨2727,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2727,by decide⟩ = (⟨28225063259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2727,by decide⟩ = (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2727_0_0j0
  · exact n2727_0_0j1
  · exact n2727_0_0j2
  · exact n2727_0_0j3
  · exact n2727_0_0j4
  · exact n2727_0_0j5
  · exact n2727_0_0j6
  · exact n2727_0_0j7
  · exact n2727_0_0j8
  · exact n2727_0_0j9
  · exact n2727_0_0j10
private theorem n2728_0_0j0 : SpanFeatureComponent (atomOwner ⟨2728,by decide⟩) 124 (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2728_0_0v (by simp) n2728_0_0t0
private theorem n2728_0_0j1 : SpanFeatureComponent (atomOwner ⟨2728,by decide⟩) 124 (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2728_0_0v (by simp) n2728_0_0t1
private theorem n2728_0_0j2 : SpanFeatureComponent (atomOwner ⟨2728,by decide⟩) 124 (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2728_0_0v (by simp) n2728_0_0t2
private theorem n2728_0_0j3 : SpanFeatureComponent (atomOwner ⟨2728,by decide⟩) 124 (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2728_0_0v (by simp) n2728_0_0t3
private theorem n2728_0_0j5 : SpanFeatureComponent (atomOwner ⟨2728,by decide⟩) 124 (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2728_0_0v (by simp) n2728_0_0t5
private theorem n2728_0_0j6 : SpanFeatureComponent (atomOwner ⟨2728,by decide⟩) 124 (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2728_0_0v (fun _ => activeSpan124) n2728_0_0t6
private theorem n2728_0_0j7 : SpanFeatureComponent (atomOwner ⟨2728,by decide⟩) 124 (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2728_0_0v (by simp) n2728_0_0t7
private theorem n2728_0_0j8 : SpanFeatureComponent (atomOwner ⟨2728,by decide⟩) 124 (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2728_0_0v (by simp) n2728_0_0t8
private theorem n2728_0_0j9 : SpanFeatureComponent (atomOwner ⟨2728,by decide⟩) 124 (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2728_0_0v (by simp) n2728_0_0t9
private theorem n2728_0_0j4 : SpanFeatureComponent (atomOwner ⟨2728,by decide⟩) 124 (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2728_valid endpointValue2729_valid endpointPass2728_4
private theorem n2728_0_0j10 : SpanFeatureComponent (atomOwner ⟨2728,by decide⟩) 124 (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2728_valid endpointValue2729_valid endpointPass2728_10
theorem atomReplay2728 : Numerics.SpanFeatureBounds (atomOwner ⟨2728,by decide⟩) (atomSpan ⟨2728,by decide⟩) (atomLeft ⟨2728,by decide⟩) (atomRight ⟨2728,by decide⟩) := by
  have hs : atomSpan ⟨2728,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2728,by decide⟩ = (⟨705637357,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2728,by decide⟩ = (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2728_0_0j0
  · exact n2728_0_0j1
  · exact n2728_0_0j2
  · exact n2728_0_0j3
  · exact n2728_0_0j4
  · exact n2728_0_0j5
  · exact n2728_0_0j6
  · exact n2728_0_0j7
  · exact n2728_0_0j8
  · exact n2728_0_0j9
  · exact n2728_0_0j10
private theorem n2729_0_0j0 : SpanFeatureComponent (atomOwner ⟨2729,by decide⟩) 124 (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) (⟨4307,6912,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2729_0_0v (by simp) n2729_0_0t0
private theorem n2729_0_0j1 : SpanFeatureComponent (atomOwner ⟨2729,by decide⟩) 124 (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) (⟨4307,6912,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2729_0_0v (by simp) n2729_0_0t1
private theorem n2729_0_0j2 : SpanFeatureComponent (atomOwner ⟨2729,by decide⟩) 124 (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) (⟨4307,6912,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2729_0_0v (by simp) n2729_0_0t2
private theorem n2729_0_0j3 : SpanFeatureComponent (atomOwner ⟨2729,by decide⟩) 124 (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) (⟨4307,6912,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2729_0_0v (by simp) n2729_0_0t3
private theorem n2729_0_0j5 : SpanFeatureComponent (atomOwner ⟨2729,by decide⟩) 124 (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) (⟨4307,6912,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2729_0_0v (by simp) n2729_0_0t5
private theorem n2729_0_0j6 : SpanFeatureComponent (atomOwner ⟨2729,by decide⟩) 124 (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) (⟨4307,6912,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2729_0_0v (fun _ => activeSpan124) n2729_0_0t6
private theorem n2729_0_0j7 : SpanFeatureComponent (atomOwner ⟨2729,by decide⟩) 124 (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) (⟨4307,6912,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2729_0_0v (by simp) n2729_0_0t7
private theorem n2729_0_0j8 : SpanFeatureComponent (atomOwner ⟨2729,by decide⟩) 124 (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) (⟨4307,6912,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2729_0_0v (by simp) n2729_0_0t8
private theorem n2729_0_0j9 : SpanFeatureComponent (atomOwner ⟨2729,by decide⟩) 124 (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) (⟨4307,6912,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2729_0_0v (by simp) n2729_0_0t9
private theorem n2729_0_0j4 : SpanFeatureComponent (atomOwner ⟨2729,by decide⟩) 124 (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) (⟨4307,6912,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2729_valid endpointValue2730_valid endpointPass2729_4
private theorem n2729_0_0j10 : SpanFeatureComponent (atomOwner ⟨2729,by decide⟩) 124 (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) (⟨4307,6912,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2729_valid endpointValue2730_valid endpointPass2729_10
theorem atomReplay2729 : Numerics.SpanFeatureBounds (atomOwner ⟨2729,by decide⟩) (atomSpan ⟨2729,by decide⟩) (atomLeft ⟨2729,by decide⟩) (atomRight ⟨2729,by decide⟩) := by
  have hs : atomSpan ⟨2729,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2729,by decide⟩ = (⟨1045404627,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2729,by decide⟩ = (⟨4307,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2729_0_0j0
  · exact n2729_0_0j1
  · exact n2729_0_0j2
  · exact n2729_0_0j3
  · exact n2729_0_0j4
  · exact n2729_0_0j5
  · exact n2729_0_0j6
  · exact n2729_0_0j7
  · exact n2729_0_0j8
  · exact n2729_0_0j9
  · exact n2729_0_0j10
private theorem n2730_0_0j0 : SpanFeatureComponent (atomOwner ⟨2730,by decide⟩) 124 (⟨4307,6912,by decide,by decide⟩ : ℚ) (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2730_0_0v (by simp) n2730_0_0t0
private theorem n2730_0_0j1 : SpanFeatureComponent (atomOwner ⟨2730,by decide⟩) 124 (⟨4307,6912,by decide,by decide⟩ : ℚ) (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2730_0_0v (by simp) n2730_0_0t1
private theorem n2730_0_0j2 : SpanFeatureComponent (atomOwner ⟨2730,by decide⟩) 124 (⟨4307,6912,by decide,by decide⟩ : ℚ) (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2730_0_0v (by simp) n2730_0_0t2
private theorem n2730_0_0j3 : SpanFeatureComponent (atomOwner ⟨2730,by decide⟩) 124 (⟨4307,6912,by decide,by decide⟩ : ℚ) (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2730_0_0v (by simp) n2730_0_0t3
private theorem n2730_0_0j5 : SpanFeatureComponent (atomOwner ⟨2730,by decide⟩) 124 (⟨4307,6912,by decide,by decide⟩ : ℚ) (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2730_0_0v (by simp) n2730_0_0t5
private theorem n2730_0_0j6 : SpanFeatureComponent (atomOwner ⟨2730,by decide⟩) 124 (⟨4307,6912,by decide,by decide⟩ : ℚ) (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2730_0_0v (fun _ => activeSpan124) n2730_0_0t6
private theorem n2730_0_0j7 : SpanFeatureComponent (atomOwner ⟨2730,by decide⟩) 124 (⟨4307,6912,by decide,by decide⟩ : ℚ) (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2730_0_0v (by simp) n2730_0_0t7
private theorem n2730_0_0j8 : SpanFeatureComponent (atomOwner ⟨2730,by decide⟩) 124 (⟨4307,6912,by decide,by decide⟩ : ℚ) (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2730_0_0v (by simp) n2730_0_0t8
private theorem n2730_0_0j9 : SpanFeatureComponent (atomOwner ⟨2730,by decide⟩) 124 (⟨4307,6912,by decide,by decide⟩ : ℚ) (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2730_0_0v (by simp) n2730_0_0t9
private theorem n2730_0_0j4 : SpanFeatureComponent (atomOwner ⟨2730,by decide⟩) 124 (⟨4307,6912,by decide,by decide⟩ : ℚ) (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2730_valid endpointValue2731_valid endpointPass2730_4
private theorem n2730_0_0j10 : SpanFeatureComponent (atomOwner ⟨2730,by decide⟩) 124 (⟨4307,6912,by decide,by decide⟩ : ℚ) (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2730_valid endpointValue2731_valid endpointPass2730_10
theorem atomReplay2730 : Numerics.SpanFeatureBounds (atomOwner ⟨2730,by decide⟩) (atomSpan ⟨2730,by decide⟩) (atomLeft ⟨2730,by decide⟩) (atomRight ⟨2730,by decide⟩) := by
  have hs : atomSpan ⟨2730,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2730,by decide⟩ = (⟨4307,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2730,by decide⟩ = (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2730_0_0j0
  · exact n2730_0_0j1
  · exact n2730_0_0j2
  · exact n2730_0_0j3
  · exact n2730_0_0j4
  · exact n2730_0_0j5
  · exact n2730_0_0j6
  · exact n2730_0_0j7
  · exact n2730_0_0j8
  · exact n2730_0_0j9
  · exact n2730_0_0j10
private theorem n2731_0_0j0 : SpanFeatureComponent (atomOwner ⟨2731,by decide⟩) 124 (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) (⟨130681549,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2731_0_0v (by simp) n2731_0_0t0
private theorem n2731_0_0j1 : SpanFeatureComponent (atomOwner ⟨2731,by decide⟩) 124 (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) (⟨130681549,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2731_0_0v (by simp) n2731_0_0t1
private theorem n2731_0_0j2 : SpanFeatureComponent (atomOwner ⟨2731,by decide⟩) 124 (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) (⟨130681549,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2731_0_0v (by simp) n2731_0_0t2
private theorem n2731_0_0j3 : SpanFeatureComponent (atomOwner ⟨2731,by decide⟩) 124 (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) (⟨130681549,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2731_0_0v (by simp) n2731_0_0t3
private theorem n2731_0_0j5 : SpanFeatureComponent (atomOwner ⟨2731,by decide⟩) 124 (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) (⟨130681549,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2731_0_0v (by simp) n2731_0_0t5
private theorem n2731_0_0j6 : SpanFeatureComponent (atomOwner ⟨2731,by decide⟩) 124 (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) (⟨130681549,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2731_0_0v (fun _ => activeSpan124) n2731_0_0t6
private theorem n2731_0_0j7 : SpanFeatureComponent (atomOwner ⟨2731,by decide⟩) 124 (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) (⟨130681549,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2731_0_0v (by simp) n2731_0_0t7
private theorem n2731_0_0j8 : SpanFeatureComponent (atomOwner ⟨2731,by decide⟩) 124 (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) (⟨130681549,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2731_0_0v (by simp) n2731_0_0t8
private theorem n2731_0_0j9 : SpanFeatureComponent (atomOwner ⟨2731,by decide⟩) 124 (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) (⟨130681549,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2731_0_0v (by simp) n2731_0_0t9
private theorem n2731_0_0j4 : SpanFeatureComponent (atomOwner ⟨2731,by decide⟩) 124 (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) (⟨130681549,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2731_valid endpointValue2732_valid endpointPass2731_4
private theorem n2731_0_0j10 : SpanFeatureComponent (atomOwner ⟨2731,by decide⟩) 124 (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) (⟨130681549,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2731_valid endpointValue2732_valid endpointPass2731_10
theorem atomReplay2731 : Numerics.SpanFeatureBounds (atomOwner ⟨2731,by decide⟩) (atomSpan ⟨2731,by decide⟩) (atomLeft ⟨2731,by decide⟩) (atomRight ⟨2731,by decide⟩) := by
  have hs : atomSpan ⟨2731,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2731,by decide⟩ = (⟨28226785087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2731,by decide⟩ = (⟨130681549,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2731_0_0j0
  · exact n2731_0_0j1
  · exact n2731_0_0j2
  · exact n2731_0_0j3
  · exact n2731_0_0j4
  · exact n2731_0_0j5
  · exact n2731_0_0j6
  · exact n2731_0_0j7
  · exact n2731_0_0j8
  · exact n2731_0_0j9
  · exact n2731_0_0j10
private theorem n2732_0_0j0 : SpanFeatureComponent (atomOwner ⟨2732,by decide⟩) 124 (⟨130681549,209715200,by decide,by decide⟩ : ℚ) (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2732_0_0v (by simp) n2732_0_0t0
private theorem n2732_0_0j1 : SpanFeatureComponent (atomOwner ⟨2732,by decide⟩) 124 (⟨130681549,209715200,by decide,by decide⟩ : ℚ) (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2732_0_0v (by simp) n2732_0_0t1
private theorem n2732_0_0j2 : SpanFeatureComponent (atomOwner ⟨2732,by decide⟩) 124 (⟨130681549,209715200,by decide,by decide⟩ : ℚ) (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2732_0_0v (by simp) n2732_0_0t2
private theorem n2732_0_0j3 : SpanFeatureComponent (atomOwner ⟨2732,by decide⟩) 124 (⟨130681549,209715200,by decide,by decide⟩ : ℚ) (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2732_0_0v (by simp) n2732_0_0t3
private theorem n2732_0_0j5 : SpanFeatureComponent (atomOwner ⟨2732,by decide⟩) 124 (⟨130681549,209715200,by decide,by decide⟩ : ℚ) (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2732_0_0v (by simp) n2732_0_0t5
private theorem n2732_0_0j6 : SpanFeatureComponent (atomOwner ⟨2732,by decide⟩) 124 (⟨130681549,209715200,by decide,by decide⟩ : ℚ) (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2732_0_0v (fun _ => activeSpan124) n2732_0_0t6
private theorem n2732_0_0j7 : SpanFeatureComponent (atomOwner ⟨2732,by decide⟩) 124 (⟨130681549,209715200,by decide,by decide⟩ : ℚ) (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2732_0_0v (by simp) n2732_0_0t7
private theorem n2732_0_0j8 : SpanFeatureComponent (atomOwner ⟨2732,by decide⟩) 124 (⟨130681549,209715200,by decide,by decide⟩ : ℚ) (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2732_0_0v (by simp) n2732_0_0t8
private theorem n2732_0_0j9 : SpanFeatureComponent (atomOwner ⟨2732,by decide⟩) 124 (⟨130681549,209715200,by decide,by decide⟩ : ℚ) (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2732_0_0v (by simp) n2732_0_0t9
private theorem n2732_0_0j4 : SpanFeatureComponent (atomOwner ⟨2732,by decide⟩) 124 (⟨130681549,209715200,by decide,by decide⟩ : ℚ) (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2732_valid endpointValue2733_valid endpointPass2732_4
private theorem n2732_0_0j10 : SpanFeatureComponent (atomOwner ⟨2732,by decide⟩) 124 (⟨130681549,209715200,by decide,by decide⟩ : ℚ) (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2732_valid endpointValue2733_valid endpointPass2732_10
theorem atomReplay2732 : Numerics.SpanFeatureBounds (atomOwner ⟨2732,by decide⟩) (atomSpan ⟨2732,by decide⟩) (atomLeft ⟨2732,by decide⟩) (atomRight ⟨2732,by decide⟩) := by
  have hs : atomSpan ⟨2732,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2732,by decide⟩ = (⟨130681549,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2732,by decide⟩ = (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2732_0_0j0
  · exact n2732_0_0j1
  · exact n2732_0_0j2
  · exact n2732_0_0j3
  · exact n2732_0_0j4
  · exact n2732_0_0j5
  · exact n2732_0_0j6
  · exact n2732_0_0j7
  · exact n2732_0_0j8
  · exact n2732_0_0j9
  · exact n2732_0_0j10
private theorem n2733_0_0j0 : SpanFeatureComponent (atomOwner ⟨2733,by decide⟩) 124 (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) (⟨441063631,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2733_0_0v (by simp) n2733_0_0t0
private theorem n2733_0_0j1 : SpanFeatureComponent (atomOwner ⟨2733,by decide⟩) 124 (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) (⟨441063631,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2733_0_0v (by simp) n2733_0_0t1
private theorem n2733_0_0j2 : SpanFeatureComponent (atomOwner ⟨2733,by decide⟩) 124 (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) (⟨441063631,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2733_0_0v (by simp) n2733_0_0t2
private theorem n2733_0_0j3 : SpanFeatureComponent (atomOwner ⟨2733,by decide⟩) 124 (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) (⟨441063631,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2733_0_0v (by simp) n2733_0_0t3
private theorem n2733_0_0j5 : SpanFeatureComponent (atomOwner ⟨2733,by decide⟩) 124 (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) (⟨441063631,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2733_0_0v (by simp) n2733_0_0t5
private theorem n2733_0_0j6 : SpanFeatureComponent (atomOwner ⟨2733,by decide⟩) 124 (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) (⟨441063631,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2733_0_0v (fun _ => activeSpan124) n2733_0_0t6
private theorem n2733_0_0j7 : SpanFeatureComponent (atomOwner ⟨2733,by decide⟩) 124 (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) (⟨441063631,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2733_0_0v (by simp) n2733_0_0t7
private theorem n2733_0_0j8 : SpanFeatureComponent (atomOwner ⟨2733,by decide⟩) 124 (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) (⟨441063631,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2733_0_0v (by simp) n2733_0_0t8
private theorem n2733_0_0j9 : SpanFeatureComponent (atomOwner ⟨2733,by decide⟩) 124 (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) (⟨441063631,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2733_0_0v (by simp) n2733_0_0t9
private theorem n2733_0_0j4 : SpanFeatureComponent (atomOwner ⟨2733,by decide⟩) 124 (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) (⟨441063631,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2733_valid endpointValue2734_valid endpointPass2733_4
private theorem n2733_0_0j10 : SpanFeatureComponent (atomOwner ⟨2733,by decide⟩) 124 (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) (⟨441063631,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2733_valid endpointValue2734_valid endpointPass2733_10
theorem atomReplay2733 : Numerics.SpanFeatureBounds (atomOwner ⟨2733,by decide⟩) (atomSpan ⟨2733,by decide⟩) (atomLeft ⟨2733,by decide⟩) (atomRight ⟨2733,by decide⟩) := by
  have hs : atomSpan ⟨2733,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2733,by decide⟩ = (⟨5645528737,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2733,by decide⟩ = (⟨441063631,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2733_0_0j0
  · exact n2733_0_0j1
  · exact n2733_0_0j2
  · exact n2733_0_0j3
  · exact n2733_0_0j4
  · exact n2733_0_0j5
  · exact n2733_0_0j6
  · exact n2733_0_0j7
  · exact n2733_0_0j8
  · exact n2733_0_0j9
  · exact n2733_0_0j10
private theorem n2734_0_0j0 : SpanFeatureComponent (atomOwner ⟨2734,by decide⟩) 124 (⟨441063631,707788800,by decide,by decide⟩ : ℚ) (⟨41820001,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2734_0_0v (by simp) n2734_0_0t0
private theorem n2734_0_0j1 : SpanFeatureComponent (atomOwner ⟨2734,by decide⟩) 124 (⟨441063631,707788800,by decide,by decide⟩ : ℚ) (⟨41820001,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2734_0_0v (by simp) n2734_0_0t1
private theorem n2734_0_0j2 : SpanFeatureComponent (atomOwner ⟨2734,by decide⟩) 124 (⟨441063631,707788800,by decide,by decide⟩ : ℚ) (⟨41820001,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2734_0_0v (by simp) n2734_0_0t2
private theorem n2734_0_0j3 : SpanFeatureComponent (atomOwner ⟨2734,by decide⟩) 124 (⟨441063631,707788800,by decide,by decide⟩ : ℚ) (⟨41820001,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2734_0_0v (by simp) n2734_0_0t3
private theorem n2734_0_0j5 : SpanFeatureComponent (atomOwner ⟨2734,by decide⟩) 124 (⟨441063631,707788800,by decide,by decide⟩ : ℚ) (⟨41820001,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2734_0_0v (by simp) n2734_0_0t5
private theorem n2734_0_0j6 : SpanFeatureComponent (atomOwner ⟨2734,by decide⟩) 124 (⟨441063631,707788800,by decide,by decide⟩ : ℚ) (⟨41820001,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2734_0_0v (fun _ => activeSpan124) n2734_0_0t6
private theorem n2734_0_0j7 : SpanFeatureComponent (atomOwner ⟨2734,by decide⟩) 124 (⟨441063631,707788800,by decide,by decide⟩ : ℚ) (⟨41820001,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2734_0_0v (by simp) n2734_0_0t7
private theorem n2734_0_0j8 : SpanFeatureComponent (atomOwner ⟨2734,by decide⟩) 124 (⟨441063631,707788800,by decide,by decide⟩ : ℚ) (⟨41820001,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2734_0_0v (by simp) n2734_0_0t8
private theorem n2734_0_0j9 : SpanFeatureComponent (atomOwner ⟨2734,by decide⟩) 124 (⟨441063631,707788800,by decide,by decide⟩ : ℚ) (⟨41820001,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2734_0_0v (by simp) n2734_0_0t9
private theorem n2734_0_0j4 : SpanFeatureComponent (atomOwner ⟨2734,by decide⟩) 124 (⟨441063631,707788800,by decide,by decide⟩ : ℚ) (⟨41820001,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2734_valid endpointValue2735_valid endpointPass2734_4
private theorem n2734_0_0j10 : SpanFeatureComponent (atomOwner ⟨2734,by decide⟩) 124 (⟨441063631,707788800,by decide,by decide⟩ : ℚ) (⟨41820001,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2734_valid endpointValue2735_valid endpointPass2734_10
theorem atomReplay2734 : Numerics.SpanFeatureBounds (atomOwner ⟨2734,by decide⟩) (atomSpan ⟨2734,by decide⟩) (atomLeft ⟨2734,by decide⟩) (atomRight ⟨2734,by decide⟩) := by
  have hs : atomSpan ⟨2734,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2734,by decide⟩ = (⟨441063631,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2734,by decide⟩ = (⟨41820001,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2734_0_0j0
  · exact n2734_0_0j1
  · exact n2734_0_0j2
  · exact n2734_0_0j3
  · exact n2734_0_0j4
  · exact n2734_0_0j5
  · exact n2734_0_0j6
  · exact n2734_0_0j7
  · exact n2734_0_0j8
  · exact n2734_0_0j9
  · exact n2734_0_0j10
private theorem n2735_0_0j0 : SpanFeatureComponent (atomOwner ⟨2735,by decide⟩) 124 (⟨41820001,67108864,by decide,by decide⟩ : ℚ) (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2735_0_0v (by simp) n2735_0_0t0
private theorem n2735_0_0j1 : SpanFeatureComponent (atomOwner ⟨2735,by decide⟩) 124 (⟨41820001,67108864,by decide,by decide⟩ : ℚ) (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2735_0_0v (by simp) n2735_0_0t1
private theorem n2735_0_0j2 : SpanFeatureComponent (atomOwner ⟨2735,by decide⟩) 124 (⟨41820001,67108864,by decide,by decide⟩ : ℚ) (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2735_0_0v (by simp) n2735_0_0t2
private theorem n2735_0_0j3 : SpanFeatureComponent (atomOwner ⟨2735,by decide⟩) 124 (⟨41820001,67108864,by decide,by decide⟩ : ℚ) (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2735_0_0v (by simp) n2735_0_0t3
private theorem n2735_0_0j5 : SpanFeatureComponent (atomOwner ⟨2735,by decide⟩) 124 (⟨41820001,67108864,by decide,by decide⟩ : ℚ) (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2735_0_0v (by simp) n2735_0_0t5
private theorem n2735_0_0j6 : SpanFeatureComponent (atomOwner ⟨2735,by decide⟩) 124 (⟨41820001,67108864,by decide,by decide⟩ : ℚ) (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2735_0_0v (fun _ => activeSpan124) n2735_0_0t6
private theorem n2735_0_0j7 : SpanFeatureComponent (atomOwner ⟨2735,by decide⟩) 124 (⟨41820001,67108864,by decide,by decide⟩ : ℚ) (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2735_0_0v (by simp) n2735_0_0t7
private theorem n2735_0_0j8 : SpanFeatureComponent (atomOwner ⟨2735,by decide⟩) 124 (⟨41820001,67108864,by decide,by decide⟩ : ℚ) (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2735_0_0v (by simp) n2735_0_0t8
private theorem n2735_0_0j9 : SpanFeatureComponent (atomOwner ⟨2735,by decide⟩) 124 (⟨41820001,67108864,by decide,by decide⟩ : ℚ) (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2735_0_0v (by simp) n2735_0_0t9
private theorem n2735_0_0j4 : SpanFeatureComponent (atomOwner ⟨2735,by decide⟩) 124 (⟨41820001,67108864,by decide,by decide⟩ : ℚ) (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2735_valid endpointValue2736_valid endpointPass2735_4
private theorem n2735_0_0j10 : SpanFeatureComponent (atomOwner ⟨2735,by decide⟩) 124 (⟨41820001,67108864,by decide,by decide⟩ : ℚ) (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2735_valid endpointValue2736_valid endpointPass2735_10
theorem atomReplay2735 : Numerics.SpanFeatureBounds (atomOwner ⟨2735,by decide⟩) (atomSpan ⟨2735,by decide⟩) (atomLeft ⟨2735,by decide⟩) (atomRight ⟨2735,by decide⟩) := by
  have hs : atomSpan ⟨2735,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2735,by decide⟩ = (⟨41820001,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2735,by decide⟩ = (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2735_0_0j0
  · exact n2735_0_0j1
  · exact n2735_0_0j2
  · exact n2735_0_0j3
  · exact n2735_0_0j4
  · exact n2735_0_0j5
  · exact n2735_0_0j6
  · exact n2735_0_0j7
  · exact n2735_0_0j8
  · exact n2735_0_0j9
  · exact n2735_0_0j10
private theorem n2736_0_0j0 : SpanFeatureComponent (atomOwner ⟨2736,by decide⟩) 124 (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2736_0_0v (by simp) n2736_0_0t0
private theorem n2736_0_0j1 : SpanFeatureComponent (atomOwner ⟨2736,by decide⟩) 124 (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2736_0_0v (by simp) n2736_0_0t1
private theorem n2736_0_0j2 : SpanFeatureComponent (atomOwner ⟨2736,by decide⟩) 124 (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2736_0_0v (by simp) n2736_0_0t2
private theorem n2736_0_0j3 : SpanFeatureComponent (atomOwner ⟨2736,by decide⟩) 124 (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2736_0_0v (by simp) n2736_0_0t3
private theorem n2736_0_0j5 : SpanFeatureComponent (atomOwner ⟨2736,by decide⟩) 124 (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2736_0_0v (by simp) n2736_0_0t5
private theorem n2736_0_0j6 : SpanFeatureComponent (atomOwner ⟨2736,by decide⟩) 124 (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2736_0_0v (fun _ => activeSpan124) n2736_0_0t6
private theorem n2736_0_0j7 : SpanFeatureComponent (atomOwner ⟨2736,by decide⟩) 124 (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2736_0_0v (by simp) n2736_0_0t7
private theorem n2736_0_0j8 : SpanFeatureComponent (atomOwner ⟨2736,by decide⟩) 124 (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2736_0_0v (by simp) n2736_0_0t8
private theorem n2736_0_0j9 : SpanFeatureComponent (atomOwner ⟨2736,by decide⟩) 124 (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2736_0_0v (by simp) n2736_0_0t9
private theorem n2736_0_0j4 : SpanFeatureComponent (atomOwner ⟨2736,by decide⟩) 124 (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2736_valid endpointValue2737_valid endpointPass2736_4
private theorem n2736_0_0j10 : SpanFeatureComponent (atomOwner ⟨2736,by decide⟩) 124 (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2736_valid endpointValue2737_valid endpointPass2736_10
theorem atomReplay2736 : Numerics.SpanFeatureBounds (atomOwner ⟨2736,by decide⟩) (atomSpan ⟨2736,by decide⟩) (atomLeft ⟨2736,by decide⟩) (atomRight ⟨2736,by decide⟩) := by
  have hs : atomSpan ⟨2736,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2736,by decide⟩ = (⟨3528616069,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2736,by decide⟩ = (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2736_0_0j0
  · exact n2736_0_0j1
  · exact n2736_0_0j2
  · exact n2736_0_0j3
  · exact n2736_0_0j4
  · exact n2736_0_0j5
  · exact n2736_0_0j6
  · exact n2736_0_0j7
  · exact n2736_0_0j8
  · exact n2736_0_0j9
  · exact n2736_0_0j10
private theorem n2737_0_0j0 : SpanFeatureComponent (atomOwner ⟨2737,by decide⟩) 124 (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) (⟨408417,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2737_0_0v (by simp) n2737_0_0t0
private theorem n2737_0_0j1 : SpanFeatureComponent (atomOwner ⟨2737,by decide⟩) 124 (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) (⟨408417,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2737_0_0v (by simp) n2737_0_0t1
private theorem n2737_0_0j2 : SpanFeatureComponent (atomOwner ⟨2737,by decide⟩) 124 (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) (⟨408417,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2737_0_0v (by simp) n2737_0_0t2
private theorem n2737_0_0j3 : SpanFeatureComponent (atomOwner ⟨2737,by decide⟩) 124 (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) (⟨408417,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2737_0_0v (by simp) n2737_0_0t3
private theorem n2737_0_0j5 : SpanFeatureComponent (atomOwner ⟨2737,by decide⟩) 124 (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) (⟨408417,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2737_0_0v (by simp) n2737_0_0t5
private theorem n2737_0_0j6 : SpanFeatureComponent (atomOwner ⟨2737,by decide⟩) 124 (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) (⟨408417,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2737_0_0v (fun _ => activeSpan124) n2737_0_0t6
private theorem n2737_0_0j7 : SpanFeatureComponent (atomOwner ⟨2737,by decide⟩) 124 (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) (⟨408417,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2737_0_0v (by simp) n2737_0_0t7
private theorem n2737_0_0j8 : SpanFeatureComponent (atomOwner ⟨2737,by decide⟩) 124 (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) (⟨408417,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2737_0_0v (by simp) n2737_0_0t8
private theorem n2737_0_0j9 : SpanFeatureComponent (atomOwner ⟨2737,by decide⟩) 124 (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) (⟨408417,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2737_0_0v (by simp) n2737_0_0t9
private theorem n2737_0_0j4 : SpanFeatureComponent (atomOwner ⟨2737,by decide⟩) 124 (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) (⟨408417,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2737_valid endpointValue2738_valid endpointPass2737_4
private theorem n2737_0_0j10 : SpanFeatureComponent (atomOwner ⟨2737,by decide⟩) 124 (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) (⟨408417,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2737_valid endpointValue2738_valid endpointPass2737_10
theorem atomReplay2737 : Numerics.SpanFeatureBounds (atomOwner ⟨2737,by decide⟩) (atomSpan ⟨2737,by decide⟩) (atomLeft ⟨2737,by decide⟩) (atomRight ⟨2737,by decide⟩) := by
  have hs : atomSpan ⟨2737,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2737,by decide⟩ = (⟨28229356009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2737,by decide⟩ = (⟨408417,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2737_0_0j0
  · exact n2737_0_0j1
  · exact n2737_0_0j2
  · exact n2737_0_0j3
  · exact n2737_0_0j4
  · exact n2737_0_0j5
  · exact n2737_0_0j6
  · exact n2737_0_0j7
  · exact n2737_0_0j8
  · exact n2737_0_0j9
  · exact n2737_0_0j10
private theorem n2738_0_0j0 : SpanFeatureComponent (atomOwner ⟨2738,by decide⟩) 124 (⟨408417,655360,by decide,by decide⟩ : ℚ) (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2738_0_0v (by simp) n2738_0_0t0
private theorem n2738_0_0j1 : SpanFeatureComponent (atomOwner ⟨2738,by decide⟩) 124 (⟨408417,655360,by decide,by decide⟩ : ℚ) (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2738_0_0v (by simp) n2738_0_0t1
private theorem n2738_0_0j2 : SpanFeatureComponent (atomOwner ⟨2738,by decide⟩) 124 (⟨408417,655360,by decide,by decide⟩ : ℚ) (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2738_0_0v (by simp) n2738_0_0t2
private theorem n2738_0_0j3 : SpanFeatureComponent (atomOwner ⟨2738,by decide⟩) 124 (⟨408417,655360,by decide,by decide⟩ : ℚ) (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2738_0_0v (by simp) n2738_0_0t3
private theorem n2738_0_0j5 : SpanFeatureComponent (atomOwner ⟨2738,by decide⟩) 124 (⟨408417,655360,by decide,by decide⟩ : ℚ) (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2738_0_0v (by simp) n2738_0_0t5
private theorem n2738_0_0j6 : SpanFeatureComponent (atomOwner ⟨2738,by decide⟩) 124 (⟨408417,655360,by decide,by decide⟩ : ℚ) (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2738_0_0v (fun _ => activeSpan124) n2738_0_0t6
private theorem n2738_0_0j7 : SpanFeatureComponent (atomOwner ⟨2738,by decide⟩) 124 (⟨408417,655360,by decide,by decide⟩ : ℚ) (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2738_0_0v (by simp) n2738_0_0t7
private theorem n2738_0_0j8 : SpanFeatureComponent (atomOwner ⟨2738,by decide⟩) 124 (⟨408417,655360,by decide,by decide⟩ : ℚ) (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2738_0_0v (by simp) n2738_0_0t8
private theorem n2738_0_0j9 : SpanFeatureComponent (atomOwner ⟨2738,by decide⟩) 124 (⟨408417,655360,by decide,by decide⟩ : ℚ) (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2738_0_0v (by simp) n2738_0_0t9
private theorem n2738_0_0j4 : SpanFeatureComponent (atomOwner ⟨2738,by decide⟩) 124 (⟨408417,655360,by decide,by decide⟩ : ℚ) (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2738_valid endpointValue2739_valid endpointPass2738_4
private theorem n2738_0_0j10 : SpanFeatureComponent (atomOwner ⟨2738,by decide⟩) 124 (⟨408417,655360,by decide,by decide⟩ : ℚ) (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2738_valid endpointValue2739_valid endpointPass2738_10
theorem atomReplay2738 : Numerics.SpanFeatureBounds (atomOwner ⟨2738,by decide⟩) (atomSpan ⟨2738,by decide⟩) (atomLeft ⟨2738,by decide⟩) (atomRight ⟨2738,by decide⟩) := by
  have hs : atomSpan ⟨2738,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2738,by decide⟩ = (⟨408417,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2738,by decide⟩ = (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2738_0_0j0
  · exact n2738_0_0j1
  · exact n2738_0_0j2
  · exact n2738_0_0j3
  · exact n2738_0_0j4
  · exact n2738_0_0j5
  · exact n2738_0_0j6
  · exact n2738_0_0j7
  · exact n2738_0_0j8
  · exact n2738_0_0j9
  · exact n2738_0_0j10
private theorem n2739_0_0j0 : SpanFeatureComponent (atomOwner ⟨2739,by decide⟩) 124 (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) (⟨141153179,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2739_0_0v (by simp) n2739_0_0t0
private theorem n2739_0_0j1 : SpanFeatureComponent (atomOwner ⟨2739,by decide⟩) 124 (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) (⟨141153179,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2739_0_0v (by simp) n2739_0_0t1
private theorem n2739_0_0j2 : SpanFeatureComponent (atomOwner ⟨2739,by decide⟩) 124 (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) (⟨141153179,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2739_0_0v (by simp) n2739_0_0t2
private theorem n2739_0_0j3 : SpanFeatureComponent (atomOwner ⟨2739,by decide⟩) 124 (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) (⟨141153179,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2739_0_0v (by simp) n2739_0_0t3
private theorem n2739_0_0j5 : SpanFeatureComponent (atomOwner ⟨2739,by decide⟩) 124 (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) (⟨141153179,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2739_0_0v (by simp) n2739_0_0t5
private theorem n2739_0_0j6 : SpanFeatureComponent (atomOwner ⟨2739,by decide⟩) 124 (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) (⟨141153179,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2739_0_0v (fun _ => activeSpan124) n2739_0_0t6
private theorem n2739_0_0j7 : SpanFeatureComponent (atomOwner ⟨2739,by decide⟩) 124 (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) (⟨141153179,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2739_0_0v (by simp) n2739_0_0t7
private theorem n2739_0_0j8 : SpanFeatureComponent (atomOwner ⟨2739,by decide⟩) 124 (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) (⟨141153179,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2739_0_0v (by simp) n2739_0_0t8
private theorem n2739_0_0j9 : SpanFeatureComponent (atomOwner ⟨2739,by decide⟩) 124 (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) (⟨141153179,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2739_0_0v (by simp) n2739_0_0t9
private theorem n2739_0_0j4 : SpanFeatureComponent (atomOwner ⟨2739,by decide⟩) 124 (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) (⟨141153179,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2739_valid endpointValue2740_valid endpointPass2739_4
private theorem n2739_0_0j10 : SpanFeatureComponent (atomOwner ⟨2739,by decide⟩) 124 (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) (⟨141153179,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2739_valid endpointValue2740_valid endpointPass2739_10
theorem atomReplay2739 : Numerics.SpanFeatureBounds (atomOwner ⟨2739,by decide⟩) (atomSpan ⟨2739,by decide⟩) (atomLeft ⟨2739,by decide⟩) (atomRight ⟨2739,by decide⟩) := by
  have hs : atomSpan ⟨2739,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2739,by decide⟩ = (⟨28230209639,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2739,by decide⟩ = (⟨141153179,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2739_0_0j0
  · exact n2739_0_0j1
  · exact n2739_0_0j2
  · exact n2739_0_0j3
  · exact n2739_0_0j4
  · exact n2739_0_0j5
  · exact n2739_0_0j6
  · exact n2739_0_0j7
  · exact n2739_0_0j8
  · exact n2739_0_0j9
  · exact n2739_0_0j10
private theorem n2740_0_0j0 : SpanFeatureComponent (atomOwner ⟨2740,by decide⟩) 124 (⟨141153179,226492416,by decide,by decide⟩ : ℚ) (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2740_0_0v (by simp) n2740_0_0t0
private theorem n2740_0_0j1 : SpanFeatureComponent (atomOwner ⟨2740,by decide⟩) 124 (⟨141153179,226492416,by decide,by decide⟩ : ℚ) (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2740_0_0v (by simp) n2740_0_0t1
private theorem n2740_0_0j2 : SpanFeatureComponent (atomOwner ⟨2740,by decide⟩) 124 (⟨141153179,226492416,by decide,by decide⟩ : ℚ) (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2740_0_0v (by simp) n2740_0_0t2
private theorem n2740_0_0j3 : SpanFeatureComponent (atomOwner ⟨2740,by decide⟩) 124 (⟨141153179,226492416,by decide,by decide⟩ : ℚ) (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2740_0_0v (by simp) n2740_0_0t3
private theorem n2740_0_0j5 : SpanFeatureComponent (atomOwner ⟨2740,by decide⟩) 124 (⟨141153179,226492416,by decide,by decide⟩ : ℚ) (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2740_0_0v (by simp) n2740_0_0t5
private theorem n2740_0_0j6 : SpanFeatureComponent (atomOwner ⟨2740,by decide⟩) 124 (⟨141153179,226492416,by decide,by decide⟩ : ℚ) (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2740_0_0v (fun _ => activeSpan124) n2740_0_0t6
private theorem n2740_0_0j7 : SpanFeatureComponent (atomOwner ⟨2740,by decide⟩) 124 (⟨141153179,226492416,by decide,by decide⟩ : ℚ) (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2740_0_0v (by simp) n2740_0_0t7
private theorem n2740_0_0j8 : SpanFeatureComponent (atomOwner ⟨2740,by decide⟩) 124 (⟨141153179,226492416,by decide,by decide⟩ : ℚ) (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2740_0_0v (by simp) n2740_0_0t8
private theorem n2740_0_0j9 : SpanFeatureComponent (atomOwner ⟨2740,by decide⟩) 124 (⟨141153179,226492416,by decide,by decide⟩ : ℚ) (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2740_0_0v (by simp) n2740_0_0t9
private theorem n2740_0_0j4 : SpanFeatureComponent (atomOwner ⟨2740,by decide⟩) 124 (⟨141153179,226492416,by decide,by decide⟩ : ℚ) (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2740_valid endpointValue2741_valid endpointPass2740_4
private theorem n2740_0_0j10 : SpanFeatureComponent (atomOwner ⟨2740,by decide⟩) 124 (⟨141153179,226492416,by decide,by decide⟩ : ℚ) (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2740_valid endpointValue2741_valid endpointPass2740_10
theorem atomReplay2740 : Numerics.SpanFeatureBounds (atomOwner ⟨2740,by decide⟩) (atomSpan ⟨2740,by decide⟩) (atomLeft ⟨2740,by decide⟩) (atomRight ⟨2740,by decide⟩) := by
  have hs : atomSpan ⟨2740,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2740,by decide⟩ = (⟨141153179,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2740,by decide⟩ = (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2740_0_0j0
  · exact n2740_0_0j1
  · exact n2740_0_0j2
  · exact n2740_0_0j3
  · exact n2740_0_0j4
  · exact n2740_0_0j5
  · exact n2740_0_0j6
  · exact n2740_0_0j7
  · exact n2740_0_0j8
  · exact n2740_0_0j9
  · exact n2740_0_0j10
private theorem n2741_0_0j0 : SpanFeatureComponent (atomOwner ⟨2741,by decide⟩) 124 (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) (⟨441116981,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2741_0_0v (by simp) n2741_0_0t0
private theorem n2741_0_0j1 : SpanFeatureComponent (atomOwner ⟨2741,by decide⟩) 124 (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) (⟨441116981,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2741_0_0v (by simp) n2741_0_0t1
private theorem n2741_0_0j2 : SpanFeatureComponent (atomOwner ⟨2741,by decide⟩) 124 (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) (⟨441116981,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2741_0_0v (by simp) n2741_0_0t2
private theorem n2741_0_0j3 : SpanFeatureComponent (atomOwner ⟨2741,by decide⟩) 124 (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) (⟨441116981,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2741_0_0v (by simp) n2741_0_0t3
private theorem n2741_0_0j5 : SpanFeatureComponent (atomOwner ⟨2741,by decide⟩) 124 (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) (⟨441116981,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2741_0_0v (by simp) n2741_0_0t5
private theorem n2741_0_0j6 : SpanFeatureComponent (atomOwner ⟨2741,by decide⟩) 124 (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) (⟨441116981,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2741_0_0v (fun _ => activeSpan124) n2741_0_0t6
private theorem n2741_0_0j7 : SpanFeatureComponent (atomOwner ⟨2741,by decide⟩) 124 (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) (⟨441116981,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2741_0_0v (by simp) n2741_0_0t7
private theorem n2741_0_0j8 : SpanFeatureComponent (atomOwner ⟨2741,by decide⟩) 124 (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) (⟨441116981,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2741_0_0v (by simp) n2741_0_0t8
private theorem n2741_0_0j9 : SpanFeatureComponent (atomOwner ⟨2741,by decide⟩) 124 (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) (⟨441116981,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2741_0_0v (by simp) n2741_0_0t9
private theorem n2741_0_0j4 : SpanFeatureComponent (atomOwner ⟨2741,by decide⟩) 124 (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) (⟨441116981,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2741_valid endpointValue2742_valid endpointPass2741_4
private theorem n2741_0_0j10 : SpanFeatureComponent (atomOwner ⟨2741,by decide⟩) 124 (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) (⟨441116981,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2741_valid endpointValue2742_valid endpointPass2741_10
theorem atomReplay2741 : Numerics.SpanFeatureBounds (atomOwner ⟨2741,by decide⟩) (atomSpan ⟨2741,by decide⟩) (atomLeft ⟨2741,by decide⟩) (atomRight ⟨2741,by decide⟩) := by
  have hs : atomSpan ⟨2741,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2741,by decide⟩ = (⟨1045594871,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2741,by decide⟩ = (⟨441116981,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2741_0_0j0
  · exact n2741_0_0j1
  · exact n2741_0_0j2
  · exact n2741_0_0j3
  · exact n2741_0_0j4
  · exact n2741_0_0j5
  · exact n2741_0_0j6
  · exact n2741_0_0j7
  · exact n2741_0_0j8
  · exact n2741_0_0j9
  · exact n2741_0_0j10
private theorem n2742_0_0j0 : SpanFeatureComponent (atomOwner ⟨2742,by decide⟩) 124 (⟨441116981,707788800,by decide,by decide⟩ : ℚ) (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2742_0_0v (by simp) n2742_0_0t0
private theorem n2742_0_0j1 : SpanFeatureComponent (atomOwner ⟨2742,by decide⟩) 124 (⟨441116981,707788800,by decide,by decide⟩ : ℚ) (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2742_0_0v (by simp) n2742_0_0t1
private theorem n2742_0_0j2 : SpanFeatureComponent (atomOwner ⟨2742,by decide⟩) 124 (⟨441116981,707788800,by decide,by decide⟩ : ℚ) (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2742_0_0v (by simp) n2742_0_0t2
private theorem n2742_0_0j3 : SpanFeatureComponent (atomOwner ⟨2742,by decide⟩) 124 (⟨441116981,707788800,by decide,by decide⟩ : ℚ) (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2742_0_0v (by simp) n2742_0_0t3
private theorem n2742_0_0j5 : SpanFeatureComponent (atomOwner ⟨2742,by decide⟩) 124 (⟨441116981,707788800,by decide,by decide⟩ : ℚ) (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2742_0_0v (by simp) n2742_0_0t5
private theorem n2742_0_0j6 : SpanFeatureComponent (atomOwner ⟨2742,by decide⟩) 124 (⟨441116981,707788800,by decide,by decide⟩ : ℚ) (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2742_0_0v (fun _ => activeSpan124) n2742_0_0t6
private theorem n2742_0_0j7 : SpanFeatureComponent (atomOwner ⟨2742,by decide⟩) 124 (⟨441116981,707788800,by decide,by decide⟩ : ℚ) (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2742_0_0v (by simp) n2742_0_0t7
private theorem n2742_0_0j8 : SpanFeatureComponent (atomOwner ⟨2742,by decide⟩) 124 (⟨441116981,707788800,by decide,by decide⟩ : ℚ) (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2742_0_0v (by simp) n2742_0_0t8
private theorem n2742_0_0j9 : SpanFeatureComponent (atomOwner ⟨2742,by decide⟩) 124 (⟨441116981,707788800,by decide,by decide⟩ : ℚ) (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2742_0_0v (by simp) n2742_0_0t9
private theorem n2742_0_0j4 : SpanFeatureComponent (atomOwner ⟨2742,by decide⟩) 124 (⟨441116981,707788800,by decide,by decide⟩ : ℚ) (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2742_valid endpointValue2743_valid endpointPass2742_4
private theorem n2742_0_0j10 : SpanFeatureComponent (atomOwner ⟨2742,by decide⟩) 124 (⟨441116981,707788800,by decide,by decide⟩ : ℚ) (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2742_valid endpointValue2743_valid endpointPass2742_10
theorem atomReplay2742 : Numerics.SpanFeatureBounds (atomOwner ⟨2742,by decide⟩) (atomSpan ⟨2742,by decide⟩) (atomLeft ⟨2742,by decide⟩) (atomRight ⟨2742,by decide⟩) := by
  have hs : atomSpan ⟨2742,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2742,by decide⟩ = (⟨441116981,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2742,by decide⟩ = (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2742_0_0j0
  · exact n2742_0_0j1
  · exact n2742_0_0j2
  · exact n2742_0_0j3
  · exact n2742_0_0j4
  · exact n2742_0_0j5
  · exact n2742_0_0j6
  · exact n2742_0_0j7
  · exact n2742_0_0j8
  · exact n2742_0_0j9
  · exact n2742_0_0j10
private theorem n2743_0_0j0 : SpanFeatureComponent (atomOwner ⟨2743,by decide⟩) 124 (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) (⟨130705259,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2743_0_0v (by simp) n2743_0_0t0
private theorem n2743_0_0j1 : SpanFeatureComponent (atomOwner ⟨2743,by decide⟩) 124 (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) (⟨130705259,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2743_0_0v (by simp) n2743_0_0t1
private theorem n2743_0_0j2 : SpanFeatureComponent (atomOwner ⟨2743,by decide⟩) 124 (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) (⟨130705259,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2743_0_0v (by simp) n2743_0_0t2
private theorem n2743_0_0j3 : SpanFeatureComponent (atomOwner ⟨2743,by decide⟩) 124 (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) (⟨130705259,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2743_0_0v (by simp) n2743_0_0t3
private theorem n2743_0_0j5 : SpanFeatureComponent (atomOwner ⟨2743,by decide⟩) 124 (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) (⟨130705259,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2743_0_0v (by simp) n2743_0_0t5
private theorem n2743_0_0j6 : SpanFeatureComponent (atomOwner ⟨2743,by decide⟩) 124 (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) (⟨130705259,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2743_0_0v (fun _ => activeSpan124) n2743_0_0t6
private theorem n2743_0_0j7 : SpanFeatureComponent (atomOwner ⟨2743,by decide⟩) 124 (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) (⟨130705259,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2743_0_0v (by simp) n2743_0_0t7
private theorem n2743_0_0j8 : SpanFeatureComponent (atomOwner ⟨2743,by decide⟩) 124 (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) (⟨130705259,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2743_0_0v (by simp) n2743_0_0t8
private theorem n2743_0_0j9 : SpanFeatureComponent (atomOwner ⟨2743,by decide⟩) 124 (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) (⟨130705259,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2743_0_0v (by simp) n2743_0_0t9
private theorem n2743_0_0j4 : SpanFeatureComponent (atomOwner ⟨2743,by decide⟩) 124 (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) (⟨130705259,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2743_valid endpointValue2744_valid endpointPass2743_4
private theorem n2743_0_0j10 : SpanFeatureComponent (atomOwner ⟨2743,by decide⟩) 124 (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) (⟨130705259,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2743_valid endpointValue2744_valid endpointPass2743_10
theorem atomReplay2743 : Numerics.SpanFeatureBounds (atomOwner ⟨2743,by decide⟩) (atomSpan ⟨2743,by decide⟩) (atomLeft ⟨2743,by decide⟩) (atomRight ⟨2743,by decide⟩) := by
  have hs : atomSpan ⟨2743,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2743,by decide⟩ = (⟨5646382319,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2743,by decide⟩ = (⟨130705259,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2743_0_0j0
  · exact n2743_0_0j1
  · exact n2743_0_0j2
  · exact n2743_0_0j3
  · exact n2743_0_0j4
  · exact n2743_0_0j5
  · exact n2743_0_0j6
  · exact n2743_0_0j7
  · exact n2743_0_0j8
  · exact n2743_0_0j9
  · exact n2743_0_0j10
private theorem n2744_0_0j0 : SpanFeatureComponent (atomOwner ⟨2744,by decide⟩) 124 (⟨130705259,209715200,by decide,by decide⟩ : ℚ) (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2744_0_0v (by simp) n2744_0_0t0
private theorem n2744_0_0j1 : SpanFeatureComponent (atomOwner ⟨2744,by decide⟩) 124 (⟨130705259,209715200,by decide,by decide⟩ : ℚ) (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2744_0_0v (by simp) n2744_0_0t1
private theorem n2744_0_0j2 : SpanFeatureComponent (atomOwner ⟨2744,by decide⟩) 124 (⟨130705259,209715200,by decide,by decide⟩ : ℚ) (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2744_0_0v (by simp) n2744_0_0t2
private theorem n2744_0_0j3 : SpanFeatureComponent (atomOwner ⟨2744,by decide⟩) 124 (⟨130705259,209715200,by decide,by decide⟩ : ℚ) (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2744_0_0v (by simp) n2744_0_0t3
private theorem n2744_0_0j5 : SpanFeatureComponent (atomOwner ⟨2744,by decide⟩) 124 (⟨130705259,209715200,by decide,by decide⟩ : ℚ) (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2744_0_0v (by simp) n2744_0_0t5
private theorem n2744_0_0j6 : SpanFeatureComponent (atomOwner ⟨2744,by decide⟩) 124 (⟨130705259,209715200,by decide,by decide⟩ : ℚ) (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2744_0_0v (fun _ => activeSpan124) n2744_0_0t6
private theorem n2744_0_0j7 : SpanFeatureComponent (atomOwner ⟨2744,by decide⟩) 124 (⟨130705259,209715200,by decide,by decide⟩ : ℚ) (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2744_0_0v (by simp) n2744_0_0t7
private theorem n2744_0_0j8 : SpanFeatureComponent (atomOwner ⟨2744,by decide⟩) 124 (⟨130705259,209715200,by decide,by decide⟩ : ℚ) (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2744_0_0v (by simp) n2744_0_0t8
private theorem n2744_0_0j9 : SpanFeatureComponent (atomOwner ⟨2744,by decide⟩) 124 (⟨130705259,209715200,by decide,by decide⟩ : ℚ) (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2744_0_0v (by simp) n2744_0_0t9
private theorem n2744_0_0j4 : SpanFeatureComponent (atomOwner ⟨2744,by decide⟩) 124 (⟨130705259,209715200,by decide,by decide⟩ : ℚ) (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2744_valid endpointValue2745_valid endpointPass2744_4
private theorem n2744_0_0j10 : SpanFeatureComponent (atomOwner ⟨2744,by decide⟩) 124 (⟨130705259,209715200,by decide,by decide⟩ : ℚ) (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2744_valid endpointValue2745_valid endpointPass2744_10
theorem atomReplay2744 : Numerics.SpanFeatureBounds (atomOwner ⟨2744,by decide⟩) (atomSpan ⟨2744,by decide⟩) (atomLeft ⟨2744,by decide⟩) (atomRight ⟨2744,by decide⟩) := by
  have hs : atomSpan ⟨2744,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2744,by decide⟩ = (⟨130705259,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2744,by decide⟩ = (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2744_0_0j0
  · exact n2744_0_0j1
  · exact n2744_0_0j2
  · exact n2744_0_0j3
  · exact n2744_0_0j4
  · exact n2744_0_0j5
  · exact n2744_0_0j6
  · exact n2744_0_0j7
  · exact n2744_0_0j8
  · exact n2744_0_0j9
  · exact n2744_0_0j10
private theorem n2745_0_0j0 : SpanFeatureComponent (atomOwner ⟨2745,by decide⟩) 124 (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) (⟨6892867,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2745_0_0v (by simp) n2745_0_0t0
private theorem n2745_0_0j1 : SpanFeatureComponent (atomOwner ⟨2745,by decide⟩) 124 (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) (⟨6892867,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2745_0_0v (by simp) n2745_0_0t1
private theorem n2745_0_0j2 : SpanFeatureComponent (atomOwner ⟨2745,by decide⟩) 124 (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) (⟨6892867,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2745_0_0v (by simp) n2745_0_0t2
private theorem n2745_0_0j3 : SpanFeatureComponent (atomOwner ⟨2745,by decide⟩) 124 (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) (⟨6892867,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2745_0_0v (by simp) n2745_0_0t3
private theorem n2745_0_0j5 : SpanFeatureComponent (atomOwner ⟨2745,by decide⟩) 124 (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) (⟨6892867,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2745_0_0v (by simp) n2745_0_0t5
private theorem n2745_0_0j6 : SpanFeatureComponent (atomOwner ⟨2745,by decide⟩) 124 (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) (⟨6892867,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2745_0_0v (fun _ => activeSpan124) n2745_0_0t6
private theorem n2745_0_0j7 : SpanFeatureComponent (atomOwner ⟨2745,by decide⟩) 124 (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) (⟨6892867,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2745_0_0v (by simp) n2745_0_0t7
private theorem n2745_0_0j8 : SpanFeatureComponent (atomOwner ⟨2745,by decide⟩) 124 (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) (⟨6892867,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2745_0_0v (by simp) n2745_0_0t8
private theorem n2745_0_0j9 : SpanFeatureComponent (atomOwner ⟨2745,by decide⟩) 124 (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) (⟨6892867,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2745_0_0v (by simp) n2745_0_0t9
private theorem n2745_0_0j4 : SpanFeatureComponent (atomOwner ⟨2745,by decide⟩) 124 (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) (⟨6892867,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2745_valid endpointValue2746_valid endpointPass2745_4
private theorem n2745_0_0j10 : SpanFeatureComponent (atomOwner ⟨2745,by decide⟩) 124 (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) (⟨6892867,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2745_valid endpointValue2746_valid endpointPass2745_10
theorem atomReplay2745 : Numerics.SpanFeatureBounds (atomOwner ⟨2745,by decide⟩) (atomSpan ⟨2745,by decide⟩) (atomLeft ⟨2745,by decide⟩) (atomRight ⟨2745,by decide⟩) := by
  have hs : atomSpan ⟨2745,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2745,by decide⟩ = (⟨1129310393,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2745,by decide⟩ = (⟨6892867,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2745_0_0j0
  · exact n2745_0_0j1
  · exact n2745_0_0j2
  · exact n2745_0_0j3
  · exact n2745_0_0j4
  · exact n2745_0_0j5
  · exact n2745_0_0j6
  · exact n2745_0_0j7
  · exact n2745_0_0j8
  · exact n2745_0_0j9
  · exact n2745_0_0j10
private theorem n2746_0_0j0 : SpanFeatureComponent (atomOwner ⟨2746,by decide⟩) 124 (⟨6892867,11059200,by decide,by decide⟩ : ℚ) (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2746_0_0v (by simp) n2746_0_0t0
private theorem n2746_0_0j1 : SpanFeatureComponent (atomOwner ⟨2746,by decide⟩) 124 (⟨6892867,11059200,by decide,by decide⟩ : ℚ) (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2746_0_0v (by simp) n2746_0_0t1
private theorem n2746_0_0j2 : SpanFeatureComponent (atomOwner ⟨2746,by decide⟩) 124 (⟨6892867,11059200,by decide,by decide⟩ : ℚ) (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2746_0_0v (by simp) n2746_0_0t2
private theorem n2746_0_0j3 : SpanFeatureComponent (atomOwner ⟨2746,by decide⟩) 124 (⟨6892867,11059200,by decide,by decide⟩ : ℚ) (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2746_0_0v (by simp) n2746_0_0t3
private theorem n2746_0_0j5 : SpanFeatureComponent (atomOwner ⟨2746,by decide⟩) 124 (⟨6892867,11059200,by decide,by decide⟩ : ℚ) (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2746_0_0v (by simp) n2746_0_0t5
private theorem n2746_0_0j6 : SpanFeatureComponent (atomOwner ⟨2746,by decide⟩) 124 (⟨6892867,11059200,by decide,by decide⟩ : ℚ) (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2746_0_0v (fun _ => activeSpan124) n2746_0_0t6
private theorem n2746_0_0j7 : SpanFeatureComponent (atomOwner ⟨2746,by decide⟩) 124 (⟨6892867,11059200,by decide,by decide⟩ : ℚ) (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2746_0_0v (by simp) n2746_0_0t7
private theorem n2746_0_0j8 : SpanFeatureComponent (atomOwner ⟨2746,by decide⟩) 124 (⟨6892867,11059200,by decide,by decide⟩ : ℚ) (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2746_0_0v (by simp) n2746_0_0t8
private theorem n2746_0_0j9 : SpanFeatureComponent (atomOwner ⟨2746,by decide⟩) 124 (⟨6892867,11059200,by decide,by decide⟩ : ℚ) (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2746_0_0v (by simp) n2746_0_0t9
private theorem n2746_0_0j4 : SpanFeatureComponent (atomOwner ⟨2746,by decide⟩) 124 (⟨6892867,11059200,by decide,by decide⟩ : ℚ) (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2746_valid endpointValue2747_valid endpointPass2746_4
private theorem n2746_0_0j10 : SpanFeatureComponent (atomOwner ⟨2746,by decide⟩) 124 (⟨6892867,11059200,by decide,by decide⟩ : ℚ) (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2746_valid endpointValue2747_valid endpointPass2746_10
theorem atomReplay2746 : Numerics.SpanFeatureBounds (atomOwner ⟨2746,by decide⟩) (atomSpan ⟨2746,by decide⟩) (atomLeft ⟨2746,by decide⟩) (atomRight ⟨2746,by decide⟩) := by
  have hs : atomSpan ⟨2746,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2746,by decide⟩ = (⟨6892867,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2746,by decide⟩ = (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2746_0_0j0
  · exact n2746_0_0j1
  · exact n2746_0_0j2
  · exact n2746_0_0j3
  · exact n2746_0_0j4
  · exact n2746_0_0j5
  · exact n2746_0_0j6
  · exact n2746_0_0j7
  · exact n2746_0_0j8
  · exact n2746_0_0j9
  · exact n2746_0_0j10
private theorem n2747_0_0j0 : SpanFeatureComponent (atomOwner ⟨2747,by decide⟩) 124 (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) (⟨141170143,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2747_0_0v (by simp) n2747_0_0t0
private theorem n2747_0_0j1 : SpanFeatureComponent (atomOwner ⟨2747,by decide⟩) 124 (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) (⟨141170143,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2747_0_0v (by simp) n2747_0_0t1
private theorem n2747_0_0j2 : SpanFeatureComponent (atomOwner ⟨2747,by decide⟩) 124 (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) (⟨141170143,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2747_0_0v (by simp) n2747_0_0t2
private theorem n2747_0_0j3 : SpanFeatureComponent (atomOwner ⟨2747,by decide⟩) 124 (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) (⟨141170143,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2747_0_0v (by simp) n2747_0_0t3
private theorem n2747_0_0j5 : SpanFeatureComponent (atomOwner ⟨2747,by decide⟩) 124 (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) (⟨141170143,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2747_0_0v (by simp) n2747_0_0t5
private theorem n2747_0_0j6 : SpanFeatureComponent (atomOwner ⟨2747,by decide⟩) 124 (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) (⟨141170143,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2747_0_0v (fun _ => activeSpan124) n2747_0_0t6
private theorem n2747_0_0j7 : SpanFeatureComponent (atomOwner ⟨2747,by decide⟩) 124 (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) (⟨141170143,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2747_0_0v (by simp) n2747_0_0t7
private theorem n2747_0_0j8 : SpanFeatureComponent (atomOwner ⟨2747,by decide⟩) 124 (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) (⟨141170143,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2747_0_0v (by simp) n2747_0_0t8
private theorem n2747_0_0j9 : SpanFeatureComponent (atomOwner ⟨2747,by decide⟩) 124 (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) (⟨141170143,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2747_0_0v (by simp) n2747_0_0t9
private theorem n2747_0_0j4 : SpanFeatureComponent (atomOwner ⟨2747,by decide⟩) 124 (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) (⟨141170143,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2747_valid endpointValue2748_valid endpointPass2747_4
private theorem n2747_0_0j10 : SpanFeatureComponent (atomOwner ⟨2747,by decide⟩) 124 (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) (⟨141170143,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2747_valid endpointValue2748_valid endpointPass2747_10
theorem atomReplay2747 : Numerics.SpanFeatureBounds (atomOwner ⟨2747,by decide⟩) (atomSpan ⟨2747,by decide⟩) (atomLeft ⟨2747,by decide⟩) (atomRight ⟨2747,by decide⟩) := by
  have hs : atomSpan ⟨2747,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2747,by decide⟩ = (⟨1045689117,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2747,by decide⟩ = (⟨141170143,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2747_0_0j0
  · exact n2747_0_0j1
  · exact n2747_0_0j2
  · exact n2747_0_0j3
  · exact n2747_0_0j4
  · exact n2747_0_0j5
  · exact n2747_0_0j6
  · exact n2747_0_0j7
  · exact n2747_0_0j8
  · exact n2747_0_0j9
  · exact n2747_0_0j10
private theorem n2748_0_0j0 : SpanFeatureComponent (atomOwner ⟨2748,by decide⟩) 124 (⟨141170143,226492416,by decide,by decide⟩ : ℚ) (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2748_0_0v (by simp) n2748_0_0t0
private theorem n2748_0_0j1 : SpanFeatureComponent (atomOwner ⟨2748,by decide⟩) 124 (⟨141170143,226492416,by decide,by decide⟩ : ℚ) (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2748_0_0v (by simp) n2748_0_0t1
private theorem n2748_0_0j2 : SpanFeatureComponent (atomOwner ⟨2748,by decide⟩) 124 (⟨141170143,226492416,by decide,by decide⟩ : ℚ) (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2748_0_0v (by simp) n2748_0_0t2
private theorem n2748_0_0j3 : SpanFeatureComponent (atomOwner ⟨2748,by decide⟩) 124 (⟨141170143,226492416,by decide,by decide⟩ : ℚ) (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2748_0_0v (by simp) n2748_0_0t3
private theorem n2748_0_0j5 : SpanFeatureComponent (atomOwner ⟨2748,by decide⟩) 124 (⟨141170143,226492416,by decide,by decide⟩ : ℚ) (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2748_0_0v (by simp) n2748_0_0t5
private theorem n2748_0_0j6 : SpanFeatureComponent (atomOwner ⟨2748,by decide⟩) 124 (⟨141170143,226492416,by decide,by decide⟩ : ℚ) (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2748_0_0v (fun _ => activeSpan124) n2748_0_0t6
private theorem n2748_0_0j7 : SpanFeatureComponent (atomOwner ⟨2748,by decide⟩) 124 (⟨141170143,226492416,by decide,by decide⟩ : ℚ) (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2748_0_0v (by simp) n2748_0_0t7
private theorem n2748_0_0j8 : SpanFeatureComponent (atomOwner ⟨2748,by decide⟩) 124 (⟨141170143,226492416,by decide,by decide⟩ : ℚ) (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2748_0_0v (by simp) n2748_0_0t8
private theorem n2748_0_0j9 : SpanFeatureComponent (atomOwner ⟨2748,by decide⟩) 124 (⟨141170143,226492416,by decide,by decide⟩ : ℚ) (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2748_0_0v (by simp) n2748_0_0t9
private theorem n2748_0_0j4 : SpanFeatureComponent (atomOwner ⟨2748,by decide⟩) 124 (⟨141170143,226492416,by decide,by decide⟩ : ℚ) (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2748_valid endpointValue2749_valid endpointPass2748_4
private theorem n2748_0_0j10 : SpanFeatureComponent (atomOwner ⟨2748,by decide⟩) 124 (⟨141170143,226492416,by decide,by decide⟩ : ℚ) (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2748_valid endpointValue2749_valid endpointPass2748_10
theorem atomReplay2748 : Numerics.SpanFeatureBounds (atomOwner ⟨2748,by decide⟩) (atomSpan ⟨2748,by decide⟩) (atomLeft ⟨2748,by decide⟩) (atomRight ⟨2748,by decide⟩) := by
  have hs : atomSpan ⟨2748,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2748,by decide⟩ = (⟨141170143,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2748,by decide⟩ = (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2748_0_0j0
  · exact n2748_0_0j1
  · exact n2748_0_0j2
  · exact n2748_0_0j3
  · exact n2748_0_0j4
  · exact n2748_0_0j5
  · exact n2748_0_0j6
  · exact n2748_0_0j7
  · exact n2748_0_0j8
  · exact n2748_0_0j9
  · exact n2748_0_0j10
private theorem n2749_0_0j0 : SpanFeatureComponent (atomOwner ⟨2749,by decide⟩) 124 (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) (⟨653585,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2749_0_0v (by simp) n2749_0_0t0
private theorem n2749_0_0j1 : SpanFeatureComponent (atomOwner ⟨2749,by decide⟩) 124 (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) (⟨653585,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2749_0_0v (by simp) n2749_0_0t1
private theorem n2749_0_0j2 : SpanFeatureComponent (atomOwner ⟨2749,by decide⟩) 124 (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) (⟨653585,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2749_0_0v (by simp) n2749_0_0t2
private theorem n2749_0_0j3 : SpanFeatureComponent (atomOwner ⟨2749,by decide⟩) 124 (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) (⟨653585,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2749_0_0v (by simp) n2749_0_0t3
private theorem n2749_0_0j5 : SpanFeatureComponent (atomOwner ⟨2749,by decide⟩) 124 (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) (⟨653585,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2749_0_0v (by simp) n2749_0_0t5
private theorem n2749_0_0j6 : SpanFeatureComponent (atomOwner ⟨2749,by decide⟩) 124 (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) (⟨653585,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2749_0_0v (fun _ => activeSpan124) n2749_0_0t6
private theorem n2749_0_0j7 : SpanFeatureComponent (atomOwner ⟨2749,by decide⟩) 124 (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) (⟨653585,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2749_0_0v (by simp) n2749_0_0t7
private theorem n2749_0_0j8 : SpanFeatureComponent (atomOwner ⟨2749,by decide⟩) 124 (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) (⟨653585,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2749_0_0v (by simp) n2749_0_0t8
private theorem n2749_0_0j9 : SpanFeatureComponent (atomOwner ⟨2749,by decide⟩) 124 (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) (⟨653585,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2749_0_0v (by simp) n2749_0_0t9
private theorem n2749_0_0j4 : SpanFeatureComponent (atomOwner ⟨2749,by decide⟩) 124 (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) (⟨653585,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2749_valid endpointValue2750_valid endpointPass2749_4
private theorem n2749_0_0j10 : SpanFeatureComponent (atomOwner ⟨2749,by decide⟩) 124 (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) (⟨653585,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2749_valid endpointValue2750_valid endpointPass2749_10
theorem atomReplay2749 : Numerics.SpanFeatureBounds (atomOwner ⟨2749,by decide⟩) (atomSpan ⟨2749,by decide⟩) (atomLeft ⟨2749,by decide⟩) (atomRight ⟨2749,by decide⟩) := by
  have hs : atomSpan ⟨2749,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2749,by decide⟩ = (⟨28234450549,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2749,by decide⟩ = (⟨653585,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2749_0_0j0
  · exact n2749_0_0j1
  · exact n2749_0_0j2
  · exact n2749_0_0j3
  · exact n2749_0_0j4
  · exact n2749_0_0j5
  · exact n2749_0_0j6
  · exact n2749_0_0j7
  · exact n2749_0_0j8
  · exact n2749_0_0j9
  · exact n2749_0_0j10
private theorem n2750_0_0j0 : SpanFeatureComponent (atomOwner ⟨2750,by decide⟩) 124 (⟨653585,1048576,by decide,by decide⟩ : ℚ) (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2750_0_0v (by simp) n2750_0_0t0
private theorem n2750_0_0j1 : SpanFeatureComponent (atomOwner ⟨2750,by decide⟩) 124 (⟨653585,1048576,by decide,by decide⟩ : ℚ) (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2750_0_0v (by simp) n2750_0_0t1
private theorem n2750_0_0j2 : SpanFeatureComponent (atomOwner ⟨2750,by decide⟩) 124 (⟨653585,1048576,by decide,by decide⟩ : ℚ) (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2750_0_0v (by simp) n2750_0_0t2
private theorem n2750_0_0j3 : SpanFeatureComponent (atomOwner ⟨2750,by decide⟩) 124 (⟨653585,1048576,by decide,by decide⟩ : ℚ) (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2750_0_0v (by simp) n2750_0_0t3
private theorem n2750_0_0j5 : SpanFeatureComponent (atomOwner ⟨2750,by decide⟩) 124 (⟨653585,1048576,by decide,by decide⟩ : ℚ) (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2750_0_0v (by simp) n2750_0_0t5
private theorem n2750_0_0j6 : SpanFeatureComponent (atomOwner ⟨2750,by decide⟩) 124 (⟨653585,1048576,by decide,by decide⟩ : ℚ) (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2750_0_0v (fun _ => activeSpan124) n2750_0_0t6
private theorem n2750_0_0j7 : SpanFeatureComponent (atomOwner ⟨2750,by decide⟩) 124 (⟨653585,1048576,by decide,by decide⟩ : ℚ) (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2750_0_0v (by simp) n2750_0_0t7
private theorem n2750_0_0j8 : SpanFeatureComponent (atomOwner ⟨2750,by decide⟩) 124 (⟨653585,1048576,by decide,by decide⟩ : ℚ) (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2750_0_0v (by simp) n2750_0_0t8
private theorem n2750_0_0j9 : SpanFeatureComponent (atomOwner ⟨2750,by decide⟩) 124 (⟨653585,1048576,by decide,by decide⟩ : ℚ) (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2750_0_0v (by simp) n2750_0_0t9
private theorem n2750_0_0j4 : SpanFeatureComponent (atomOwner ⟨2750,by decide⟩) 124 (⟨653585,1048576,by decide,by decide⟩ : ℚ) (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2750_valid endpointValue2751_valid endpointPass2750_4
private theorem n2750_0_0j10 : SpanFeatureComponent (atomOwner ⟨2750,by decide⟩) 124 (⟨653585,1048576,by decide,by decide⟩ : ℚ) (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2750_valid endpointValue2751_valid endpointPass2750_10
theorem atomReplay2750 : Numerics.SpanFeatureBounds (atomOwner ⟨2750,by decide⟩) (atomSpan ⟨2750,by decide⟩) (atomLeft ⟨2750,by decide⟩) (atomRight ⟨2750,by decide⟩) := by
  have hs : atomSpan ⟨2750,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2750,by decide⟩ = (⟨653585,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2750,by decide⟩ = (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2750_0_0j0
  · exact n2750_0_0j1
  · exact n2750_0_0j2
  · exact n2750_0_0j3
  · exact n2750_0_0j4
  · exact n2750_0_0j5
  · exact n2750_0_0j6
  · exact n2750_0_0j7
  · exact n2750_0_0j8
  · exact n2750_0_0j9
  · exact n2750_0_0j10
private theorem n2751_0_0j0 : SpanFeatureComponent (atomOwner ⟨2751,by decide⟩) 124 (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2751_0_0v (by simp) n2751_0_0t0
private theorem n2751_0_0j1 : SpanFeatureComponent (atomOwner ⟨2751,by decide⟩) 124 (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2751_0_0v (by simp) n2751_0_0t1
private theorem n2751_0_0j2 : SpanFeatureComponent (atomOwner ⟨2751,by decide⟩) 124 (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2751_0_0v (by simp) n2751_0_0t2
private theorem n2751_0_0j3 : SpanFeatureComponent (atomOwner ⟨2751,by decide⟩) 124 (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2751_0_0v (by simp) n2751_0_0t3
private theorem n2751_0_0j5 : SpanFeatureComponent (atomOwner ⟨2751,by decide⟩) 124 (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2751_0_0v (by simp) n2751_0_0t5
private theorem n2751_0_0j6 : SpanFeatureComponent (atomOwner ⟨2751,by decide⟩) 124 (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2751_0_0v (fun _ => activeSpan124) n2751_0_0t6
private theorem n2751_0_0j7 : SpanFeatureComponent (atomOwner ⟨2751,by decide⟩) 124 (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2751_0_0v (by simp) n2751_0_0t7
private theorem n2751_0_0j8 : SpanFeatureComponent (atomOwner ⟨2751,by decide⟩) 124 (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2751_0_0v (by simp) n2751_0_0t8
private theorem n2751_0_0j9 : SpanFeatureComponent (atomOwner ⟨2751,by decide⟩) 124 (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2751_0_0v (by simp) n2751_0_0t9
private theorem n2751_0_0j4 : SpanFeatureComponent (atomOwner ⟨2751,by decide⟩) 124 (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2751_valid endpointValue2752_valid endpointPass2751_4
private theorem n2751_0_0j10 : SpanFeatureComponent (atomOwner ⟨2751,by decide⟩) 124 (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2751_valid endpointValue2752_valid endpointPass2751_10
theorem atomReplay2751 : Numerics.SpanFeatureBounds (atomOwner ⟨2751,by decide⟩) (atomSpan ⟨2751,by decide⟩) (atomLeft ⟨2751,by decide⟩) (atomRight ⟨2751,by decide⟩) := by
  have hs : atomSpan ⟨2751,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2751,by decide⟩ = (⟨28235292947,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2751,by decide⟩ = (⟨3529464173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2751_0_0j0
  · exact n2751_0_0j1
  · exact n2751_0_0j2
  · exact n2751_0_0j3
  · exact n2751_0_0j4
  · exact n2751_0_0j5
  · exact n2751_0_0j6
  · exact n2751_0_0j7
  · exact n2751_0_0j8
  · exact n2751_0_0j9
  · exact n2751_0_0j10

theorem replayPart85 : CoversIndices AtomReplayed 2720 2752 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2720 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2720
  · intro h
    exact atomReplay2721
  · intro h
    exact atomReplay2722
  · intro h
    exact atomReplay2723
  · intro h
    exact atomReplay2724
  · intro h
    exact atomReplay2725
  · intro h
    exact atomReplay2726
  · intro h
    exact atomReplay2727
  · intro h
    exact atomReplay2728
  · intro h
    exact atomReplay2729
  · intro h
    exact atomReplay2730
  · intro h
    exact atomReplay2731
  · intro h
    exact atomReplay2732
  · intro h
    exact atomReplay2733
  · intro h
    exact atomReplay2734
  · intro h
    exact atomReplay2735
  · intro h
    exact atomReplay2736
  · intro h
    exact atomReplay2737
  · intro h
    exact atomReplay2738
  · intro h
    exact atomReplay2739
  · intro h
    exact atomReplay2740
  · intro h
    exact atomReplay2741
  · intro h
    exact atomReplay2742
  · intro h
    exact atomReplay2743
  · intro h
    exact atomReplay2744
  · intro h
    exact atomReplay2745
  · intro h
    exact atomReplay2746
  · intro h
    exact atomReplay2747
  · intro h
    exact atomReplay2748
  · intro h
    exact atomReplay2749
  · intro h
    exact atomReplay2750
  · intro h
    exact atomReplay2751
end Frankl.CertificateFeature
