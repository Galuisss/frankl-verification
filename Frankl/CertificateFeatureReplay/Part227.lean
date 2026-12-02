import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part227
import Frankl.CertificateFeatureReplay.Part225
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7264_0_0j0 : SpanFeatureComponent (atomOwner ⟨7264,by decide⟩) 131 (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7264_0_0v (by simp) n7264_0_0t0
private theorem n7264_0_0j1 : SpanFeatureComponent (atomOwner ⟨7264,by decide⟩) 131 (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7264_0_0v (by simp) n7264_0_0t1
private theorem n7264_0_0j2 : SpanFeatureComponent (atomOwner ⟨7264,by decide⟩) 131 (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7264_0_0v (by simp) n7264_0_0t2
private theorem n7264_0_0j3 : SpanFeatureComponent (atomOwner ⟨7264,by decide⟩) 131 (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7264_0_0v (by simp) n7264_0_0t3
private theorem n7264_0_0j5 : SpanFeatureComponent (atomOwner ⟨7264,by decide⟩) 131 (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7264_0_0v (by simp) n7264_0_0t5
private theorem n7264_0_0j6 : SpanFeatureComponent (atomOwner ⟨7264,by decide⟩) 131 (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7264_0_0v (fun _ => activeSpan131) n7264_0_0t6
private theorem n7264_0_0j7 : SpanFeatureComponent (atomOwner ⟨7264,by decide⟩) 131 (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7264_0_0v (by simp) n7264_0_0t7
private theorem n7264_0_0j8 : SpanFeatureComponent (atomOwner ⟨7264,by decide⟩) 131 (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7264_0_0v (by simp) n7264_0_0t8
private theorem n7264_0_0j9 : SpanFeatureComponent (atomOwner ⟨7264,by decide⟩) 131 (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7264_0_0v (by simp) n7264_0_0t9
private theorem n7264_0_0j4 : SpanFeatureComponent (atomOwner ⟨7264,by decide⟩) 131 (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7264_valid endpointValue7265_valid endpointPass7264_4
private theorem n7264_0_0j10 : SpanFeatureComponent (atomOwner ⟨7264,by decide⟩) 131 (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7264_valid endpointValue7265_valid endpointPass7264_10
theorem atomReplay7264 : Numerics.SpanFeatureBounds (atomOwner ⟨7264,by decide⟩) (atomSpan ⟨7264,by decide⟩) (atomLeft ⟨7264,by decide⟩) (atomRight ⟨7264,by decide⟩) := by
  have hs : atomSpan ⟨7264,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7264,by decide⟩ = (⟨29857891571,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7264,by decide⟩ = (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7264_0_0j0
  · exact n7264_0_0j1
  · exact n7264_0_0j2
  · exact n7264_0_0j3
  · exact n7264_0_0j4
  · exact n7264_0_0j5
  · exact n7264_0_0j6
  · exact n7264_0_0j7
  · exact n7264_0_0j8
  · exact n7264_0_0j9
  · exact n7264_0_0j10
private theorem n7265_0_0j0 : SpanFeatureComponent (atomOwner ⟨7265,by decide⟩) 131 (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7265_0_0v (by simp) n7265_0_0t0
private theorem n7265_0_0j1 : SpanFeatureComponent (atomOwner ⟨7265,by decide⟩) 131 (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7265_0_0v (by simp) n7265_0_0t1
private theorem n7265_0_0j2 : SpanFeatureComponent (atomOwner ⟨7265,by decide⟩) 131 (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7265_0_0v (by simp) n7265_0_0t2
private theorem n7265_0_0j3 : SpanFeatureComponent (atomOwner ⟨7265,by decide⟩) 131 (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7265_0_0v (by simp) n7265_0_0t3
private theorem n7265_0_0j5 : SpanFeatureComponent (atomOwner ⟨7265,by decide⟩) 131 (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7265_0_0v (by simp) n7265_0_0t5
private theorem n7265_0_0j6 : SpanFeatureComponent (atomOwner ⟨7265,by decide⟩) 131 (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7265_0_0v (fun _ => activeSpan131) n7265_0_0t6
private theorem n7265_0_0j7 : SpanFeatureComponent (atomOwner ⟨7265,by decide⟩) 131 (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7265_0_0v (by simp) n7265_0_0t7
private theorem n7265_0_0j8 : SpanFeatureComponent (atomOwner ⟨7265,by decide⟩) 131 (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7265_0_0v (by simp) n7265_0_0t8
private theorem n7265_0_0j9 : SpanFeatureComponent (atomOwner ⟨7265,by decide⟩) 131 (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7265_0_0v (by simp) n7265_0_0t9
private theorem n7265_0_0j4 : SpanFeatureComponent (atomOwner ⟨7265,by decide⟩) 131 (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7265_valid endpointValue7266_valid endpointPass7265_4
private theorem n7265_0_0j10 : SpanFeatureComponent (atomOwner ⟨7265,by decide⟩) 131 (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7265_valid endpointValue7266_valid endpointPass7265_10
theorem atomReplay7265 : Numerics.SpanFeatureBounds (atomOwner ⟨7265,by decide⟩) (atomSpan ⟨7265,by decide⟩) (atomLeft ⟨7265,by decide⟩) (atomRight ⟨7265,by decide⟩) := by
  have hs : atomSpan ⟨7265,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7265,by decide⟩ = (⟨3732279389,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7265,by decide⟩ = (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7265_0_0j0
  · exact n7265_0_0j1
  · exact n7265_0_0j2
  · exact n7265_0_0j3
  · exact n7265_0_0j4
  · exact n7265_0_0j5
  · exact n7265_0_0j6
  · exact n7265_0_0j7
  · exact n7265_0_0j8
  · exact n7265_0_0j9
  · exact n7265_0_0j10
private theorem n7266_0_0j0 : SpanFeatureComponent (atomOwner ⟨7266,by decide⟩) 131 (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) (⟨58318201,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7266_0_0v (by simp) n7266_0_0t0
private theorem n7266_0_0j1 : SpanFeatureComponent (atomOwner ⟨7266,by decide⟩) 131 (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) (⟨58318201,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7266_0_0v (by simp) n7266_0_0t1
private theorem n7266_0_0j2 : SpanFeatureComponent (atomOwner ⟨7266,by decide⟩) 131 (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) (⟨58318201,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7266_0_0v (by simp) n7266_0_0t2
private theorem n7266_0_0j3 : SpanFeatureComponent (atomOwner ⟨7266,by decide⟩) 131 (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) (⟨58318201,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7266_0_0v (by simp) n7266_0_0t3
private theorem n7266_0_0j5 : SpanFeatureComponent (atomOwner ⟨7266,by decide⟩) 131 (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) (⟨58318201,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7266_0_0v (by simp) n7266_0_0t5
private theorem n7266_0_0j6 : SpanFeatureComponent (atomOwner ⟨7266,by decide⟩) 131 (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) (⟨58318201,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7266_0_0v (fun _ => activeSpan131) n7266_0_0t6
private theorem n7266_0_0j7 : SpanFeatureComponent (atomOwner ⟨7266,by decide⟩) 131 (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) (⟨58318201,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7266_0_0v (by simp) n7266_0_0t7
private theorem n7266_0_0j8 : SpanFeatureComponent (atomOwner ⟨7266,by decide⟩) 131 (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) (⟨58318201,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7266_0_0v (by simp) n7266_0_0t8
private theorem n7266_0_0j9 : SpanFeatureComponent (atomOwner ⟨7266,by decide⟩) 131 (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) (⟨58318201,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7266_0_0v (by simp) n7266_0_0t9
private theorem n7266_0_0j4 : SpanFeatureComponent (atomOwner ⟨7266,by decide⟩) 131 (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) (⟨58318201,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7266_valid endpointValue7267_valid endpointPass7266_4
private theorem n7266_0_0j10 : SpanFeatureComponent (atomOwner ⟨7266,by decide⟩) 131 (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) (⟨58318201,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7266_valid endpointValue7267_valid endpointPass7266_10
theorem atomReplay7266 : Numerics.SpanFeatureBounds (atomOwner ⟨7266,by decide⟩) (atomSpan ⟨7266,by decide⟩) (atomLeft ⟨7266,by decide⟩) (atomRight ⟨7266,by decide⟩) := by
  have hs : atomSpan ⟨7266,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7266,by decide⟩ = (⟨1105873243,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7266,by decide⟩ = (⟨58318201,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7266_0_0j0
  · exact n7266_0_0j1
  · exact n7266_0_0j2
  · exact n7266_0_0j3
  · exact n7266_0_0j4
  · exact n7266_0_0j5
  · exact n7266_0_0j6
  · exact n7266_0_0j7
  · exact n7266_0_0j8
  · exact n7266_0_0j9
  · exact n7266_0_0j10
private theorem n7267_0_0j0 : SpanFeatureComponent (atomOwner ⟨7267,by decide⟩) 131 (⟨58318201,88473600,by decide,by decide⟩ : ℚ) (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7267_0_0v (by simp) n7267_0_0t0
private theorem n7267_0_0j1 : SpanFeatureComponent (atomOwner ⟨7267,by decide⟩) 131 (⟨58318201,88473600,by decide,by decide⟩ : ℚ) (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7267_0_0v (by simp) n7267_0_0t1
private theorem n7267_0_0j2 : SpanFeatureComponent (atomOwner ⟨7267,by decide⟩) 131 (⟨58318201,88473600,by decide,by decide⟩ : ℚ) (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7267_0_0v (by simp) n7267_0_0t2
private theorem n7267_0_0j3 : SpanFeatureComponent (atomOwner ⟨7267,by decide⟩) 131 (⟨58318201,88473600,by decide,by decide⟩ : ℚ) (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7267_0_0v (by simp) n7267_0_0t3
private theorem n7267_0_0j5 : SpanFeatureComponent (atomOwner ⟨7267,by decide⟩) 131 (⟨58318201,88473600,by decide,by decide⟩ : ℚ) (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7267_0_0v (by simp) n7267_0_0t5
private theorem n7267_0_0j6 : SpanFeatureComponent (atomOwner ⟨7267,by decide⟩) 131 (⟨58318201,88473600,by decide,by decide⟩ : ℚ) (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7267_0_0v (fun _ => activeSpan131) n7267_0_0t6
private theorem n7267_0_0j7 : SpanFeatureComponent (atomOwner ⟨7267,by decide⟩) 131 (⟨58318201,88473600,by decide,by decide⟩ : ℚ) (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7267_0_0v (by simp) n7267_0_0t7
private theorem n7267_0_0j8 : SpanFeatureComponent (atomOwner ⟨7267,by decide⟩) 131 (⟨58318201,88473600,by decide,by decide⟩ : ℚ) (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7267_0_0v (by simp) n7267_0_0t8
private theorem n7267_0_0j9 : SpanFeatureComponent (atomOwner ⟨7267,by decide⟩) 131 (⟨58318201,88473600,by decide,by decide⟩ : ℚ) (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7267_0_0v (by simp) n7267_0_0t9
private theorem n7267_0_0j4 : SpanFeatureComponent (atomOwner ⟨7267,by decide⟩) 131 (⟨58318201,88473600,by decide,by decide⟩ : ℚ) (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7267_valid endpointValue7268_valid endpointPass7267_4
private theorem n7267_0_0j10 : SpanFeatureComponent (atomOwner ⟨7267,by decide⟩) 131 (⟨58318201,88473600,by decide,by decide⟩ : ℚ) (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7267_valid endpointValue7268_valid endpointPass7267_10
theorem atomReplay7267 : Numerics.SpanFeatureBounds (atomOwner ⟨7267,by decide⟩) (atomSpan ⟨7267,by decide⟩) (atomLeft ⟨7267,by decide⟩) (atomRight ⟨7267,by decide⟩) := by
  have hs : atomSpan ⟨7267,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7267,by decide⟩ = (⟨58318201,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7267,by decide⟩ = (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7267_0_0j0
  · exact n7267_0_0j1
  · exact n7267_0_0j2
  · exact n7267_0_0j3
  · exact n7267_0_0j4
  · exact n7267_0_0j5
  · exact n7267_0_0j6
  · exact n7267_0_0j7
  · exact n7267_0_0j8
  · exact n7267_0_0j9
  · exact n7267_0_0j10
private theorem n7268_0_0j0 : SpanFeatureComponent (atomOwner ⟨7268,by decide⟩) 131 (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) (⟨138238881,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7268_0_0v (by simp) n7268_0_0t0
private theorem n7268_0_0j1 : SpanFeatureComponent (atomOwner ⟨7268,by decide⟩) 131 (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) (⟨138238881,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7268_0_0v (by simp) n7268_0_0t1
private theorem n7268_0_0j2 : SpanFeatureComponent (atomOwner ⟨7268,by decide⟩) 131 (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) (⟨138238881,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7268_0_0v (by simp) n7268_0_0t2
private theorem n7268_0_0j3 : SpanFeatureComponent (atomOwner ⟨7268,by decide⟩) 131 (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) (⟨138238881,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7268_0_0v (by simp) n7268_0_0t3
private theorem n7268_0_0j5 : SpanFeatureComponent (atomOwner ⟨7268,by decide⟩) 131 (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) (⟨138238881,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7268_0_0v (by simp) n7268_0_0t5
private theorem n7268_0_0j6 : SpanFeatureComponent (atomOwner ⟨7268,by decide⟩) 131 (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) (⟨138238881,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7268_0_0v (fun _ => activeSpan131) n7268_0_0t6
private theorem n7268_0_0j7 : SpanFeatureComponent (atomOwner ⟨7268,by decide⟩) 131 (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) (⟨138238881,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7268_0_0v (by simp) n7268_0_0t7
private theorem n7268_0_0j8 : SpanFeatureComponent (atomOwner ⟨7268,by decide⟩) 131 (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) (⟨138238881,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7268_0_0v (by simp) n7268_0_0t8
private theorem n7268_0_0j9 : SpanFeatureComponent (atomOwner ⟨7268,by decide⟩) 131 (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) (⟨138238881,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7268_0_0v (by simp) n7268_0_0t9
private theorem n7268_0_0j4 : SpanFeatureComponent (atomOwner ⟨7268,by decide⟩) 131 (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) (⟨138238881,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7268_valid endpointValue7269_valid endpointPass7268_4
private theorem n7268_0_0j10 : SpanFeatureComponent (atomOwner ⟨7268,by decide⟩) 131 (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) (⟨138238881,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7268_valid endpointValue7269_valid endpointPass7268_10
theorem atomReplay7268 : Numerics.SpanFeatureBounds (atomOwner ⟨7268,by decide⟩) (atomSpan ⟨7268,by decide⟩) (atomLeft ⟨7268,by decide⟩) (atomRight ⟨7268,by decide⟩) := by
  have hs : atomSpan ⟨7268,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7268,by decide⟩ = (⟨29859259159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7268,by decide⟩ = (⟨138238881,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7268_0_0j0
  · exact n7268_0_0j1
  · exact n7268_0_0j2
  · exact n7268_0_0j3
  · exact n7268_0_0j4
  · exact n7268_0_0j5
  · exact n7268_0_0j6
  · exact n7268_0_0j7
  · exact n7268_0_0j8
  · exact n7268_0_0j9
  · exact n7268_0_0j10
private theorem n7269_0_0j0 : SpanFeatureComponent (atomOwner ⟨7269,by decide⟩) 131 (⟨138238881,209715200,by decide,by decide⟩ : ℚ) (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7269_0_0v (by simp) n7269_0_0t0
private theorem n7269_0_0j1 : SpanFeatureComponent (atomOwner ⟨7269,by decide⟩) 131 (⟨138238881,209715200,by decide,by decide⟩ : ℚ) (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7269_0_0v (by simp) n7269_0_0t1
private theorem n7269_0_0j2 : SpanFeatureComponent (atomOwner ⟨7269,by decide⟩) 131 (⟨138238881,209715200,by decide,by decide⟩ : ℚ) (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7269_0_0v (by simp) n7269_0_0t2
private theorem n7269_0_0j3 : SpanFeatureComponent (atomOwner ⟨7269,by decide⟩) 131 (⟨138238881,209715200,by decide,by decide⟩ : ℚ) (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7269_0_0v (by simp) n7269_0_0t3
private theorem n7269_0_0j5 : SpanFeatureComponent (atomOwner ⟨7269,by decide⟩) 131 (⟨138238881,209715200,by decide,by decide⟩ : ℚ) (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7269_0_0v (by simp) n7269_0_0t5
private theorem n7269_0_0j6 : SpanFeatureComponent (atomOwner ⟨7269,by decide⟩) 131 (⟨138238881,209715200,by decide,by decide⟩ : ℚ) (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7269_0_0v (fun _ => activeSpan131) n7269_0_0t6
private theorem n7269_0_0j7 : SpanFeatureComponent (atomOwner ⟨7269,by decide⟩) 131 (⟨138238881,209715200,by decide,by decide⟩ : ℚ) (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7269_0_0v (by simp) n7269_0_0t7
private theorem n7269_0_0j8 : SpanFeatureComponent (atomOwner ⟨7269,by decide⟩) 131 (⟨138238881,209715200,by decide,by decide⟩ : ℚ) (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7269_0_0v (by simp) n7269_0_0t8
private theorem n7269_0_0j9 : SpanFeatureComponent (atomOwner ⟨7269,by decide⟩) 131 (⟨138238881,209715200,by decide,by decide⟩ : ℚ) (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7269_0_0v (by simp) n7269_0_0t9
private theorem n7269_0_0j4 : SpanFeatureComponent (atomOwner ⟨7269,by decide⟩) 131 (⟨138238881,209715200,by decide,by decide⟩ : ℚ) (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7269_valid endpointValue7270_valid endpointPass7269_4
private theorem n7269_0_0j10 : SpanFeatureComponent (atomOwner ⟨7269,by decide⟩) 131 (⟨138238881,209715200,by decide,by decide⟩ : ℚ) (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7269_valid endpointValue7270_valid endpointPass7269_10
theorem atomReplay7269 : Numerics.SpanFeatureBounds (atomOwner ⟨7269,by decide⟩) (atomSpan ⟨7269,by decide⟩) (atomLeft ⟨7269,by decide⟩) (atomRight ⟨7269,by decide⟩) := by
  have hs : atomSpan ⟨7269,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7269,by decide⟩ = (⟨138238881,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7269,by decide⟩ = (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7269_0_0j0
  · exact n7269_0_0j1
  · exact n7269_0_0j2
  · exact n7269_0_0j3
  · exact n7269_0_0j4
  · exact n7269_0_0j5
  · exact n7269_0_0j6
  · exact n7269_0_0j7
  · exact n7269_0_0j8
  · exact n7269_0_0j9
  · exact n7269_0_0j10
private theorem n7270_0_0j0 : SpanFeatureComponent (atomOwner ⟨7270,by decide⟩) 131 (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) (⟨466566769,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7270_0_0v (by simp) n7270_0_0t0
private theorem n7270_0_0j1 : SpanFeatureComponent (atomOwner ⟨7270,by decide⟩) 131 (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) (⟨466566769,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7270_0_0v (by simp) n7270_0_0t1
private theorem n7270_0_0j2 : SpanFeatureComponent (atomOwner ⟨7270,by decide⟩) 131 (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) (⟨466566769,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7270_0_0v (by simp) n7270_0_0t2
private theorem n7270_0_0j3 : SpanFeatureComponent (atomOwner ⟨7270,by decide⟩) 131 (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) (⟨466566769,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7270_0_0v (by simp) n7270_0_0t3
private theorem n7270_0_0j5 : SpanFeatureComponent (atomOwner ⟨7270,by decide⟩) 131 (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) (⟨466566769,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7270_0_0v (by simp) n7270_0_0t5
private theorem n7270_0_0j6 : SpanFeatureComponent (atomOwner ⟨7270,by decide⟩) 131 (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) (⟨466566769,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7270_0_0v (fun _ => activeSpan131) n7270_0_0t6
private theorem n7270_0_0j7 : SpanFeatureComponent (atomOwner ⟨7270,by decide⟩) 131 (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) (⟨466566769,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7270_0_0v (by simp) n7270_0_0t7
private theorem n7270_0_0j8 : SpanFeatureComponent (atomOwner ⟨7270,by decide⟩) 131 (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) (⟨466566769,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7270_0_0v (by simp) n7270_0_0t8
private theorem n7270_0_0j9 : SpanFeatureComponent (atomOwner ⟨7270,by decide⟩) 131 (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) (⟨466566769,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7270_0_0v (by simp) n7270_0_0t9
private theorem n7270_0_0j4 : SpanFeatureComponent (atomOwner ⟨7270,by decide⟩) 131 (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) (⟨466566769,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7270_valid endpointValue7271_valid endpointPass7270_4
private theorem n7270_0_0j10 : SpanFeatureComponent (atomOwner ⟨7270,by decide⟩) 131 (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) (⟨466566769,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7270_valid endpointValue7271_valid endpointPass7270_10
theorem atomReplay7270 : Numerics.SpanFeatureBounds (atomOwner ⟨7270,by decide⟩) (atomSpan ⟨7270,by decide⟩) (atomLeft ⟨7270,by decide⟩) (atomRight ⟨7270,by decide⟩) := by
  have hs : atomSpan ⟨7270,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7270,by decide⟩ = (⟨29859936317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7270,by decide⟩ = (⟨466566769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7270_0_0j0
  · exact n7270_0_0j1
  · exact n7270_0_0j2
  · exact n7270_0_0j3
  · exact n7270_0_0j4
  · exact n7270_0_0j5
  · exact n7270_0_0j6
  · exact n7270_0_0j7
  · exact n7270_0_0j8
  · exact n7270_0_0j9
  · exact n7270_0_0j10
private theorem n7271_0_0j0 : SpanFeatureComponent (atomOwner ⟨7271,by decide⟩) 131 (⟨466566769,707788800,by decide,by decide⟩ : ℚ) (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7271_0_0v (by simp) n7271_0_0t0
private theorem n7271_0_0j1 : SpanFeatureComponent (atomOwner ⟨7271,by decide⟩) 131 (⟨466566769,707788800,by decide,by decide⟩ : ℚ) (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7271_0_0v (by simp) n7271_0_0t1
private theorem n7271_0_0j2 : SpanFeatureComponent (atomOwner ⟨7271,by decide⟩) 131 (⟨466566769,707788800,by decide,by decide⟩ : ℚ) (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7271_0_0v (by simp) n7271_0_0t2
private theorem n7271_0_0j3 : SpanFeatureComponent (atomOwner ⟨7271,by decide⟩) 131 (⟨466566769,707788800,by decide,by decide⟩ : ℚ) (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7271_0_0v (by simp) n7271_0_0t3
private theorem n7271_0_0j5 : SpanFeatureComponent (atomOwner ⟨7271,by decide⟩) 131 (⟨466566769,707788800,by decide,by decide⟩ : ℚ) (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7271_0_0v (by simp) n7271_0_0t5
private theorem n7271_0_0j6 : SpanFeatureComponent (atomOwner ⟨7271,by decide⟩) 131 (⟨466566769,707788800,by decide,by decide⟩ : ℚ) (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7271_0_0v (fun _ => activeSpan131) n7271_0_0t6
private theorem n7271_0_0j7 : SpanFeatureComponent (atomOwner ⟨7271,by decide⟩) 131 (⟨466566769,707788800,by decide,by decide⟩ : ℚ) (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7271_0_0v (by simp) n7271_0_0t7
private theorem n7271_0_0j8 : SpanFeatureComponent (atomOwner ⟨7271,by decide⟩) 131 (⟨466566769,707788800,by decide,by decide⟩ : ℚ) (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7271_0_0v (by simp) n7271_0_0t8
private theorem n7271_0_0j9 : SpanFeatureComponent (atomOwner ⟨7271,by decide⟩) 131 (⟨466566769,707788800,by decide,by decide⟩ : ℚ) (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7271_0_0v (by simp) n7271_0_0t9
private theorem n7271_0_0j4 : SpanFeatureComponent (atomOwner ⟨7271,by decide⟩) 131 (⟨466566769,707788800,by decide,by decide⟩ : ℚ) (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7271_valid endpointValue7272_valid endpointPass7271_4
private theorem n7271_0_0j10 : SpanFeatureComponent (atomOwner ⟨7271,by decide⟩) 131 (⟨466566769,707788800,by decide,by decide⟩ : ℚ) (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7271_valid endpointValue7272_valid endpointPass7271_10
theorem atomReplay7271 : Numerics.SpanFeatureBounds (atomOwner ⟨7271,by decide⟩) (atomSpan ⟨7271,by decide⟩) (atomLeft ⟨7271,by decide⟩) (atomRight ⟨7271,by decide⟩) := by
  have hs : atomSpan ⟨7271,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7271,by decide⟩ = (⟨466566769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7271,by decide⟩ = (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7271_0_0j0
  · exact n7271_0_0j1
  · exact n7271_0_0j2
  · exact n7271_0_0j3
  · exact n7271_0_0j4
  · exact n7271_0_0j5
  · exact n7271_0_0j6
  · exact n7271_0_0j7
  · exact n7271_0_0j8
  · exact n7271_0_0j9
  · exact n7271_0_0j10
private theorem n7272_0_0j0 : SpanFeatureComponent (atomOwner ⟨7272,by decide⟩) 131 (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7272_0_0v (by simp) n7272_0_0t0
private theorem n7272_0_0j1 : SpanFeatureComponent (atomOwner ⟨7272,by decide⟩) 131 (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7272_0_0v (by simp) n7272_0_0t1
private theorem n7272_0_0j2 : SpanFeatureComponent (atomOwner ⟨7272,by decide⟩) 131 (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7272_0_0v (by simp) n7272_0_0t2
private theorem n7272_0_0j3 : SpanFeatureComponent (atomOwner ⟨7272,by decide⟩) 131 (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7272_0_0v (by simp) n7272_0_0t3
private theorem n7272_0_0j5 : SpanFeatureComponent (atomOwner ⟨7272,by decide⟩) 131 (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7272_0_0v (by simp) n7272_0_0t5
private theorem n7272_0_0j6 : SpanFeatureComponent (atomOwner ⟨7272,by decide⟩) 131 (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7272_0_0v (fun _ => activeSpan131) n7272_0_0t6
private theorem n7272_0_0j7 : SpanFeatureComponent (atomOwner ⟨7272,by decide⟩) 131 (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7272_0_0v (by simp) n7272_0_0t7
private theorem n7272_0_0j8 : SpanFeatureComponent (atomOwner ⟨7272,by decide⟩) 131 (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7272_0_0v (by simp) n7272_0_0t8
private theorem n7272_0_0j9 : SpanFeatureComponent (atomOwner ⟨7272,by decide⟩) 131 (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7272_0_0v (by simp) n7272_0_0t9
private theorem n7272_0_0j4 : SpanFeatureComponent (atomOwner ⟨7272,by decide⟩) 131 (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7272_valid endpointValue7273_valid endpointPass7272_4
private theorem n7272_0_0j10 : SpanFeatureComponent (atomOwner ⟨7272,by decide⟩) 131 (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7272_valid endpointValue7273_valid endpointPass7272_10
theorem atomReplay7272 : Numerics.SpanFeatureBounds (atomOwner ⟨7272,by decide⟩) (atomSpan ⟨7272,by decide⟩) (atomLeft ⟨7272,by decide⟩) (atomRight ⟨7272,by decide⟩) := by
  have hs : atomSpan ⟨7272,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7272,by decide⟩ = (⟨1105948481,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7272,by decide⟩ = (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7272_0_0j0
  · exact n7272_0_0j1
  · exact n7272_0_0j2
  · exact n7272_0_0j3
  · exact n7272_0_0j4
  · exact n7272_0_0j5
  · exact n7272_0_0j6
  · exact n7272_0_0j7
  · exact n7272_0_0j8
  · exact n7272_0_0j9
  · exact n7272_0_0j10
private theorem n7273_0_0j0 : SpanFeatureComponent (atomOwner ⟨7273,by decide⟩) 131 (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7273_0_0v (by simp) n7273_0_0t0
private theorem n7273_0_0j1 : SpanFeatureComponent (atomOwner ⟨7273,by decide⟩) 131 (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7273_0_0v (by simp) n7273_0_0t1
private theorem n7273_0_0j2 : SpanFeatureComponent (atomOwner ⟨7273,by decide⟩) 131 (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7273_0_0v (by simp) n7273_0_0t2
private theorem n7273_0_0j3 : SpanFeatureComponent (atomOwner ⟨7273,by decide⟩) 131 (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7273_0_0v (by simp) n7273_0_0t3
private theorem n7273_0_0j5 : SpanFeatureComponent (atomOwner ⟨7273,by decide⟩) 131 (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7273_0_0v (by simp) n7273_0_0t5
private theorem n7273_0_0j6 : SpanFeatureComponent (atomOwner ⟨7273,by decide⟩) 131 (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7273_0_0v (fun _ => activeSpan131) n7273_0_0t6
private theorem n7273_0_0j7 : SpanFeatureComponent (atomOwner ⟨7273,by decide⟩) 131 (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7273_0_0v (by simp) n7273_0_0t7
private theorem n7273_0_0j8 : SpanFeatureComponent (atomOwner ⟨7273,by decide⟩) 131 (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7273_0_0v (by simp) n7273_0_0t8
private theorem n7273_0_0j9 : SpanFeatureComponent (atomOwner ⟨7273,by decide⟩) 131 (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7273_0_0v (by simp) n7273_0_0t9
private theorem n7273_0_0j4 : SpanFeatureComponent (atomOwner ⟨7273,by decide⟩) 131 (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7273_valid endpointValue7274_valid endpointPass7273_4
private theorem n7273_0_0j10 : SpanFeatureComponent (atomOwner ⟨7273,by decide⟩) 131 (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7273_valid endpointValue7274_valid endpointPass7273_10
theorem atomReplay7273 : Numerics.SpanFeatureBounds (atomOwner ⟨7273,by decide⟩) (atomSpan ⟨7273,by decide⟩) (atomLeft ⟨7273,by decide⟩) (atomRight ⟨7273,by decide⟩) := by
  have hs : atomSpan ⟨7273,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7273,by decide⟩ = (⟨3732617953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7273,by decide⟩ = (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7273_0_0j0
  · exact n7273_0_0j1
  · exact n7273_0_0j2
  · exact n7273_0_0j3
  · exact n7273_0_0j4
  · exact n7273_0_0j5
  · exact n7273_0_0j6
  · exact n7273_0_0j7
  · exact n7273_0_0j8
  · exact n7273_0_0j9
  · exact n7273_0_0j10
private theorem n7274_0_0j0 : SpanFeatureComponent (atomOwner ⟨7274,by decide⟩) 131 (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) (⟨4219,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7274_0_0v (by simp) n7274_0_0t0
private theorem n7274_0_0j1 : SpanFeatureComponent (atomOwner ⟨7274,by decide⟩) 131 (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) (⟨4219,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7274_0_0v (by simp) n7274_0_0t1
private theorem n7274_0_0j2 : SpanFeatureComponent (atomOwner ⟨7274,by decide⟩) 131 (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) (⟨4219,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7274_0_0v (by simp) n7274_0_0t2
private theorem n7274_0_0j3 : SpanFeatureComponent (atomOwner ⟨7274,by decide⟩) 131 (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) (⟨4219,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7274_0_0v (by simp) n7274_0_0t3
private theorem n7274_0_0j5 : SpanFeatureComponent (atomOwner ⟨7274,by decide⟩) 131 (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) (⟨4219,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7274_0_0v (by simp) n7274_0_0t5
private theorem n7274_0_0j6 : SpanFeatureComponent (atomOwner ⟨7274,by decide⟩) 131 (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) (⟨4219,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7274_0_0v (fun _ => activeSpan131) n7274_0_0t6
private theorem n7274_0_0j7 : SpanFeatureComponent (atomOwner ⟨7274,by decide⟩) 131 (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) (⟨4219,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7274_0_0v (by simp) n7274_0_0t7
private theorem n7274_0_0j8 : SpanFeatureComponent (atomOwner ⟨7274,by decide⟩) 131 (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) (⟨4219,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7274_0_0v (by simp) n7274_0_0t8
private theorem n7274_0_0j9 : SpanFeatureComponent (atomOwner ⟨7274,by decide⟩) 131 (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) (⟨4219,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7274_0_0v (by simp) n7274_0_0t9
private theorem n7274_0_0j4 : SpanFeatureComponent (atomOwner ⟨7274,by decide⟩) 131 (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) (⟨4219,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7274_valid endpointValue7275_valid endpointPass7274_4
private theorem n7274_0_0j10 : SpanFeatureComponent (atomOwner ⟨7274,by decide⟩) 131 (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) (⟨4219,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7274_valid endpointValue7275_valid endpointPass7274_10
theorem atomReplay7274 : Numerics.SpanFeatureBounds (atomOwner ⟨7274,by decide⟩) (atomSpan ⟨7274,by decide⟩) (atomLeft ⟨7274,by decide⟩) (atomRight ⟨7274,by decide⟩) := by
  have hs : atomSpan ⟨7274,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7274,by decide⟩ = (⟨29861277121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7274,by decide⟩ = (⟨4219,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7274_0_0j0
  · exact n7274_0_0j1
  · exact n7274_0_0j2
  · exact n7274_0_0j3
  · exact n7274_0_0j4
  · exact n7274_0_0j5
  · exact n7274_0_0j6
  · exact n7274_0_0j7
  · exact n7274_0_0j8
  · exact n7274_0_0j9
  · exact n7274_0_0j10
private theorem n7275_0_0j0 : SpanFeatureComponent (atomOwner ⟨7275,by decide⟩) 131 (⟨4219,6400,by decide,by decide⟩ : ℚ) (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7275_0_0v (by simp) n7275_0_0t0
private theorem n7275_0_0j1 : SpanFeatureComponent (atomOwner ⟨7275,by decide⟩) 131 (⟨4219,6400,by decide,by decide⟩ : ℚ) (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7275_0_0v (by simp) n7275_0_0t1
private theorem n7275_0_0j2 : SpanFeatureComponent (atomOwner ⟨7275,by decide⟩) 131 (⟨4219,6400,by decide,by decide⟩ : ℚ) (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7275_0_0v (by simp) n7275_0_0t2
private theorem n7275_0_0j3 : SpanFeatureComponent (atomOwner ⟨7275,by decide⟩) 131 (⟨4219,6400,by decide,by decide⟩ : ℚ) (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7275_0_0v (by simp) n7275_0_0t3
private theorem n7275_0_0j5 : SpanFeatureComponent (atomOwner ⟨7275,by decide⟩) 131 (⟨4219,6400,by decide,by decide⟩ : ℚ) (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7275_0_0v (by simp) n7275_0_0t5
private theorem n7275_0_0j6 : SpanFeatureComponent (atomOwner ⟨7275,by decide⟩) 131 (⟨4219,6400,by decide,by decide⟩ : ℚ) (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7275_0_0v (fun _ => activeSpan131) n7275_0_0t6
private theorem n7275_0_0j7 : SpanFeatureComponent (atomOwner ⟨7275,by decide⟩) 131 (⟨4219,6400,by decide,by decide⟩ : ℚ) (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7275_0_0v (by simp) n7275_0_0t7
private theorem n7275_0_0j8 : SpanFeatureComponent (atomOwner ⟨7275,by decide⟩) 131 (⟨4219,6400,by decide,by decide⟩ : ℚ) (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7275_0_0v (by simp) n7275_0_0t8
private theorem n7275_0_0j9 : SpanFeatureComponent (atomOwner ⟨7275,by decide⟩) 131 (⟨4219,6400,by decide,by decide⟩ : ℚ) (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7275_0_0v (by simp) n7275_0_0t9
private theorem n7275_0_0j4 : SpanFeatureComponent (atomOwner ⟨7275,by decide⟩) 131 (⟨4219,6400,by decide,by decide⟩ : ℚ) (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7275_valid endpointValue7276_valid endpointPass7275_4
private theorem n7275_0_0j10 : SpanFeatureComponent (atomOwner ⟨7275,by decide⟩) 131 (⟨4219,6400,by decide,by decide⟩ : ℚ) (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7275_valid endpointValue7276_valid endpointPass7275_10
theorem atomReplay7275 : Numerics.SpanFeatureBounds (atomOwner ⟨7275,by decide⟩) (atomSpan ⟨7275,by decide⟩) (atomLeft ⟨7275,by decide⟩) (atomRight ⟨7275,by decide⟩) := by
  have hs : atomSpan ⟨7275,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7275,by decide⟩ = (⟨4219,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7275,by decide⟩ = (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7275_0_0j0
  · exact n7275_0_0j1
  · exact n7275_0_0j2
  · exact n7275_0_0j3
  · exact n7275_0_0j4
  · exact n7275_0_0j5
  · exact n7275_0_0j6
  · exact n7275_0_0j7
  · exact n7275_0_0j8
  · exact n7275_0_0j9
  · exact n7275_0_0j10
private theorem n7276_0_0j0 : SpanFeatureComponent (atomOwner ⟨7276,by decide⟩) 131 (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7276_0_0v (by simp) n7276_0_0t0
private theorem n7276_0_0j1 : SpanFeatureComponent (atomOwner ⟨7276,by decide⟩) 131 (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7276_0_0v (by simp) n7276_0_0t1
private theorem n7276_0_0j2 : SpanFeatureComponent (atomOwner ⟨7276,by decide⟩) 131 (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7276_0_0v (by simp) n7276_0_0t2
private theorem n7276_0_0j3 : SpanFeatureComponent (atomOwner ⟨7276,by decide⟩) 131 (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7276_0_0v (by simp) n7276_0_0t3
private theorem n7276_0_0j5 : SpanFeatureComponent (atomOwner ⟨7276,by decide⟩) 131 (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7276_0_0v (by simp) n7276_0_0t5
private theorem n7276_0_0j6 : SpanFeatureComponent (atomOwner ⟨7276,by decide⟩) 131 (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7276_0_0v (fun _ => activeSpan131) n7276_0_0t6
private theorem n7276_0_0j7 : SpanFeatureComponent (atomOwner ⟨7276,by decide⟩) 131 (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7276_0_0v (by simp) n7276_0_0t7
private theorem n7276_0_0j8 : SpanFeatureComponent (atomOwner ⟨7276,by decide⟩) 131 (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7276_0_0v (by simp) n7276_0_0t8
private theorem n7276_0_0j9 : SpanFeatureComponent (atomOwner ⟨7276,by decide⟩) 131 (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7276_0_0v (by simp) n7276_0_0t9
private theorem n7276_0_0j4 : SpanFeatureComponent (atomOwner ⟨7276,by decide⟩) 131 (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7276_valid endpointValue7277_valid endpointPass7276_4
private theorem n7276_0_0j10 : SpanFeatureComponent (atomOwner ⟨7276,by decide⟩) 131 (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7276_valid endpointValue7277_valid endpointPass7276_10
theorem atomReplay7276 : Numerics.SpanFeatureBounds (atomOwner ⟨7276,by decide⟩) (atomSpan ⟨7276,by decide⟩) (atomLeft ⟨7276,by decide⟩) (atomRight ⟨7276,by decide⟩) := by
  have hs : atomSpan ⟨7276,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7276,by decide⟩ = (⟨29861940671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7276,by decide⟩ = (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7276_0_0j0
  · exact n7276_0_0j1
  · exact n7276_0_0j2
  · exact n7276_0_0j3
  · exact n7276_0_0j4
  · exact n7276_0_0j5
  · exact n7276_0_0j6
  · exact n7276_0_0j7
  · exact n7276_0_0j8
  · exact n7276_0_0j9
  · exact n7276_0_0j10
private theorem n7277_0_0j0 : SpanFeatureComponent (atomOwner ⟨7277,by decide⟩) 131 (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7277_0_0v (by simp) n7277_0_0t0
private theorem n7277_0_0j1 : SpanFeatureComponent (atomOwner ⟨7277,by decide⟩) 131 (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7277_0_0v (by simp) n7277_0_0t1
private theorem n7277_0_0j2 : SpanFeatureComponent (atomOwner ⟨7277,by decide⟩) 131 (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7277_0_0v (by simp) n7277_0_0t2
private theorem n7277_0_0j3 : SpanFeatureComponent (atomOwner ⟨7277,by decide⟩) 131 (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7277_0_0v (by simp) n7277_0_0t3
private theorem n7277_0_0j5 : SpanFeatureComponent (atomOwner ⟨7277,by decide⟩) 131 (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7277_0_0v (by simp) n7277_0_0t5
private theorem n7277_0_0j6 : SpanFeatureComponent (atomOwner ⟨7277,by decide⟩) 131 (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7277_0_0v (fun _ => activeSpan131) n7277_0_0t6
private theorem n7277_0_0j7 : SpanFeatureComponent (atomOwner ⟨7277,by decide⟩) 131 (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7277_0_0v (by simp) n7277_0_0t7
private theorem n7277_0_0j8 : SpanFeatureComponent (atomOwner ⟨7277,by decide⟩) 131 (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7277_0_0v (by simp) n7277_0_0t8
private theorem n7277_0_0j9 : SpanFeatureComponent (atomOwner ⟨7277,by decide⟩) 131 (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7277_0_0v (by simp) n7277_0_0t9
private theorem n7277_0_0j4 : SpanFeatureComponent (atomOwner ⟨7277,by decide⟩) 131 (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7277_valid endpointValue7278_valid endpointPass7277_4
private theorem n7277_0_0j10 : SpanFeatureComponent (atomOwner ⟨7277,by decide⟩) 131 (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7277_valid endpointValue7278_valid endpointPass7277_10
theorem atomReplay7277 : Numerics.SpanFeatureBounds (atomOwner ⟨7277,by decide⟩) (atomSpan ⟨7277,by decide⟩) (atomLeft ⟨7277,by decide⟩) (atomRight ⟨7277,by decide⟩) := by
  have hs : atomSpan ⟨7277,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7277,by decide⟩ = (⟨3732783839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7277,by decide⟩ = (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7277_0_0j0
  · exact n7277_0_0j1
  · exact n7277_0_0j2
  · exact n7277_0_0j3
  · exact n7277_0_0j4
  · exact n7277_0_0j5
  · exact n7277_0_0j6
  · exact n7277_0_0j7
  · exact n7277_0_0j8
  · exact n7277_0_0j9
  · exact n7277_0_0j10
private theorem n7278_0_0j0 : SpanFeatureComponent (atomOwner ⟨7278,by decide⟩) 131 (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) (⟨466608239,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7278_0_0v (by simp) n7278_0_0t0
private theorem n7278_0_0j1 : SpanFeatureComponent (atomOwner ⟨7278,by decide⟩) 131 (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) (⟨466608239,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7278_0_0v (by simp) n7278_0_0t1
private theorem n7278_0_0j2 : SpanFeatureComponent (atomOwner ⟨7278,by decide⟩) 131 (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) (⟨466608239,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7278_0_0v (by simp) n7278_0_0t2
private theorem n7278_0_0j3 : SpanFeatureComponent (atomOwner ⟨7278,by decide⟩) 131 (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) (⟨466608239,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7278_0_0v (by simp) n7278_0_0t3
private theorem n7278_0_0j5 : SpanFeatureComponent (atomOwner ⟨7278,by decide⟩) 131 (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) (⟨466608239,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7278_0_0v (by simp) n7278_0_0t5
private theorem n7278_0_0j6 : SpanFeatureComponent (atomOwner ⟨7278,by decide⟩) 131 (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) (⟨466608239,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7278_0_0v (fun _ => activeSpan131) n7278_0_0t6
private theorem n7278_0_0j7 : SpanFeatureComponent (atomOwner ⟨7278,by decide⟩) 131 (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) (⟨466608239,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7278_0_0v (by simp) n7278_0_0t7
private theorem n7278_0_0j8 : SpanFeatureComponent (atomOwner ⟨7278,by decide⟩) 131 (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) (⟨466608239,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7278_0_0v (by simp) n7278_0_0t8
private theorem n7278_0_0j9 : SpanFeatureComponent (atomOwner ⟨7278,by decide⟩) 131 (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) (⟨466608239,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7278_0_0v (by simp) n7278_0_0t9
private theorem n7278_0_0j4 : SpanFeatureComponent (atomOwner ⟨7278,by decide⟩) 131 (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) (⟨466608239,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7278_valid endpointValue7279_valid endpointPass7278_4
private theorem n7278_0_0j10 : SpanFeatureComponent (atomOwner ⟨7278,by decide⟩) 131 (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) (⟨466608239,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7278_valid endpointValue7279_valid endpointPass7278_10
theorem atomReplay7278 : Numerics.SpanFeatureBounds (atomOwner ⟨7278,by decide⟩) (atomSpan ⟨7278,by decide⟩) (atomLeft ⟨7278,by decide⟩) (atomRight ⟨7278,by decide⟩) := by
  have hs : atomSpan ⟨7278,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7278,by decide⟩ = (⟨1106022207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7278,by decide⟩ = (⟨466608239,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7278_0_0j0
  · exact n7278_0_0j1
  · exact n7278_0_0j2
  · exact n7278_0_0j3
  · exact n7278_0_0j4
  · exact n7278_0_0j5
  · exact n7278_0_0j6
  · exact n7278_0_0j7
  · exact n7278_0_0j8
  · exact n7278_0_0j9
  · exact n7278_0_0j10
private theorem n7279_0_0j0 : SpanFeatureComponent (atomOwner ⟨7279,by decide⟩) 131 (⟨466608239,707788800,by decide,by decide⟩ : ℚ) (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7279_0_0v (by simp) n7279_0_0t0
private theorem n7279_0_0j1 : SpanFeatureComponent (atomOwner ⟨7279,by decide⟩) 131 (⟨466608239,707788800,by decide,by decide⟩ : ℚ) (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7279_0_0v (by simp) n7279_0_0t1
private theorem n7279_0_0j2 : SpanFeatureComponent (atomOwner ⟨7279,by decide⟩) 131 (⟨466608239,707788800,by decide,by decide⟩ : ℚ) (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7279_0_0v (by simp) n7279_0_0t2
private theorem n7279_0_0j3 : SpanFeatureComponent (atomOwner ⟨7279,by decide⟩) 131 (⟨466608239,707788800,by decide,by decide⟩ : ℚ) (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7279_0_0v (by simp) n7279_0_0t3
private theorem n7279_0_0j5 : SpanFeatureComponent (atomOwner ⟨7279,by decide⟩) 131 (⟨466608239,707788800,by decide,by decide⟩ : ℚ) (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7279_0_0v (by simp) n7279_0_0t5
private theorem n7279_0_0j6 : SpanFeatureComponent (atomOwner ⟨7279,by decide⟩) 131 (⟨466608239,707788800,by decide,by decide⟩ : ℚ) (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7279_0_0v (fun _ => activeSpan131) n7279_0_0t6
private theorem n7279_0_0j7 : SpanFeatureComponent (atomOwner ⟨7279,by decide⟩) 131 (⟨466608239,707788800,by decide,by decide⟩ : ℚ) (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7279_0_0v (by simp) n7279_0_0t7
private theorem n7279_0_0j8 : SpanFeatureComponent (atomOwner ⟨7279,by decide⟩) 131 (⟨466608239,707788800,by decide,by decide⟩ : ℚ) (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7279_0_0v (by simp) n7279_0_0t8
private theorem n7279_0_0j9 : SpanFeatureComponent (atomOwner ⟨7279,by decide⟩) 131 (⟨466608239,707788800,by decide,by decide⟩ : ℚ) (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7279_0_0v (by simp) n7279_0_0t9
private theorem n7279_0_0j4 : SpanFeatureComponent (atomOwner ⟨7279,by decide⟩) 131 (⟨466608239,707788800,by decide,by decide⟩ : ℚ) (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7279_valid endpointValue7280_valid endpointPass7279_4
private theorem n7279_0_0j10 : SpanFeatureComponent (atomOwner ⟨7279,by decide⟩) 131 (⟨466608239,707788800,by decide,by decide⟩ : ℚ) (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7279_valid endpointValue7280_valid endpointPass7279_10
theorem atomReplay7279 : Numerics.SpanFeatureBounds (atomOwner ⟨7279,by decide⟩) (atomSpan ⟨7279,by decide⟩) (atomLeft ⟨7279,by decide⟩) (atomRight ⟨7279,by decide⟩) := by
  have hs : atomSpan ⟨7279,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7279,by decide⟩ = (⟨466608239,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7279,by decide⟩ = (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7279_0_0j0
  · exact n7279_0_0j1
  · exact n7279_0_0j2
  · exact n7279_0_0j3
  · exact n7279_0_0j4
  · exact n7279_0_0j5
  · exact n7279_0_0j6
  · exact n7279_0_0j7
  · exact n7279_0_0j8
  · exact n7279_0_0j9
  · exact n7279_0_0j10
private theorem n7280_0_0j0 : SpanFeatureComponent (atomOwner ⟨7280,by decide⟩) 131 (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) (⟨138257311,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7280_0_0v (by simp) n7280_0_0t0
private theorem n7280_0_0j1 : SpanFeatureComponent (atomOwner ⟨7280,by decide⟩) 131 (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) (⟨138257311,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7280_0_0v (by simp) n7280_0_0t1
private theorem n7280_0_0j2 : SpanFeatureComponent (atomOwner ⟨7280,by decide⟩) 131 (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) (⟨138257311,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7280_0_0v (by simp) n7280_0_0t2
private theorem n7280_0_0j3 : SpanFeatureComponent (atomOwner ⟨7280,by decide⟩) 131 (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) (⟨138257311,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7280_0_0v (by simp) n7280_0_0t3
private theorem n7280_0_0j5 : SpanFeatureComponent (atomOwner ⟨7280,by decide⟩) 131 (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) (⟨138257311,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7280_0_0v (by simp) n7280_0_0t5
private theorem n7280_0_0j6 : SpanFeatureComponent (atomOwner ⟨7280,by decide⟩) 131 (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) (⟨138257311,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7280_0_0v (fun _ => activeSpan131) n7280_0_0t6
private theorem n7280_0_0j7 : SpanFeatureComponent (atomOwner ⟨7280,by decide⟩) 131 (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) (⟨138257311,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7280_0_0v (by simp) n7280_0_0t7
private theorem n7280_0_0j8 : SpanFeatureComponent (atomOwner ⟨7280,by decide⟩) 131 (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) (⟨138257311,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7280_0_0v (by simp) n7280_0_0t8
private theorem n7280_0_0j9 : SpanFeatureComponent (atomOwner ⟨7280,by decide⟩) 131 (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) (⟨138257311,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7280_0_0v (by simp) n7280_0_0t9
private theorem n7280_0_0j4 : SpanFeatureComponent (atomOwner ⟨7280,by decide⟩) 131 (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) (⟨138257311,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7280_valid endpointValue7281_valid endpointPass7280_4
private theorem n7280_0_0j10 : SpanFeatureComponent (atomOwner ⟨7280,by decide⟩) 131 (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) (⟨138257311,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7280_valid endpointValue7281_valid endpointPass7280_10
theorem atomReplay7280 : Numerics.SpanFeatureBounds (atomOwner ⟨7280,by decide⟩) (atomSpan ⟨7280,by decide⟩) (atomLeft ⟨7280,by decide⟩) (atomRight ⟨7280,by decide⟩) := by
  have hs : atomSpan ⟨7280,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7280,by decide⟩ = (⟨29863253827,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7280,by decide⟩ = (⟨138257311,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7280_0_0j0
  · exact n7280_0_0j1
  · exact n7280_0_0j2
  · exact n7280_0_0j3
  · exact n7280_0_0j4
  · exact n7280_0_0j5
  · exact n7280_0_0j6
  · exact n7280_0_0j7
  · exact n7280_0_0j8
  · exact n7280_0_0j9
  · exact n7280_0_0j10
private theorem n7281_0_0j0 : SpanFeatureComponent (atomOwner ⟨7281,by decide⟩) 131 (⟨138257311,209715200,by decide,by decide⟩ : ℚ) (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7281_0_0v (by simp) n7281_0_0t0
private theorem n7281_0_0j1 : SpanFeatureComponent (atomOwner ⟨7281,by decide⟩) 131 (⟨138257311,209715200,by decide,by decide⟩ : ℚ) (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7281_0_0v (by simp) n7281_0_0t1
private theorem n7281_0_0j2 : SpanFeatureComponent (atomOwner ⟨7281,by decide⟩) 131 (⟨138257311,209715200,by decide,by decide⟩ : ℚ) (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7281_0_0v (by simp) n7281_0_0t2
private theorem n7281_0_0j3 : SpanFeatureComponent (atomOwner ⟨7281,by decide⟩) 131 (⟨138257311,209715200,by decide,by decide⟩ : ℚ) (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7281_0_0v (by simp) n7281_0_0t3
private theorem n7281_0_0j5 : SpanFeatureComponent (atomOwner ⟨7281,by decide⟩) 131 (⟨138257311,209715200,by decide,by decide⟩ : ℚ) (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7281_0_0v (by simp) n7281_0_0t5
private theorem n7281_0_0j6 : SpanFeatureComponent (atomOwner ⟨7281,by decide⟩) 131 (⟨138257311,209715200,by decide,by decide⟩ : ℚ) (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7281_0_0v (fun _ => activeSpan131) n7281_0_0t6
private theorem n7281_0_0j7 : SpanFeatureComponent (atomOwner ⟨7281,by decide⟩) 131 (⟨138257311,209715200,by decide,by decide⟩ : ℚ) (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7281_0_0v (by simp) n7281_0_0t7
private theorem n7281_0_0j8 : SpanFeatureComponent (atomOwner ⟨7281,by decide⟩) 131 (⟨138257311,209715200,by decide,by decide⟩ : ℚ) (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7281_0_0v (by simp) n7281_0_0t8
private theorem n7281_0_0j9 : SpanFeatureComponent (atomOwner ⟨7281,by decide⟩) 131 (⟨138257311,209715200,by decide,by decide⟩ : ℚ) (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7281_0_0v (by simp) n7281_0_0t9
private theorem n7281_0_0j4 : SpanFeatureComponent (atomOwner ⟨7281,by decide⟩) 131 (⟨138257311,209715200,by decide,by decide⟩ : ℚ) (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7281_valid endpointValue7282_valid endpointPass7281_4
private theorem n7281_0_0j10 : SpanFeatureComponent (atomOwner ⟨7281,by decide⟩) 131 (⟨138257311,209715200,by decide,by decide⟩ : ℚ) (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7281_valid endpointValue7282_valid endpointPass7281_10
theorem atomReplay7281 : Numerics.SpanFeatureBounds (atomOwner ⟨7281,by decide⟩) (atomSpan ⟨7281,by decide⟩) (atomLeft ⟨7281,by decide⟩) (atomRight ⟨7281,by decide⟩) := by
  have hs : atomSpan ⟨7281,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7281,by decide⟩ = (⟨138257311,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7281,by decide⟩ = (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7281_0_0j0
  · exact n7281_0_0j1
  · exact n7281_0_0j2
  · exact n7281_0_0j3
  · exact n7281_0_0j4
  · exact n7281_0_0j5
  · exact n7281_0_0j6
  · exact n7281_0_0j7
  · exact n7281_0_0j8
  · exact n7281_0_0j9
  · exact n7281_0_0j10
private theorem n7282_0_0j0 : SpanFeatureComponent (atomOwner ⟨7282,by decide⟩) 131 (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) (⟨58328567,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7282_0_0v (by simp) n7282_0_0t0
private theorem n7282_0_0j1 : SpanFeatureComponent (atomOwner ⟨7282,by decide⟩) 131 (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) (⟨58328567,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7282_0_0v (by simp) n7282_0_0t1
private theorem n7282_0_0j2 : SpanFeatureComponent (atomOwner ⟨7282,by decide⟩) 131 (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) (⟨58328567,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7282_0_0v (by simp) n7282_0_0t2
private theorem n7282_0_0j3 : SpanFeatureComponent (atomOwner ⟨7282,by decide⟩) 131 (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) (⟨58328567,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7282_0_0v (by simp) n7282_0_0t3
private theorem n7282_0_0j5 : SpanFeatureComponent (atomOwner ⟨7282,by decide⟩) 131 (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) (⟨58328567,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7282_0_0v (by simp) n7282_0_0t5
private theorem n7282_0_0j6 : SpanFeatureComponent (atomOwner ⟨7282,by decide⟩) 131 (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) (⟨58328567,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7282_0_0v (fun _ => activeSpan131) n7282_0_0t6
private theorem n7282_0_0j7 : SpanFeatureComponent (atomOwner ⟨7282,by decide⟩) 131 (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) (⟨58328567,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7282_0_0v (by simp) n7282_0_0t7
private theorem n7282_0_0j8 : SpanFeatureComponent (atomOwner ⟨7282,by decide⟩) 131 (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) (⟨58328567,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7282_0_0v (by simp) n7282_0_0t8
private theorem n7282_0_0j9 : SpanFeatureComponent (atomOwner ⟨7282,by decide⟩) 131 (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) (⟨58328567,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7282_0_0v (by simp) n7282_0_0t9
private theorem n7282_0_0j4 : SpanFeatureComponent (atomOwner ⟨7282,by decide⟩) 131 (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) (⟨58328567,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7282_valid endpointValue7283_valid endpointPass7282_4
private theorem n7282_0_0j10 : SpanFeatureComponent (atomOwner ⟨7282,by decide⟩) 131 (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) (⟨58328567,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7282_valid endpointValue7283_valid endpointPass7282_10
theorem atomReplay7282 : Numerics.SpanFeatureBounds (atomOwner ⟨7282,by decide⟩) (atomSpan ⟨7282,by decide⟩) (atomLeft ⟨7282,by decide⟩) (atomRight ⟨7282,by decide⟩) := by
  have hs : atomSpan ⟨7282,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7282,by decide⟩ = (⟨29863903337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7282,by decide⟩ = (⟨58328567,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7282_0_0j0
  · exact n7282_0_0j1
  · exact n7282_0_0j2
  · exact n7282_0_0j3
  · exact n7282_0_0j4
  · exact n7282_0_0j5
  · exact n7282_0_0j6
  · exact n7282_0_0j7
  · exact n7282_0_0j8
  · exact n7282_0_0j9
  · exact n7282_0_0j10
private theorem n7283_0_0j0 : SpanFeatureComponent (atomOwner ⟨7283,by decide⟩) 131 (⟨58328567,88473600,by decide,by decide⟩ : ℚ) (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7283_0_0v (by simp) n7283_0_0t0
private theorem n7283_0_0j1 : SpanFeatureComponent (atomOwner ⟨7283,by decide⟩) 131 (⟨58328567,88473600,by decide,by decide⟩ : ℚ) (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7283_0_0v (by simp) n7283_0_0t1
private theorem n7283_0_0j2 : SpanFeatureComponent (atomOwner ⟨7283,by decide⟩) 131 (⟨58328567,88473600,by decide,by decide⟩ : ℚ) (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7283_0_0v (by simp) n7283_0_0t2
private theorem n7283_0_0j3 : SpanFeatureComponent (atomOwner ⟨7283,by decide⟩) 131 (⟨58328567,88473600,by decide,by decide⟩ : ℚ) (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7283_0_0v (by simp) n7283_0_0t3
private theorem n7283_0_0j5 : SpanFeatureComponent (atomOwner ⟨7283,by decide⟩) 131 (⟨58328567,88473600,by decide,by decide⟩ : ℚ) (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7283_0_0v (by simp) n7283_0_0t5
private theorem n7283_0_0j6 : SpanFeatureComponent (atomOwner ⟨7283,by decide⟩) 131 (⟨58328567,88473600,by decide,by decide⟩ : ℚ) (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7283_0_0v (fun _ => activeSpan131) n7283_0_0t6
private theorem n7283_0_0j7 : SpanFeatureComponent (atomOwner ⟨7283,by decide⟩) 131 (⟨58328567,88473600,by decide,by decide⟩ : ℚ) (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7283_0_0v (by simp) n7283_0_0t7
private theorem n7283_0_0j8 : SpanFeatureComponent (atomOwner ⟨7283,by decide⟩) 131 (⟨58328567,88473600,by decide,by decide⟩ : ℚ) (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7283_0_0v (by simp) n7283_0_0t8
private theorem n7283_0_0j9 : SpanFeatureComponent (atomOwner ⟨7283,by decide⟩) 131 (⟨58328567,88473600,by decide,by decide⟩ : ℚ) (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7283_0_0v (by simp) n7283_0_0t9
private theorem n7283_0_0j4 : SpanFeatureComponent (atomOwner ⟨7283,by decide⟩) 131 (⟨58328567,88473600,by decide,by decide⟩ : ℚ) (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7283_valid endpointValue7284_valid endpointPass7283_4
private theorem n7283_0_0j10 : SpanFeatureComponent (atomOwner ⟨7283,by decide⟩) 131 (⟨58328567,88473600,by decide,by decide⟩ : ℚ) (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7283_valid endpointValue7284_valid endpointPass7283_10
theorem atomReplay7283 : Numerics.SpanFeatureBounds (atomOwner ⟨7283,by decide⟩) (atomSpan ⟨7283,by decide⟩) (atomLeft ⟨7283,by decide⟩) (atomRight ⟨7283,by decide⟩) := by
  have hs : atomSpan ⟨7283,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7283,by decide⟩ = (⟨58328567,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7283,by decide⟩ = (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7283_0_0j0
  · exact n7283_0_0j1
  · exact n7283_0_0j2
  · exact n7283_0_0j3
  · exact n7283_0_0j4
  · exact n7283_0_0j5
  · exact n7283_0_0j6
  · exact n7283_0_0j7
  · exact n7283_0_0j8
  · exact n7283_0_0j9
  · exact n7283_0_0j10
private theorem n7284_0_0j0 : SpanFeatureComponent (atomOwner ⟨7284,by decide⟩) 131 (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7284_0_0v (by simp) n7284_0_0t0
private theorem n7284_0_0j1 : SpanFeatureComponent (atomOwner ⟨7284,by decide⟩) 131 (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7284_0_0v (by simp) n7284_0_0t1
private theorem n7284_0_0j2 : SpanFeatureComponent (atomOwner ⟨7284,by decide⟩) 131 (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7284_0_0v (by simp) n7284_0_0t2
private theorem n7284_0_0j3 : SpanFeatureComponent (atomOwner ⟨7284,by decide⟩) 131 (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7284_0_0v (by simp) n7284_0_0t3
private theorem n7284_0_0j5 : SpanFeatureComponent (atomOwner ⟨7284,by decide⟩) 131 (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7284_0_0v (by simp) n7284_0_0t5
private theorem n7284_0_0j6 : SpanFeatureComponent (atomOwner ⟨7284,by decide⟩) 131 (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7284_0_0v (fun _ => activeSpan131) n7284_0_0t6
private theorem n7284_0_0j7 : SpanFeatureComponent (atomOwner ⟨7284,by decide⟩) 131 (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7284_0_0v (by simp) n7284_0_0t7
private theorem n7284_0_0j8 : SpanFeatureComponent (atomOwner ⟨7284,by decide⟩) 131 (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7284_0_0v (by simp) n7284_0_0t8
private theorem n7284_0_0j9 : SpanFeatureComponent (atomOwner ⟨7284,by decide⟩) 131 (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7284_0_0v (by simp) n7284_0_0t9
private theorem n7284_0_0j4 : SpanFeatureComponent (atomOwner ⟨7284,by decide⟩) 131 (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7284_valid endpointValue7285_valid endpointPass7284_4
private theorem n7284_0_0j10 : SpanFeatureComponent (atomOwner ⟨7284,by decide⟩) 131 (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7284_valid endpointValue7285_valid endpointPass7284_10
theorem atomReplay7284 : Numerics.SpanFeatureBounds (atomOwner ⟨7284,by decide⟩) (atomSpan ⟨7284,by decide⟩) (atomLeft ⟨7284,by decide⟩) (atomRight ⟨7284,by decide⟩) := by
  have hs : atomSpan ⟨7284,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7284,by decide⟩ = (⟨1106094373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7284,by decide⟩ = (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7284_0_0j0
  · exact n7284_0_0j1
  · exact n7284_0_0j2
  · exact n7284_0_0j3
  · exact n7284_0_0j4
  · exact n7284_0_0j5
  · exact n7284_0_0j6
  · exact n7284_0_0j7
  · exact n7284_0_0j8
  · exact n7284_0_0j9
  · exact n7284_0_0j10
private theorem n7285_0_0j0 : SpanFeatureComponent (atomOwner ⟨7285,by decide⟩) 131 (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7285_0_0v (by simp) n7285_0_0t0
private theorem n7285_0_0j1 : SpanFeatureComponent (atomOwner ⟨7285,by decide⟩) 131 (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7285_0_0v (by simp) n7285_0_0t1
private theorem n7285_0_0j2 : SpanFeatureComponent (atomOwner ⟨7285,by decide⟩) 131 (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7285_0_0v (by simp) n7285_0_0t2
private theorem n7285_0_0j3 : SpanFeatureComponent (atomOwner ⟨7285,by decide⟩) 131 (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7285_0_0v (by simp) n7285_0_0t3
private theorem n7285_0_0j5 : SpanFeatureComponent (atomOwner ⟨7285,by decide⟩) 131 (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7285_0_0v (by simp) n7285_0_0t5
private theorem n7285_0_0j6 : SpanFeatureComponent (atomOwner ⟨7285,by decide⟩) 131 (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7285_0_0v (fun _ => activeSpan131) n7285_0_0t6
private theorem n7285_0_0j7 : SpanFeatureComponent (atomOwner ⟨7285,by decide⟩) 131 (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7285_0_0v (by simp) n7285_0_0t7
private theorem n7285_0_0j8 : SpanFeatureComponent (atomOwner ⟨7285,by decide⟩) 131 (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7285_0_0v (by simp) n7285_0_0t8
private theorem n7285_0_0j9 : SpanFeatureComponent (atomOwner ⟨7285,by decide⟩) 131 (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7285_0_0v (by simp) n7285_0_0t9
private theorem n7285_0_0j4 : SpanFeatureComponent (atomOwner ⟨7285,by decide⟩) 131 (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7285_valid endpointValue7286_valid endpointPass7285_4
private theorem n7285_0_0j10 : SpanFeatureComponent (atomOwner ⟨7285,by decide⟩) 131 (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7285_valid endpointValue7286_valid endpointPass7285_10
theorem atomReplay7285 : Numerics.SpanFeatureBounds (atomOwner ⟨7285,by decide⟩) (atomSpan ⟨7285,by decide⟩) (atomLeft ⟨7285,by decide⟩) (atomRight ⟨7285,by decide⟩) := by
  have hs : atomSpan ⟨7285,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7285,by decide⟩ = (⟨3733108579,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7285,by decide⟩ = (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7285_0_0j0
  · exact n7285_0_0j1
  · exact n7285_0_0j2
  · exact n7285_0_0j3
  · exact n7285_0_0j4
  · exact n7285_0_0j5
  · exact n7285_0_0j6
  · exact n7285_0_0j7
  · exact n7285_0_0j8
  · exact n7285_0_0j9
  · exact n7285_0_0j10
private theorem n7286_0_0j0 : SpanFeatureComponent (atomOwner ⟨7286,by decide⟩) 131 (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) (⟨17283279,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7286_0_0v (by simp) n7286_0_0t0
private theorem n7286_0_0j1 : SpanFeatureComponent (atomOwner ⟨7286,by decide⟩) 131 (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) (⟨17283279,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7286_0_0v (by simp) n7286_0_0t1
private theorem n7286_0_0j2 : SpanFeatureComponent (atomOwner ⟨7286,by decide⟩) 131 (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) (⟨17283279,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7286_0_0v (by simp) n7286_0_0t2
private theorem n7286_0_0j3 : SpanFeatureComponent (atomOwner ⟨7286,by decide⟩) 131 (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) (⟨17283279,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7286_0_0v (by simp) n7286_0_0t3
private theorem n7286_0_0j5 : SpanFeatureComponent (atomOwner ⟨7286,by decide⟩) 131 (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) (⟨17283279,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7286_0_0v (by simp) n7286_0_0t5
private theorem n7286_0_0j6 : SpanFeatureComponent (atomOwner ⟨7286,by decide⟩) 131 (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) (⟨17283279,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7286_0_0v (fun _ => activeSpan131) n7286_0_0t6
private theorem n7286_0_0j7 : SpanFeatureComponent (atomOwner ⟨7286,by decide⟩) 131 (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) (⟨17283279,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7286_0_0v (by simp) n7286_0_0t7
private theorem n7286_0_0j8 : SpanFeatureComponent (atomOwner ⟨7286,by decide⟩) 131 (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) (⟨17283279,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7286_0_0v (by simp) n7286_0_0t8
private theorem n7286_0_0j9 : SpanFeatureComponent (atomOwner ⟨7286,by decide⟩) 131 (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) (⟨17283279,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7286_0_0v (by simp) n7286_0_0t9
private theorem n7286_0_0j4 : SpanFeatureComponent (atomOwner ⟨7286,by decide⟩) 131 (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) (⟨17283279,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7286_valid endpointValue7287_valid endpointPass7286_4
private theorem n7286_0_0j10 : SpanFeatureComponent (atomOwner ⟨7286,by decide⟩) 131 (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) (⟨17283279,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7286_valid endpointValue7287_valid endpointPass7286_10
theorem atomReplay7286 : Numerics.SpanFeatureBounds (atomOwner ⟨7286,by decide⟩) (atomSpan ⟨7286,by decide⟩) (atomLeft ⟨7286,by decide⟩) (atomRight ⟨7286,by decide⟩) := by
  have hs : atomSpan ⟨7286,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7286,by decide⟩ = (⟨29865187981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7286,by decide⟩ = (⟨17283279,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7286_0_0j0
  · exact n7286_0_0j1
  · exact n7286_0_0j2
  · exact n7286_0_0j3
  · exact n7286_0_0j4
  · exact n7286_0_0j5
  · exact n7286_0_0j6
  · exact n7286_0_0j7
  · exact n7286_0_0j8
  · exact n7286_0_0j9
  · exact n7286_0_0j10
private theorem n7287_0_0j0 : SpanFeatureComponent (atomOwner ⟨7287,by decide⟩) 131 (⟨17283279,26214400,by decide,by decide⟩ : ℚ) (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7287_0_0v (by simp) n7287_0_0t0
private theorem n7287_0_0j1 : SpanFeatureComponent (atomOwner ⟨7287,by decide⟩) 131 (⟨17283279,26214400,by decide,by decide⟩ : ℚ) (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7287_0_0v (by simp) n7287_0_0t1
private theorem n7287_0_0j2 : SpanFeatureComponent (atomOwner ⟨7287,by decide⟩) 131 (⟨17283279,26214400,by decide,by decide⟩ : ℚ) (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7287_0_0v (by simp) n7287_0_0t2
private theorem n7287_0_0j3 : SpanFeatureComponent (atomOwner ⟨7287,by decide⟩) 131 (⟨17283279,26214400,by decide,by decide⟩ : ℚ) (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7287_0_0v (by simp) n7287_0_0t3
private theorem n7287_0_0j5 : SpanFeatureComponent (atomOwner ⟨7287,by decide⟩) 131 (⟨17283279,26214400,by decide,by decide⟩ : ℚ) (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7287_0_0v (by simp) n7287_0_0t5
private theorem n7287_0_0j6 : SpanFeatureComponent (atomOwner ⟨7287,by decide⟩) 131 (⟨17283279,26214400,by decide,by decide⟩ : ℚ) (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7287_0_0v (fun _ => activeSpan131) n7287_0_0t6
private theorem n7287_0_0j7 : SpanFeatureComponent (atomOwner ⟨7287,by decide⟩) 131 (⟨17283279,26214400,by decide,by decide⟩ : ℚ) (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7287_0_0v (by simp) n7287_0_0t7
private theorem n7287_0_0j8 : SpanFeatureComponent (atomOwner ⟨7287,by decide⟩) 131 (⟨17283279,26214400,by decide,by decide⟩ : ℚ) (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7287_0_0v (by simp) n7287_0_0t8
private theorem n7287_0_0j9 : SpanFeatureComponent (atomOwner ⟨7287,by decide⟩) 131 (⟨17283279,26214400,by decide,by decide⟩ : ℚ) (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7287_0_0v (by simp) n7287_0_0t9
private theorem n7287_0_0j4 : SpanFeatureComponent (atomOwner ⟨7287,by decide⟩) 131 (⟨17283279,26214400,by decide,by decide⟩ : ℚ) (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7287_valid endpointValue7288_valid endpointPass7287_4
private theorem n7287_0_0j10 : SpanFeatureComponent (atomOwner ⟨7287,by decide⟩) 131 (⟨17283279,26214400,by decide,by decide⟩ : ℚ) (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7287_valid endpointValue7288_valid endpointPass7287_10
theorem atomReplay7287 : Numerics.SpanFeatureBounds (atomOwner ⟨7287,by decide⟩) (atomSpan ⟨7287,by decide⟩) (atomLeft ⟨7287,by decide⟩) (atomRight ⟨7287,by decide⟩) := by
  have hs : atomSpan ⟨7287,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7287,by decide⟩ = (⟨17283279,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7287,by decide⟩ = (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7287_0_0j0
  · exact n7287_0_0j1
  · exact n7287_0_0j2
  · exact n7287_0_0j3
  · exact n7287_0_0j4
  · exact n7287_0_0j5
  · exact n7287_0_0j6
  · exact n7287_0_0j7
  · exact n7287_0_0j8
  · exact n7287_0_0j9
  · exact n7287_0_0j10
private theorem n7288_0_0j0 : SpanFeatureComponent (atomOwner ⟨7288,by decide⟩) 131 (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7288_0_0v (by simp) n7288_0_0t0
private theorem n7288_0_0j1 : SpanFeatureComponent (atomOwner ⟨7288,by decide⟩) 131 (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7288_0_0v (by simp) n7288_0_0t1
private theorem n7288_0_0j2 : SpanFeatureComponent (atomOwner ⟨7288,by decide⟩) 131 (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7288_0_0v (by simp) n7288_0_0t2
private theorem n7288_0_0j3 : SpanFeatureComponent (atomOwner ⟨7288,by decide⟩) 131 (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7288_0_0v (by simp) n7288_0_0t3
private theorem n7288_0_0j5 : SpanFeatureComponent (atomOwner ⟨7288,by decide⟩) 131 (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7288_0_0v (by simp) n7288_0_0t5
private theorem n7288_0_0j6 : SpanFeatureComponent (atomOwner ⟨7288,by decide⟩) 131 (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7288_0_0v (fun _ => activeSpan131) n7288_0_0t6
private theorem n7288_0_0j7 : SpanFeatureComponent (atomOwner ⟨7288,by decide⟩) 131 (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7288_0_0v (by simp) n7288_0_0t7
private theorem n7288_0_0j8 : SpanFeatureComponent (atomOwner ⟨7288,by decide⟩) 131 (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7288_0_0v (by simp) n7288_0_0t8
private theorem n7288_0_0j9 : SpanFeatureComponent (atomOwner ⟨7288,by decide⟩) 131 (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7288_0_0v (by simp) n7288_0_0t9
private theorem n7288_0_0j4 : SpanFeatureComponent (atomOwner ⟨7288,by decide⟩) 131 (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7288_valid endpointValue7289_valid endpointPass7288_4
private theorem n7288_0_0j10 : SpanFeatureComponent (atomOwner ⟨7288,by decide⟩) 131 (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7288_valid endpointValue7289_valid endpointPass7288_10
theorem atomReplay7288 : Numerics.SpanFeatureBounds (atomOwner ⟨7288,by decide⟩) (atomSpan ⟨7288,by decide⟩) (atomLeft ⟨7288,by decide⟩) (atomRight ⟨7288,by decide⟩) := by
  have hs : atomSpan ⟨7288,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7288,by decide⟩ = (⟨29865823019,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7288,by decide⟩ = (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7288_0_0j0
  · exact n7288_0_0j1
  · exact n7288_0_0j2
  · exact n7288_0_0j3
  · exact n7288_0_0j4
  · exact n7288_0_0j5
  · exact n7288_0_0j6
  · exact n7288_0_0j7
  · exact n7288_0_0j8
  · exact n7288_0_0j9
  · exact n7288_0_0j10
private theorem n7289_0_0j0 : SpanFeatureComponent (atomOwner ⟨7289,by decide⟩) 131 (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7289_0_0v (by simp) n7289_0_0t0
private theorem n7289_0_0j1 : SpanFeatureComponent (atomOwner ⟨7289,by decide⟩) 131 (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7289_0_0v (by simp) n7289_0_0t1
private theorem n7289_0_0j2 : SpanFeatureComponent (atomOwner ⟨7289,by decide⟩) 131 (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7289_0_0v (by simp) n7289_0_0t2
private theorem n7289_0_0j3 : SpanFeatureComponent (atomOwner ⟨7289,by decide⟩) 131 (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7289_0_0v (by simp) n7289_0_0t3
private theorem n7289_0_0j5 : SpanFeatureComponent (atomOwner ⟨7289,by decide⟩) 131 (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7289_0_0v (by simp) n7289_0_0t5
private theorem n7289_0_0j6 : SpanFeatureComponent (atomOwner ⟨7289,by decide⟩) 131 (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7289_0_0v (fun _ => activeSpan131) n7289_0_0t6
private theorem n7289_0_0j7 : SpanFeatureComponent (atomOwner ⟨7289,by decide⟩) 131 (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7289_0_0v (by simp) n7289_0_0t7
private theorem n7289_0_0j8 : SpanFeatureComponent (atomOwner ⟨7289,by decide⟩) 131 (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7289_0_0v (by simp) n7289_0_0t8
private theorem n7289_0_0j9 : SpanFeatureComponent (atomOwner ⟨7289,by decide⟩) 131 (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7289_0_0v (by simp) n7289_0_0t9
private theorem n7289_0_0j4 : SpanFeatureComponent (atomOwner ⟨7289,by decide⟩) 131 (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7289_valid endpointValue7290_valid endpointPass7289_4
private theorem n7289_0_0j10 : SpanFeatureComponent (atomOwner ⟨7289,by decide⟩) 131 (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7289_valid endpointValue7290_valid endpointPass7289_10
theorem atomReplay7289 : Numerics.SpanFeatureBounds (atomOwner ⟨7289,by decide⟩) (atomSpan ⟨7289,by decide⟩) (atomLeft ⟨7289,by decide⟩) (atomRight ⟨7289,by decide⟩) := by
  have hs : atomSpan ⟨7289,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7289,by decide⟩ = (⟨3733267337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7289,by decide⟩ = (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7289_0_0j0
  · exact n7289_0_0j1
  · exact n7289_0_0j2
  · exact n7289_0_0j3
  · exact n7289_0_0j4
  · exact n7289_0_0j5
  · exact n7289_0_0j6
  · exact n7289_0_0j7
  · exact n7289_0_0j8
  · exact n7289_0_0j9
  · exact n7289_0_0j10
private theorem n7290_0_0j0 : SpanFeatureComponent (atomOwner ⟨7290,by decide⟩) 131 (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) (⟨7291691,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7290_0_0v (by simp) n7290_0_0t0
private theorem n7290_0_0j1 : SpanFeatureComponent (atomOwner ⟨7290,by decide⟩) 131 (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) (⟨7291691,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7290_0_0v (by simp) n7290_0_0t1
private theorem n7290_0_0j2 : SpanFeatureComponent (atomOwner ⟨7290,by decide⟩) 131 (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) (⟨7291691,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7290_0_0v (by simp) n7290_0_0t2
private theorem n7290_0_0j3 : SpanFeatureComponent (atomOwner ⟨7290,by decide⟩) 131 (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) (⟨7291691,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7290_0_0v (by simp) n7290_0_0t3
private theorem n7290_0_0j5 : SpanFeatureComponent (atomOwner ⟨7290,by decide⟩) 131 (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) (⟨7291691,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7290_0_0v (by simp) n7290_0_0t5
private theorem n7290_0_0j6 : SpanFeatureComponent (atomOwner ⟨7290,by decide⟩) 131 (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) (⟨7291691,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7290_0_0v (fun _ => activeSpan131) n7290_0_0t6
private theorem n7290_0_0j7 : SpanFeatureComponent (atomOwner ⟨7290,by decide⟩) 131 (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) (⟨7291691,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7290_0_0v (by simp) n7290_0_0t7
private theorem n7290_0_0j8 : SpanFeatureComponent (atomOwner ⟨7290,by decide⟩) 131 (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) (⟨7291691,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7290_0_0v (by simp) n7290_0_0t8
private theorem n7290_0_0j9 : SpanFeatureComponent (atomOwner ⟨7290,by decide⟩) 131 (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) (⟨7291691,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7290_0_0v (by simp) n7290_0_0t9
private theorem n7290_0_0j4 : SpanFeatureComponent (atomOwner ⟨7290,by decide⟩) 131 (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) (⟨7291691,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7290_valid endpointValue7291_valid endpointPass7290_4
private theorem n7290_0_0j10 : SpanFeatureComponent (atomOwner ⟨7290,by decide⟩) 131 (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) (⟨7291691,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7290_valid endpointValue7291_valid endpointPass7290_10
theorem atomReplay7290 : Numerics.SpanFeatureBounds (atomOwner ⟨7290,by decide⟩) (atomSpan ⟨7290,by decide⟩) (atomLeft ⟨7290,by decide⟩) (atomRight ⟨7290,by decide⟩) := by
  have hs : atomSpan ⟨7290,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7290,by decide⟩ = (⟨1106164931,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7290,by decide⟩ = (⟨7291691,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7290_0_0j0
  · exact n7290_0_0j1
  · exact n7290_0_0j2
  · exact n7290_0_0j3
  · exact n7290_0_0j4
  · exact n7290_0_0j5
  · exact n7290_0_0j6
  · exact n7290_0_0j7
  · exact n7290_0_0j8
  · exact n7290_0_0j9
  · exact n7290_0_0j10
private theorem n7291_0_0j0 : SpanFeatureComponent (atomOwner ⟨7291,by decide⟩) 131 (⟨7291691,11059200,by decide,by decide⟩ : ℚ) (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7291_0_0v (by simp) n7291_0_0t0
private theorem n7291_0_0j1 : SpanFeatureComponent (atomOwner ⟨7291,by decide⟩) 131 (⟨7291691,11059200,by decide,by decide⟩ : ℚ) (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7291_0_0v (by simp) n7291_0_0t1
private theorem n7291_0_0j2 : SpanFeatureComponent (atomOwner ⟨7291,by decide⟩) 131 (⟨7291691,11059200,by decide,by decide⟩ : ℚ) (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7291_0_0v (by simp) n7291_0_0t2
private theorem n7291_0_0j3 : SpanFeatureComponent (atomOwner ⟨7291,by decide⟩) 131 (⟨7291691,11059200,by decide,by decide⟩ : ℚ) (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7291_0_0v (by simp) n7291_0_0t3
private theorem n7291_0_0j5 : SpanFeatureComponent (atomOwner ⟨7291,by decide⟩) 131 (⟨7291691,11059200,by decide,by decide⟩ : ℚ) (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7291_0_0v (by simp) n7291_0_0t5
private theorem n7291_0_0j6 : SpanFeatureComponent (atomOwner ⟨7291,by decide⟩) 131 (⟨7291691,11059200,by decide,by decide⟩ : ℚ) (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7291_0_0v (fun _ => activeSpan131) n7291_0_0t6
private theorem n7291_0_0j7 : SpanFeatureComponent (atomOwner ⟨7291,by decide⟩) 131 (⟨7291691,11059200,by decide,by decide⟩ : ℚ) (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7291_0_0v (by simp) n7291_0_0t7
private theorem n7291_0_0j8 : SpanFeatureComponent (atomOwner ⟨7291,by decide⟩) 131 (⟨7291691,11059200,by decide,by decide⟩ : ℚ) (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7291_0_0v (by simp) n7291_0_0t8
private theorem n7291_0_0j9 : SpanFeatureComponent (atomOwner ⟨7291,by decide⟩) 131 (⟨7291691,11059200,by decide,by decide⟩ : ℚ) (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7291_0_0v (by simp) n7291_0_0t9
private theorem n7291_0_0j4 : SpanFeatureComponent (atomOwner ⟨7291,by decide⟩) 131 (⟨7291691,11059200,by decide,by decide⟩ : ℚ) (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7291_valid endpointValue7292_valid endpointPass7291_4
private theorem n7291_0_0j10 : SpanFeatureComponent (atomOwner ⟨7291,by decide⟩) 131 (⟨7291691,11059200,by decide,by decide⟩ : ℚ) (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7291_valid endpointValue7292_valid endpointPass7291_10
theorem atomReplay7291 : Numerics.SpanFeatureBounds (atomOwner ⟨7291,by decide⟩) (atomSpan ⟨7291,by decide⟩) (atomLeft ⟨7291,by decide⟩) (atomRight ⟨7291,by decide⟩) := by
  have hs : atomSpan ⟨7291,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7291,by decide⟩ = (⟨7291691,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7291,by decide⟩ = (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7291_0_0j0
  · exact n7291_0_0j1
  · exact n7291_0_0j2
  · exact n7291_0_0j3
  · exact n7291_0_0j4
  · exact n7291_0_0j5
  · exact n7291_0_0j6
  · exact n7291_0_0j7
  · exact n7291_0_0j8
  · exact n7291_0_0j9
  · exact n7291_0_0j10
private theorem n7292_0_0j0 : SpanFeatureComponent (atomOwner ⟨7292,by decide⟩) 131 (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) (⟨138274949,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7292_0_0v (by simp) n7292_0_0t0
private theorem n7292_0_0j1 : SpanFeatureComponent (atomOwner ⟨7292,by decide⟩) 131 (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) (⟨138274949,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7292_0_0v (by simp) n7292_0_0t1
private theorem n7292_0_0j2 : SpanFeatureComponent (atomOwner ⟨7292,by decide⟩) 131 (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) (⟨138274949,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7292_0_0v (by simp) n7292_0_0t2
private theorem n7292_0_0j3 : SpanFeatureComponent (atomOwner ⟨7292,by decide⟩) 131 (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) (⟨138274949,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7292_0_0v (by simp) n7292_0_0t3
private theorem n7292_0_0j5 : SpanFeatureComponent (atomOwner ⟨7292,by decide⟩) 131 (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) (⟨138274949,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7292_0_0v (by simp) n7292_0_0t5
private theorem n7292_0_0j6 : SpanFeatureComponent (atomOwner ⟨7292,by decide⟩) 131 (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) (⟨138274949,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7292_0_0v (fun _ => activeSpan131) n7292_0_0t6
private theorem n7292_0_0j7 : SpanFeatureComponent (atomOwner ⟨7292,by decide⟩) 131 (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) (⟨138274949,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7292_0_0v (by simp) n7292_0_0t7
private theorem n7292_0_0j8 : SpanFeatureComponent (atomOwner ⟨7292,by decide⟩) 131 (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) (⟨138274949,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7292_0_0v (by simp) n7292_0_0t8
private theorem n7292_0_0j9 : SpanFeatureComponent (atomOwner ⟨7292,by decide⟩) 131 (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) (⟨138274949,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7292_0_0v (by simp) n7292_0_0t9
private theorem n7292_0_0j4 : SpanFeatureComponent (atomOwner ⟨7292,by decide⟩) 131 (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) (⟨138274949,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7292_valid endpointValue7293_valid endpointPass7292_4
private theorem n7292_0_0j10 : SpanFeatureComponent (atomOwner ⟨7292,by decide⟩) 131 (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) (⟨138274949,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7292_valid endpointValue7293_valid endpointPass7292_10
theorem atomReplay7292 : Numerics.SpanFeatureBounds (atomOwner ⟨7292,by decide⟩) (atomSpan ⟨7292,by decide⟩) (atomLeft ⟨7292,by decide⟩) (atomRight ⟨7292,by decide⟩) := by
  have hs : atomSpan ⟨7292,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7292,by decide⟩ = (⟨29867078287,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7292,by decide⟩ = (⟨138274949,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7292_0_0j0
  · exact n7292_0_0j1
  · exact n7292_0_0j2
  · exact n7292_0_0j3
  · exact n7292_0_0j4
  · exact n7292_0_0j5
  · exact n7292_0_0j6
  · exact n7292_0_0j7
  · exact n7292_0_0j8
  · exact n7292_0_0j9
  · exact n7292_0_0j10
private theorem n7293_0_0j0 : SpanFeatureComponent (atomOwner ⟨7293,by decide⟩) 131 (⟨138274949,209715200,by decide,by decide⟩ : ℚ) (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7293_0_0v (by simp) n7293_0_0t0
private theorem n7293_0_0j1 : SpanFeatureComponent (atomOwner ⟨7293,by decide⟩) 131 (⟨138274949,209715200,by decide,by decide⟩ : ℚ) (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7293_0_0v (by simp) n7293_0_0t1
private theorem n7293_0_0j2 : SpanFeatureComponent (atomOwner ⟨7293,by decide⟩) 131 (⟨138274949,209715200,by decide,by decide⟩ : ℚ) (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7293_0_0v (by simp) n7293_0_0t2
private theorem n7293_0_0j3 : SpanFeatureComponent (atomOwner ⟨7293,by decide⟩) 131 (⟨138274949,209715200,by decide,by decide⟩ : ℚ) (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7293_0_0v (by simp) n7293_0_0t3
private theorem n7293_0_0j5 : SpanFeatureComponent (atomOwner ⟨7293,by decide⟩) 131 (⟨138274949,209715200,by decide,by decide⟩ : ℚ) (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7293_0_0v (by simp) n7293_0_0t5
private theorem n7293_0_0j6 : SpanFeatureComponent (atomOwner ⟨7293,by decide⟩) 131 (⟨138274949,209715200,by decide,by decide⟩ : ℚ) (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7293_0_0v (fun _ => activeSpan131) n7293_0_0t6
private theorem n7293_0_0j7 : SpanFeatureComponent (atomOwner ⟨7293,by decide⟩) 131 (⟨138274949,209715200,by decide,by decide⟩ : ℚ) (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7293_0_0v (by simp) n7293_0_0t7
private theorem n7293_0_0j8 : SpanFeatureComponent (atomOwner ⟨7293,by decide⟩) 131 (⟨138274949,209715200,by decide,by decide⟩ : ℚ) (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7293_0_0v (by simp) n7293_0_0t8
private theorem n7293_0_0j9 : SpanFeatureComponent (atomOwner ⟨7293,by decide⟩) 131 (⟨138274949,209715200,by decide,by decide⟩ : ℚ) (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7293_0_0v (by simp) n7293_0_0t9
private theorem n7293_0_0j4 : SpanFeatureComponent (atomOwner ⟨7293,by decide⟩) 131 (⟨138274949,209715200,by decide,by decide⟩ : ℚ) (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7293_valid endpointValue7294_valid endpointPass7293_4
private theorem n7293_0_0j10 : SpanFeatureComponent (atomOwner ⟨7293,by decide⟩) 131 (⟨138274949,209715200,by decide,by decide⟩ : ℚ) (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7293_valid endpointValue7294_valid endpointPass7293_10
theorem atomReplay7293 : Numerics.SpanFeatureBounds (atomOwner ⟨7293,by decide⟩) (atomSpan ⟨7293,by decide⟩) (atomLeft ⟨7293,by decide⟩) (atomRight ⟨7293,by decide⟩) := by
  have hs : atomSpan ⟨7293,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7293,by decide⟩ = (⟨138274949,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7293,by decide⟩ = (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7293_0_0j0
  · exact n7293_0_0j1
  · exact n7293_0_0j2
  · exact n7293_0_0j3
  · exact n7293_0_0j4
  · exact n7293_0_0j5
  · exact n7293_0_0j6
  · exact n7293_0_0j7
  · exact n7293_0_0j8
  · exact n7293_0_0j9
  · exact n7293_0_0j10
private theorem n7294_0_0j0 : SpanFeatureComponent (atomOwner ⟨7294,by decide⟩) 131 (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) (⟨466687603,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7294_0_0v (by simp) n7294_0_0t0
private theorem n7294_0_0j1 : SpanFeatureComponent (atomOwner ⟨7294,by decide⟩) 131 (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) (⟨466687603,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7294_0_0v (by simp) n7294_0_0t1
private theorem n7294_0_0j2 : SpanFeatureComponent (atomOwner ⟨7294,by decide⟩) 131 (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) (⟨466687603,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7294_0_0v (by simp) n7294_0_0t2
private theorem n7294_0_0j3 : SpanFeatureComponent (atomOwner ⟨7294,by decide⟩) 131 (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) (⟨466687603,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7294_0_0v (by simp) n7294_0_0t3
private theorem n7294_0_0j5 : SpanFeatureComponent (atomOwner ⟨7294,by decide⟩) 131 (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) (⟨466687603,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7294_0_0v (by simp) n7294_0_0t5
private theorem n7294_0_0j6 : SpanFeatureComponent (atomOwner ⟨7294,by decide⟩) 131 (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) (⟨466687603,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7294_0_0v (fun _ => activeSpan131) n7294_0_0t6
private theorem n7294_0_0j7 : SpanFeatureComponent (atomOwner ⟨7294,by decide⟩) 131 (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) (⟨466687603,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7294_0_0v (by simp) n7294_0_0t7
private theorem n7294_0_0j8 : SpanFeatureComponent (atomOwner ⟨7294,by decide⟩) 131 (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) (⟨466687603,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7294_0_0v (by simp) n7294_0_0t8
private theorem n7294_0_0j9 : SpanFeatureComponent (atomOwner ⟨7294,by decide⟩) 131 (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) (⟨466687603,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7294_0_0v (by simp) n7294_0_0t9
private theorem n7294_0_0j4 : SpanFeatureComponent (atomOwner ⟨7294,by decide⟩) 131 (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) (⟨466687603,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7294_valid endpointValue7295_valid endpointPass7294_4
private theorem n7294_0_0j10 : SpanFeatureComponent (atomOwner ⟨7294,by decide⟩) 131 (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) (⟨466687603,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7294_valid endpointValue7295_valid endpointPass7294_10
theorem atomReplay7294 : Numerics.SpanFeatureBounds (atomOwner ⟨7294,by decide⟩) (atomSpan ⟨7294,by decide⟩) (atomLeft ⟨7294,by decide⟩) (atomRight ⟨7294,by decide⟩) := by
  have hs : atomSpan ⟨7294,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7294,by decide⟩ = (⟨29867698421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7294,by decide⟩ = (⟨466687603,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7294_0_0j0
  · exact n7294_0_0j1
  · exact n7294_0_0j2
  · exact n7294_0_0j3
  · exact n7294_0_0j4
  · exact n7294_0_0j5
  · exact n7294_0_0j6
  · exact n7294_0_0j7
  · exact n7294_0_0j8
  · exact n7294_0_0j9
  · exact n7294_0_0j10
private theorem n7295_0_0j0 : SpanFeatureComponent (atomOwner ⟨7295,by decide⟩) 131 (⟨466687603,707788800,by decide,by decide⟩ : ℚ) (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7295_0_0v (by simp) n7295_0_0t0
private theorem n7295_0_0j1 : SpanFeatureComponent (atomOwner ⟨7295,by decide⟩) 131 (⟨466687603,707788800,by decide,by decide⟩ : ℚ) (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7295_0_0v (by simp) n7295_0_0t1
private theorem n7295_0_0j2 : SpanFeatureComponent (atomOwner ⟨7295,by decide⟩) 131 (⟨466687603,707788800,by decide,by decide⟩ : ℚ) (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7295_0_0v (by simp) n7295_0_0t2
private theorem n7295_0_0j3 : SpanFeatureComponent (atomOwner ⟨7295,by decide⟩) 131 (⟨466687603,707788800,by decide,by decide⟩ : ℚ) (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7295_0_0v (by simp) n7295_0_0t3
private theorem n7295_0_0j5 : SpanFeatureComponent (atomOwner ⟨7295,by decide⟩) 131 (⟨466687603,707788800,by decide,by decide⟩ : ℚ) (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7295_0_0v (by simp) n7295_0_0t5
private theorem n7295_0_0j6 : SpanFeatureComponent (atomOwner ⟨7295,by decide⟩) 131 (⟨466687603,707788800,by decide,by decide⟩ : ℚ) (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7295_0_0v (fun _ => activeSpan131) n7295_0_0t6
private theorem n7295_0_0j7 : SpanFeatureComponent (atomOwner ⟨7295,by decide⟩) 131 (⟨466687603,707788800,by decide,by decide⟩ : ℚ) (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7295_0_0v (by simp) n7295_0_0t7
private theorem n7295_0_0j8 : SpanFeatureComponent (atomOwner ⟨7295,by decide⟩) 131 (⟨466687603,707788800,by decide,by decide⟩ : ℚ) (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7295_0_0v (by simp) n7295_0_0t8
private theorem n7295_0_0j9 : SpanFeatureComponent (atomOwner ⟨7295,by decide⟩) 131 (⟨466687603,707788800,by decide,by decide⟩ : ℚ) (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7295_0_0v (by simp) n7295_0_0t9
private theorem n7295_0_0j4 : SpanFeatureComponent (atomOwner ⟨7295,by decide⟩) 131 (⟨466687603,707788800,by decide,by decide⟩ : ℚ) (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7295_valid endpointValue7296_valid endpointPass7295_4
private theorem n7295_0_0j10 : SpanFeatureComponent (atomOwner ⟨7295,by decide⟩) 131 (⟨466687603,707788800,by decide,by decide⟩ : ℚ) (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7295_valid endpointValue7296_valid endpointPass7295_10
theorem atomReplay7295 : Numerics.SpanFeatureBounds (atomOwner ⟨7295,by decide⟩) (atomSpan ⟨7295,by decide⟩) (atomLeft ⟨7295,by decide⟩) (atomRight ⟨7295,by decide⟩) := by
  have hs : atomSpan ⟨7295,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7295,by decide⟩ = (⟨466687603,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7295,by decide⟩ = (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7295_0_0j0
  · exact n7295_0_0j1
  · exact n7295_0_0j2
  · exact n7295_0_0j3
  · exact n7295_0_0j4
  · exact n7295_0_0j5
  · exact n7295_0_0j6
  · exact n7295_0_0j7
  · exact n7295_0_0j8
  · exact n7295_0_0j9
  · exact n7295_0_0j10

theorem replayPart227 : CoversIndices AtomReplayed 7264 7296 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7264 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7264
  · intro h
    exact atomReplay7265
  · intro h
    exact atomReplay7266
  · intro h
    exact atomReplay7267
  · intro h
    exact atomReplay7268
  · intro h
    exact atomReplay7269
  · intro h
    exact atomReplay7270
  · intro h
    exact atomReplay7271
  · intro h
    exact atomReplay7272
  · intro h
    exact atomReplay7273
  · intro h
    exact atomReplay7274
  · intro h
    exact atomReplay7275
  · intro h
    exact atomReplay7276
  · intro h
    exact atomReplay7277
  · intro h
    exact atomReplay7278
  · intro h
    exact atomReplay7279
  · intro h
    exact atomReplay7280
  · intro h
    exact atomReplay7281
  · intro h
    exact atomReplay7282
  · intro h
    exact atomReplay7283
  · intro h
    exact atomReplay7284
  · intro h
    exact atomReplay7285
  · intro h
    exact atomReplay7286
  · intro h
    exact atomReplay7287
  · intro h
    exact atomReplay7288
  · intro h
    exact atomReplay7289
  · intro h
    exact atomReplay7290
  · intro h
    exact atomReplay7291
  · intro h
    exact atomReplay7292
  · intro h
    exact atomReplay7293
  · intro h
    exact atomReplay7294
  · intro h
    exact atomReplay7295
end Frankl.CertificateFeature
