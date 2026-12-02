import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part314
import Frankl.CertificateFeatureReplay.Part312
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10048_0_0j0 : SpanFeatureComponent (atomOwner ⟨10048,by decide⟩) 136 (⟨483584309,707788800,by decide,by decide⟩ : ℚ) (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10048_0_0v (by simp) n10048_0_0t0
private theorem n10048_0_0j1 : SpanFeatureComponent (atomOwner ⟨10048,by decide⟩) 136 (⟨483584309,707788800,by decide,by decide⟩ : ℚ) (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10048_0_0v (by simp) n10048_0_0t1
private theorem n10048_0_0j2 : SpanFeatureComponent (atomOwner ⟨10048,by decide⟩) 136 (⟨483584309,707788800,by decide,by decide⟩ : ℚ) (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10048_0_0v (by simp) n10048_0_0t2
private theorem n10048_0_0j3 : SpanFeatureComponent (atomOwner ⟨10048,by decide⟩) 136 (⟨483584309,707788800,by decide,by decide⟩ : ℚ) (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10048_0_0v (by simp) n10048_0_0t3
private theorem n10048_0_0j5 : SpanFeatureComponent (atomOwner ⟨10048,by decide⟩) 136 (⟨483584309,707788800,by decide,by decide⟩ : ℚ) (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10048_0_0v (by simp) n10048_0_0t5
private theorem n10048_0_0j6 : SpanFeatureComponent (atomOwner ⟨10048,by decide⟩) 136 (⟨483584309,707788800,by decide,by decide⟩ : ℚ) (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10048_0_0v (fun _ => activeSpan136) n10048_0_0t6
private theorem n10048_0_0j7 : SpanFeatureComponent (atomOwner ⟨10048,by decide⟩) 136 (⟨483584309,707788800,by decide,by decide⟩ : ℚ) (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10048_0_0v (by simp) n10048_0_0t7
private theorem n10048_0_0j8 : SpanFeatureComponent (atomOwner ⟨10048,by decide⟩) 136 (⟨483584309,707788800,by decide,by decide⟩ : ℚ) (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10048_0_0v (by simp) n10048_0_0t8
private theorem n10048_0_0j9 : SpanFeatureComponent (atomOwner ⟨10048,by decide⟩) 136 (⟨483584309,707788800,by decide,by decide⟩ : ℚ) (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10048_0_0v (by simp) n10048_0_0t9
private theorem n10048_0_0j4 : SpanFeatureComponent (atomOwner ⟨10048,by decide⟩) 136 (⟨483584309,707788800,by decide,by decide⟩ : ℚ) (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10048_valid endpointValue10049_valid endpointPass10048_4
private theorem n10048_0_0j10 : SpanFeatureComponent (atomOwner ⟨10048,by decide⟩) 136 (⟨483584309,707788800,by decide,by decide⟩ : ℚ) (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10048_valid endpointValue10049_valid endpointPass10048_10
theorem atomReplay10048 : Numerics.SpanFeatureBounds (atomOwner ⟨10048,by decide⟩) (atomSpan ⟨10048,by decide⟩) (atomLeft ⟨10048,by decide⟩) (atomRight ⟨10048,by decide⟩) := by
  have hs : atomSpan ⟨10048,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10048,by decide⟩ = (⟨483584309,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10048,by decide⟩ = (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10048_0_0j0
  · exact n10048_0_0j1
  · exact n10048_0_0j2
  · exact n10048_0_0j3
  · exact n10048_0_0j4
  · exact n10048_0_0j5
  · exact n10048_0_0j6
  · exact n10048_0_0j7
  · exact n10048_0_0j8
  · exact n10048_0_0j9
  · exact n10048_0_0j10
private theorem n10049_0_0j0 : SpanFeatureComponent (atomOwner ⟨10049,by decide⟩) 136 (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) (⟨143288171,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10049_0_0v (by simp) n10049_0_0t0
private theorem n10049_0_0j1 : SpanFeatureComponent (atomOwner ⟨10049,by decide⟩) 136 (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) (⟨143288171,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10049_0_0v (by simp) n10049_0_0t1
private theorem n10049_0_0j2 : SpanFeatureComponent (atomOwner ⟨10049,by decide⟩) 136 (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) (⟨143288171,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10049_0_0v (by simp) n10049_0_0t2
private theorem n10049_0_0j3 : SpanFeatureComponent (atomOwner ⟨10049,by decide⟩) 136 (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) (⟨143288171,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10049_0_0v (by simp) n10049_0_0t3
private theorem n10049_0_0j5 : SpanFeatureComponent (atomOwner ⟨10049,by decide⟩) 136 (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) (⟨143288171,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10049_0_0v (by simp) n10049_0_0t5
private theorem n10049_0_0j6 : SpanFeatureComponent (atomOwner ⟨10049,by decide⟩) 136 (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) (⟨143288171,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10049_0_0v (fun _ => activeSpan136) n10049_0_0t6
private theorem n10049_0_0j7 : SpanFeatureComponent (atomOwner ⟨10049,by decide⟩) 136 (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) (⟨143288171,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10049_0_0v (by simp) n10049_0_0t7
private theorem n10049_0_0j8 : SpanFeatureComponent (atomOwner ⟨10049,by decide⟩) 136 (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) (⟨143288171,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10049_0_0v (by simp) n10049_0_0t8
private theorem n10049_0_0j9 : SpanFeatureComponent (atomOwner ⟨10049,by decide⟩) 136 (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) (⟨143288171,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10049_0_0v (by simp) n10049_0_0t9
private theorem n10049_0_0j4 : SpanFeatureComponent (atomOwner ⟨10049,by decide⟩) 136 (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) (⟨143288171,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10049_valid endpointValue10050_valid endpointPass10049_4
private theorem n10049_0_0j10 : SpanFeatureComponent (atomOwner ⟨10049,by decide⟩) 136 (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) (⟨143288171,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10049_valid endpointValue10050_valid endpointPass10049_10
theorem atomReplay10049 : Numerics.SpanFeatureBounds (atomOwner ⟨10049,by decide⟩) (atomSpan ⟨10049,by decide⟩) (atomLeft ⟨10049,by decide⟩) (atomRight ⟨10049,by decide⟩) := by
  have hs : atomSpan ⟨10049,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10049,by decide⟩ = (⟨30949820587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10049,by decide⟩ = (⟨143288171,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10049_0_0j0
  · exact n10049_0_0j1
  · exact n10049_0_0j2
  · exact n10049_0_0j3
  · exact n10049_0_0j4
  · exact n10049_0_0j5
  · exact n10049_0_0j6
  · exact n10049_0_0j7
  · exact n10049_0_0j8
  · exact n10049_0_0j9
  · exact n10049_0_0j10
private theorem n10050_0_0j0 : SpanFeatureComponent (atomOwner ⟨10050,by decide⟩) 136 (⟨143288171,209715200,by decide,by decide⟩ : ℚ) (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10050_0_0v (by simp) n10050_0_0t0
private theorem n10050_0_0j1 : SpanFeatureComponent (atomOwner ⟨10050,by decide⟩) 136 (⟨143288171,209715200,by decide,by decide⟩ : ℚ) (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10050_0_0v (by simp) n10050_0_0t1
private theorem n10050_0_0j2 : SpanFeatureComponent (atomOwner ⟨10050,by decide⟩) 136 (⟨143288171,209715200,by decide,by decide⟩ : ℚ) (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10050_0_0v (by simp) n10050_0_0t2
private theorem n10050_0_0j3 : SpanFeatureComponent (atomOwner ⟨10050,by decide⟩) 136 (⟨143288171,209715200,by decide,by decide⟩ : ℚ) (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10050_0_0v (by simp) n10050_0_0t3
private theorem n10050_0_0j5 : SpanFeatureComponent (atomOwner ⟨10050,by decide⟩) 136 (⟨143288171,209715200,by decide,by decide⟩ : ℚ) (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10050_0_0v (by simp) n10050_0_0t5
private theorem n10050_0_0j6 : SpanFeatureComponent (atomOwner ⟨10050,by decide⟩) 136 (⟨143288171,209715200,by decide,by decide⟩ : ℚ) (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10050_0_0v (fun _ => activeSpan136) n10050_0_0t6
private theorem n10050_0_0j7 : SpanFeatureComponent (atomOwner ⟨10050,by decide⟩) 136 (⟨143288171,209715200,by decide,by decide⟩ : ℚ) (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10050_0_0v (by simp) n10050_0_0t7
private theorem n10050_0_0j8 : SpanFeatureComponent (atomOwner ⟨10050,by decide⟩) 136 (⟨143288171,209715200,by decide,by decide⟩ : ℚ) (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10050_0_0v (by simp) n10050_0_0t8
private theorem n10050_0_0j9 : SpanFeatureComponent (atomOwner ⟨10050,by decide⟩) 136 (⟨143288171,209715200,by decide,by decide⟩ : ℚ) (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10050_0_0v (by simp) n10050_0_0t9
private theorem n10050_0_0j4 : SpanFeatureComponent (atomOwner ⟨10050,by decide⟩) 136 (⟨143288171,209715200,by decide,by decide⟩ : ℚ) (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10050_valid endpointValue10051_valid endpointPass10050_4
private theorem n10050_0_0j10 : SpanFeatureComponent (atomOwner ⟨10050,by decide⟩) 136 (⟨143288171,209715200,by decide,by decide⟩ : ℚ) (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10050_valid endpointValue10051_valid endpointPass10050_10
theorem atomReplay10050 : Numerics.SpanFeatureBounds (atomOwner ⟨10050,by decide⟩) (atomSpan ⟨10050,by decide⟩) (atomLeft ⟨10050,by decide⟩) (atomRight ⟨10050,by decide⟩) := by
  have hs : atomSpan ⟨10050,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10050,by decide⟩ = (⟨143288171,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10050,by decide⟩ = (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10050_0_0j0
  · exact n10050_0_0j1
  · exact n10050_0_0j2
  · exact n10050_0_0j3
  · exact n10050_0_0j4
  · exact n10050_0_0j5
  · exact n10050_0_0j6
  · exact n10050_0_0j7
  · exact n10050_0_0j8
  · exact n10050_0_0j9
  · exact n10050_0_0j10
private theorem n10051_0_0j0 : SpanFeatureComponent (atomOwner ⟨10051,by decide⟩) 136 (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) (⟨7556419,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10051_0_0v (by simp) n10051_0_0t0
private theorem n10051_0_0j1 : SpanFeatureComponent (atomOwner ⟨10051,by decide⟩) 136 (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) (⟨7556419,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10051_0_0v (by simp) n10051_0_0t1
private theorem n10051_0_0j2 : SpanFeatureComponent (atomOwner ⟨10051,by decide⟩) 136 (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) (⟨7556419,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10051_0_0v (by simp) n10051_0_0t2
private theorem n10051_0_0j3 : SpanFeatureComponent (atomOwner ⟨10051,by decide⟩) 136 (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) (⟨7556419,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10051_0_0v (by simp) n10051_0_0t3
private theorem n10051_0_0j5 : SpanFeatureComponent (atomOwner ⟨10051,by decide⟩) 136 (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) (⟨7556419,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10051_0_0v (by simp) n10051_0_0t5
private theorem n10051_0_0j6 : SpanFeatureComponent (atomOwner ⟨10051,by decide⟩) 136 (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) (⟨7556419,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10051_0_0v (fun _ => activeSpan136) n10051_0_0t6
private theorem n10051_0_0j7 : SpanFeatureComponent (atomOwner ⟨10051,by decide⟩) 136 (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) (⟨7556419,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10051_0_0v (by simp) n10051_0_0t7
private theorem n10051_0_0j8 : SpanFeatureComponent (atomOwner ⟨10051,by decide⟩) 136 (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) (⟨7556419,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10051_0_0v (by simp) n10051_0_0t8
private theorem n10051_0_0j9 : SpanFeatureComponent (atomOwner ⟨10051,by decide⟩) 136 (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) (⟨7556419,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10051_0_0v (by simp) n10051_0_0t9
private theorem n10051_0_0j4 : SpanFeatureComponent (atomOwner ⟨10051,by decide⟩) 136 (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) (⟨7556419,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10051_valid endpointValue10052_valid endpointPass10051_4
private theorem n10051_0_0j10 : SpanFeatureComponent (atomOwner ⟨10051,by decide⟩) 136 (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) (⟨7556419,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10051_valid endpointValue10052_valid endpointPass10051_10
theorem atomReplay10051 : Numerics.SpanFeatureBounds (atomOwner ⟨10051,by decide⟩) (atomSpan ⟨10051,by decide⟩) (atomLeft ⟨10051,by decide⟩) (atomRight ⟨10051,by decide⟩) := by
  have hs : atomSpan ⟨10051,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10051,by decide⟩ = (⟨30950668817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10051,by decide⟩ = (⟨7556419,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10051_0_0j0
  · exact n10051_0_0j1
  · exact n10051_0_0j2
  · exact n10051_0_0j3
  · exact n10051_0_0j4
  · exact n10051_0_0j5
  · exact n10051_0_0j6
  · exact n10051_0_0j7
  · exact n10051_0_0j8
  · exact n10051_0_0j9
  · exact n10051_0_0j10
private theorem n10052_0_0j0 : SpanFeatureComponent (atomOwner ⟨10052,by decide⟩) 136 (⟨7556419,11059200,by decide,by decide⟩ : ℚ) (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10052_0_0v (by simp) n10052_0_0t0
private theorem n10052_0_0j1 : SpanFeatureComponent (atomOwner ⟨10052,by decide⟩) 136 (⟨7556419,11059200,by decide,by decide⟩ : ℚ) (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10052_0_0v (by simp) n10052_0_0t1
private theorem n10052_0_0j2 : SpanFeatureComponent (atomOwner ⟨10052,by decide⟩) 136 (⟨7556419,11059200,by decide,by decide⟩ : ℚ) (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10052_0_0v (by simp) n10052_0_0t2
private theorem n10052_0_0j3 : SpanFeatureComponent (atomOwner ⟨10052,by decide⟩) 136 (⟨7556419,11059200,by decide,by decide⟩ : ℚ) (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10052_0_0v (by simp) n10052_0_0t3
private theorem n10052_0_0j5 : SpanFeatureComponent (atomOwner ⟨10052,by decide⟩) 136 (⟨7556419,11059200,by decide,by decide⟩ : ℚ) (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10052_0_0v (by simp) n10052_0_0t5
private theorem n10052_0_0j6 : SpanFeatureComponent (atomOwner ⟨10052,by decide⟩) 136 (⟨7556419,11059200,by decide,by decide⟩ : ℚ) (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10052_0_0v (fun _ => activeSpan136) n10052_0_0t6
private theorem n10052_0_0j7 : SpanFeatureComponent (atomOwner ⟨10052,by decide⟩) 136 (⟨7556419,11059200,by decide,by decide⟩ : ℚ) (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10052_0_0v (by simp) n10052_0_0t7
private theorem n10052_0_0j8 : SpanFeatureComponent (atomOwner ⟨10052,by decide⟩) 136 (⟨7556419,11059200,by decide,by decide⟩ : ℚ) (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10052_0_0v (by simp) n10052_0_0t8
private theorem n10052_0_0j9 : SpanFeatureComponent (atomOwner ⟨10052,by decide⟩) 136 (⟨7556419,11059200,by decide,by decide⟩ : ℚ) (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10052_0_0v (by simp) n10052_0_0t9
private theorem n10052_0_0j4 : SpanFeatureComponent (atomOwner ⟨10052,by decide⟩) 136 (⟨7556419,11059200,by decide,by decide⟩ : ℚ) (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10052_valid endpointValue10053_valid endpointPass10052_4
private theorem n10052_0_0j10 : SpanFeatureComponent (atomOwner ⟨10052,by decide⟩) 136 (⟨7556419,11059200,by decide,by decide⟩ : ℚ) (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10052_valid endpointValue10053_valid endpointPass10052_10
theorem atomReplay10052 : Numerics.SpanFeatureBounds (atomOwner ⟨10052,by decide⟩) (atomSpan ⟨10052,by decide⟩) (atomLeft ⟨10052,by decide⟩) (atomRight ⟨10052,by decide⟩) := by
  have hs : atomSpan ⟨10052,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10052,by decide⟩ = (⟨7556419,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10052,by decide⟩ = (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10052_0_0j0
  · exact n10052_0_0j1
  · exact n10052_0_0j2
  · exact n10052_0_0j3
  · exact n10052_0_0j4
  · exact n10052_0_0j5
  · exact n10052_0_0j6
  · exact n10052_0_0j7
  · exact n10052_0_0j8
  · exact n10052_0_0j9
  · exact n10052_0_0j10
private theorem n10053_0_0j0 : SpanFeatureComponent (atomOwner ⟨10053,by decide⟩) 136 (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10053_0_0v (by simp) n10053_0_0t0
private theorem n10053_0_0j1 : SpanFeatureComponent (atomOwner ⟨10053,by decide⟩) 136 (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10053_0_0v (by simp) n10053_0_0t1
private theorem n10053_0_0j2 : SpanFeatureComponent (atomOwner ⟨10053,by decide⟩) 136 (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10053_0_0v (by simp) n10053_0_0t2
private theorem n10053_0_0j3 : SpanFeatureComponent (atomOwner ⟨10053,by decide⟩) 136 (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10053_0_0v (by simp) n10053_0_0t3
private theorem n10053_0_0j5 : SpanFeatureComponent (atomOwner ⟨10053,by decide⟩) 136 (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10053_0_0v (by simp) n10053_0_0t5
private theorem n10053_0_0j6 : SpanFeatureComponent (atomOwner ⟨10053,by decide⟩) 136 (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10053_0_0v (fun _ => activeSpan136) n10053_0_0t6
private theorem n10053_0_0j7 : SpanFeatureComponent (atomOwner ⟨10053,by decide⟩) 136 (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10053_0_0v (by simp) n10053_0_0t7
private theorem n10053_0_0j8 : SpanFeatureComponent (atomOwner ⟨10053,by decide⟩) 136 (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10053_0_0v (by simp) n10053_0_0t8
private theorem n10053_0_0j9 : SpanFeatureComponent (atomOwner ⟨10053,by decide⟩) 136 (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10053_0_0v (by simp) n10053_0_0t9
private theorem n10053_0_0j4 : SpanFeatureComponent (atomOwner ⟨10053,by decide⟩) 136 (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10053_valid endpointValue10054_valid endpointPass10053_4
private theorem n10053_0_0j10 : SpanFeatureComponent (atomOwner ⟨10053,by decide⟩) 136 (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10053_valid endpointValue10054_valid endpointPass10053_10
theorem atomReplay10053 : Numerics.SpanFeatureBounds (atomOwner ⟨10053,by decide⟩) (atomSpan ⟨10053,by decide⟩) (atomLeft ⟨10053,by decide⟩) (atomRight ⟨10053,by decide⟩) := by
  have hs : atomSpan ⟨10053,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10053,by decide⟩ = (⟨1146352413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10053,by decide⟩ = (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10053_0_0j0
  · exact n10053_0_0j1
  · exact n10053_0_0j2
  · exact n10053_0_0j3
  · exact n10053_0_0j4
  · exact n10053_0_0j5
  · exact n10053_0_0j6
  · exact n10053_0_0j7
  · exact n10053_0_0j8
  · exact n10053_0_0j9
  · exact n10053_0_0j10
private theorem n10054_0_0j0 : SpanFeatureComponent (atomOwner ⟨10054,by decide⟩) 136 (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10054_0_0v (by simp) n10054_0_0t0
private theorem n10054_0_0j1 : SpanFeatureComponent (atomOwner ⟨10054,by decide⟩) 136 (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10054_0_0v (by simp) n10054_0_0t1
private theorem n10054_0_0j2 : SpanFeatureComponent (atomOwner ⟨10054,by decide⟩) 136 (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10054_0_0v (by simp) n10054_0_0t2
private theorem n10054_0_0j3 : SpanFeatureComponent (atomOwner ⟨10054,by decide⟩) 136 (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10054_0_0v (by simp) n10054_0_0t3
private theorem n10054_0_0j5 : SpanFeatureComponent (atomOwner ⟨10054,by decide⟩) 136 (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10054_0_0v (by simp) n10054_0_0t5
private theorem n10054_0_0j6 : SpanFeatureComponent (atomOwner ⟨10054,by decide⟩) 136 (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10054_0_0v (fun _ => activeSpan136) n10054_0_0t6
private theorem n10054_0_0j7 : SpanFeatureComponent (atomOwner ⟨10054,by decide⟩) 136 (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10054_0_0v (by simp) n10054_0_0t7
private theorem n10054_0_0j8 : SpanFeatureComponent (atomOwner ⟨10054,by decide⟩) 136 (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10054_0_0v (by simp) n10054_0_0t8
private theorem n10054_0_0j9 : SpanFeatureComponent (atomOwner ⟨10054,by decide⟩) 136 (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10054_0_0v (by simp) n10054_0_0t9
private theorem n10054_0_0j4 : SpanFeatureComponent (atomOwner ⟨10054,by decide⟩) 136 (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10054_valid endpointValue10055_valid endpointPass10054_4
private theorem n10054_0_0j10 : SpanFeatureComponent (atomOwner ⟨10054,by decide⟩) 136 (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10054_valid endpointValue10055_valid endpointPass10054_10
theorem atomReplay10054 : Numerics.SpanFeatureBounds (atomOwner ⟨10054,by decide⟩) (atomSpan ⟨10054,by decide⟩) (atomLeft ⟨10054,by decide⟩) (atomRight ⟨10054,by decide⟩) := by
  have hs : atomSpan ⟨10054,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10054,by decide⟩ = (⟨3868992199,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10054,by decide⟩ = (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10054_0_0j0
  · exact n10054_0_0j1
  · exact n10054_0_0j2
  · exact n10054_0_0j3
  · exact n10054_0_0j4
  · exact n10054_0_0j5
  · exact n10054_0_0j6
  · exact n10054_0_0j7
  · exact n10054_0_0j8
  · exact n10054_0_0j9
  · exact n10054_0_0j10
private theorem n10055_0_0j0 : SpanFeatureComponent (atomOwner ⟨10055,by decide⟩) 136 (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) (⟨17912489,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10055_0_0v (by simp) n10055_0_0t0
private theorem n10055_0_0j1 : SpanFeatureComponent (atomOwner ⟨10055,by decide⟩) 136 (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) (⟨17912489,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10055_0_0v (by simp) n10055_0_0t1
private theorem n10055_0_0j2 : SpanFeatureComponent (atomOwner ⟨10055,by decide⟩) 136 (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) (⟨17912489,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10055_0_0v (by simp) n10055_0_0t2
private theorem n10055_0_0j3 : SpanFeatureComponent (atomOwner ⟨10055,by decide⟩) 136 (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) (⟨17912489,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10055_0_0v (by simp) n10055_0_0t3
private theorem n10055_0_0j5 : SpanFeatureComponent (atomOwner ⟨10055,by decide⟩) 136 (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) (⟨17912489,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10055_0_0v (by simp) n10055_0_0t5
private theorem n10055_0_0j6 : SpanFeatureComponent (atomOwner ⟨10055,by decide⟩) 136 (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) (⟨17912489,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10055_0_0v (fun _ => activeSpan136) n10055_0_0t6
private theorem n10055_0_0j7 : SpanFeatureComponent (atomOwner ⟨10055,by decide⟩) 136 (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) (⟨17912489,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10055_0_0v (by simp) n10055_0_0t7
private theorem n10055_0_0j8 : SpanFeatureComponent (atomOwner ⟨10055,by decide⟩) 136 (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) (⟨17912489,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10055_0_0v (by simp) n10055_0_0t8
private theorem n10055_0_0j9 : SpanFeatureComponent (atomOwner ⟨10055,by decide⟩) 136 (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) (⟨17912489,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10055_0_0v (by simp) n10055_0_0t9
private theorem n10055_0_0j4 : SpanFeatureComponent (atomOwner ⟨10055,by decide⟩) 136 (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) (⟨17912489,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10055_valid endpointValue10056_valid endpointPass10055_4
private theorem n10055_0_0j10 : SpanFeatureComponent (atomOwner ⟨10055,by decide⟩) 136 (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) (⟨17912489,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10055_valid endpointValue10056_valid endpointPass10055_10
theorem atomReplay10055 : Numerics.SpanFeatureBounds (atomOwner ⟨10055,by decide⟩) (atomSpan ⟨10055,by decide⟩) (atomLeft ⟨10055,by decide⟩) (atomRight ⟨10055,by decide⟩) := by
  have hs : atomSpan ⟨10055,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10055,by decide⟩ = (⟨30952359541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10055,by decide⟩ = (⟨17912489,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10055_0_0j0
  · exact n10055_0_0j1
  · exact n10055_0_0j2
  · exact n10055_0_0j3
  · exact n10055_0_0j4
  · exact n10055_0_0j5
  · exact n10055_0_0j6
  · exact n10055_0_0j7
  · exact n10055_0_0j8
  · exact n10055_0_0j9
  · exact n10055_0_0j10
private theorem n10056_0_0j0 : SpanFeatureComponent (atomOwner ⟨10056,by decide⟩) 136 (⟨17912489,26214400,by decide,by decide⟩ : ℚ) (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10056_0_0v (by simp) n10056_0_0t0
private theorem n10056_0_0j1 : SpanFeatureComponent (atomOwner ⟨10056,by decide⟩) 136 (⟨17912489,26214400,by decide,by decide⟩ : ℚ) (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10056_0_0v (by simp) n10056_0_0t1
private theorem n10056_0_0j2 : SpanFeatureComponent (atomOwner ⟨10056,by decide⟩) 136 (⟨17912489,26214400,by decide,by decide⟩ : ℚ) (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10056_0_0v (by simp) n10056_0_0t2
private theorem n10056_0_0j3 : SpanFeatureComponent (atomOwner ⟨10056,by decide⟩) 136 (⟨17912489,26214400,by decide,by decide⟩ : ℚ) (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10056_0_0v (by simp) n10056_0_0t3
private theorem n10056_0_0j5 : SpanFeatureComponent (atomOwner ⟨10056,by decide⟩) 136 (⟨17912489,26214400,by decide,by decide⟩ : ℚ) (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10056_0_0v (by simp) n10056_0_0t5
private theorem n10056_0_0j6 : SpanFeatureComponent (atomOwner ⟨10056,by decide⟩) 136 (⟨17912489,26214400,by decide,by decide⟩ : ℚ) (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10056_0_0v (fun _ => activeSpan136) n10056_0_0t6
private theorem n10056_0_0j7 : SpanFeatureComponent (atomOwner ⟨10056,by decide⟩) 136 (⟨17912489,26214400,by decide,by decide⟩ : ℚ) (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10056_0_0v (by simp) n10056_0_0t7
private theorem n10056_0_0j8 : SpanFeatureComponent (atomOwner ⟨10056,by decide⟩) 136 (⟨17912489,26214400,by decide,by decide⟩ : ℚ) (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10056_0_0v (by simp) n10056_0_0t8
private theorem n10056_0_0j9 : SpanFeatureComponent (atomOwner ⟨10056,by decide⟩) 136 (⟨17912489,26214400,by decide,by decide⟩ : ℚ) (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10056_0_0v (by simp) n10056_0_0t9
private theorem n10056_0_0j4 : SpanFeatureComponent (atomOwner ⟨10056,by decide⟩) 136 (⟨17912489,26214400,by decide,by decide⟩ : ℚ) (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10056_valid endpointValue10057_valid endpointPass10056_4
private theorem n10056_0_0j10 : SpanFeatureComponent (atomOwner ⟨10056,by decide⟩) 136 (⟨17912489,26214400,by decide,by decide⟩ : ℚ) (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10056_valid endpointValue10057_valid endpointPass10056_10
theorem atomReplay10056 : Numerics.SpanFeatureBounds (atomOwner ⟨10056,by decide⟩) (atomSpan ⟨10056,by decide⟩) (atomLeft ⟨10056,by decide⟩) (atomRight ⟨10056,by decide⟩) := by
  have hs : atomSpan ⟨10056,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10056,by decide⟩ = (⟨17912489,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10056,by decide⟩ = (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10056_0_0j0
  · exact n10056_0_0j1
  · exact n10056_0_0j2
  · exact n10056_0_0j3
  · exact n10056_0_0j4
  · exact n10056_0_0j5
  · exact n10056_0_0j6
  · exact n10056_0_0j7
  · exact n10056_0_0j8
  · exact n10056_0_0j9
  · exact n10056_0_0j10
private theorem n10057_0_0j0 : SpanFeatureComponent (atomOwner ⟨10057,by decide⟩) 136 (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10057_0_0v (by simp) n10057_0_0t0
private theorem n10057_0_0j1 : SpanFeatureComponent (atomOwner ⟨10057,by decide⟩) 136 (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10057_0_0v (by simp) n10057_0_0t1
private theorem n10057_0_0j2 : SpanFeatureComponent (atomOwner ⟨10057,by decide⟩) 136 (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10057_0_0v (by simp) n10057_0_0t2
private theorem n10057_0_0j3 : SpanFeatureComponent (atomOwner ⟨10057,by decide⟩) 136 (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10057_0_0v (by simp) n10057_0_0t3
private theorem n10057_0_0j5 : SpanFeatureComponent (atomOwner ⟨10057,by decide⟩) 136 (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10057_0_0v (by simp) n10057_0_0t5
private theorem n10057_0_0j6 : SpanFeatureComponent (atomOwner ⟨10057,by decide⟩) 136 (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10057_0_0v (fun _ => activeSpan136) n10057_0_0t6
private theorem n10057_0_0j7 : SpanFeatureComponent (atomOwner ⟨10057,by decide⟩) 136 (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10057_0_0v (by simp) n10057_0_0t7
private theorem n10057_0_0j8 : SpanFeatureComponent (atomOwner ⟨10057,by decide⟩) 136 (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10057_0_0v (by simp) n10057_0_0t8
private theorem n10057_0_0j9 : SpanFeatureComponent (atomOwner ⟨10057,by decide⟩) 136 (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10057_0_0v (by simp) n10057_0_0t9
private theorem n10057_0_0j4 : SpanFeatureComponent (atomOwner ⟨10057,by decide⟩) 136 (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10057_valid endpointValue10058_valid endpointPass10057_4
private theorem n10057_0_0j10 : SpanFeatureComponent (atomOwner ⟨10057,by decide⟩) 136 (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10057_valid endpointValue10058_valid endpointPass10057_10
theorem atomReplay10057 : Numerics.SpanFeatureBounds (atomOwner ⟨10057,by decide⟩) (atomSpan ⟨10057,by decide⟩) (atomLeft ⟨10057,by decide⟩) (atomRight ⟨10057,by decide⟩) := by
  have hs : atomSpan ⟨10057,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10057,by decide⟩ = (⟨30953201939,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10057,by decide⟩ = (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10057_0_0j0
  · exact n10057_0_0j1
  · exact n10057_0_0j2
  · exact n10057_0_0j3
  · exact n10057_0_0j4
  · exact n10057_0_0j5
  · exact n10057_0_0j6
  · exact n10057_0_0j7
  · exact n10057_0_0j8
  · exact n10057_0_0j9
  · exact n10057_0_0j10
private theorem n10058_0_0j0 : SpanFeatureComponent (atomOwner ⟨10058,by decide⟩) 136 (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10058_0_0v (by simp) n10058_0_0t0
private theorem n10058_0_0j1 : SpanFeatureComponent (atomOwner ⟨10058,by decide⟩) 136 (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10058_0_0v (by simp) n10058_0_0t1
private theorem n10058_0_0j2 : SpanFeatureComponent (atomOwner ⟨10058,by decide⟩) 136 (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10058_0_0v (by simp) n10058_0_0t2
private theorem n10058_0_0j3 : SpanFeatureComponent (atomOwner ⟨10058,by decide⟩) 136 (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10058_0_0v (by simp) n10058_0_0t3
private theorem n10058_0_0j5 : SpanFeatureComponent (atomOwner ⟨10058,by decide⟩) 136 (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10058_0_0v (by simp) n10058_0_0t5
private theorem n10058_0_0j6 : SpanFeatureComponent (atomOwner ⟨10058,by decide⟩) 136 (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10058_0_0v (fun _ => activeSpan136) n10058_0_0t6
private theorem n10058_0_0j7 : SpanFeatureComponent (atomOwner ⟨10058,by decide⟩) 136 (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10058_0_0v (by simp) n10058_0_0t7
private theorem n10058_0_0j8 : SpanFeatureComponent (atomOwner ⟨10058,by decide⟩) 136 (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10058_0_0v (by simp) n10058_0_0t8
private theorem n10058_0_0j9 : SpanFeatureComponent (atomOwner ⟨10058,by decide⟩) 136 (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10058_0_0v (by simp) n10058_0_0t9
private theorem n10058_0_0j4 : SpanFeatureComponent (atomOwner ⟨10058,by decide⟩) 136 (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10058_valid endpointValue10059_valid endpointPass10058_4
private theorem n10058_0_0j10 : SpanFeatureComponent (atomOwner ⟨10058,by decide⟩) 136 (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10058_valid endpointValue10059_valid endpointPass10058_10
theorem atomReplay10058 : Numerics.SpanFeatureBounds (atomOwner ⟨10058,by decide⟩) (atomSpan ⟨10058,by decide⟩) (atomLeft ⟨10058,by decide⟩) (atomRight ⟨10058,by decide⟩) := by
  have hs : atomSpan ⟨10058,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10058,by decide⟩ = (⟨3869202797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10058,by decide⟩ = (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10058_0_0j0
  · exact n10058_0_0j1
  · exact n10058_0_0j2
  · exact n10058_0_0j3
  · exact n10058_0_0j4
  · exact n10058_0_0j5
  · exact n10058_0_0j6
  · exact n10058_0_0j7
  · exact n10058_0_0j8
  · exact n10058_0_0j9
  · exact n10058_0_0j10
private theorem n10059_0_0j0 : SpanFeatureComponent (atomOwner ⟨10059,by decide⟩) 136 (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) (⟨60457933,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10059_0_0v (by simp) n10059_0_0t0
private theorem n10059_0_0j1 : SpanFeatureComponent (atomOwner ⟨10059,by decide⟩) 136 (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) (⟨60457933,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10059_0_0v (by simp) n10059_0_0t1
private theorem n10059_0_0j2 : SpanFeatureComponent (atomOwner ⟨10059,by decide⟩) 136 (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) (⟨60457933,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10059_0_0v (by simp) n10059_0_0t2
private theorem n10059_0_0j3 : SpanFeatureComponent (atomOwner ⟨10059,by decide⟩) 136 (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) (⟨60457933,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10059_0_0v (by simp) n10059_0_0t3
private theorem n10059_0_0j5 : SpanFeatureComponent (atomOwner ⟨10059,by decide⟩) 136 (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) (⟨60457933,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10059_0_0v (by simp) n10059_0_0t5
private theorem n10059_0_0j6 : SpanFeatureComponent (atomOwner ⟨10059,by decide⟩) 136 (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) (⟨60457933,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10059_0_0v (fun _ => activeSpan136) n10059_0_0t6
private theorem n10059_0_0j7 : SpanFeatureComponent (atomOwner ⟨10059,by decide⟩) 136 (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) (⟨60457933,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10059_0_0v (by simp) n10059_0_0t7
private theorem n10059_0_0j8 : SpanFeatureComponent (atomOwner ⟨10059,by decide⟩) 136 (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) (⟨60457933,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10059_0_0v (by simp) n10059_0_0t8
private theorem n10059_0_0j9 : SpanFeatureComponent (atomOwner ⟨10059,by decide⟩) 136 (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) (⟨60457933,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10059_0_0v (by simp) n10059_0_0t9
private theorem n10059_0_0j4 : SpanFeatureComponent (atomOwner ⟨10059,by decide⟩) 136 (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) (⟨60457933,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10059_valid endpointValue10060_valid endpointPass10059_4
private theorem n10059_0_0j10 : SpanFeatureComponent (atomOwner ⟨10059,by decide⟩) 136 (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) (⟨60457933,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10059_valid endpointValue10060_valid endpointPass10059_10
theorem atomReplay10059 : Numerics.SpanFeatureBounds (atomOwner ⟨10059,by decide⟩) (atomSpan ⟨10059,by decide⟩) (atomLeft ⟨10059,by decide⟩) (atomRight ⟨10059,by decide⟩) := by
  have hs : atomSpan ⟨10059,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10059,by decide⟩ = (⟨1146446011,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10059,by decide⟩ = (⟨60457933,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10059_0_0j0
  · exact n10059_0_0j1
  · exact n10059_0_0j2
  · exact n10059_0_0j3
  · exact n10059_0_0j4
  · exact n10059_0_0j5
  · exact n10059_0_0j6
  · exact n10059_0_0j7
  · exact n10059_0_0j8
  · exact n10059_0_0j9
  · exact n10059_0_0j10
private theorem n10060_0_0j0 : SpanFeatureComponent (atomOwner ⟨10060,by decide⟩) 136 (⟨60457933,88473600,by decide,by decide⟩ : ℚ) (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10060_0_0v (by simp) n10060_0_0t0
private theorem n10060_0_0j1 : SpanFeatureComponent (atomOwner ⟨10060,by decide⟩) 136 (⟨60457933,88473600,by decide,by decide⟩ : ℚ) (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10060_0_0v (by simp) n10060_0_0t1
private theorem n10060_0_0j2 : SpanFeatureComponent (atomOwner ⟨10060,by decide⟩) 136 (⟨60457933,88473600,by decide,by decide⟩ : ℚ) (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10060_0_0v (by simp) n10060_0_0t2
private theorem n10060_0_0j3 : SpanFeatureComponent (atomOwner ⟨10060,by decide⟩) 136 (⟨60457933,88473600,by decide,by decide⟩ : ℚ) (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10060_0_0v (by simp) n10060_0_0t3
private theorem n10060_0_0j5 : SpanFeatureComponent (atomOwner ⟨10060,by decide⟩) 136 (⟨60457933,88473600,by decide,by decide⟩ : ℚ) (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10060_0_0v (by simp) n10060_0_0t5
private theorem n10060_0_0j6 : SpanFeatureComponent (atomOwner ⟨10060,by decide⟩) 136 (⟨60457933,88473600,by decide,by decide⟩ : ℚ) (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10060_0_0v (fun _ => activeSpan136) n10060_0_0t6
private theorem n10060_0_0j7 : SpanFeatureComponent (atomOwner ⟨10060,by decide⟩) 136 (⟨60457933,88473600,by decide,by decide⟩ : ℚ) (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10060_0_0v (by simp) n10060_0_0t7
private theorem n10060_0_0j8 : SpanFeatureComponent (atomOwner ⟨10060,by decide⟩) 136 (⟨60457933,88473600,by decide,by decide⟩ : ℚ) (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10060_0_0v (by simp) n10060_0_0t8
private theorem n10060_0_0j9 : SpanFeatureComponent (atomOwner ⟨10060,by decide⟩) 136 (⟨60457933,88473600,by decide,by decide⟩ : ℚ) (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10060_0_0v (by simp) n10060_0_0t9
private theorem n10060_0_0j4 : SpanFeatureComponent (atomOwner ⟨10060,by decide⟩) 136 (⟨60457933,88473600,by decide,by decide⟩ : ℚ) (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10060_valid endpointValue10061_valid endpointPass10060_4
private theorem n10060_0_0j10 : SpanFeatureComponent (atomOwner ⟨10060,by decide⟩) 136 (⟨60457933,88473600,by decide,by decide⟩ : ℚ) (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10060_valid endpointValue10061_valid endpointPass10060_10
theorem atomReplay10060 : Numerics.SpanFeatureBounds (atomOwner ⟨10060,by decide⟩) (atomSpan ⟨10060,by decide⟩) (atomLeft ⟨10060,by decide⟩) (atomRight ⟨10060,by decide⟩) := by
  have hs : atomSpan ⟨10060,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10060,by decide⟩ = (⟨60457933,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10060,by decide⟩ = (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10060_0_0j0
  · exact n10060_0_0j1
  · exact n10060_0_0j2
  · exact n10060_0_0j3
  · exact n10060_0_0j4
  · exact n10060_0_0j5
  · exact n10060_0_0j6
  · exact n10060_0_0j7
  · exact n10060_0_0j8
  · exact n10060_0_0j9
  · exact n10060_0_0j10
private theorem n10061_0_0j0 : SpanFeatureComponent (atomOwner ⟨10061,by decide⟩) 136 (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) (⟨143311569,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10061_0_0v (by simp) n10061_0_0t0
private theorem n10061_0_0j1 : SpanFeatureComponent (atomOwner ⟨10061,by decide⟩) 136 (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) (⟨143311569,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10061_0_0v (by simp) n10061_0_0t1
private theorem n10061_0_0j2 : SpanFeatureComponent (atomOwner ⟨10061,by decide⟩) 136 (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) (⟨143311569,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10061_0_0v (by simp) n10061_0_0t2
private theorem n10061_0_0j3 : SpanFeatureComponent (atomOwner ⟨10061,by decide⟩) 136 (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) (⟨143311569,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10061_0_0v (by simp) n10061_0_0t3
private theorem n10061_0_0j5 : SpanFeatureComponent (atomOwner ⟨10061,by decide⟩) 136 (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) (⟨143311569,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10061_0_0v (by simp) n10061_0_0t5
private theorem n10061_0_0j6 : SpanFeatureComponent (atomOwner ⟨10061,by decide⟩) 136 (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) (⟨143311569,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10061_0_0v (fun _ => activeSpan136) n10061_0_0t6
private theorem n10061_0_0j7 : SpanFeatureComponent (atomOwner ⟨10061,by decide⟩) 136 (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) (⟨143311569,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10061_0_0v (by simp) n10061_0_0t7
private theorem n10061_0_0j8 : SpanFeatureComponent (atomOwner ⟨10061,by decide⟩) 136 (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) (⟨143311569,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10061_0_0v (by simp) n10061_0_0t8
private theorem n10061_0_0j9 : SpanFeatureComponent (atomOwner ⟨10061,by decide⟩) 136 (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) (⟨143311569,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10061_0_0v (by simp) n10061_0_0t9
private theorem n10061_0_0j4 : SpanFeatureComponent (atomOwner ⟨10061,by decide⟩) 136 (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) (⟨143311569,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10061_valid endpointValue10062_valid endpointPass10061_4
private theorem n10061_0_0j10 : SpanFeatureComponent (atomOwner ⟨10061,by decide⟩) 136 (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) (⟨143311569,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10061_valid endpointValue10062_valid endpointPass10061_10
theorem atomReplay10061 : Numerics.SpanFeatureBounds (atomOwner ⟨10061,by decide⟩) (atomSpan ⟨10061,by decide⟩) (atomLeft ⟨10061,by decide⟩) (atomRight ⟨10061,by decide⟩) := by
  have hs : atomSpan ⟨10061,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10061,by decide⟩ = (⟨30954880567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10061,by decide⟩ = (⟨143311569,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10061_0_0j0
  · exact n10061_0_0j1
  · exact n10061_0_0j2
  · exact n10061_0_0j3
  · exact n10061_0_0j4
  · exact n10061_0_0j5
  · exact n10061_0_0j6
  · exact n10061_0_0j7
  · exact n10061_0_0j8
  · exact n10061_0_0j9
  · exact n10061_0_0j10
private theorem n10062_0_0j0 : SpanFeatureComponent (atomOwner ⟨10062,by decide⟩) 136 (⟨143311569,209715200,by decide,by decide⟩ : ℚ) (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10062_0_0v (by simp) n10062_0_0t0
private theorem n10062_0_0j1 : SpanFeatureComponent (atomOwner ⟨10062,by decide⟩) 136 (⟨143311569,209715200,by decide,by decide⟩ : ℚ) (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10062_0_0v (by simp) n10062_0_0t1
private theorem n10062_0_0j2 : SpanFeatureComponent (atomOwner ⟨10062,by decide⟩) 136 (⟨143311569,209715200,by decide,by decide⟩ : ℚ) (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10062_0_0v (by simp) n10062_0_0t2
private theorem n10062_0_0j3 : SpanFeatureComponent (atomOwner ⟨10062,by decide⟩) 136 (⟨143311569,209715200,by decide,by decide⟩ : ℚ) (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10062_0_0v (by simp) n10062_0_0t3
private theorem n10062_0_0j5 : SpanFeatureComponent (atomOwner ⟨10062,by decide⟩) 136 (⟨143311569,209715200,by decide,by decide⟩ : ℚ) (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10062_0_0v (by simp) n10062_0_0t5
private theorem n10062_0_0j6 : SpanFeatureComponent (atomOwner ⟨10062,by decide⟩) 136 (⟨143311569,209715200,by decide,by decide⟩ : ℚ) (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10062_0_0v (fun _ => activeSpan136) n10062_0_0t6
private theorem n10062_0_0j7 : SpanFeatureComponent (atomOwner ⟨10062,by decide⟩) 136 (⟨143311569,209715200,by decide,by decide⟩ : ℚ) (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10062_0_0v (by simp) n10062_0_0t7
private theorem n10062_0_0j8 : SpanFeatureComponent (atomOwner ⟨10062,by decide⟩) 136 (⟨143311569,209715200,by decide,by decide⟩ : ℚ) (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10062_0_0v (by simp) n10062_0_0t8
private theorem n10062_0_0j9 : SpanFeatureComponent (atomOwner ⟨10062,by decide⟩) 136 (⟨143311569,209715200,by decide,by decide⟩ : ℚ) (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10062_0_0v (by simp) n10062_0_0t9
private theorem n10062_0_0j4 : SpanFeatureComponent (atomOwner ⟨10062,by decide⟩) 136 (⟨143311569,209715200,by decide,by decide⟩ : ℚ) (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10062_valid endpointValue10063_valid endpointPass10062_4
private theorem n10062_0_0j10 : SpanFeatureComponent (atomOwner ⟨10062,by decide⟩) 136 (⟨143311569,209715200,by decide,by decide⟩ : ℚ) (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10062_valid endpointValue10063_valid endpointPass10062_10
theorem atomReplay10062 : Numerics.SpanFeatureBounds (atomOwner ⟨10062,by decide⟩) (atomSpan ⟨10062,by decide⟩) (atomLeft ⟨10062,by decide⟩) (atomRight ⟨10062,by decide⟩) := by
  have hs : atomSpan ⟨10062,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10062,by decide⟩ = (⟨143311569,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10062,by decide⟩ = (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10062_0_0j0
  · exact n10062_0_0j1
  · exact n10062_0_0j2
  · exact n10062_0_0j3
  · exact n10062_0_0j4
  · exact n10062_0_0j5
  · exact n10062_0_0j6
  · exact n10062_0_0j7
  · exact n10062_0_0j8
  · exact n10062_0_0j9
  · exact n10062_0_0j10
private theorem n10063_0_0j0 : SpanFeatureComponent (atomOwner ⟨10063,by decide⟩) 136 (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) (⟨483689593,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10063_0_0v (by simp) n10063_0_0t0
private theorem n10063_0_0j1 : SpanFeatureComponent (atomOwner ⟨10063,by decide⟩) 136 (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) (⟨483689593,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10063_0_0v (by simp) n10063_0_0t1
private theorem n10063_0_0j2 : SpanFeatureComponent (atomOwner ⟨10063,by decide⟩) 136 (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) (⟨483689593,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10063_0_0v (by simp) n10063_0_0t2
private theorem n10063_0_0j3 : SpanFeatureComponent (atomOwner ⟨10063,by decide⟩) 136 (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) (⟨483689593,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10063_0_0v (by simp) n10063_0_0t3
private theorem n10063_0_0j5 : SpanFeatureComponent (atomOwner ⟨10063,by decide⟩) 136 (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) (⟨483689593,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10063_0_0v (by simp) n10063_0_0t5
private theorem n10063_0_0j6 : SpanFeatureComponent (atomOwner ⟨10063,by decide⟩) 136 (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) (⟨483689593,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10063_0_0v (fun _ => activeSpan136) n10063_0_0t6
private theorem n10063_0_0j7 : SpanFeatureComponent (atomOwner ⟨10063,by decide⟩) 136 (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) (⟨483689593,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10063_0_0v (by simp) n10063_0_0t7
private theorem n10063_0_0j8 : SpanFeatureComponent (atomOwner ⟨10063,by decide⟩) 136 (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) (⟨483689593,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10063_0_0v (by simp) n10063_0_0t8
private theorem n10063_0_0j9 : SpanFeatureComponent (atomOwner ⟨10063,by decide⟩) 136 (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) (⟨483689593,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10063_0_0v (by simp) n10063_0_0t9
private theorem n10063_0_0j4 : SpanFeatureComponent (atomOwner ⟨10063,by decide⟩) 136 (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) (⟨483689593,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10063_valid endpointValue10064_valid endpointPass10063_4
private theorem n10063_0_0j10 : SpanFeatureComponent (atomOwner ⟨10063,by decide⟩) 136 (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) (⟨483689593,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10063_valid endpointValue10064_valid endpointPass10063_10
theorem atomReplay10063 : Numerics.SpanFeatureBounds (atomOwner ⟨10063,by decide⟩) (atomSpan ⟨10063,by decide⟩) (atomLeft ⟨10063,by decide⟩) (atomRight ⟨10063,by decide⟩) := by
  have hs : atomSpan ⟨10063,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10063,by decide⟩ = (⟨30955716701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10063,by decide⟩ = (⟨483689593,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10063_0_0j0
  · exact n10063_0_0j1
  · exact n10063_0_0j2
  · exact n10063_0_0j3
  · exact n10063_0_0j4
  · exact n10063_0_0j5
  · exact n10063_0_0j6
  · exact n10063_0_0j7
  · exact n10063_0_0j8
  · exact n10063_0_0j9
  · exact n10063_0_0j10
private theorem n10064_0_0j0 : SpanFeatureComponent (atomOwner ⟨10064,by decide⟩) 136 (⟨483689593,707788800,by decide,by decide⟩ : ℚ) (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10064_0_0v (by simp) n10064_0_0t0
private theorem n10064_0_0j1 : SpanFeatureComponent (atomOwner ⟨10064,by decide⟩) 136 (⟨483689593,707788800,by decide,by decide⟩ : ℚ) (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10064_0_0v (by simp) n10064_0_0t1
private theorem n10064_0_0j2 : SpanFeatureComponent (atomOwner ⟨10064,by decide⟩) 136 (⟨483689593,707788800,by decide,by decide⟩ : ℚ) (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10064_0_0v (by simp) n10064_0_0t2
private theorem n10064_0_0j3 : SpanFeatureComponent (atomOwner ⟨10064,by decide⟩) 136 (⟨483689593,707788800,by decide,by decide⟩ : ℚ) (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10064_0_0v (by simp) n10064_0_0t3
private theorem n10064_0_0j5 : SpanFeatureComponent (atomOwner ⟨10064,by decide⟩) 136 (⟨483689593,707788800,by decide,by decide⟩ : ℚ) (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10064_0_0v (by simp) n10064_0_0t5
private theorem n10064_0_0j6 : SpanFeatureComponent (atomOwner ⟨10064,by decide⟩) 136 (⟨483689593,707788800,by decide,by decide⟩ : ℚ) (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10064_0_0v (fun _ => activeSpan136) n10064_0_0t6
private theorem n10064_0_0j7 : SpanFeatureComponent (atomOwner ⟨10064,by decide⟩) 136 (⟨483689593,707788800,by decide,by decide⟩ : ℚ) (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10064_0_0v (by simp) n10064_0_0t7
private theorem n10064_0_0j8 : SpanFeatureComponent (atomOwner ⟨10064,by decide⟩) 136 (⟨483689593,707788800,by decide,by decide⟩ : ℚ) (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10064_0_0v (by simp) n10064_0_0t8
private theorem n10064_0_0j9 : SpanFeatureComponent (atomOwner ⟨10064,by decide⟩) 136 (⟨483689593,707788800,by decide,by decide⟩ : ℚ) (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10064_0_0v (by simp) n10064_0_0t9
private theorem n10064_0_0j4 : SpanFeatureComponent (atomOwner ⟨10064,by decide⟩) 136 (⟨483689593,707788800,by decide,by decide⟩ : ℚ) (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10064_valid endpointValue10065_valid endpointPass10064_4
private theorem n10064_0_0j10 : SpanFeatureComponent (atomOwner ⟨10064,by decide⟩) 136 (⟨483689593,707788800,by decide,by decide⟩ : ℚ) (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10064_valid endpointValue10065_valid endpointPass10064_10
theorem atomReplay10064 : Numerics.SpanFeatureBounds (atomOwner ⟨10064,by decide⟩) (atomSpan ⟨10064,by decide⟩) (atomLeft ⟨10064,by decide⟩) (atomRight ⟨10064,by decide⟩) := by
  have hs : atomSpan ⟨10064,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10064,by decide⟩ = (⟨483689593,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10064,by decide⟩ = (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10064_0_0j0
  · exact n10064_0_0j1
  · exact n10064_0_0j2
  · exact n10064_0_0j3
  · exact n10064_0_0j4
  · exact n10064_0_0j5
  · exact n10064_0_0j6
  · exact n10064_0_0j7
  · exact n10064_0_0j8
  · exact n10064_0_0j9
  · exact n10064_0_0j10
private theorem n10065_0_0j0 : SpanFeatureComponent (atomOwner ⟨10065,by decide⟩) 136 (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10065_0_0v (by simp) n10065_0_0t0
private theorem n10065_0_0j1 : SpanFeatureComponent (atomOwner ⟨10065,by decide⟩) 136 (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10065_0_0v (by simp) n10065_0_0t1
private theorem n10065_0_0j2 : SpanFeatureComponent (atomOwner ⟨10065,by decide⟩) 136 (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10065_0_0v (by simp) n10065_0_0t2
private theorem n10065_0_0j3 : SpanFeatureComponent (atomOwner ⟨10065,by decide⟩) 136 (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10065_0_0v (by simp) n10065_0_0t3
private theorem n10065_0_0j5 : SpanFeatureComponent (atomOwner ⟨10065,by decide⟩) 136 (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10065_0_0v (by simp) n10065_0_0t5
private theorem n10065_0_0j6 : SpanFeatureComponent (atomOwner ⟨10065,by decide⟩) 136 (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10065_0_0v (fun _ => activeSpan136) n10065_0_0t6
private theorem n10065_0_0j7 : SpanFeatureComponent (atomOwner ⟨10065,by decide⟩) 136 (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10065_0_0v (by simp) n10065_0_0t7
private theorem n10065_0_0j8 : SpanFeatureComponent (atomOwner ⟨10065,by decide⟩) 136 (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10065_0_0v (by simp) n10065_0_0t8
private theorem n10065_0_0j9 : SpanFeatureComponent (atomOwner ⟨10065,by decide⟩) 136 (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10065_0_0v (by simp) n10065_0_0t9
private theorem n10065_0_0j4 : SpanFeatureComponent (atomOwner ⟨10065,by decide⟩) 136 (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10065_valid endpointValue10066_valid endpointPass10065_4
private theorem n10065_0_0j10 : SpanFeatureComponent (atomOwner ⟨10065,by decide⟩) 136 (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10065_valid endpointValue10066_valid endpointPass10065_10
theorem atomReplay10065 : Numerics.SpanFeatureBounds (atomOwner ⟨10065,by decide⟩) (atomSpan ⟨10065,by decide⟩) (atomLeft ⟨10065,by decide⟩) (atomRight ⟨10065,by decide⟩) := by
  have hs : atomSpan ⟨10065,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10065,by decide⟩ = (⟨1146538913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10065,by decide⟩ = (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10065_0_0j0
  · exact n10065_0_0j1
  · exact n10065_0_0j2
  · exact n10065_0_0j3
  · exact n10065_0_0j4
  · exact n10065_0_0j5
  · exact n10065_0_0j6
  · exact n10065_0_0j7
  · exact n10065_0_0j8
  · exact n10065_0_0j9
  · exact n10065_0_0j10
private theorem n10066_0_0j0 : SpanFeatureComponent (atomOwner ⟨10066,by decide⟩) 136 (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10066_0_0v (by simp) n10066_0_0t0
private theorem n10066_0_0j1 : SpanFeatureComponent (atomOwner ⟨10066,by decide⟩) 136 (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10066_0_0v (by simp) n10066_0_0t1
private theorem n10066_0_0j2 : SpanFeatureComponent (atomOwner ⟨10066,by decide⟩) 136 (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10066_0_0v (by simp) n10066_0_0t2
private theorem n10066_0_0j3 : SpanFeatureComponent (atomOwner ⟨10066,by decide⟩) 136 (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10066_0_0v (by simp) n10066_0_0t3
private theorem n10066_0_0j5 : SpanFeatureComponent (atomOwner ⟨10066,by decide⟩) 136 (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10066_0_0v (by simp) n10066_0_0t5
private theorem n10066_0_0j6 : SpanFeatureComponent (atomOwner ⟨10066,by decide⟩) 136 (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10066_0_0v (fun _ => activeSpan136) n10066_0_0t6
private theorem n10066_0_0j7 : SpanFeatureComponent (atomOwner ⟨10066,by decide⟩) 136 (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10066_0_0v (by simp) n10066_0_0t7
private theorem n10066_0_0j8 : SpanFeatureComponent (atomOwner ⟨10066,by decide⟩) 136 (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10066_0_0v (by simp) n10066_0_0t8
private theorem n10066_0_0j9 : SpanFeatureComponent (atomOwner ⟨10066,by decide⟩) 136 (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10066_0_0v (by simp) n10066_0_0t9
private theorem n10066_0_0j4 : SpanFeatureComponent (atomOwner ⟨10066,by decide⟩) 136 (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10066_valid endpointValue10067_valid endpointPass10066_4
private theorem n10066_0_0j10 : SpanFeatureComponent (atomOwner ⟨10066,by decide⟩) 136 (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10066_valid endpointValue10067_valid endpointPass10066_10
theorem atomReplay10066 : Numerics.SpanFeatureBounds (atomOwner ⟨10066,by decide⟩) (atomSpan ⟨10066,by decide⟩) (atomLeft ⟨10066,by decide⟩) (atomRight ⟨10066,by decide⟩) := by
  have hs : atomSpan ⟨10066,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10066,by decide⟩ = (⟨3869620849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10066,by decide⟩ = (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10066_0_0j0
  · exact n10066_0_0j1
  · exact n10066_0_0j2
  · exact n10066_0_0j3
  · exact n10066_0_0j4
  · exact n10066_0_0j5
  · exact n10066_0_0j6
  · exact n10066_0_0j7
  · exact n10066_0_0j8
  · exact n10066_0_0j9
  · exact n10066_0_0j10
private theorem n10067_0_0j0 : SpanFeatureComponent (atomOwner ⟨10067,by decide⟩) 136 (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) (⟨34991,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10067_0_0v (by simp) n10067_0_0t0
private theorem n10067_0_0j1 : SpanFeatureComponent (atomOwner ⟨10067,by decide⟩) 136 (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) (⟨34991,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10067_0_0v (by simp) n10067_0_0t1
private theorem n10067_0_0j2 : SpanFeatureComponent (atomOwner ⟨10067,by decide⟩) 136 (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) (⟨34991,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10067_0_0v (by simp) n10067_0_0t2
private theorem n10067_0_0j3 : SpanFeatureComponent (atomOwner ⟨10067,by decide⟩) 136 (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) (⟨34991,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10067_0_0v (by simp) n10067_0_0t3
private theorem n10067_0_0j5 : SpanFeatureComponent (atomOwner ⟨10067,by decide⟩) 136 (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) (⟨34991,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10067_0_0v (by simp) n10067_0_0t5
private theorem n10067_0_0j6 : SpanFeatureComponent (atomOwner ⟨10067,by decide⟩) 136 (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) (⟨34991,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10067_0_0v (fun _ => activeSpan136) n10067_0_0t6
private theorem n10067_0_0j7 : SpanFeatureComponent (atomOwner ⟨10067,by decide⟩) 136 (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) (⟨34991,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10067_0_0v (by simp) n10067_0_0t7
private theorem n10067_0_0j8 : SpanFeatureComponent (atomOwner ⟨10067,by decide⟩) 136 (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) (⟨34991,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10067_0_0v (by simp) n10067_0_0t8
private theorem n10067_0_0j9 : SpanFeatureComponent (atomOwner ⟨10067,by decide⟩) 136 (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) (⟨34991,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10067_0_0v (by simp) n10067_0_0t9
private theorem n10067_0_0j4 : SpanFeatureComponent (atomOwner ⟨10067,by decide⟩) 136 (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) (⟨34991,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10067_valid endpointValue10068_valid endpointPass10067_4
private theorem n10067_0_0j10 : SpanFeatureComponent (atomOwner ⟨10067,by decide⟩) 136 (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) (⟨34991,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10067_valid endpointValue10068_valid endpointPass10067_10
theorem atomReplay10067 : Numerics.SpanFeatureBounds (atomOwner ⟨10067,by decide⟩) (atomSpan ⟨10067,by decide⟩) (atomLeft ⟨10067,by decide⟩) (atomRight ⟨10067,by decide⟩) := by
  have hs : atomSpan ⟨10067,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10067,by decide⟩ = (⟨30957382369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10067,by decide⟩ = (⟨34991,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10067_0_0j0
  · exact n10067_0_0j1
  · exact n10067_0_0j2
  · exact n10067_0_0j3
  · exact n10067_0_0j4
  · exact n10067_0_0j5
  · exact n10067_0_0j6
  · exact n10067_0_0j7
  · exact n10067_0_0j8
  · exact n10067_0_0j9
  · exact n10067_0_0j10
private theorem n10068_0_0j0 : SpanFeatureComponent (atomOwner ⟨10068,by decide⟩) 136 (⟨34991,51200,by decide,by decide⟩ : ℚ) (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10068_0_0v (by simp) n10068_0_0t0
private theorem n10068_0_0j1 : SpanFeatureComponent (atomOwner ⟨10068,by decide⟩) 136 (⟨34991,51200,by decide,by decide⟩ : ℚ) (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10068_0_0v (by simp) n10068_0_0t1
private theorem n10068_0_0j2 : SpanFeatureComponent (atomOwner ⟨10068,by decide⟩) 136 (⟨34991,51200,by decide,by decide⟩ : ℚ) (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10068_0_0v (by simp) n10068_0_0t2
private theorem n10068_0_0j3 : SpanFeatureComponent (atomOwner ⟨10068,by decide⟩) 136 (⟨34991,51200,by decide,by decide⟩ : ℚ) (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10068_0_0v (by simp) n10068_0_0t3
private theorem n10068_0_0j5 : SpanFeatureComponent (atomOwner ⟨10068,by decide⟩) 136 (⟨34991,51200,by decide,by decide⟩ : ℚ) (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10068_0_0v (by simp) n10068_0_0t5
private theorem n10068_0_0j6 : SpanFeatureComponent (atomOwner ⟨10068,by decide⟩) 136 (⟨34991,51200,by decide,by decide⟩ : ℚ) (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10068_0_0v (fun _ => activeSpan136) n10068_0_0t6
private theorem n10068_0_0j7 : SpanFeatureComponent (atomOwner ⟨10068,by decide⟩) 136 (⟨34991,51200,by decide,by decide⟩ : ℚ) (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10068_0_0v (by simp) n10068_0_0t7
private theorem n10068_0_0j8 : SpanFeatureComponent (atomOwner ⟨10068,by decide⟩) 136 (⟨34991,51200,by decide,by decide⟩ : ℚ) (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10068_0_0v (by simp) n10068_0_0t8
private theorem n10068_0_0j9 : SpanFeatureComponent (atomOwner ⟨10068,by decide⟩) 136 (⟨34991,51200,by decide,by decide⟩ : ℚ) (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10068_0_0v (by simp) n10068_0_0t9
private theorem n10068_0_0j4 : SpanFeatureComponent (atomOwner ⟨10068,by decide⟩) 136 (⟨34991,51200,by decide,by decide⟩ : ℚ) (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10068_valid endpointValue10069_valid endpointPass10068_4
private theorem n10068_0_0j10 : SpanFeatureComponent (atomOwner ⟨10068,by decide⟩) 136 (⟨34991,51200,by decide,by decide⟩ : ℚ) (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10068_valid endpointValue10069_valid endpointPass10068_10
theorem atomReplay10068 : Numerics.SpanFeatureBounds (atomOwner ⟨10068,by decide⟩) (atomSpan ⟨10068,by decide⟩) (atomLeft ⟨10068,by decide⟩) (atomRight ⟨10068,by decide⟩) := by
  have hs : atomSpan ⟨10068,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10068,by decide⟩ = (⟨34991,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10068,by decide⟩ = (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10068_0_0j0
  · exact n10068_0_0j1
  · exact n10068_0_0j2
  · exact n10068_0_0j3
  · exact n10068_0_0j4
  · exact n10068_0_0j5
  · exact n10068_0_0j6
  · exact n10068_0_0j7
  · exact n10068_0_0j8
  · exact n10068_0_0j9
  · exact n10068_0_0j10
private theorem n10069_0_0j0 : SpanFeatureComponent (atomOwner ⟨10069,by decide⟩) 136 (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10069_0_0v (by simp) n10069_0_0t0
private theorem n10069_0_0j1 : SpanFeatureComponent (atomOwner ⟨10069,by decide⟩) 136 (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10069_0_0v (by simp) n10069_0_0t1
private theorem n10069_0_0j2 : SpanFeatureComponent (atomOwner ⟨10069,by decide⟩) 136 (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10069_0_0v (by simp) n10069_0_0t2
private theorem n10069_0_0j3 : SpanFeatureComponent (atomOwner ⟨10069,by decide⟩) 136 (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10069_0_0v (by simp) n10069_0_0t3
private theorem n10069_0_0j5 : SpanFeatureComponent (atomOwner ⟨10069,by decide⟩) 136 (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10069_0_0v (by simp) n10069_0_0t5
private theorem n10069_0_0j6 : SpanFeatureComponent (atomOwner ⟨10069,by decide⟩) 136 (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10069_0_0v (fun _ => activeSpan136) n10069_0_0t6
private theorem n10069_0_0j7 : SpanFeatureComponent (atomOwner ⟨10069,by decide⟩) 136 (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10069_0_0v (by simp) n10069_0_0t7
private theorem n10069_0_0j8 : SpanFeatureComponent (atomOwner ⟨10069,by decide⟩) 136 (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10069_0_0v (by simp) n10069_0_0t8
private theorem n10069_0_0j9 : SpanFeatureComponent (atomOwner ⟨10069,by decide⟩) 136 (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10069_0_0v (by simp) n10069_0_0t9
private theorem n10069_0_0j4 : SpanFeatureComponent (atomOwner ⟨10069,by decide⟩) 136 (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10069_valid endpointValue10070_valid endpointPass10069_4
private theorem n10069_0_0j10 : SpanFeatureComponent (atomOwner ⟨10069,by decide⟩) 136 (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10069_valid endpointValue10070_valid endpointPass10069_10
theorem atomReplay10069 : Numerics.SpanFeatureBounds (atomOwner ⟨10069,by decide⟩) (atomSpan ⟨10069,by decide⟩) (atomLeft ⟨10069,by decide⟩) (atomRight ⟨10069,by decide⟩) := by
  have hs : atomSpan ⟨10069,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10069,by decide⟩ = (⟨30958211807,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10069,by decide⟩ = (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10069_0_0j0
  · exact n10069_0_0j1
  · exact n10069_0_0j2
  · exact n10069_0_0j3
  · exact n10069_0_0j4
  · exact n10069_0_0j5
  · exact n10069_0_0j6
  · exact n10069_0_0j7
  · exact n10069_0_0j8
  · exact n10069_0_0j9
  · exact n10069_0_0j10
private theorem n10070_0_0j0 : SpanFeatureComponent (atomOwner ⟨10070,by decide⟩) 136 (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10070_0_0v (by simp) n10070_0_0t0
private theorem n10070_0_0j1 : SpanFeatureComponent (atomOwner ⟨10070,by decide⟩) 136 (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10070_0_0v (by simp) n10070_0_0t1
private theorem n10070_0_0j2 : SpanFeatureComponent (atomOwner ⟨10070,by decide⟩) 136 (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10070_0_0v (by simp) n10070_0_0t2
private theorem n10070_0_0j3 : SpanFeatureComponent (atomOwner ⟨10070,by decide⟩) 136 (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10070_0_0v (by simp) n10070_0_0t3
private theorem n10070_0_0j5 : SpanFeatureComponent (atomOwner ⟨10070,by decide⟩) 136 (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10070_0_0v (by simp) n10070_0_0t5
private theorem n10070_0_0j6 : SpanFeatureComponent (atomOwner ⟨10070,by decide⟩) 136 (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10070_0_0v (fun _ => activeSpan136) n10070_0_0t6
private theorem n10070_0_0j7 : SpanFeatureComponent (atomOwner ⟨10070,by decide⟩) 136 (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10070_0_0v (by simp) n10070_0_0t7
private theorem n10070_0_0j8 : SpanFeatureComponent (atomOwner ⟨10070,by decide⟩) 136 (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10070_0_0v (by simp) n10070_0_0t8
private theorem n10070_0_0j9 : SpanFeatureComponent (atomOwner ⟨10070,by decide⟩) 136 (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10070_0_0v (by simp) n10070_0_0t9
private theorem n10070_0_0j4 : SpanFeatureComponent (atomOwner ⟨10070,by decide⟩) 136 (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10070_valid endpointValue10071_valid endpointPass10070_4
private theorem n10070_0_0j10 : SpanFeatureComponent (atomOwner ⟨10070,by decide⟩) 136 (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10070_valid endpointValue10071_valid endpointPass10070_10
theorem atomReplay10070 : Numerics.SpanFeatureBounds (atomOwner ⟨10070,by decide⟩) (atomSpan ⟨10070,by decide⟩) (atomLeft ⟨10070,by decide⟩) (atomRight ⟨10070,by decide⟩) := by
  have hs : atomSpan ⟨10070,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10070,by decide⟩ = (⟨3869828207,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10070,by decide⟩ = (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10070_0_0j0
  · exact n10070_0_0j1
  · exact n10070_0_0j2
  · exact n10070_0_0j3
  · exact n10070_0_0j4
  · exact n10070_0_0j5
  · exact n10070_0_0j6
  · exact n10070_0_0j7
  · exact n10070_0_0j8
  · exact n10070_0_0j9
  · exact n10070_0_0j10
private theorem n10071_0_0j0 : SpanFeatureComponent (atomOwner ⟨10071,by decide⟩) 136 (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) (⟨483741431,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10071_0_0v (by simp) n10071_0_0t0
private theorem n10071_0_0j1 : SpanFeatureComponent (atomOwner ⟨10071,by decide⟩) 136 (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) (⟨483741431,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10071_0_0v (by simp) n10071_0_0t1
private theorem n10071_0_0j2 : SpanFeatureComponent (atomOwner ⟨10071,by decide⟩) 136 (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) (⟨483741431,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10071_0_0v (by simp) n10071_0_0t2
private theorem n10071_0_0j3 : SpanFeatureComponent (atomOwner ⟨10071,by decide⟩) 136 (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) (⟨483741431,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10071_0_0v (by simp) n10071_0_0t3
private theorem n10071_0_0j5 : SpanFeatureComponent (atomOwner ⟨10071,by decide⟩) 136 (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) (⟨483741431,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10071_0_0v (by simp) n10071_0_0t5
private theorem n10071_0_0j6 : SpanFeatureComponent (atomOwner ⟨10071,by decide⟩) 136 (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) (⟨483741431,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10071_0_0v (fun _ => activeSpan136) n10071_0_0t6
private theorem n10071_0_0j7 : SpanFeatureComponent (atomOwner ⟨10071,by decide⟩) 136 (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) (⟨483741431,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10071_0_0v (by simp) n10071_0_0t7
private theorem n10071_0_0j8 : SpanFeatureComponent (atomOwner ⟨10071,by decide⟩) 136 (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) (⟨483741431,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10071_0_0v (by simp) n10071_0_0t8
private theorem n10071_0_0j9 : SpanFeatureComponent (atomOwner ⟨10071,by decide⟩) 136 (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) (⟨483741431,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10071_0_0v (by simp) n10071_0_0t9
private theorem n10071_0_0j4 : SpanFeatureComponent (atomOwner ⟨10071,by decide⟩) 136 (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) (⟨483741431,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10071_valid endpointValue10072_valid endpointPass10071_4
private theorem n10071_0_0j10 : SpanFeatureComponent (atomOwner ⟨10071,by decide⟩) 136 (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) (⟨483741431,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10071_valid endpointValue10072_valid endpointPass10071_10
theorem atomReplay10071 : Numerics.SpanFeatureBounds (atomOwner ⟨10071,by decide⟩) (atomSpan ⟨10071,by decide⟩) (atomLeft ⟨10071,by decide⟩) (atomRight ⟨10071,by decide⟩) := by
  have hs : atomSpan ⟨10071,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10071,by decide⟩ = (⟨1146631071,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10071,by decide⟩ = (⟨483741431,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10071_0_0j0
  · exact n10071_0_0j1
  · exact n10071_0_0j2
  · exact n10071_0_0j3
  · exact n10071_0_0j4
  · exact n10071_0_0j5
  · exact n10071_0_0j6
  · exact n10071_0_0j7
  · exact n10071_0_0j8
  · exact n10071_0_0j9
  · exact n10071_0_0j10
private theorem n10072_0_0j0 : SpanFeatureComponent (atomOwner ⟨10072,by decide⟩) 136 (⟨483741431,707788800,by decide,by decide⟩ : ℚ) (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10072_0_0v (by simp) n10072_0_0t0
private theorem n10072_0_0j1 : SpanFeatureComponent (atomOwner ⟨10072,by decide⟩) 136 (⟨483741431,707788800,by decide,by decide⟩ : ℚ) (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10072_0_0v (by simp) n10072_0_0t1
private theorem n10072_0_0j2 : SpanFeatureComponent (atomOwner ⟨10072,by decide⟩) 136 (⟨483741431,707788800,by decide,by decide⟩ : ℚ) (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10072_0_0v (by simp) n10072_0_0t2
private theorem n10072_0_0j3 : SpanFeatureComponent (atomOwner ⟨10072,by decide⟩) 136 (⟨483741431,707788800,by decide,by decide⟩ : ℚ) (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10072_0_0v (by simp) n10072_0_0t3
private theorem n10072_0_0j5 : SpanFeatureComponent (atomOwner ⟨10072,by decide⟩) 136 (⟨483741431,707788800,by decide,by decide⟩ : ℚ) (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10072_0_0v (by simp) n10072_0_0t5
private theorem n10072_0_0j6 : SpanFeatureComponent (atomOwner ⟨10072,by decide⟩) 136 (⟨483741431,707788800,by decide,by decide⟩ : ℚ) (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10072_0_0v (fun _ => activeSpan136) n10072_0_0t6
private theorem n10072_0_0j7 : SpanFeatureComponent (atomOwner ⟨10072,by decide⟩) 136 (⟨483741431,707788800,by decide,by decide⟩ : ℚ) (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10072_0_0v (by simp) n10072_0_0t7
private theorem n10072_0_0j8 : SpanFeatureComponent (atomOwner ⟨10072,by decide⟩) 136 (⟨483741431,707788800,by decide,by decide⟩ : ℚ) (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10072_0_0v (by simp) n10072_0_0t8
private theorem n10072_0_0j9 : SpanFeatureComponent (atomOwner ⟨10072,by decide⟩) 136 (⟨483741431,707788800,by decide,by decide⟩ : ℚ) (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10072_0_0v (by simp) n10072_0_0t9
private theorem n10072_0_0j4 : SpanFeatureComponent (atomOwner ⟨10072,by decide⟩) 136 (⟨483741431,707788800,by decide,by decide⟩ : ℚ) (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10072_valid endpointValue10073_valid endpointPass10072_4
private theorem n10072_0_0j10 : SpanFeatureComponent (atomOwner ⟨10072,by decide⟩) 136 (⟨483741431,707788800,by decide,by decide⟩ : ℚ) (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10072_valid endpointValue10073_valid endpointPass10072_10
theorem atomReplay10072 : Numerics.SpanFeatureBounds (atomOwner ⟨10072,by decide⟩) (atomSpan ⟨10072,by decide⟩) (atomLeft ⟨10072,by decide⟩) (atomRight ⟨10072,by decide⟩) := by
  have hs : atomSpan ⟨10072,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10072,by decide⟩ = (⟨483741431,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10072,by decide⟩ = (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10072_0_0j0
  · exact n10072_0_0j1
  · exact n10072_0_0j2
  · exact n10072_0_0j3
  · exact n10072_0_0j4
  · exact n10072_0_0j5
  · exact n10072_0_0j6
  · exact n10072_0_0j7
  · exact n10072_0_0j8
  · exact n10072_0_0j9
  · exact n10072_0_0j10
private theorem n10073_0_0j0 : SpanFeatureComponent (atomOwner ⟨10073,by decide⟩) 136 (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) (⟨143334607,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10073_0_0v (by simp) n10073_0_0t0
private theorem n10073_0_0j1 : SpanFeatureComponent (atomOwner ⟨10073,by decide⟩) 136 (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) (⟨143334607,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10073_0_0v (by simp) n10073_0_0t1
private theorem n10073_0_0j2 : SpanFeatureComponent (atomOwner ⟨10073,by decide⟩) 136 (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) (⟨143334607,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10073_0_0v (by simp) n10073_0_0t2
private theorem n10073_0_0j3 : SpanFeatureComponent (atomOwner ⟨10073,by decide⟩) 136 (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) (⟨143334607,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10073_0_0v (by simp) n10073_0_0t3
private theorem n10073_0_0j5 : SpanFeatureComponent (atomOwner ⟨10073,by decide⟩) 136 (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) (⟨143334607,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10073_0_0v (by simp) n10073_0_0t5
private theorem n10073_0_0j6 : SpanFeatureComponent (atomOwner ⟨10073,by decide⟩) 136 (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) (⟨143334607,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10073_0_0v (fun _ => activeSpan136) n10073_0_0t6
private theorem n10073_0_0j7 : SpanFeatureComponent (atomOwner ⟨10073,by decide⟩) 136 (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) (⟨143334607,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10073_0_0v (by simp) n10073_0_0t7
private theorem n10073_0_0j8 : SpanFeatureComponent (atomOwner ⟨10073,by decide⟩) 136 (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) (⟨143334607,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10073_0_0v (by simp) n10073_0_0t8
private theorem n10073_0_0j9 : SpanFeatureComponent (atomOwner ⟨10073,by decide⟩) 136 (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) (⟨143334607,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10073_0_0v (by simp) n10073_0_0t9
private theorem n10073_0_0j4 : SpanFeatureComponent (atomOwner ⟨10073,by decide⟩) 136 (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) (⟨143334607,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10073_valid endpointValue10074_valid endpointPass10073_4
private theorem n10073_0_0j10 : SpanFeatureComponent (atomOwner ⟨10073,by decide⟩) 136 (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) (⟨143334607,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10073_valid endpointValue10074_valid endpointPass10073_10
theorem atomReplay10073 : Numerics.SpanFeatureBounds (atomOwner ⟨10073,by decide⟩) (atomSpan ⟨10073,by decide⟩) (atomLeft ⟨10073,by decide⟩) (atomRight ⟨10073,by decide⟩) := by
  have hs : atomSpan ⟨10073,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10073,by decide⟩ = (⟨30959863651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10073,by decide⟩ = (⟨143334607,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10073_0_0j0
  · exact n10073_0_0j1
  · exact n10073_0_0j2
  · exact n10073_0_0j3
  · exact n10073_0_0j4
  · exact n10073_0_0j5
  · exact n10073_0_0j6
  · exact n10073_0_0j7
  · exact n10073_0_0j8
  · exact n10073_0_0j9
  · exact n10073_0_0j10
private theorem n10074_0_0j0 : SpanFeatureComponent (atomOwner ⟨10074,by decide⟩) 136 (⟨143334607,209715200,by decide,by decide⟩ : ℚ) (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10074_0_0v (by simp) n10074_0_0t0
private theorem n10074_0_0j1 : SpanFeatureComponent (atomOwner ⟨10074,by decide⟩) 136 (⟨143334607,209715200,by decide,by decide⟩ : ℚ) (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10074_0_0v (by simp) n10074_0_0t1
private theorem n10074_0_0j2 : SpanFeatureComponent (atomOwner ⟨10074,by decide⟩) 136 (⟨143334607,209715200,by decide,by decide⟩ : ℚ) (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10074_0_0v (by simp) n10074_0_0t2
private theorem n10074_0_0j3 : SpanFeatureComponent (atomOwner ⟨10074,by decide⟩) 136 (⟨143334607,209715200,by decide,by decide⟩ : ℚ) (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10074_0_0v (by simp) n10074_0_0t3
private theorem n10074_0_0j5 : SpanFeatureComponent (atomOwner ⟨10074,by decide⟩) 136 (⟨143334607,209715200,by decide,by decide⟩ : ℚ) (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10074_0_0v (by simp) n10074_0_0t5
private theorem n10074_0_0j6 : SpanFeatureComponent (atomOwner ⟨10074,by decide⟩) 136 (⟨143334607,209715200,by decide,by decide⟩ : ℚ) (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10074_0_0v (fun _ => activeSpan136) n10074_0_0t6
private theorem n10074_0_0j7 : SpanFeatureComponent (atomOwner ⟨10074,by decide⟩) 136 (⟨143334607,209715200,by decide,by decide⟩ : ℚ) (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10074_0_0v (by simp) n10074_0_0t7
private theorem n10074_0_0j8 : SpanFeatureComponent (atomOwner ⟨10074,by decide⟩) 136 (⟨143334607,209715200,by decide,by decide⟩ : ℚ) (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10074_0_0v (by simp) n10074_0_0t8
private theorem n10074_0_0j9 : SpanFeatureComponent (atomOwner ⟨10074,by decide⟩) 136 (⟨143334607,209715200,by decide,by decide⟩ : ℚ) (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10074_0_0v (by simp) n10074_0_0t9
private theorem n10074_0_0j4 : SpanFeatureComponent (atomOwner ⟨10074,by decide⟩) 136 (⟨143334607,209715200,by decide,by decide⟩ : ℚ) (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10074_valid endpointValue10075_valid endpointPass10074_4
private theorem n10074_0_0j10 : SpanFeatureComponent (atomOwner ⟨10074,by decide⟩) 136 (⟨143334607,209715200,by decide,by decide⟩ : ℚ) (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10074_valid endpointValue10075_valid endpointPass10074_10
theorem atomReplay10074 : Numerics.SpanFeatureBounds (atomOwner ⟨10074,by decide⟩) (atomSpan ⟨10074,by decide⟩) (atomLeft ⟨10074,by decide⟩) (atomRight ⟨10074,by decide⟩) := by
  have hs : atomSpan ⟨10074,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10074,by decide⟩ = (⟨143334607,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10074,by decide⟩ = (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10074_0_0j0
  · exact n10074_0_0j1
  · exact n10074_0_0j2
  · exact n10074_0_0j3
  · exact n10074_0_0j4
  · exact n10074_0_0j5
  · exact n10074_0_0j6
  · exact n10074_0_0j7
  · exact n10074_0_0j8
  · exact n10074_0_0j9
  · exact n10074_0_0j10
private theorem n10075_0_0j0 : SpanFeatureComponent (atomOwner ⟨10075,by decide⟩) 136 (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) (⟨60470891,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10075_0_0v (by simp) n10075_0_0t0
private theorem n10075_0_0j1 : SpanFeatureComponent (atomOwner ⟨10075,by decide⟩) 136 (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) (⟨60470891,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10075_0_0v (by simp) n10075_0_0t1
private theorem n10075_0_0j2 : SpanFeatureComponent (atomOwner ⟨10075,by decide⟩) 136 (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) (⟨60470891,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10075_0_0v (by simp) n10075_0_0t2
private theorem n10075_0_0j3 : SpanFeatureComponent (atomOwner ⟨10075,by decide⟩) 136 (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) (⟨60470891,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10075_0_0v (by simp) n10075_0_0t3
private theorem n10075_0_0j5 : SpanFeatureComponent (atomOwner ⟨10075,by decide⟩) 136 (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) (⟨60470891,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10075_0_0v (by simp) n10075_0_0t5
private theorem n10075_0_0j6 : SpanFeatureComponent (atomOwner ⟨10075,by decide⟩) 136 (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) (⟨60470891,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10075_0_0v (fun _ => activeSpan136) n10075_0_0t6
private theorem n10075_0_0j7 : SpanFeatureComponent (atomOwner ⟨10075,by decide⟩) 136 (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) (⟨60470891,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10075_0_0v (by simp) n10075_0_0t7
private theorem n10075_0_0j8 : SpanFeatureComponent (atomOwner ⟨10075,by decide⟩) 136 (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) (⟨60470891,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10075_0_0v (by simp) n10075_0_0t8
private theorem n10075_0_0j9 : SpanFeatureComponent (atomOwner ⟨10075,by decide⟩) 136 (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) (⟨60470891,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10075_0_0v (by simp) n10075_0_0t9
private theorem n10075_0_0j4 : SpanFeatureComponent (atomOwner ⟨10075,by decide⟩) 136 (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) (⟨60470891,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10075_valid endpointValue10076_valid endpointPass10075_4
private theorem n10075_0_0j10 : SpanFeatureComponent (atomOwner ⟨10075,by decide⟩) 136 (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) (⟨60470891,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10075_valid endpointValue10076_valid endpointPass10075_10
theorem atomReplay10075 : Numerics.SpanFeatureBounds (atomOwner ⟨10075,by decide⟩) (atomSpan ⟨10075,by decide⟩) (atomLeft ⟨10075,by decide⟩) (atomRight ⟨10075,by decide⟩) := by
  have hs : atomSpan ⟨10075,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10075,by decide⟩ = (⟨30960685961,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10075,by decide⟩ = (⟨60470891,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10075_0_0j0
  · exact n10075_0_0j1
  · exact n10075_0_0j2
  · exact n10075_0_0j3
  · exact n10075_0_0j4
  · exact n10075_0_0j5
  · exact n10075_0_0j6
  · exact n10075_0_0j7
  · exact n10075_0_0j8
  · exact n10075_0_0j9
  · exact n10075_0_0j10
private theorem n10076_0_0j0 : SpanFeatureComponent (atomOwner ⟨10076,by decide⟩) 136 (⟨60470891,88473600,by decide,by decide⟩ : ℚ) (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10076_0_0v (by simp) n10076_0_0t0
private theorem n10076_0_0j1 : SpanFeatureComponent (atomOwner ⟨10076,by decide⟩) 136 (⟨60470891,88473600,by decide,by decide⟩ : ℚ) (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10076_0_0v (by simp) n10076_0_0t1
private theorem n10076_0_0j2 : SpanFeatureComponent (atomOwner ⟨10076,by decide⟩) 136 (⟨60470891,88473600,by decide,by decide⟩ : ℚ) (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10076_0_0v (by simp) n10076_0_0t2
private theorem n10076_0_0j3 : SpanFeatureComponent (atomOwner ⟨10076,by decide⟩) 136 (⟨60470891,88473600,by decide,by decide⟩ : ℚ) (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10076_0_0v (by simp) n10076_0_0t3
private theorem n10076_0_0j5 : SpanFeatureComponent (atomOwner ⟨10076,by decide⟩) 136 (⟨60470891,88473600,by decide,by decide⟩ : ℚ) (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10076_0_0v (by simp) n10076_0_0t5
private theorem n10076_0_0j6 : SpanFeatureComponent (atomOwner ⟨10076,by decide⟩) 136 (⟨60470891,88473600,by decide,by decide⟩ : ℚ) (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10076_0_0v (fun _ => activeSpan136) n10076_0_0t6
private theorem n10076_0_0j7 : SpanFeatureComponent (atomOwner ⟨10076,by decide⟩) 136 (⟨60470891,88473600,by decide,by decide⟩ : ℚ) (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10076_0_0v (by simp) n10076_0_0t7
private theorem n10076_0_0j8 : SpanFeatureComponent (atomOwner ⟨10076,by decide⟩) 136 (⟨60470891,88473600,by decide,by decide⟩ : ℚ) (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10076_0_0v (by simp) n10076_0_0t8
private theorem n10076_0_0j9 : SpanFeatureComponent (atomOwner ⟨10076,by decide⟩) 136 (⟨60470891,88473600,by decide,by decide⟩ : ℚ) (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10076_0_0v (by simp) n10076_0_0t9
private theorem n10076_0_0j4 : SpanFeatureComponent (atomOwner ⟨10076,by decide⟩) 136 (⟨60470891,88473600,by decide,by decide⟩ : ℚ) (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10076_valid endpointValue10077_valid endpointPass10076_4
private theorem n10076_0_0j10 : SpanFeatureComponent (atomOwner ⟨10076,by decide⟩) 136 (⟨60470891,88473600,by decide,by decide⟩ : ℚ) (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10076_valid endpointValue10077_valid endpointPass10076_10
theorem atomReplay10076 : Numerics.SpanFeatureBounds (atomOwner ⟨10076,by decide⟩) (atomSpan ⟨10076,by decide⟩) (atomLeft ⟨10076,by decide⟩) (atomRight ⟨10076,by decide⟩) := by
  have hs : atomSpan ⟨10076,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10076,by decide⟩ = (⟨60470891,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10076,by decide⟩ = (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10076_0_0j0
  · exact n10076_0_0j1
  · exact n10076_0_0j2
  · exact n10076_0_0j3
  · exact n10076_0_0j4
  · exact n10076_0_0j5
  · exact n10076_0_0j6
  · exact n10076_0_0j7
  · exact n10076_0_0j8
  · exact n10076_0_0j9
  · exact n10076_0_0j10
private theorem n10077_0_0j0 : SpanFeatureComponent (atomOwner ⟨10077,by decide⟩) 136 (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10077_0_0v (by simp) n10077_0_0t0
private theorem n10077_0_0j1 : SpanFeatureComponent (atomOwner ⟨10077,by decide⟩) 136 (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10077_0_0v (by simp) n10077_0_0t1
private theorem n10077_0_0j2 : SpanFeatureComponent (atomOwner ⟨10077,by decide⟩) 136 (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10077_0_0v (by simp) n10077_0_0t2
private theorem n10077_0_0j3 : SpanFeatureComponent (atomOwner ⟨10077,by decide⟩) 136 (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10077_0_0v (by simp) n10077_0_0t3
private theorem n10077_0_0j5 : SpanFeatureComponent (atomOwner ⟨10077,by decide⟩) 136 (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10077_0_0v (by simp) n10077_0_0t5
private theorem n10077_0_0j6 : SpanFeatureComponent (atomOwner ⟨10077,by decide⟩) 136 (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10077_0_0v (fun _ => activeSpan136) n10077_0_0t6
private theorem n10077_0_0j7 : SpanFeatureComponent (atomOwner ⟨10077,by decide⟩) 136 (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10077_0_0v (by simp) n10077_0_0t7
private theorem n10077_0_0j8 : SpanFeatureComponent (atomOwner ⟨10077,by decide⟩) 136 (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10077_0_0v (by simp) n10077_0_0t8
private theorem n10077_0_0j9 : SpanFeatureComponent (atomOwner ⟨10077,by decide⟩) 136 (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10077_0_0v (by simp) n10077_0_0t9
private theorem n10077_0_0j4 : SpanFeatureComponent (atomOwner ⟨10077,by decide⟩) 136 (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10077_valid endpointValue10078_valid endpointPass10077_4
private theorem n10077_0_0j10 : SpanFeatureComponent (atomOwner ⟨10077,by decide⟩) 136 (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10077_valid endpointValue10078_valid endpointPass10077_10
theorem atomReplay10077 : Numerics.SpanFeatureBounds (atomOwner ⟨10077,by decide⟩) (atomSpan ⟨10077,by decide⟩) (atomLeft ⟨10077,by decide⟩) (atomRight ⟨10077,by decide⟩) := by
  have hs : atomSpan ⟨10077,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10077,by decide⟩ = (⟨1146722437,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10077,by decide⟩ = (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10077_0_0j0
  · exact n10077_0_0j1
  · exact n10077_0_0j2
  · exact n10077_0_0j3
  · exact n10077_0_0j4
  · exact n10077_0_0j5
  · exact n10077_0_0j6
  · exact n10077_0_0j7
  · exact n10077_0_0j8
  · exact n10077_0_0j9
  · exact n10077_0_0j10
private theorem n10078_0_0j0 : SpanFeatureComponent (atomOwner ⟨10078,by decide⟩) 136 (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10078_0_0v (by simp) n10078_0_0t0
private theorem n10078_0_0j1 : SpanFeatureComponent (atomOwner ⟨10078,by decide⟩) 136 (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10078_0_0v (by simp) n10078_0_0t1
private theorem n10078_0_0j2 : SpanFeatureComponent (atomOwner ⟨10078,by decide⟩) 136 (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10078_0_0v (by simp) n10078_0_0t2
private theorem n10078_0_0j3 : SpanFeatureComponent (atomOwner ⟨10078,by decide⟩) 136 (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10078_0_0v (by simp) n10078_0_0t3
private theorem n10078_0_0j5 : SpanFeatureComponent (atomOwner ⟨10078,by decide⟩) 136 (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10078_0_0v (by simp) n10078_0_0t5
private theorem n10078_0_0j6 : SpanFeatureComponent (atomOwner ⟨10078,by decide⟩) 136 (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10078_0_0v (fun _ => activeSpan136) n10078_0_0t6
private theorem n10078_0_0j7 : SpanFeatureComponent (atomOwner ⟨10078,by decide⟩) 136 (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10078_0_0v (by simp) n10078_0_0t7
private theorem n10078_0_0j8 : SpanFeatureComponent (atomOwner ⟨10078,by decide⟩) 136 (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10078_0_0v (by simp) n10078_0_0t8
private theorem n10078_0_0j9 : SpanFeatureComponent (atomOwner ⟨10078,by decide⟩) 136 (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10078_0_0v (by simp) n10078_0_0t9
private theorem n10078_0_0j4 : SpanFeatureComponent (atomOwner ⟨10078,by decide⟩) 136 (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10078_valid endpointValue10079_valid endpointPass10078_4
private theorem n10078_0_0j10 : SpanFeatureComponent (atomOwner ⟨10078,by decide⟩) 136 (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10078_valid endpointValue10079_valid endpointPass10078_10
theorem atomReplay10078 : Numerics.SpanFeatureBounds (atomOwner ⟨10078,by decide⟩) (atomSpan ⟨10078,by decide⟩) (atomLeft ⟨10078,by decide⟩) (atomRight ⟨10078,by decide⟩) := by
  have hs : atomSpan ⟨10078,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10078,by decide⟩ = (⟨3870239347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10078,by decide⟩ = (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10078_0_0j0
  · exact n10078_0_0j1
  · exact n10078_0_0j2
  · exact n10078_0_0j3
  · exact n10078_0_0j4
  · exact n10078_0_0j5
  · exact n10078_0_0j6
  · exact n10078_0_0j7
  · exact n10078_0_0j8
  · exact n10078_0_0j9
  · exact n10078_0_0j10
private theorem n10079_0_0j0 : SpanFeatureComponent (atomOwner ⟨10079,by decide⟩) 136 (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) (⟨17918247,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10079_0_0v (by simp) n10079_0_0t0
private theorem n10079_0_0j1 : SpanFeatureComponent (atomOwner ⟨10079,by decide⟩) 136 (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) (⟨17918247,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10079_0_0v (by simp) n10079_0_0t1
private theorem n10079_0_0j2 : SpanFeatureComponent (atomOwner ⟨10079,by decide⟩) 136 (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) (⟨17918247,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10079_0_0v (by simp) n10079_0_0t2
private theorem n10079_0_0j3 : SpanFeatureComponent (atomOwner ⟨10079,by decide⟩) 136 (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) (⟨17918247,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10079_0_0v (by simp) n10079_0_0t3
private theorem n10079_0_0j5 : SpanFeatureComponent (atomOwner ⟨10079,by decide⟩) 136 (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) (⟨17918247,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10079_0_0v (by simp) n10079_0_0t5
private theorem n10079_0_0j6 : SpanFeatureComponent (atomOwner ⟨10079,by decide⟩) 136 (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) (⟨17918247,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10079_0_0v (fun _ => activeSpan136) n10079_0_0t6
private theorem n10079_0_0j7 : SpanFeatureComponent (atomOwner ⟨10079,by decide⟩) 136 (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) (⟨17918247,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10079_0_0v (by simp) n10079_0_0t7
private theorem n10079_0_0j8 : SpanFeatureComponent (atomOwner ⟨10079,by decide⟩) 136 (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) (⟨17918247,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10079_0_0v (by simp) n10079_0_0t8
private theorem n10079_0_0j9 : SpanFeatureComponent (atomOwner ⟨10079,by decide⟩) 136 (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) (⟨17918247,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10079_0_0v (by simp) n10079_0_0t9
private theorem n10079_0_0j4 : SpanFeatureComponent (atomOwner ⟨10079,by decide⟩) 136 (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) (⟨17918247,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10079_valid endpointValue10080_valid endpointPass10079_4
private theorem n10079_0_0j10 : SpanFeatureComponent (atomOwner ⟨10079,by decide⟩) 136 (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) (⟨17918247,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10079_valid endpointValue10080_valid endpointPass10079_10
theorem atomReplay10079 : Numerics.SpanFeatureBounds (atomOwner ⟨10079,by decide⟩) (atomSpan ⟨10079,by decide⟩) (atomLeft ⟨10079,by decide⟩) (atomRight ⟨10079,by decide⟩) := by
  have hs : atomSpan ⟨10079,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10079,by decide⟩ = (⟨30962323117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10079,by decide⟩ = (⟨17918247,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10079_0_0j0
  · exact n10079_0_0j1
  · exact n10079_0_0j2
  · exact n10079_0_0j3
  · exact n10079_0_0j4
  · exact n10079_0_0j5
  · exact n10079_0_0j6
  · exact n10079_0_0j7
  · exact n10079_0_0j8
  · exact n10079_0_0j9
  · exact n10079_0_0j10

theorem replayPart314 : CoversIndices AtomReplayed 10048 10080 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10048 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10048
  · intro h
    exact atomReplay10049
  · intro h
    exact atomReplay10050
  · intro h
    exact atomReplay10051
  · intro h
    exact atomReplay10052
  · intro h
    exact atomReplay10053
  · intro h
    exact atomReplay10054
  · intro h
    exact atomReplay10055
  · intro h
    exact atomReplay10056
  · intro h
    exact atomReplay10057
  · intro h
    exact atomReplay10058
  · intro h
    exact atomReplay10059
  · intro h
    exact atomReplay10060
  · intro h
    exact atomReplay10061
  · intro h
    exact atomReplay10062
  · intro h
    exact atomReplay10063
  · intro h
    exact atomReplay10064
  · intro h
    exact atomReplay10065
  · intro h
    exact atomReplay10066
  · intro h
    exact atomReplay10067
  · intro h
    exact atomReplay10068
  · intro h
    exact atomReplay10069
  · intro h
    exact atomReplay10070
  · intro h
    exact atomReplay10071
  · intro h
    exact atomReplay10072
  · intro h
    exact atomReplay10073
  · intro h
    exact atomReplay10074
  · intro h
    exact atomReplay10075
  · intro h
    exact atomReplay10076
  · intro h
    exact atomReplay10077
  · intro h
    exact atomReplay10078
  · intro h
    exact atomReplay10079
end Frankl.CertificateFeature
