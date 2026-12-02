import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part320
import Frankl.CertificateFeatureReplay.Part318
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10240_0_0j0 : SpanFeatureComponent (atomOwner ⟨10240,by decide⟩) 136 (⟨484617509,707788800,by decide,by decide⟩ : ℚ) (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10240_0_0v (by simp) n10240_0_0t0
private theorem n10240_0_0j1 : SpanFeatureComponent (atomOwner ⟨10240,by decide⟩) 136 (⟨484617509,707788800,by decide,by decide⟩ : ℚ) (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10240_0_0v (by simp) n10240_0_0t1
private theorem n10240_0_0j2 : SpanFeatureComponent (atomOwner ⟨10240,by decide⟩) 136 (⟨484617509,707788800,by decide,by decide⟩ : ℚ) (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10240_0_0v (by simp) n10240_0_0t2
private theorem n10240_0_0j3 : SpanFeatureComponent (atomOwner ⟨10240,by decide⟩) 136 (⟨484617509,707788800,by decide,by decide⟩ : ℚ) (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10240_0_0v (by simp) n10240_0_0t3
private theorem n10240_0_0j5 : SpanFeatureComponent (atomOwner ⟨10240,by decide⟩) 136 (⟨484617509,707788800,by decide,by decide⟩ : ℚ) (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10240_0_0v (by simp) n10240_0_0t5
private theorem n10240_0_0j6 : SpanFeatureComponent (atomOwner ⟨10240,by decide⟩) 136 (⟨484617509,707788800,by decide,by decide⟩ : ℚ) (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10240_0_0v (fun _ => activeSpan136) n10240_0_0t6
private theorem n10240_0_0j7 : SpanFeatureComponent (atomOwner ⟨10240,by decide⟩) 136 (⟨484617509,707788800,by decide,by decide⟩ : ℚ) (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10240_0_0v (by simp) n10240_0_0t7
private theorem n10240_0_0j8 : SpanFeatureComponent (atomOwner ⟨10240,by decide⟩) 136 (⟨484617509,707788800,by decide,by decide⟩ : ℚ) (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10240_0_0v (by simp) n10240_0_0t8
private theorem n10240_0_0j9 : SpanFeatureComponent (atomOwner ⟨10240,by decide⟩) 136 (⟨484617509,707788800,by decide,by decide⟩ : ℚ) (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10240_0_0v (by simp) n10240_0_0t9
private theorem n10240_0_0j4 : SpanFeatureComponent (atomOwner ⟨10240,by decide⟩) 136 (⟨484617509,707788800,by decide,by decide⟩ : ℚ) (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10240_valid endpointValue10241_valid endpointPass10240_4
private theorem n10240_0_0j10 : SpanFeatureComponent (atomOwner ⟨10240,by decide⟩) 136 (⟨484617509,707788800,by decide,by decide⟩ : ℚ) (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10240_valid endpointValue10241_valid endpointPass10240_10
theorem atomReplay10240 : Numerics.SpanFeatureBounds (atomOwner ⟨10240,by decide⟩) (atomSpan ⟨10240,by decide⟩) (atomLeft ⟨10240,by decide⟩) (atomRight ⟨10240,by decide⟩) := by
  have hs : atomSpan ⟨10240,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10240,by decide⟩ = (⟨484617509,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10240,by decide⟩ = (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10240_0_0j0
  · exact n10240_0_0j1
  · exact n10240_0_0j2
  · exact n10240_0_0j3
  · exact n10240_0_0j4
  · exact n10240_0_0j5
  · exact n10240_0_0j6
  · exact n10240_0_0j7
  · exact n10240_0_0j8
  · exact n10240_0_0j9
  · exact n10240_0_0j10
private theorem n10241_0_0j0 : SpanFeatureComponent (atomOwner ⟨10241,by decide⟩) 136 (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) (⟨143592459,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10241_0_0v (by simp) n10241_0_0t0
private theorem n10241_0_0j1 : SpanFeatureComponent (atomOwner ⟨10241,by decide⟩) 136 (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) (⟨143592459,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10241_0_0v (by simp) n10241_0_0t1
private theorem n10241_0_0j2 : SpanFeatureComponent (atomOwner ⟨10241,by decide⟩) 136 (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) (⟨143592459,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10241_0_0v (by simp) n10241_0_0t2
private theorem n10241_0_0j3 : SpanFeatureComponent (atomOwner ⟨10241,by decide⟩) 136 (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) (⟨143592459,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10241_0_0v (by simp) n10241_0_0t3
private theorem n10241_0_0j5 : SpanFeatureComponent (atomOwner ⟨10241,by decide⟩) 136 (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) (⟨143592459,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10241_0_0v (by simp) n10241_0_0t5
private theorem n10241_0_0j6 : SpanFeatureComponent (atomOwner ⟨10241,by decide⟩) 136 (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) (⟨143592459,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10241_0_0v (fun _ => activeSpan136) n10241_0_0t6
private theorem n10241_0_0j7 : SpanFeatureComponent (atomOwner ⟨10241,by decide⟩) 136 (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) (⟨143592459,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10241_0_0v (by simp) n10241_0_0t7
private theorem n10241_0_0j8 : SpanFeatureComponent (atomOwner ⟨10241,by decide⟩) 136 (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) (⟨143592459,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10241_0_0v (by simp) n10241_0_0t8
private theorem n10241_0_0j9 : SpanFeatureComponent (atomOwner ⟨10241,by decide⟩) 136 (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) (⟨143592459,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10241_0_0v (by simp) n10241_0_0t9
private theorem n10241_0_0j4 : SpanFeatureComponent (atomOwner ⟨10241,by decide⟩) 136 (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) (⟨143592459,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10241_valid endpointValue10242_valid endpointPass10241_4
private theorem n10241_0_0j10 : SpanFeatureComponent (atomOwner ⟨10241,by decide⟩) 136 (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) (⟨143592459,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10241_valid endpointValue10242_valid endpointPass10241_10
theorem atomReplay10241 : Numerics.SpanFeatureBounds (atomOwner ⟨10241,by decide⟩) (atomSpan ⟨10241,by decide⟩) (atomLeft ⟨10241,by decide⟩) (atomRight ⟨10241,by decide⟩) := by
  have hs : atomSpan ⟨10241,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10241,by decide⟩ = (⟨31015746667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10241,by decide⟩ = (⟨143592459,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10241_0_0j0
  · exact n10241_0_0j1
  · exact n10241_0_0j2
  · exact n10241_0_0j3
  · exact n10241_0_0j4
  · exact n10241_0_0j5
  · exact n10241_0_0j6
  · exact n10241_0_0j7
  · exact n10241_0_0j8
  · exact n10241_0_0j9
  · exact n10241_0_0j10
private theorem n10242_0_0j0 : SpanFeatureComponent (atomOwner ⟨10242,by decide⟩) 136 (⟨143592459,209715200,by decide,by decide⟩ : ℚ) (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10242_0_0v (by simp) n10242_0_0t0
private theorem n10242_0_0j1 : SpanFeatureComponent (atomOwner ⟨10242,by decide⟩) 136 (⟨143592459,209715200,by decide,by decide⟩ : ℚ) (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10242_0_0v (by simp) n10242_0_0t1
private theorem n10242_0_0j2 : SpanFeatureComponent (atomOwner ⟨10242,by decide⟩) 136 (⟨143592459,209715200,by decide,by decide⟩ : ℚ) (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10242_0_0v (by simp) n10242_0_0t2
private theorem n10242_0_0j3 : SpanFeatureComponent (atomOwner ⟨10242,by decide⟩) 136 (⟨143592459,209715200,by decide,by decide⟩ : ℚ) (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10242_0_0v (by simp) n10242_0_0t3
private theorem n10242_0_0j5 : SpanFeatureComponent (atomOwner ⟨10242,by decide⟩) 136 (⟨143592459,209715200,by decide,by decide⟩ : ℚ) (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10242_0_0v (by simp) n10242_0_0t5
private theorem n10242_0_0j6 : SpanFeatureComponent (atomOwner ⟨10242,by decide⟩) 136 (⟨143592459,209715200,by decide,by decide⟩ : ℚ) (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10242_0_0v (fun _ => activeSpan136) n10242_0_0t6
private theorem n10242_0_0j7 : SpanFeatureComponent (atomOwner ⟨10242,by decide⟩) 136 (⟨143592459,209715200,by decide,by decide⟩ : ℚ) (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10242_0_0v (by simp) n10242_0_0t7
private theorem n10242_0_0j8 : SpanFeatureComponent (atomOwner ⟨10242,by decide⟩) 136 (⟨143592459,209715200,by decide,by decide⟩ : ℚ) (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10242_0_0v (by simp) n10242_0_0t8
private theorem n10242_0_0j9 : SpanFeatureComponent (atomOwner ⟨10242,by decide⟩) 136 (⟨143592459,209715200,by decide,by decide⟩ : ℚ) (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10242_0_0v (by simp) n10242_0_0t9
private theorem n10242_0_0j4 : SpanFeatureComponent (atomOwner ⟨10242,by decide⟩) 136 (⟨143592459,209715200,by decide,by decide⟩ : ℚ) (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10242_valid endpointValue10243_valid endpointPass10242_4
private theorem n10242_0_0j10 : SpanFeatureComponent (atomOwner ⟨10242,by decide⟩) 136 (⟨143592459,209715200,by decide,by decide⟩ : ℚ) (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10242_valid endpointValue10243_valid endpointPass10242_10
theorem atomReplay10242 : Numerics.SpanFeatureBounds (atomOwner ⟨10242,by decide⟩) (atomSpan ⟨10242,by decide⟩) (atomLeft ⟨10242,by decide⟩) (atomRight ⟨10242,by decide⟩) := by
  have hs : atomSpan ⟨10242,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10242,by decide⟩ = (⟨143592459,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10242,by decide⟩ = (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10242_0_0j0
  · exact n10242_0_0j1
  · exact n10242_0_0j2
  · exact n10242_0_0j3
  · exact n10242_0_0j4
  · exact n10242_0_0j5
  · exact n10242_0_0j6
  · exact n10242_0_0j7
  · exact n10242_0_0j8
  · exact n10242_0_0j9
  · exact n10242_0_0j10
private theorem n10243_0_0j0 : SpanFeatureComponent (atomOwner ⟨10243,by decide⟩) 136 (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) (⟨7572367,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10243_0_0v (by simp) n10243_0_0t0
private theorem n10243_0_0j1 : SpanFeatureComponent (atomOwner ⟨10243,by decide⟩) 136 (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) (⟨7572367,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10243_0_0v (by simp) n10243_0_0t1
private theorem n10243_0_0j2 : SpanFeatureComponent (atomOwner ⟨10243,by decide⟩) 136 (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) (⟨7572367,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10243_0_0v (by simp) n10243_0_0t2
private theorem n10243_0_0j3 : SpanFeatureComponent (atomOwner ⟨10243,by decide⟩) 136 (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) (⟨7572367,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10243_0_0v (by simp) n10243_0_0t3
private theorem n10243_0_0j5 : SpanFeatureComponent (atomOwner ⟨10243,by decide⟩) 136 (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) (⟨7572367,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10243_0_0v (by simp) n10243_0_0t5
private theorem n10243_0_0j6 : SpanFeatureComponent (atomOwner ⟨10243,by decide⟩) 136 (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) (⟨7572367,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10243_0_0v (fun _ => activeSpan136) n10243_0_0t6
private theorem n10243_0_0j7 : SpanFeatureComponent (atomOwner ⟨10243,by decide⟩) 136 (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) (⟨7572367,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10243_0_0v (by simp) n10243_0_0t7
private theorem n10243_0_0j8 : SpanFeatureComponent (atomOwner ⟨10243,by decide⟩) 136 (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) (⟨7572367,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10243_0_0v (by simp) n10243_0_0t8
private theorem n10243_0_0j9 : SpanFeatureComponent (atomOwner ⟨10243,by decide⟩) 136 (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) (⟨7572367,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10243_0_0v (by simp) n10243_0_0t9
private theorem n10243_0_0j4 : SpanFeatureComponent (atomOwner ⟨10243,by decide⟩) 136 (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) (⟨7572367,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10243_valid endpointValue10244_valid endpointPass10243_4
private theorem n10243_0_0j10 : SpanFeatureComponent (atomOwner ⟨10243,by decide⟩) 136 (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) (⟨7572367,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10243_valid endpointValue10244_valid endpointPass10243_10
theorem atomReplay10243 : Numerics.SpanFeatureBounds (atomOwner ⟨10243,by decide⟩) (atomSpan ⟨10243,by decide⟩) (atomLeft ⟨10243,by decide⟩) (atomRight ⟨10243,by decide⟩) := by
  have hs : atomSpan ⟨10243,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10243,by decide⟩ = (⟨31016194001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10243,by decide⟩ = (⟨7572367,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10243_0_0j0
  · exact n10243_0_0j1
  · exact n10243_0_0j2
  · exact n10243_0_0j3
  · exact n10243_0_0j4
  · exact n10243_0_0j5
  · exact n10243_0_0j6
  · exact n10243_0_0j7
  · exact n10243_0_0j8
  · exact n10243_0_0j9
  · exact n10243_0_0j10
private theorem n10244_0_0j0 : SpanFeatureComponent (atomOwner ⟨10244,by decide⟩) 136 (⟨7572367,11059200,by decide,by decide⟩ : ℚ) (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10244_0_0v (by simp) n10244_0_0t0
private theorem n10244_0_0j1 : SpanFeatureComponent (atomOwner ⟨10244,by decide⟩) 136 (⟨7572367,11059200,by decide,by decide⟩ : ℚ) (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10244_0_0v (by simp) n10244_0_0t1
private theorem n10244_0_0j2 : SpanFeatureComponent (atomOwner ⟨10244,by decide⟩) 136 (⟨7572367,11059200,by decide,by decide⟩ : ℚ) (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10244_0_0v (by simp) n10244_0_0t2
private theorem n10244_0_0j3 : SpanFeatureComponent (atomOwner ⟨10244,by decide⟩) 136 (⟨7572367,11059200,by decide,by decide⟩ : ℚ) (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10244_0_0v (by simp) n10244_0_0t3
private theorem n10244_0_0j5 : SpanFeatureComponent (atomOwner ⟨10244,by decide⟩) 136 (⟨7572367,11059200,by decide,by decide⟩ : ℚ) (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10244_0_0v (by simp) n10244_0_0t5
private theorem n10244_0_0j6 : SpanFeatureComponent (atomOwner ⟨10244,by decide⟩) 136 (⟨7572367,11059200,by decide,by decide⟩ : ℚ) (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10244_0_0v (fun _ => activeSpan136) n10244_0_0t6
private theorem n10244_0_0j7 : SpanFeatureComponent (atomOwner ⟨10244,by decide⟩) 136 (⟨7572367,11059200,by decide,by decide⟩ : ℚ) (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10244_0_0v (by simp) n10244_0_0t7
private theorem n10244_0_0j8 : SpanFeatureComponent (atomOwner ⟨10244,by decide⟩) 136 (⟨7572367,11059200,by decide,by decide⟩ : ℚ) (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10244_0_0v (by simp) n10244_0_0t8
private theorem n10244_0_0j9 : SpanFeatureComponent (atomOwner ⟨10244,by decide⟩) 136 (⟨7572367,11059200,by decide,by decide⟩ : ℚ) (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10244_0_0v (by simp) n10244_0_0t9
private theorem n10244_0_0j4 : SpanFeatureComponent (atomOwner ⟨10244,by decide⟩) 136 (⟨7572367,11059200,by decide,by decide⟩ : ℚ) (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10244_valid endpointValue10245_valid endpointPass10244_4
private theorem n10244_0_0j10 : SpanFeatureComponent (atomOwner ⟨10244,by decide⟩) 136 (⟨7572367,11059200,by decide,by decide⟩ : ℚ) (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10244_valid endpointValue10245_valid endpointPass10244_10
theorem atomReplay10244 : Numerics.SpanFeatureBounds (atomOwner ⟨10244,by decide⟩) (atomSpan ⟨10244,by decide⟩) (atomLeft ⟨10244,by decide⟩) (atomRight ⟨10244,by decide⟩) := by
  have hs : atomSpan ⟨10244,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10244,by decide⟩ = (⟨7572367,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10244,by decide⟩ = (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10244_0_0j0
  · exact n10244_0_0j1
  · exact n10244_0_0j2
  · exact n10244_0_0j3
  · exact n10244_0_0j4
  · exact n10244_0_0j5
  · exact n10244_0_0j6
  · exact n10244_0_0j7
  · exact n10244_0_0j8
  · exact n10244_0_0j9
  · exact n10244_0_0j10
private theorem n10245_0_0j0 : SpanFeatureComponent (atomOwner ⟨10245,by decide⟩) 136 (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10245_0_0v (by simp) n10245_0_0t0
private theorem n10245_0_0j1 : SpanFeatureComponent (atomOwner ⟨10245,by decide⟩) 136 (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10245_0_0v (by simp) n10245_0_0t1
private theorem n10245_0_0j2 : SpanFeatureComponent (atomOwner ⟨10245,by decide⟩) 136 (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10245_0_0v (by simp) n10245_0_0t2
private theorem n10245_0_0j3 : SpanFeatureComponent (atomOwner ⟨10245,by decide⟩) 136 (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10245_0_0v (by simp) n10245_0_0t3
private theorem n10245_0_0j5 : SpanFeatureComponent (atomOwner ⟨10245,by decide⟩) 136 (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10245_0_0v (by simp) n10245_0_0t5
private theorem n10245_0_0j6 : SpanFeatureComponent (atomOwner ⟨10245,by decide⟩) 136 (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10245_0_0v (fun _ => activeSpan136) n10245_0_0t6
private theorem n10245_0_0j7 : SpanFeatureComponent (atomOwner ⟨10245,by decide⟩) 136 (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10245_0_0v (by simp) n10245_0_0t7
private theorem n10245_0_0j8 : SpanFeatureComponent (atomOwner ⟨10245,by decide⟩) 136 (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10245_0_0v (by simp) n10245_0_0t8
private theorem n10245_0_0j9 : SpanFeatureComponent (atomOwner ⟨10245,by decide⟩) 136 (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10245_0_0v (by simp) n10245_0_0t9
private theorem n10245_0_0j4 : SpanFeatureComponent (atomOwner ⟨10245,by decide⟩) 136 (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10245_valid endpointValue10246_valid endpointPass10245_4
private theorem n10245_0_0j10 : SpanFeatureComponent (atomOwner ⟨10245,by decide⟩) 136 (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10245_valid endpointValue10246_valid endpointPass10245_10
theorem atomReplay10245 : Numerics.SpanFeatureBounds (atomOwner ⟨10245,by decide⟩) (atomSpan ⟨10245,by decide⟩) (atomLeft ⟨10245,by decide⟩) (atomRight ⟨10245,by decide⟩) := by
  have hs : atomSpan ⟨10245,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10245,by decide⟩ = (⟨1148764253,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10245,by decide⟩ = (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10245_0_0j0
  · exact n10245_0_0j1
  · exact n10245_0_0j2
  · exact n10245_0_0j3
  · exact n10245_0_0j4
  · exact n10245_0_0j5
  · exact n10245_0_0j6
  · exact n10245_0_0j7
  · exact n10245_0_0j8
  · exact n10245_0_0j9
  · exact n10245_0_0j10
private theorem n10246_0_0j0 : SpanFeatureComponent (atomOwner ⟨10246,by decide⟩) 136 (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10246_0_0v (by simp) n10246_0_0t0
private theorem n10246_0_0j1 : SpanFeatureComponent (atomOwner ⟨10246,by decide⟩) 136 (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10246_0_0v (by simp) n10246_0_0t1
private theorem n10246_0_0j2 : SpanFeatureComponent (atomOwner ⟨10246,by decide⟩) 136 (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10246_0_0v (by simp) n10246_0_0t2
private theorem n10246_0_0j3 : SpanFeatureComponent (atomOwner ⟨10246,by decide⟩) 136 (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10246_0_0v (by simp) n10246_0_0t3
private theorem n10246_0_0j5 : SpanFeatureComponent (atomOwner ⟨10246,by decide⟩) 136 (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10246_0_0v (by simp) n10246_0_0t5
private theorem n10246_0_0j6 : SpanFeatureComponent (atomOwner ⟨10246,by decide⟩) 136 (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10246_0_0v (fun _ => activeSpan136) n10246_0_0t6
private theorem n10246_0_0j7 : SpanFeatureComponent (atomOwner ⟨10246,by decide⟩) 136 (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10246_0_0v (by simp) n10246_0_0t7
private theorem n10246_0_0j8 : SpanFeatureComponent (atomOwner ⟨10246,by decide⟩) 136 (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10246_0_0v (by simp) n10246_0_0t8
private theorem n10246_0_0j9 : SpanFeatureComponent (atomOwner ⟨10246,by decide⟩) 136 (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10246_0_0v (by simp) n10246_0_0t9
private theorem n10246_0_0j4 : SpanFeatureComponent (atomOwner ⟨10246,by decide⟩) 136 (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10246_valid endpointValue10247_valid endpointPass10246_4
private theorem n10246_0_0j10 : SpanFeatureComponent (atomOwner ⟨10246,by decide⟩) 136 (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10246_valid endpointValue10247_valid endpointPass10246_10
theorem atomReplay10246 : Numerics.SpanFeatureBounds (atomOwner ⟨10246,by decide⟩) (atomSpan ⟨10246,by decide⟩) (atomLeft ⟨10246,by decide⟩) (atomRight ⟨10246,by decide⟩) := by
  have hs : atomSpan ⟨10246,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10246,by decide⟩ = (⟨3877106599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10246,by decide⟩ = (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10246_0_0j0
  · exact n10246_0_0j1
  · exact n10246_0_0j2
  · exact n10246_0_0j3
  · exact n10246_0_0j4
  · exact n10246_0_0j5
  · exact n10246_0_0j6
  · exact n10246_0_0j7
  · exact n10246_0_0j8
  · exact n10246_0_0j9
  · exact n10246_0_0j10
private theorem n10247_0_0j0 : SpanFeatureComponent (atomOwner ⟨10247,by decide⟩) 136 (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) (⟨17949817,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10247_0_0v (by simp) n10247_0_0t0
private theorem n10247_0_0j1 : SpanFeatureComponent (atomOwner ⟨10247,by decide⟩) 136 (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) (⟨17949817,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10247_0_0v (by simp) n10247_0_0t1
private theorem n10247_0_0j2 : SpanFeatureComponent (atomOwner ⟨10247,by decide⟩) 136 (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) (⟨17949817,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10247_0_0v (by simp) n10247_0_0t2
private theorem n10247_0_0j3 : SpanFeatureComponent (atomOwner ⟨10247,by decide⟩) 136 (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) (⟨17949817,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10247_0_0v (by simp) n10247_0_0t3
private theorem n10247_0_0j5 : SpanFeatureComponent (atomOwner ⟨10247,by decide⟩) 136 (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) (⟨17949817,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10247_0_0v (by simp) n10247_0_0t5
private theorem n10247_0_0j6 : SpanFeatureComponent (atomOwner ⟨10247,by decide⟩) 136 (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) (⟨17949817,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10247_0_0v (fun _ => activeSpan136) n10247_0_0t6
private theorem n10247_0_0j7 : SpanFeatureComponent (atomOwner ⟨10247,by decide⟩) 136 (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) (⟨17949817,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10247_0_0v (by simp) n10247_0_0t7
private theorem n10247_0_0j8 : SpanFeatureComponent (atomOwner ⟨10247,by decide⟩) 136 (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) (⟨17949817,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10247_0_0v (by simp) n10247_0_0t8
private theorem n10247_0_0j9 : SpanFeatureComponent (atomOwner ⟨10247,by decide⟩) 136 (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) (⟨17949817,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10247_0_0v (by simp) n10247_0_0t9
private theorem n10247_0_0j4 : SpanFeatureComponent (atomOwner ⟨10247,by decide⟩) 136 (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) (⟨17949817,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10247_valid endpointValue10248_valid endpointPass10247_4
private theorem n10247_0_0j10 : SpanFeatureComponent (atomOwner ⟨10247,by decide⟩) 136 (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) (⟨17949817,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10247_valid endpointValue10248_valid endpointPass10247_10
theorem atomReplay10247 : Numerics.SpanFeatureBounds (atomOwner ⟨10247,by decide⟩) (atomSpan ⟨10247,by decide⟩) (atomLeft ⟨10247,by decide⟩) (atomRight ⟨10247,by decide⟩) := by
  have hs : atomSpan ⟨10247,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10247,by decide⟩ = (⟨31017069109,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10247,by decide⟩ = (⟨17949817,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10247_0_0j0
  · exact n10247_0_0j1
  · exact n10247_0_0j2
  · exact n10247_0_0j3
  · exact n10247_0_0j4
  · exact n10247_0_0j5
  · exact n10247_0_0j6
  · exact n10247_0_0j7
  · exact n10247_0_0j8
  · exact n10247_0_0j9
  · exact n10247_0_0j10
private theorem n10248_0_0j0 : SpanFeatureComponent (atomOwner ⟨10248,by decide⟩) 136 (⟨17949817,26214400,by decide,by decide⟩ : ℚ) (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10248_0_0v (by simp) n10248_0_0t0
private theorem n10248_0_0j1 : SpanFeatureComponent (atomOwner ⟨10248,by decide⟩) 136 (⟨17949817,26214400,by decide,by decide⟩ : ℚ) (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10248_0_0v (by simp) n10248_0_0t1
private theorem n10248_0_0j2 : SpanFeatureComponent (atomOwner ⟨10248,by decide⟩) 136 (⟨17949817,26214400,by decide,by decide⟩ : ℚ) (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10248_0_0v (by simp) n10248_0_0t2
private theorem n10248_0_0j3 : SpanFeatureComponent (atomOwner ⟨10248,by decide⟩) 136 (⟨17949817,26214400,by decide,by decide⟩ : ℚ) (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10248_0_0v (by simp) n10248_0_0t3
private theorem n10248_0_0j5 : SpanFeatureComponent (atomOwner ⟨10248,by decide⟩) 136 (⟨17949817,26214400,by decide,by decide⟩ : ℚ) (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10248_0_0v (by simp) n10248_0_0t5
private theorem n10248_0_0j6 : SpanFeatureComponent (atomOwner ⟨10248,by decide⟩) 136 (⟨17949817,26214400,by decide,by decide⟩ : ℚ) (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10248_0_0v (fun _ => activeSpan136) n10248_0_0t6
private theorem n10248_0_0j7 : SpanFeatureComponent (atomOwner ⟨10248,by decide⟩) 136 (⟨17949817,26214400,by decide,by decide⟩ : ℚ) (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10248_0_0v (by simp) n10248_0_0t7
private theorem n10248_0_0j8 : SpanFeatureComponent (atomOwner ⟨10248,by decide⟩) 136 (⟨17949817,26214400,by decide,by decide⟩ : ℚ) (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10248_0_0v (by simp) n10248_0_0t8
private theorem n10248_0_0j9 : SpanFeatureComponent (atomOwner ⟨10248,by decide⟩) 136 (⟨17949817,26214400,by decide,by decide⟩ : ℚ) (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10248_0_0v (by simp) n10248_0_0t9
private theorem n10248_0_0j4 : SpanFeatureComponent (atomOwner ⟨10248,by decide⟩) 136 (⟨17949817,26214400,by decide,by decide⟩ : ℚ) (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10248_valid endpointValue10249_valid endpointPass10248_4
private theorem n10248_0_0j10 : SpanFeatureComponent (atomOwner ⟨10248,by decide⟩) 136 (⟨17949817,26214400,by decide,by decide⟩ : ℚ) (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10248_valid endpointValue10249_valid endpointPass10248_10
theorem atomReplay10248 : Numerics.SpanFeatureBounds (atomOwner ⟨10248,by decide⟩) (atomSpan ⟨10248,by decide⟩) (atomLeft ⟨10248,by decide⟩) (atomRight ⟨10248,by decide⟩) := by
  have hs : atomSpan ⟨10248,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10248,by decide⟩ = (⟨17949817,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10248,by decide⟩ = (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10248_0_0j0
  · exact n10248_0_0j1
  · exact n10248_0_0j2
  · exact n10248_0_0j3
  · exact n10248_0_0j4
  · exact n10248_0_0j5
  · exact n10248_0_0j6
  · exact n10248_0_0j7
  · exact n10248_0_0j8
  · exact n10248_0_0j9
  · exact n10248_0_0j10
private theorem n10249_0_0j0 : SpanFeatureComponent (atomOwner ⟨10249,by decide⟩) 136 (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10249_0_0v (by simp) n10249_0_0t0
private theorem n10249_0_0j1 : SpanFeatureComponent (atomOwner ⟨10249,by decide⟩) 136 (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10249_0_0v (by simp) n10249_0_0t1
private theorem n10249_0_0j2 : SpanFeatureComponent (atomOwner ⟨10249,by decide⟩) 136 (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10249_0_0v (by simp) n10249_0_0t2
private theorem n10249_0_0j3 : SpanFeatureComponent (atomOwner ⟨10249,by decide⟩) 136 (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10249_0_0v (by simp) n10249_0_0t3
private theorem n10249_0_0j5 : SpanFeatureComponent (atomOwner ⟨10249,by decide⟩) 136 (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10249_0_0v (by simp) n10249_0_0t5
private theorem n10249_0_0j6 : SpanFeatureComponent (atomOwner ⟨10249,by decide⟩) 136 (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10249_0_0v (fun _ => activeSpan136) n10249_0_0t6
private theorem n10249_0_0j7 : SpanFeatureComponent (atomOwner ⟨10249,by decide⟩) 136 (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10249_0_0v (by simp) n10249_0_0t7
private theorem n10249_0_0j8 : SpanFeatureComponent (atomOwner ⟨10249,by decide⟩) 136 (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10249_0_0v (by simp) n10249_0_0t8
private theorem n10249_0_0j9 : SpanFeatureComponent (atomOwner ⟨10249,by decide⟩) 136 (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10249_0_0v (by simp) n10249_0_0t9
private theorem n10249_0_0j4 : SpanFeatureComponent (atomOwner ⟨10249,by decide⟩) 136 (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10249_valid endpointValue10250_valid endpointPass10249_4
private theorem n10249_0_0j10 : SpanFeatureComponent (atomOwner ⟨10249,by decide⟩) 136 (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10249_valid endpointValue10250_valid endpointPass10249_10
theorem atomReplay10249 : Numerics.SpanFeatureBounds (atomOwner ⟨10249,by decide⟩) (atomSpan ⟨10249,by decide⟩) (atomLeft ⟨10249,by decide⟩) (atomRight ⟨10249,by decide⟩) := by
  have hs : atomSpan ⟨10249,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10249,by decide⟩ = (⟨31017496787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10249,by decide⟩ = (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10249_0_0j0
  · exact n10249_0_0j1
  · exact n10249_0_0j2
  · exact n10249_0_0j3
  · exact n10249_0_0j4
  · exact n10249_0_0j5
  · exact n10249_0_0j6
  · exact n10249_0_0j7
  · exact n10249_0_0j8
  · exact n10249_0_0j9
  · exact n10249_0_0j10
private theorem n10250_0_0j0 : SpanFeatureComponent (atomOwner ⟨10250,by decide⟩) 136 (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10250_0_0v (by simp) n10250_0_0t0
private theorem n10250_0_0j1 : SpanFeatureComponent (atomOwner ⟨10250,by decide⟩) 136 (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10250_0_0v (by simp) n10250_0_0t1
private theorem n10250_0_0j2 : SpanFeatureComponent (atomOwner ⟨10250,by decide⟩) 136 (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10250_0_0v (by simp) n10250_0_0t2
private theorem n10250_0_0j3 : SpanFeatureComponent (atomOwner ⟨10250,by decide⟩) 136 (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10250_0_0v (by simp) n10250_0_0t3
private theorem n10250_0_0j5 : SpanFeatureComponent (atomOwner ⟨10250,by decide⟩) 136 (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10250_0_0v (by simp) n10250_0_0t5
private theorem n10250_0_0j6 : SpanFeatureComponent (atomOwner ⟨10250,by decide⟩) 136 (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10250_0_0v (fun _ => activeSpan136) n10250_0_0t6
private theorem n10250_0_0j7 : SpanFeatureComponent (atomOwner ⟨10250,by decide⟩) 136 (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10250_0_0v (by simp) n10250_0_0t7
private theorem n10250_0_0j8 : SpanFeatureComponent (atomOwner ⟨10250,by decide⟩) 136 (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10250_0_0v (by simp) n10250_0_0t8
private theorem n10250_0_0j9 : SpanFeatureComponent (atomOwner ⟨10250,by decide⟩) 136 (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10250_0_0v (by simp) n10250_0_0t9
private theorem n10250_0_0j4 : SpanFeatureComponent (atomOwner ⟨10250,by decide⟩) 136 (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10250_valid endpointValue10251_valid endpointPass10250_4
private theorem n10250_0_0j10 : SpanFeatureComponent (atomOwner ⟨10250,by decide⟩) 136 (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10250_valid endpointValue10251_valid endpointPass10250_10
theorem atomReplay10250 : Numerics.SpanFeatureBounds (atomOwner ⟨10250,by decide⟩) (atomSpan ⟨10250,by decide⟩) (atomLeft ⟨10250,by decide⟩) (atomRight ⟨10250,by decide⟩) := by
  have hs : atomSpan ⟨10250,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10250,by decide⟩ = (⟨3877213517,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10250,by decide⟩ = (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10250_0_0j0
  · exact n10250_0_0j1
  · exact n10250_0_0j2
  · exact n10250_0_0j3
  · exact n10250_0_0j4
  · exact n10250_0_0j5
  · exact n10250_0_0j6
  · exact n10250_0_0j7
  · exact n10250_0_0j8
  · exact n10250_0_0j9
  · exact n10250_0_0j10
private theorem n10251_0_0j0 : SpanFeatureComponent (atomOwner ⟨10251,by decide⟩) 136 (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) (⟨60582277,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10251_0_0v (by simp) n10251_0_0t0
private theorem n10251_0_0j1 : SpanFeatureComponent (atomOwner ⟨10251,by decide⟩) 136 (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) (⟨60582277,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10251_0_0v (by simp) n10251_0_0t1
private theorem n10251_0_0j2 : SpanFeatureComponent (atomOwner ⟨10251,by decide⟩) 136 (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) (⟨60582277,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10251_0_0v (by simp) n10251_0_0t2
private theorem n10251_0_0j3 : SpanFeatureComponent (atomOwner ⟨10251,by decide⟩) 136 (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) (⟨60582277,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10251_0_0v (by simp) n10251_0_0t3
private theorem n10251_0_0j5 : SpanFeatureComponent (atomOwner ⟨10251,by decide⟩) 136 (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) (⟨60582277,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10251_0_0v (by simp) n10251_0_0t5
private theorem n10251_0_0j6 : SpanFeatureComponent (atomOwner ⟨10251,by decide⟩) 136 (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) (⟨60582277,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10251_0_0v (fun _ => activeSpan136) n10251_0_0t6
private theorem n10251_0_0j7 : SpanFeatureComponent (atomOwner ⟨10251,by decide⟩) 136 (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) (⟨60582277,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10251_0_0v (by simp) n10251_0_0t7
private theorem n10251_0_0j8 : SpanFeatureComponent (atomOwner ⟨10251,by decide⟩) 136 (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) (⟨60582277,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10251_0_0v (by simp) n10251_0_0t8
private theorem n10251_0_0j9 : SpanFeatureComponent (atomOwner ⟨10251,by decide⟩) 136 (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) (⟨60582277,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10251_0_0v (by simp) n10251_0_0t9
private theorem n10251_0_0j4 : SpanFeatureComponent (atomOwner ⟨10251,by decide⟩) 136 (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) (⟨60582277,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10251_valid endpointValue10252_valid endpointPass10251_4
private theorem n10251_0_0j10 : SpanFeatureComponent (atomOwner ⟨10251,by decide⟩) 136 (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) (⟨60582277,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10251_valid endpointValue10252_valid endpointPass10251_10
theorem atomReplay10251 : Numerics.SpanFeatureBounds (atomOwner ⟨10251,by decide⟩) (atomSpan ⟨10251,by decide⟩) (atomLeft ⟨10251,by decide⟩) (atomRight ⟨10251,by decide⟩) := by
  have hs : atomSpan ⟨10251,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10251,by decide⟩ = (⟨1148811771,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10251,by decide⟩ = (⟨60582277,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10251_0_0j0
  · exact n10251_0_0j1
  · exact n10251_0_0j2
  · exact n10251_0_0j3
  · exact n10251_0_0j4
  · exact n10251_0_0j5
  · exact n10251_0_0j6
  · exact n10251_0_0j7
  · exact n10251_0_0j8
  · exact n10251_0_0j9
  · exact n10251_0_0j10
private theorem n10252_0_0j0 : SpanFeatureComponent (atomOwner ⟨10252,by decide⟩) 136 (⟨60582277,88473600,by decide,by decide⟩ : ℚ) (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10252_0_0v (by simp) n10252_0_0t0
private theorem n10252_0_0j1 : SpanFeatureComponent (atomOwner ⟨10252,by decide⟩) 136 (⟨60582277,88473600,by decide,by decide⟩ : ℚ) (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10252_0_0v (by simp) n10252_0_0t1
private theorem n10252_0_0j2 : SpanFeatureComponent (atomOwner ⟨10252,by decide⟩) 136 (⟨60582277,88473600,by decide,by decide⟩ : ℚ) (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10252_0_0v (by simp) n10252_0_0t2
private theorem n10252_0_0j3 : SpanFeatureComponent (atomOwner ⟨10252,by decide⟩) 136 (⟨60582277,88473600,by decide,by decide⟩ : ℚ) (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10252_0_0v (by simp) n10252_0_0t3
private theorem n10252_0_0j5 : SpanFeatureComponent (atomOwner ⟨10252,by decide⟩) 136 (⟨60582277,88473600,by decide,by decide⟩ : ℚ) (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10252_0_0v (by simp) n10252_0_0t5
private theorem n10252_0_0j6 : SpanFeatureComponent (atomOwner ⟨10252,by decide⟩) 136 (⟨60582277,88473600,by decide,by decide⟩ : ℚ) (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10252_0_0v (fun _ => activeSpan136) n10252_0_0t6
private theorem n10252_0_0j7 : SpanFeatureComponent (atomOwner ⟨10252,by decide⟩) 136 (⟨60582277,88473600,by decide,by decide⟩ : ℚ) (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10252_0_0v (by simp) n10252_0_0t7
private theorem n10252_0_0j8 : SpanFeatureComponent (atomOwner ⟨10252,by decide⟩) 136 (⟨60582277,88473600,by decide,by decide⟩ : ℚ) (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10252_0_0v (by simp) n10252_0_0t8
private theorem n10252_0_0j9 : SpanFeatureComponent (atomOwner ⟨10252,by decide⟩) 136 (⟨60582277,88473600,by decide,by decide⟩ : ℚ) (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10252_0_0v (by simp) n10252_0_0t9
private theorem n10252_0_0j4 : SpanFeatureComponent (atomOwner ⟨10252,by decide⟩) 136 (⟨60582277,88473600,by decide,by decide⟩ : ℚ) (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10252_valid endpointValue10253_valid endpointPass10252_4
private theorem n10252_0_0j10 : SpanFeatureComponent (atomOwner ⟨10252,by decide⟩) 136 (⟨60582277,88473600,by decide,by decide⟩ : ℚ) (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10252_valid endpointValue10253_valid endpointPass10252_10
theorem atomReplay10252 : Numerics.SpanFeatureBounds (atomOwner ⟨10252,by decide⟩) (atomSpan ⟨10252,by decide⟩) (atomLeft ⟨10252,by decide⟩) (atomRight ⟨10252,by decide⟩) := by
  have hs : atomSpan ⟨10252,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10252,by decide⟩ = (⟨60582277,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10252,by decide⟩ = (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10252_0_0j0
  · exact n10252_0_0j1
  · exact n10252_0_0j2
  · exact n10252_0_0j3
  · exact n10252_0_0j4
  · exact n10252_0_0j5
  · exact n10252_0_0j6
  · exact n10252_0_0j7
  · exact n10252_0_0j8
  · exact n10252_0_0j9
  · exact n10252_0_0j10
private theorem n10253_0_0j0 : SpanFeatureComponent (atomOwner ⟨10253,by decide⟩) 136 (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) (⟨143604337,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10253_0_0v (by simp) n10253_0_0t0
private theorem n10253_0_0j1 : SpanFeatureComponent (atomOwner ⟨10253,by decide⟩) 136 (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) (⟨143604337,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10253_0_0v (by simp) n10253_0_0t1
private theorem n10253_0_0j2 : SpanFeatureComponent (atomOwner ⟨10253,by decide⟩) 136 (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) (⟨143604337,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10253_0_0v (by simp) n10253_0_0t2
private theorem n10253_0_0j3 : SpanFeatureComponent (atomOwner ⟨10253,by decide⟩) 136 (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) (⟨143604337,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10253_0_0v (by simp) n10253_0_0t3
private theorem n10253_0_0j5 : SpanFeatureComponent (atomOwner ⟨10253,by decide⟩) 136 (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) (⟨143604337,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10253_0_0v (by simp) n10253_0_0t5
private theorem n10253_0_0j6 : SpanFeatureComponent (atomOwner ⟨10253,by decide⟩) 136 (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) (⟨143604337,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10253_0_0v (fun _ => activeSpan136) n10253_0_0t6
private theorem n10253_0_0j7 : SpanFeatureComponent (atomOwner ⟨10253,by decide⟩) 136 (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) (⟨143604337,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10253_0_0v (by simp) n10253_0_0t7
private theorem n10253_0_0j8 : SpanFeatureComponent (atomOwner ⟨10253,by decide⟩) 136 (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) (⟨143604337,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10253_0_0v (by simp) n10253_0_0t8
private theorem n10253_0_0j9 : SpanFeatureComponent (atomOwner ⟨10253,by decide⟩) 136 (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) (⟨143604337,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10253_0_0v (by simp) n10253_0_0t9
private theorem n10253_0_0j4 : SpanFeatureComponent (atomOwner ⟨10253,by decide⟩) 136 (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) (⟨143604337,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10253_valid endpointValue10254_valid endpointPass10253_4
private theorem n10253_0_0j10 : SpanFeatureComponent (atomOwner ⟨10253,by decide⟩) 136 (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) (⟨143604337,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10253_valid endpointValue10254_valid endpointPass10253_10
theorem atomReplay10253 : Numerics.SpanFeatureBounds (atomOwner ⟨10253,by decide⟩) (atomSpan ⟨10253,by decide⟩) (atomLeft ⟨10253,by decide⟩) (atomRight ⟨10253,by decide⟩) := by
  have hs : atomSpan ⟨10253,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10253,by decide⟩ = (⟨31018332151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10253,by decide⟩ = (⟨143604337,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10253_0_0j0
  · exact n10253_0_0j1
  · exact n10253_0_0j2
  · exact n10253_0_0j3
  · exact n10253_0_0j4
  · exact n10253_0_0j5
  · exact n10253_0_0j6
  · exact n10253_0_0j7
  · exact n10253_0_0j8
  · exact n10253_0_0j9
  · exact n10253_0_0j10
private theorem n10254_0_0j0 : SpanFeatureComponent (atomOwner ⟨10254,by decide⟩) 136 (⟨143604337,209715200,by decide,by decide⟩ : ℚ) (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10254_0_0v (by simp) n10254_0_0t0
private theorem n10254_0_0j1 : SpanFeatureComponent (atomOwner ⟨10254,by decide⟩) 136 (⟨143604337,209715200,by decide,by decide⟩ : ℚ) (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10254_0_0v (by simp) n10254_0_0t1
private theorem n10254_0_0j2 : SpanFeatureComponent (atomOwner ⟨10254,by decide⟩) 136 (⟨143604337,209715200,by decide,by decide⟩ : ℚ) (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10254_0_0v (by simp) n10254_0_0t2
private theorem n10254_0_0j3 : SpanFeatureComponent (atomOwner ⟨10254,by decide⟩) 136 (⟨143604337,209715200,by decide,by decide⟩ : ℚ) (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10254_0_0v (by simp) n10254_0_0t3
private theorem n10254_0_0j5 : SpanFeatureComponent (atomOwner ⟨10254,by decide⟩) 136 (⟨143604337,209715200,by decide,by decide⟩ : ℚ) (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10254_0_0v (by simp) n10254_0_0t5
private theorem n10254_0_0j6 : SpanFeatureComponent (atomOwner ⟨10254,by decide⟩) 136 (⟨143604337,209715200,by decide,by decide⟩ : ℚ) (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10254_0_0v (fun _ => activeSpan136) n10254_0_0t6
private theorem n10254_0_0j7 : SpanFeatureComponent (atomOwner ⟨10254,by decide⟩) 136 (⟨143604337,209715200,by decide,by decide⟩ : ℚ) (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10254_0_0v (by simp) n10254_0_0t7
private theorem n10254_0_0j8 : SpanFeatureComponent (atomOwner ⟨10254,by decide⟩) 136 (⟨143604337,209715200,by decide,by decide⟩ : ℚ) (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10254_0_0v (by simp) n10254_0_0t8
private theorem n10254_0_0j9 : SpanFeatureComponent (atomOwner ⟨10254,by decide⟩) 136 (⟨143604337,209715200,by decide,by decide⟩ : ℚ) (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10254_0_0v (by simp) n10254_0_0t9
private theorem n10254_0_0j4 : SpanFeatureComponent (atomOwner ⟨10254,by decide⟩) 136 (⟨143604337,209715200,by decide,by decide⟩ : ℚ) (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10254_valid endpointValue10255_valid endpointPass10254_4
private theorem n10254_0_0j10 : SpanFeatureComponent (atomOwner ⟨10254,by decide⟩) 136 (⟨143604337,209715200,by decide,by decide⟩ : ℚ) (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10254_valid endpointValue10255_valid endpointPass10254_10
theorem atomReplay10254 : Numerics.SpanFeatureBounds (atomOwner ⟨10254,by decide⟩) (atomSpan ⟨10254,by decide⟩) (atomLeft ⟨10254,by decide⟩) (atomRight ⟨10254,by decide⟩) := by
  have hs : atomSpan ⟨10254,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10254,by decide⟩ = (⟨143604337,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10254,by decide⟩ = (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10254_0_0j0
  · exact n10254_0_0j1
  · exact n10254_0_0j2
  · exact n10254_0_0j3
  · exact n10254_0_0j4
  · exact n10254_0_0j5
  · exact n10254_0_0j6
  · exact n10254_0_0j7
  · exact n10254_0_0j8
  · exact n10254_0_0j9
  · exact n10254_0_0j10
private theorem n10255_0_0j0 : SpanFeatureComponent (atomOwner ⟨10255,by decide⟩) 136 (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) (⟨484670953,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10255_0_0v (by simp) n10255_0_0t0
private theorem n10255_0_0j1 : SpanFeatureComponent (atomOwner ⟨10255,by decide⟩) 136 (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) (⟨484670953,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10255_0_0v (by simp) n10255_0_0t1
private theorem n10255_0_0j2 : SpanFeatureComponent (atomOwner ⟨10255,by decide⟩) 136 (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) (⟨484670953,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10255_0_0v (by simp) n10255_0_0t2
private theorem n10255_0_0j3 : SpanFeatureComponent (atomOwner ⟨10255,by decide⟩) 136 (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) (⟨484670953,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10255_0_0v (by simp) n10255_0_0t3
private theorem n10255_0_0j5 : SpanFeatureComponent (atomOwner ⟨10255,by decide⟩) 136 (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) (⟨484670953,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10255_0_0v (by simp) n10255_0_0t5
private theorem n10255_0_0j6 : SpanFeatureComponent (atomOwner ⟨10255,by decide⟩) 136 (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) (⟨484670953,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10255_0_0v (fun _ => activeSpan136) n10255_0_0t6
private theorem n10255_0_0j7 : SpanFeatureComponent (atomOwner ⟨10255,by decide⟩) 136 (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) (⟨484670953,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10255_0_0v (by simp) n10255_0_0t7
private theorem n10255_0_0j8 : SpanFeatureComponent (atomOwner ⟨10255,by decide⟩) 136 (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) (⟨484670953,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10255_0_0v (by simp) n10255_0_0t8
private theorem n10255_0_0j9 : SpanFeatureComponent (atomOwner ⟨10255,by decide⟩) 136 (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) (⟨484670953,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10255_0_0v (by simp) n10255_0_0t9
private theorem n10255_0_0j4 : SpanFeatureComponent (atomOwner ⟨10255,by decide⟩) 136 (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) (⟨484670953,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10255_valid endpointValue10256_valid endpointPass10255_4
private theorem n10255_0_0j10 : SpanFeatureComponent (atomOwner ⟨10255,by decide⟩) 136 (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) (⟨484670953,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10255_valid endpointValue10256_valid endpointPass10255_10
theorem atomReplay10255 : Numerics.SpanFeatureBounds (atomOwner ⟨10255,by decide⟩) (atomSpan ⟨10255,by decide⟩) (atomLeft ⟨10255,by decide⟩) (atomRight ⟨10255,by decide⟩) := by
  have hs : atomSpan ⟨10255,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10255,by decide⟩ = (⟨31018739741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10255,by decide⟩ = (⟨484670953,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10255_0_0j0
  · exact n10255_0_0j1
  · exact n10255_0_0j2
  · exact n10255_0_0j3
  · exact n10255_0_0j4
  · exact n10255_0_0j5
  · exact n10255_0_0j6
  · exact n10255_0_0j7
  · exact n10255_0_0j8
  · exact n10255_0_0j9
  · exact n10255_0_0j10
private theorem n10256_0_0j0 : SpanFeatureComponent (atomOwner ⟨10256,by decide⟩) 136 (⟨484670953,707788800,by decide,by decide⟩ : ℚ) (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10256_0_0v (by simp) n10256_0_0t0
private theorem n10256_0_0j1 : SpanFeatureComponent (atomOwner ⟨10256,by decide⟩) 136 (⟨484670953,707788800,by decide,by decide⟩ : ℚ) (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10256_0_0v (by simp) n10256_0_0t1
private theorem n10256_0_0j2 : SpanFeatureComponent (atomOwner ⟨10256,by decide⟩) 136 (⟨484670953,707788800,by decide,by decide⟩ : ℚ) (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10256_0_0v (by simp) n10256_0_0t2
private theorem n10256_0_0j3 : SpanFeatureComponent (atomOwner ⟨10256,by decide⟩) 136 (⟨484670953,707788800,by decide,by decide⟩ : ℚ) (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10256_0_0v (by simp) n10256_0_0t3
private theorem n10256_0_0j5 : SpanFeatureComponent (atomOwner ⟨10256,by decide⟩) 136 (⟨484670953,707788800,by decide,by decide⟩ : ℚ) (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10256_0_0v (by simp) n10256_0_0t5
private theorem n10256_0_0j6 : SpanFeatureComponent (atomOwner ⟨10256,by decide⟩) 136 (⟨484670953,707788800,by decide,by decide⟩ : ℚ) (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10256_0_0v (fun _ => activeSpan136) n10256_0_0t6
private theorem n10256_0_0j7 : SpanFeatureComponent (atomOwner ⟨10256,by decide⟩) 136 (⟨484670953,707788800,by decide,by decide⟩ : ℚ) (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10256_0_0v (by simp) n10256_0_0t7
private theorem n10256_0_0j8 : SpanFeatureComponent (atomOwner ⟨10256,by decide⟩) 136 (⟨484670953,707788800,by decide,by decide⟩ : ℚ) (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10256_0_0v (by simp) n10256_0_0t8
private theorem n10256_0_0j9 : SpanFeatureComponent (atomOwner ⟨10256,by decide⟩) 136 (⟨484670953,707788800,by decide,by decide⟩ : ℚ) (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10256_0_0v (by simp) n10256_0_0t9
private theorem n10256_0_0j4 : SpanFeatureComponent (atomOwner ⟨10256,by decide⟩) 136 (⟨484670953,707788800,by decide,by decide⟩ : ℚ) (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10256_valid endpointValue10257_valid endpointPass10256_4
private theorem n10256_0_0j10 : SpanFeatureComponent (atomOwner ⟨10256,by decide⟩) 136 (⟨484670953,707788800,by decide,by decide⟩ : ℚ) (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10256_valid endpointValue10257_valid endpointPass10256_10
theorem atomReplay10256 : Numerics.SpanFeatureBounds (atomOwner ⟨10256,by decide⟩) (atomSpan ⟨10256,by decide⟩) (atomLeft ⟨10256,by decide⟩) (atomRight ⟨10256,by decide⟩) := by
  have hs : atomSpan ⟨10256,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10256,by decide⟩ = (⟨484670953,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10256,by decide⟩ = (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10256_0_0j0
  · exact n10256_0_0j1
  · exact n10256_0_0j2
  · exact n10256_0_0j3
  · exact n10256_0_0j4
  · exact n10256_0_0j5
  · exact n10256_0_0j6
  · exact n10256_0_0j7
  · exact n10256_0_0j8
  · exact n10256_0_0j9
  · exact n10256_0_0j10
private theorem n10257_0_0j0 : SpanFeatureComponent (atomOwner ⟨10257,by decide⟩) 136 (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10257_0_0v (by simp) n10257_0_0t0
private theorem n10257_0_0j1 : SpanFeatureComponent (atomOwner ⟨10257,by decide⟩) 136 (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10257_0_0v (by simp) n10257_0_0t1
private theorem n10257_0_0j2 : SpanFeatureComponent (atomOwner ⟨10257,by decide⟩) 136 (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10257_0_0v (by simp) n10257_0_0t2
private theorem n10257_0_0j3 : SpanFeatureComponent (atomOwner ⟨10257,by decide⟩) 136 (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10257_0_0v (by simp) n10257_0_0t3
private theorem n10257_0_0j5 : SpanFeatureComponent (atomOwner ⟨10257,by decide⟩) 136 (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10257_0_0v (by simp) n10257_0_0t5
private theorem n10257_0_0j6 : SpanFeatureComponent (atomOwner ⟨10257,by decide⟩) 136 (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10257_0_0v (fun _ => activeSpan136) n10257_0_0t6
private theorem n10257_0_0j7 : SpanFeatureComponent (atomOwner ⟨10257,by decide⟩) 136 (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10257_0_0v (by simp) n10257_0_0t7
private theorem n10257_0_0j8 : SpanFeatureComponent (atomOwner ⟨10257,by decide⟩) 136 (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10257_0_0v (by simp) n10257_0_0t8
private theorem n10257_0_0j9 : SpanFeatureComponent (atomOwner ⟨10257,by decide⟩) 136 (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10257_0_0v (by simp) n10257_0_0t9
private theorem n10257_0_0j4 : SpanFeatureComponent (atomOwner ⟨10257,by decide⟩) 136 (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10257_valid endpointValue10258_valid endpointPass10257_4
private theorem n10257_0_0j10 : SpanFeatureComponent (atomOwner ⟨10257,by decide⟩) 136 (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10257_valid endpointValue10258_valid endpointPass10257_10
theorem atomReplay10257 : Numerics.SpanFeatureBounds (atomOwner ⟨10257,by decide⟩) (atomSpan ⟨10257,by decide⟩) (atomLeft ⟨10257,by decide⟩) (atomRight ⟨10257,by decide⟩) := by
  have hs : atomSpan ⟨10257,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10257,by decide⟩ = (⟨1148857057,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10257,by decide⟩ = (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10257_0_0j0
  · exact n10257_0_0j1
  · exact n10257_0_0j2
  · exact n10257_0_0j3
  · exact n10257_0_0j4
  · exact n10257_0_0j5
  · exact n10257_0_0j6
  · exact n10257_0_0j7
  · exact n10257_0_0j8
  · exact n10257_0_0j9
  · exact n10257_0_0j10
private theorem n10258_0_0j0 : SpanFeatureComponent (atomOwner ⟨10258,by decide⟩) 136 (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10258_0_0v (by simp) n10258_0_0t0
private theorem n10258_0_0j1 : SpanFeatureComponent (atomOwner ⟨10258,by decide⟩) 136 (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10258_0_0v (by simp) n10258_0_0t1
private theorem n10258_0_0j2 : SpanFeatureComponent (atomOwner ⟨10258,by decide⟩) 136 (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10258_0_0v (by simp) n10258_0_0t2
private theorem n10258_0_0j3 : SpanFeatureComponent (atomOwner ⟨10258,by decide⟩) 136 (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10258_0_0v (by simp) n10258_0_0t3
private theorem n10258_0_0j5 : SpanFeatureComponent (atomOwner ⟨10258,by decide⟩) 136 (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10258_0_0v (by simp) n10258_0_0t5
private theorem n10258_0_0j6 : SpanFeatureComponent (atomOwner ⟨10258,by decide⟩) 136 (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10258_0_0v (fun _ => activeSpan136) n10258_0_0t6
private theorem n10258_0_0j7 : SpanFeatureComponent (atomOwner ⟨10258,by decide⟩) 136 (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10258_0_0v (by simp) n10258_0_0t7
private theorem n10258_0_0j8 : SpanFeatureComponent (atomOwner ⟨10258,by decide⟩) 136 (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10258_0_0v (by simp) n10258_0_0t8
private theorem n10258_0_0j9 : SpanFeatureComponent (atomOwner ⟨10258,by decide⟩) 136 (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10258_0_0v (by simp) n10258_0_0t9
private theorem n10258_0_0j4 : SpanFeatureComponent (atomOwner ⟨10258,by decide⟩) 136 (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10258_valid endpointValue10259_valid endpointPass10258_4
private theorem n10258_0_0j10 : SpanFeatureComponent (atomOwner ⟨10258,by decide⟩) 136 (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10258_valid endpointValue10259_valid endpointPass10258_10
theorem atomReplay10258 : Numerics.SpanFeatureBounds (atomOwner ⟨10258,by decide⟩) (atomSpan ⟨10258,by decide⟩) (atomLeft ⟨10258,by decide⟩) (atomRight ⟨10258,by decide⟩) := by
  have hs : atomSpan ⟨10258,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10258,by decide⟩ = (⟨3877417297,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10258,by decide⟩ = (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10258_0_0j0
  · exact n10258_0_0j1
  · exact n10258_0_0j2
  · exact n10258_0_0j3
  · exact n10258_0_0j4
  · exact n10258_0_0j5
  · exact n10258_0_0j6
  · exact n10258_0_0j7
  · exact n10258_0_0j8
  · exact n10258_0_0j9
  · exact n10258_0_0j10
private theorem n10259_0_0j0 : SpanFeatureComponent (atomOwner ⟨10259,by decide⟩) 136 (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) (⟨35061,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10259_0_0v (by simp) n10259_0_0t0
private theorem n10259_0_0j1 : SpanFeatureComponent (atomOwner ⟨10259,by decide⟩) 136 (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) (⟨35061,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10259_0_0v (by simp) n10259_0_0t1
private theorem n10259_0_0j2 : SpanFeatureComponent (atomOwner ⟨10259,by decide⟩) 136 (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) (⟨35061,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10259_0_0v (by simp) n10259_0_0t2
private theorem n10259_0_0j3 : SpanFeatureComponent (atomOwner ⟨10259,by decide⟩) 136 (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) (⟨35061,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10259_0_0v (by simp) n10259_0_0t3
private theorem n10259_0_0j5 : SpanFeatureComponent (atomOwner ⟨10259,by decide⟩) 136 (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) (⟨35061,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10259_0_0v (by simp) n10259_0_0t5
private theorem n10259_0_0j6 : SpanFeatureComponent (atomOwner ⟨10259,by decide⟩) 136 (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) (⟨35061,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10259_0_0v (fun _ => activeSpan136) n10259_0_0t6
private theorem n10259_0_0j7 : SpanFeatureComponent (atomOwner ⟨10259,by decide⟩) 136 (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) (⟨35061,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10259_0_0v (by simp) n10259_0_0t7
private theorem n10259_0_0j8 : SpanFeatureComponent (atomOwner ⟨10259,by decide⟩) 136 (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) (⟨35061,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10259_0_0v (by simp) n10259_0_0t8
private theorem n10259_0_0j9 : SpanFeatureComponent (atomOwner ⟨10259,by decide⟩) 136 (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) (⟨35061,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10259_0_0v (by simp) n10259_0_0t9
private theorem n10259_0_0j4 : SpanFeatureComponent (atomOwner ⟨10259,by decide⟩) 136 (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) (⟨35061,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10259_valid endpointValue10260_valid endpointPass10259_4
private theorem n10259_0_0j10 : SpanFeatureComponent (atomOwner ⟨10259,by decide⟩) 136 (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) (⟨35061,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10259_valid endpointValue10260_valid endpointPass10259_10
theorem atomReplay10259 : Numerics.SpanFeatureBounds (atomOwner ⟨10259,by decide⟩) (atomSpan ⟨10259,by decide⟩) (atomLeft ⟨10259,by decide⟩) (atomRight ⟨10259,by decide⟩) := by
  have hs : atomSpan ⟨10259,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10259,by decide⟩ = (⟨31019534497,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10259,by decide⟩ = (⟨35061,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10259_0_0j0
  · exact n10259_0_0j1
  · exact n10259_0_0j2
  · exact n10259_0_0j3
  · exact n10259_0_0j4
  · exact n10259_0_0j5
  · exact n10259_0_0j6
  · exact n10259_0_0j7
  · exact n10259_0_0j8
  · exact n10259_0_0j9
  · exact n10259_0_0j10
private theorem n10260_0_0j0 : SpanFeatureComponent (atomOwner ⟨10260,by decide⟩) 136 (⟨35061,51200,by decide,by decide⟩ : ℚ) (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10260_0_0v (by simp) n10260_0_0t0
private theorem n10260_0_0j1 : SpanFeatureComponent (atomOwner ⟨10260,by decide⟩) 136 (⟨35061,51200,by decide,by decide⟩ : ℚ) (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10260_0_0v (by simp) n10260_0_0t1
private theorem n10260_0_0j2 : SpanFeatureComponent (atomOwner ⟨10260,by decide⟩) 136 (⟨35061,51200,by decide,by decide⟩ : ℚ) (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10260_0_0v (by simp) n10260_0_0t2
private theorem n10260_0_0j3 : SpanFeatureComponent (atomOwner ⟨10260,by decide⟩) 136 (⟨35061,51200,by decide,by decide⟩ : ℚ) (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10260_0_0v (by simp) n10260_0_0t3
private theorem n10260_0_0j5 : SpanFeatureComponent (atomOwner ⟨10260,by decide⟩) 136 (⟨35061,51200,by decide,by decide⟩ : ℚ) (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10260_0_0v (by simp) n10260_0_0t5
private theorem n10260_0_0j6 : SpanFeatureComponent (atomOwner ⟨10260,by decide⟩) 136 (⟨35061,51200,by decide,by decide⟩ : ℚ) (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10260_0_0v (fun _ => activeSpan136) n10260_0_0t6
private theorem n10260_0_0j7 : SpanFeatureComponent (atomOwner ⟨10260,by decide⟩) 136 (⟨35061,51200,by decide,by decide⟩ : ℚ) (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10260_0_0v (by simp) n10260_0_0t7
private theorem n10260_0_0j8 : SpanFeatureComponent (atomOwner ⟨10260,by decide⟩) 136 (⟨35061,51200,by decide,by decide⟩ : ℚ) (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10260_0_0v (by simp) n10260_0_0t8
private theorem n10260_0_0j9 : SpanFeatureComponent (atomOwner ⟨10260,by decide⟩) 136 (⟨35061,51200,by decide,by decide⟩ : ℚ) (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10260_0_0v (by simp) n10260_0_0t9
private theorem n10260_0_0j4 : SpanFeatureComponent (atomOwner ⟨10260,by decide⟩) 136 (⟨35061,51200,by decide,by decide⟩ : ℚ) (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10260_valid endpointValue10261_valid endpointPass10260_4
private theorem n10260_0_0j10 : SpanFeatureComponent (atomOwner ⟨10260,by decide⟩) 136 (⟨35061,51200,by decide,by decide⟩ : ℚ) (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10260_valid endpointValue10261_valid endpointPass10260_10
theorem atomReplay10260 : Numerics.SpanFeatureBounds (atomOwner ⟨10260,by decide⟩) (atomSpan ⟨10260,by decide⟩) (atomLeft ⟨10260,by decide⟩) (atomRight ⟨10260,by decide⟩) := by
  have hs : atomSpan ⟨10260,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10260,by decide⟩ = (⟨35061,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10260,by decide⟩ = (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10260_0_0j0
  · exact n10260_0_0j1
  · exact n10260_0_0j2
  · exact n10260_0_0j3
  · exact n10260_0_0j4
  · exact n10260_0_0j5
  · exact n10260_0_0j6
  · exact n10260_0_0j7
  · exact n10260_0_0j8
  · exact n10260_0_0j9
  · exact n10260_0_0j10
private theorem n10261_0_0j0 : SpanFeatureComponent (atomOwner ⟨10261,by decide⟩) 136 (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10261_0_0v (by simp) n10261_0_0t0
private theorem n10261_0_0j1 : SpanFeatureComponent (atomOwner ⟨10261,by decide⟩) 136 (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10261_0_0v (by simp) n10261_0_0t1
private theorem n10261_0_0j2 : SpanFeatureComponent (atomOwner ⟨10261,by decide⟩) 136 (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10261_0_0v (by simp) n10261_0_0t2
private theorem n10261_0_0j3 : SpanFeatureComponent (atomOwner ⟨10261,by decide⟩) 136 (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10261_0_0v (by simp) n10261_0_0t3
private theorem n10261_0_0j5 : SpanFeatureComponent (atomOwner ⟨10261,by decide⟩) 136 (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10261_0_0v (by simp) n10261_0_0t5
private theorem n10261_0_0j6 : SpanFeatureComponent (atomOwner ⟨10261,by decide⟩) 136 (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10261_0_0v (fun _ => activeSpan136) n10261_0_0t6
private theorem n10261_0_0j7 : SpanFeatureComponent (atomOwner ⟨10261,by decide⟩) 136 (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10261_0_0v (by simp) n10261_0_0t7
private theorem n10261_0_0j8 : SpanFeatureComponent (atomOwner ⟨10261,by decide⟩) 136 (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10261_0_0v (by simp) n10261_0_0t8
private theorem n10261_0_0j9 : SpanFeatureComponent (atomOwner ⟨10261,by decide⟩) 136 (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10261_0_0v (by simp) n10261_0_0t9
private theorem n10261_0_0j4 : SpanFeatureComponent (atomOwner ⟨10261,by decide⟩) 136 (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10261_valid endpointValue10262_valid endpointPass10261_4
private theorem n10261_0_0j10 : SpanFeatureComponent (atomOwner ⟨10261,by decide⟩) 136 (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10261_valid endpointValue10262_valid endpointPass10261_10
theorem atomReplay10261 : Numerics.SpanFeatureBounds (atomOwner ⟨10261,by decide⟩) (atomSpan ⟨10261,by decide⟩) (atomLeft ⟨10261,by decide⟩) (atomRight ⟨10261,by decide⟩) := by
  have hs : atomSpan ⟨10261,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10261,by decide⟩ = (⟨31019921567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10261,by decide⟩ = (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10261_0_0j0
  · exact n10261_0_0j1
  · exact n10261_0_0j2
  · exact n10261_0_0j3
  · exact n10261_0_0j4
  · exact n10261_0_0j5
  · exact n10261_0_0j6
  · exact n10261_0_0j7
  · exact n10261_0_0j8
  · exact n10261_0_0j9
  · exact n10261_0_0j10
private theorem n10262_0_0j0 : SpanFeatureComponent (atomOwner ⟨10262,by decide⟩) 136 (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10262_0_0v (by simp) n10262_0_0t0
private theorem n10262_0_0j1 : SpanFeatureComponent (atomOwner ⟨10262,by decide⟩) 136 (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10262_0_0v (by simp) n10262_0_0t1
private theorem n10262_0_0j2 : SpanFeatureComponent (atomOwner ⟨10262,by decide⟩) 136 (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10262_0_0v (by simp) n10262_0_0t2
private theorem n10262_0_0j3 : SpanFeatureComponent (atomOwner ⟨10262,by decide⟩) 136 (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10262_0_0v (by simp) n10262_0_0t3
private theorem n10262_0_0j5 : SpanFeatureComponent (atomOwner ⟨10262,by decide⟩) 136 (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10262_0_0v (by simp) n10262_0_0t5
private theorem n10262_0_0j6 : SpanFeatureComponent (atomOwner ⟨10262,by decide⟩) 136 (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10262_0_0v (fun _ => activeSpan136) n10262_0_0t6
private theorem n10262_0_0j7 : SpanFeatureComponent (atomOwner ⟨10262,by decide⟩) 136 (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10262_0_0v (by simp) n10262_0_0t7
private theorem n10262_0_0j8 : SpanFeatureComponent (atomOwner ⟨10262,by decide⟩) 136 (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10262_0_0v (by simp) n10262_0_0t8
private theorem n10262_0_0j9 : SpanFeatureComponent (atomOwner ⟨10262,by decide⟩) 136 (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10262_0_0v (by simp) n10262_0_0t9
private theorem n10262_0_0j4 : SpanFeatureComponent (atomOwner ⟨10262,by decide⟩) 136 (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10262_valid endpointValue10263_valid endpointPass10262_4
private theorem n10262_0_0j10 : SpanFeatureComponent (atomOwner ⟨10262,by decide⟩) 136 (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10262_valid endpointValue10263_valid endpointPass10262_10
theorem atomReplay10262 : Numerics.SpanFeatureBounds (atomOwner ⟨10262,by decide⟩) (atomSpan ⟨10262,by decide⟩) (atomLeft ⟨10262,by decide⟩) (atomRight ⟨10262,by decide⟩) := by
  have hs : atomSpan ⟨10262,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10262,by decide⟩ = (⟨3877514063,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10262,by decide⟩ = (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10262_0_0j0
  · exact n10262_0_0j1
  · exact n10262_0_0j2
  · exact n10262_0_0j3
  · exact n10262_0_0j4
  · exact n10262_0_0j5
  · exact n10262_0_0j6
  · exact n10262_0_0j7
  · exact n10262_0_0j8
  · exact n10262_0_0j9
  · exact n10262_0_0j10
private theorem n10263_0_0j0 : SpanFeatureComponent (atomOwner ⟨10263,by decide⟩) 136 (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) (⟨484695143,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10263_0_0v (by simp) n10263_0_0t0
private theorem n10263_0_0j1 : SpanFeatureComponent (atomOwner ⟨10263,by decide⟩) 136 (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) (⟨484695143,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10263_0_0v (by simp) n10263_0_0t1
private theorem n10263_0_0j2 : SpanFeatureComponent (atomOwner ⟨10263,by decide⟩) 136 (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) (⟨484695143,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10263_0_0v (by simp) n10263_0_0t2
private theorem n10263_0_0j3 : SpanFeatureComponent (atomOwner ⟨10263,by decide⟩) 136 (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) (⟨484695143,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10263_0_0v (by simp) n10263_0_0t3
private theorem n10263_0_0j5 : SpanFeatureComponent (atomOwner ⟨10263,by decide⟩) 136 (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) (⟨484695143,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10263_0_0v (by simp) n10263_0_0t5
private theorem n10263_0_0j6 : SpanFeatureComponent (atomOwner ⟨10263,by decide⟩) 136 (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) (⟨484695143,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10263_0_0v (fun _ => activeSpan136) n10263_0_0t6
private theorem n10263_0_0j7 : SpanFeatureComponent (atomOwner ⟨10263,by decide⟩) 136 (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) (⟨484695143,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10263_0_0v (by simp) n10263_0_0t7
private theorem n10263_0_0j8 : SpanFeatureComponent (atomOwner ⟨10263,by decide⟩) 136 (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) (⟨484695143,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10263_0_0v (by simp) n10263_0_0t8
private theorem n10263_0_0j9 : SpanFeatureComponent (atomOwner ⟨10263,by decide⟩) 136 (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) (⟨484695143,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10263_0_0v (by simp) n10263_0_0t9
private theorem n10263_0_0j4 : SpanFeatureComponent (atomOwner ⟨10263,by decide⟩) 136 (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) (⟨484695143,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10263_valid endpointValue10264_valid endpointPass10263_4
private theorem n10263_0_0j10 : SpanFeatureComponent (atomOwner ⟨10263,by decide⟩) 136 (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) (⟨484695143,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10263_valid endpointValue10264_valid endpointPass10263_10
theorem atomReplay10263 : Numerics.SpanFeatureBounds (atomOwner ⟨10263,by decide⟩) (atomSpan ⟨10263,by decide⟩) (atomLeft ⟨10263,by decide⟩) (atomRight ⟨10263,by decide⟩) := by
  have hs : atomSpan ⟨10263,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10263,by decide⟩ = (⟨1148900063,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10263,by decide⟩ = (⟨484695143,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10263_0_0j0
  · exact n10263_0_0j1
  · exact n10263_0_0j2
  · exact n10263_0_0j3
  · exact n10263_0_0j4
  · exact n10263_0_0j5
  · exact n10263_0_0j6
  · exact n10263_0_0j7
  · exact n10263_0_0j8
  · exact n10263_0_0j9
  · exact n10263_0_0j10
private theorem n10264_0_0j0 : SpanFeatureComponent (atomOwner ⟨10264,by decide⟩) 136 (⟨484695143,707788800,by decide,by decide⟩ : ℚ) (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10264_0_0v (by simp) n10264_0_0t0
private theorem n10264_0_0j1 : SpanFeatureComponent (atomOwner ⟨10264,by decide⟩) 136 (⟨484695143,707788800,by decide,by decide⟩ : ℚ) (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10264_0_0v (by simp) n10264_0_0t1
private theorem n10264_0_0j2 : SpanFeatureComponent (atomOwner ⟨10264,by decide⟩) 136 (⟨484695143,707788800,by decide,by decide⟩ : ℚ) (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10264_0_0v (by simp) n10264_0_0t2
private theorem n10264_0_0j3 : SpanFeatureComponent (atomOwner ⟨10264,by decide⟩) 136 (⟨484695143,707788800,by decide,by decide⟩ : ℚ) (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10264_0_0v (by simp) n10264_0_0t3
private theorem n10264_0_0j5 : SpanFeatureComponent (atomOwner ⟨10264,by decide⟩) 136 (⟨484695143,707788800,by decide,by decide⟩ : ℚ) (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10264_0_0v (by simp) n10264_0_0t5
private theorem n10264_0_0j6 : SpanFeatureComponent (atomOwner ⟨10264,by decide⟩) 136 (⟨484695143,707788800,by decide,by decide⟩ : ℚ) (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10264_0_0v (fun _ => activeSpan136) n10264_0_0t6
private theorem n10264_0_0j7 : SpanFeatureComponent (atomOwner ⟨10264,by decide⟩) 136 (⟨484695143,707788800,by decide,by decide⟩ : ℚ) (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10264_0_0v (by simp) n10264_0_0t7
private theorem n10264_0_0j8 : SpanFeatureComponent (atomOwner ⟨10264,by decide⟩) 136 (⟨484695143,707788800,by decide,by decide⟩ : ℚ) (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10264_0_0v (by simp) n10264_0_0t8
private theorem n10264_0_0j9 : SpanFeatureComponent (atomOwner ⟨10264,by decide⟩) 136 (⟨484695143,707788800,by decide,by decide⟩ : ℚ) (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10264_0_0v (by simp) n10264_0_0t9
private theorem n10264_0_0j4 : SpanFeatureComponent (atomOwner ⟨10264,by decide⟩) 136 (⟨484695143,707788800,by decide,by decide⟩ : ℚ) (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10264_valid endpointValue10265_valid endpointPass10264_4
private theorem n10264_0_0j10 : SpanFeatureComponent (atomOwner ⟨10264,by decide⟩) 136 (⟨484695143,707788800,by decide,by decide⟩ : ℚ) (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10264_valid endpointValue10265_valid endpointPass10264_10
theorem atomReplay10264 : Numerics.SpanFeatureBounds (atomOwner ⟨10264,by decide⟩) (atomSpan ⟨10264,by decide⟩) (atomLeft ⟨10264,by decide⟩) (atomRight ⟨10264,by decide⟩) := by
  have hs : atomSpan ⟨10264,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10264,by decide⟩ = (⟨484695143,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10264,by decide⟩ = (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10264_0_0j0
  · exact n10264_0_0j1
  · exact n10264_0_0j2
  · exact n10264_0_0j3
  · exact n10264_0_0j4
  · exact n10264_0_0j5
  · exact n10264_0_0j6
  · exact n10264_0_0j7
  · exact n10264_0_0j8
  · exact n10264_0_0j9
  · exact n10264_0_0j10
private theorem n10265_0_0j0 : SpanFeatureComponent (atomOwner ⟨10265,by decide⟩) 136 (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) (⟨143615087,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10265_0_0v (by simp) n10265_0_0t0
private theorem n10265_0_0j1 : SpanFeatureComponent (atomOwner ⟨10265,by decide⟩) 136 (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) (⟨143615087,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10265_0_0v (by simp) n10265_0_0t1
private theorem n10265_0_0j2 : SpanFeatureComponent (atomOwner ⟨10265,by decide⟩) 136 (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) (⟨143615087,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10265_0_0v (by simp) n10265_0_0t2
private theorem n10265_0_0j3 : SpanFeatureComponent (atomOwner ⟨10265,by decide⟩) 136 (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) (⟨143615087,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10265_0_0v (by simp) n10265_0_0t3
private theorem n10265_0_0j5 : SpanFeatureComponent (atomOwner ⟨10265,by decide⟩) 136 (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) (⟨143615087,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10265_0_0v (by simp) n10265_0_0t5
private theorem n10265_0_0j6 : SpanFeatureComponent (atomOwner ⟨10265,by decide⟩) 136 (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) (⟨143615087,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10265_0_0v (fun _ => activeSpan136) n10265_0_0t6
private theorem n10265_0_0j7 : SpanFeatureComponent (atomOwner ⟨10265,by decide⟩) 136 (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) (⟨143615087,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10265_0_0v (by simp) n10265_0_0t7
private theorem n10265_0_0j8 : SpanFeatureComponent (atomOwner ⟨10265,by decide⟩) 136 (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) (⟨143615087,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10265_0_0v (by simp) n10265_0_0t8
private theorem n10265_0_0j9 : SpanFeatureComponent (atomOwner ⟨10265,by decide⟩) 136 (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) (⟨143615087,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10265_0_0v (by simp) n10265_0_0t9
private theorem n10265_0_0j4 : SpanFeatureComponent (atomOwner ⟨10265,by decide⟩) 136 (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) (⟨143615087,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10265_valid endpointValue10266_valid endpointPass10265_4
private theorem n10265_0_0j10 : SpanFeatureComponent (atomOwner ⟨10265,by decide⟩) 136 (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) (⟨143615087,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10265_valid endpointValue10266_valid endpointPass10265_10
theorem atomReplay10265 : Numerics.SpanFeatureBounds (atomOwner ⟨10265,by decide⟩) (atomSpan ⟨10265,by decide⟩) (atomLeft ⟨10265,by decide⟩) (atomRight ⟨10265,by decide⟩) := by
  have hs : atomSpan ⟨10265,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10265,by decide⟩ = (⟨31020674851,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10265,by decide⟩ = (⟨143615087,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10265_0_0j0
  · exact n10265_0_0j1
  · exact n10265_0_0j2
  · exact n10265_0_0j3
  · exact n10265_0_0j4
  · exact n10265_0_0j5
  · exact n10265_0_0j6
  · exact n10265_0_0j7
  · exact n10265_0_0j8
  · exact n10265_0_0j9
  · exact n10265_0_0j10
private theorem n10266_0_0j0 : SpanFeatureComponent (atomOwner ⟨10266,by decide⟩) 136 (⟨143615087,209715200,by decide,by decide⟩ : ℚ) (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10266_0_0v (by simp) n10266_0_0t0
private theorem n10266_0_0j1 : SpanFeatureComponent (atomOwner ⟨10266,by decide⟩) 136 (⟨143615087,209715200,by decide,by decide⟩ : ℚ) (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10266_0_0v (by simp) n10266_0_0t1
private theorem n10266_0_0j2 : SpanFeatureComponent (atomOwner ⟨10266,by decide⟩) 136 (⟨143615087,209715200,by decide,by decide⟩ : ℚ) (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10266_0_0v (by simp) n10266_0_0t2
private theorem n10266_0_0j3 : SpanFeatureComponent (atomOwner ⟨10266,by decide⟩) 136 (⟨143615087,209715200,by decide,by decide⟩ : ℚ) (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10266_0_0v (by simp) n10266_0_0t3
private theorem n10266_0_0j5 : SpanFeatureComponent (atomOwner ⟨10266,by decide⟩) 136 (⟨143615087,209715200,by decide,by decide⟩ : ℚ) (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10266_0_0v (by simp) n10266_0_0t5
private theorem n10266_0_0j6 : SpanFeatureComponent (atomOwner ⟨10266,by decide⟩) 136 (⟨143615087,209715200,by decide,by decide⟩ : ℚ) (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10266_0_0v (fun _ => activeSpan136) n10266_0_0t6
private theorem n10266_0_0j7 : SpanFeatureComponent (atomOwner ⟨10266,by decide⟩) 136 (⟨143615087,209715200,by decide,by decide⟩ : ℚ) (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10266_0_0v (by simp) n10266_0_0t7
private theorem n10266_0_0j8 : SpanFeatureComponent (atomOwner ⟨10266,by decide⟩) 136 (⟨143615087,209715200,by decide,by decide⟩ : ℚ) (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10266_0_0v (by simp) n10266_0_0t8
private theorem n10266_0_0j9 : SpanFeatureComponent (atomOwner ⟨10266,by decide⟩) 136 (⟨143615087,209715200,by decide,by decide⟩ : ℚ) (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10266_0_0v (by simp) n10266_0_0t9
private theorem n10266_0_0j4 : SpanFeatureComponent (atomOwner ⟨10266,by decide⟩) 136 (⟨143615087,209715200,by decide,by decide⟩ : ℚ) (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10266_valid endpointValue10267_valid endpointPass10266_4
private theorem n10266_0_0j10 : SpanFeatureComponent (atomOwner ⟨10266,by decide⟩) 136 (⟨143615087,209715200,by decide,by decide⟩ : ℚ) (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10266_valid endpointValue10267_valid endpointPass10266_10
theorem atomReplay10266 : Numerics.SpanFeatureBounds (atomOwner ⟨10266,by decide⟩) (atomSpan ⟨10266,by decide⟩) (atomLeft ⟨10266,by decide⟩) (atomRight ⟨10266,by decide⟩) := by
  have hs : atomSpan ⟨10266,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10266,by decide⟩ = (⟨143615087,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10266,by decide⟩ = (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10266_0_0j0
  · exact n10266_0_0j1
  · exact n10266_0_0j2
  · exact n10266_0_0j3
  · exact n10266_0_0j4
  · exact n10266_0_0j5
  · exact n10266_0_0j6
  · exact n10266_0_0j7
  · exact n10266_0_0j8
  · exact n10266_0_0j9
  · exact n10266_0_0j10
private theorem n10267_0_0j0 : SpanFeatureComponent (atomOwner ⟨10267,by decide⟩) 136 (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) (⟨60588323,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10267_0_0v (by simp) n10267_0_0t0
private theorem n10267_0_0j1 : SpanFeatureComponent (atomOwner ⟨10267,by decide⟩) 136 (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) (⟨60588323,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10267_0_0v (by simp) n10267_0_0t1
private theorem n10267_0_0j2 : SpanFeatureComponent (atomOwner ⟨10267,by decide⟩) 136 (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) (⟨60588323,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10267_0_0v (by simp) n10267_0_0t2
private theorem n10267_0_0j3 : SpanFeatureComponent (atomOwner ⟨10267,by decide⟩) 136 (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) (⟨60588323,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10267_0_0v (by simp) n10267_0_0t3
private theorem n10267_0_0j5 : SpanFeatureComponent (atomOwner ⟨10267,by decide⟩) 136 (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) (⟨60588323,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10267_0_0v (by simp) n10267_0_0t5
private theorem n10267_0_0j6 : SpanFeatureComponent (atomOwner ⟨10267,by decide⟩) 136 (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) (⟨60588323,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10267_0_0v (fun _ => activeSpan136) n10267_0_0t6
private theorem n10267_0_0j7 : SpanFeatureComponent (atomOwner ⟨10267,by decide⟩) 136 (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) (⟨60588323,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10267_0_0v (by simp) n10267_0_0t7
private theorem n10267_0_0j8 : SpanFeatureComponent (atomOwner ⟨10267,by decide⟩) 136 (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) (⟨60588323,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10267_0_0v (by simp) n10267_0_0t8
private theorem n10267_0_0j9 : SpanFeatureComponent (atomOwner ⟨10267,by decide⟩) 136 (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) (⟨60588323,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10267_0_0v (by simp) n10267_0_0t9
private theorem n10267_0_0j4 : SpanFeatureComponent (atomOwner ⟨10267,by decide⟩) 136 (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) (⟨60588323,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10267_valid endpointValue10268_valid endpointPass10267_4
private theorem n10267_0_0j10 : SpanFeatureComponent (atomOwner ⟨10267,by decide⟩) 136 (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) (⟨60588323,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10267_valid endpointValue10268_valid endpointPass10267_10
theorem atomReplay10267 : Numerics.SpanFeatureBounds (atomOwner ⟨10267,by decide⟩) (atomSpan ⟨10267,by decide⟩) (atomLeft ⟨10267,by decide⟩) (atomRight ⟨10267,by decide⟩) := by
  have hs : atomSpan ⟨10267,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10267,by decide⟩ = (⟨31021040969,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10267,by decide⟩ = (⟨60588323,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10267_0_0j0
  · exact n10267_0_0j1
  · exact n10267_0_0j2
  · exact n10267_0_0j3
  · exact n10267_0_0j4
  · exact n10267_0_0j5
  · exact n10267_0_0j6
  · exact n10267_0_0j7
  · exact n10267_0_0j8
  · exact n10267_0_0j9
  · exact n10267_0_0j10
private theorem n10268_0_0j0 : SpanFeatureComponent (atomOwner ⟨10268,by decide⟩) 136 (⟨60588323,88473600,by decide,by decide⟩ : ℚ) (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10268_0_0v (by simp) n10268_0_0t0
private theorem n10268_0_0j1 : SpanFeatureComponent (atomOwner ⟨10268,by decide⟩) 136 (⟨60588323,88473600,by decide,by decide⟩ : ℚ) (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10268_0_0v (by simp) n10268_0_0t1
private theorem n10268_0_0j2 : SpanFeatureComponent (atomOwner ⟨10268,by decide⟩) 136 (⟨60588323,88473600,by decide,by decide⟩ : ℚ) (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10268_0_0v (by simp) n10268_0_0t2
private theorem n10268_0_0j3 : SpanFeatureComponent (atomOwner ⟨10268,by decide⟩) 136 (⟨60588323,88473600,by decide,by decide⟩ : ℚ) (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10268_0_0v (by simp) n10268_0_0t3
private theorem n10268_0_0j5 : SpanFeatureComponent (atomOwner ⟨10268,by decide⟩) 136 (⟨60588323,88473600,by decide,by decide⟩ : ℚ) (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10268_0_0v (by simp) n10268_0_0t5
private theorem n10268_0_0j6 : SpanFeatureComponent (atomOwner ⟨10268,by decide⟩) 136 (⟨60588323,88473600,by decide,by decide⟩ : ℚ) (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10268_0_0v (fun _ => activeSpan136) n10268_0_0t6
private theorem n10268_0_0j7 : SpanFeatureComponent (atomOwner ⟨10268,by decide⟩) 136 (⟨60588323,88473600,by decide,by decide⟩ : ℚ) (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10268_0_0v (by simp) n10268_0_0t7
private theorem n10268_0_0j8 : SpanFeatureComponent (atomOwner ⟨10268,by decide⟩) 136 (⟨60588323,88473600,by decide,by decide⟩ : ℚ) (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10268_0_0v (by simp) n10268_0_0t8
private theorem n10268_0_0j9 : SpanFeatureComponent (atomOwner ⟨10268,by decide⟩) 136 (⟨60588323,88473600,by decide,by decide⟩ : ℚ) (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10268_0_0v (by simp) n10268_0_0t9
private theorem n10268_0_0j4 : SpanFeatureComponent (atomOwner ⟨10268,by decide⟩) 136 (⟨60588323,88473600,by decide,by decide⟩ : ℚ) (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10268_valid endpointValue10269_valid endpointPass10268_4
private theorem n10268_0_0j10 : SpanFeatureComponent (atomOwner ⟨10268,by decide⟩) 136 (⟨60588323,88473600,by decide,by decide⟩ : ℚ) (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10268_valid endpointValue10269_valid endpointPass10268_10
theorem atomReplay10268 : Numerics.SpanFeatureBounds (atomOwner ⟨10268,by decide⟩) (atomSpan ⟨10268,by decide⟩) (atomLeft ⟨10268,by decide⟩) (atomRight ⟨10268,by decide⟩) := by
  have hs : atomSpan ⟨10268,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10268,by decide⟩ = (⟨60588323,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10268,by decide⟩ = (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10268_0_0j0
  · exact n10268_0_0j1
  · exact n10268_0_0j2
  · exact n10268_0_0j3
  · exact n10268_0_0j4
  · exact n10268_0_0j5
  · exact n10268_0_0j6
  · exact n10268_0_0j7
  · exact n10268_0_0j8
  · exact n10268_0_0j9
  · exact n10268_0_0j10
private theorem n10269_0_0j0 : SpanFeatureComponent (atomOwner ⟨10269,by decide⟩) 136 (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10269_0_0v (by simp) n10269_0_0t0
private theorem n10269_0_0j1 : SpanFeatureComponent (atomOwner ⟨10269,by decide⟩) 136 (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10269_0_0v (by simp) n10269_0_0t1
private theorem n10269_0_0j2 : SpanFeatureComponent (atomOwner ⟨10269,by decide⟩) 136 (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10269_0_0v (by simp) n10269_0_0t2
private theorem n10269_0_0j3 : SpanFeatureComponent (atomOwner ⟨10269,by decide⟩) 136 (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10269_0_0v (by simp) n10269_0_0t3
private theorem n10269_0_0j5 : SpanFeatureComponent (atomOwner ⟨10269,by decide⟩) 136 (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10269_0_0v (by simp) n10269_0_0t5
private theorem n10269_0_0j6 : SpanFeatureComponent (atomOwner ⟨10269,by decide⟩) 136 (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10269_0_0v (fun _ => activeSpan136) n10269_0_0t6
private theorem n10269_0_0j7 : SpanFeatureComponent (atomOwner ⟨10269,by decide⟩) 136 (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10269_0_0v (by simp) n10269_0_0t7
private theorem n10269_0_0j8 : SpanFeatureComponent (atomOwner ⟨10269,by decide⟩) 136 (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10269_0_0v (by simp) n10269_0_0t8
private theorem n10269_0_0j9 : SpanFeatureComponent (atomOwner ⟨10269,by decide⟩) 136 (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10269_0_0v (by simp) n10269_0_0t9
private theorem n10269_0_0j4 : SpanFeatureComponent (atomOwner ⟨10269,by decide⟩) 136 (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10269_valid endpointValue10270_valid endpointPass10269_4
private theorem n10269_0_0j10 : SpanFeatureComponent (atomOwner ⟨10269,by decide⟩) 136 (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10269_valid endpointValue10270_valid endpointPass10269_10
theorem atomReplay10269 : Numerics.SpanFeatureBounds (atomOwner ⟨10269,by decide⟩) (atomSpan ⟨10269,by decide⟩) (atomLeft ⟨10269,by decide⟩) (atomRight ⟨10269,by decide⟩) := by
  have hs : atomSpan ⟨10269,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10269,by decide⟩ = (⟨1148940741,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10269,by decide⟩ = (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10269_0_0j0
  · exact n10269_0_0j1
  · exact n10269_0_0j2
  · exact n10269_0_0j3
  · exact n10269_0_0j4
  · exact n10269_0_0j5
  · exact n10269_0_0j6
  · exact n10269_0_0j7
  · exact n10269_0_0j8
  · exact n10269_0_0j9
  · exact n10269_0_0j10
private theorem n10270_0_0j0 : SpanFeatureComponent (atomOwner ⟨10270,by decide⟩) 136 (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10270_0_0v (by simp) n10270_0_0t0
private theorem n10270_0_0j1 : SpanFeatureComponent (atomOwner ⟨10270,by decide⟩) 136 (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10270_0_0v (by simp) n10270_0_0t1
private theorem n10270_0_0j2 : SpanFeatureComponent (atomOwner ⟨10270,by decide⟩) 136 (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10270_0_0v (by simp) n10270_0_0t2
private theorem n10270_0_0j3 : SpanFeatureComponent (atomOwner ⟨10270,by decide⟩) 136 (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10270_0_0v (by simp) n10270_0_0t3
private theorem n10270_0_0j5 : SpanFeatureComponent (atomOwner ⟨10270,by decide⟩) 136 (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10270_0_0v (by simp) n10270_0_0t5
private theorem n10270_0_0j6 : SpanFeatureComponent (atomOwner ⟨10270,by decide⟩) 136 (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10270_0_0v (fun _ => activeSpan136) n10270_0_0t6
private theorem n10270_0_0j7 : SpanFeatureComponent (atomOwner ⟨10270,by decide⟩) 136 (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10270_0_0v (by simp) n10270_0_0t7
private theorem n10270_0_0j8 : SpanFeatureComponent (atomOwner ⟨10270,by decide⟩) 136 (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10270_0_0v (by simp) n10270_0_0t8
private theorem n10270_0_0j9 : SpanFeatureComponent (atomOwner ⟨10270,by decide⟩) 136 (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10270_0_0v (by simp) n10270_0_0t9
private theorem n10270_0_0j4 : SpanFeatureComponent (atomOwner ⟨10270,by decide⟩) 136 (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10270_valid endpointValue10271_valid endpointPass10270_4
private theorem n10270_0_0j10 : SpanFeatureComponent (atomOwner ⟨10270,by decide⟩) 136 (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10270_valid endpointValue10271_valid endpointPass10270_10
theorem atomReplay10270 : Numerics.SpanFeatureBounds (atomOwner ⟨10270,by decide⟩) (atomSpan ⟨10270,by decide⟩) (atomLeft ⟨10270,by decide⟩) (atomRight ⟨10270,by decide⟩) := by
  have hs : atomSpan ⟨10270,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10270,by decide⟩ = (⟨3877697107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10270,by decide⟩ = (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10270_0_0j0
  · exact n10270_0_0j1
  · exact n10270_0_0j2
  · exact n10270_0_0j3
  · exact n10270_0_0j4
  · exact n10270_0_0j5
  · exact n10270_0_0j6
  · exact n10270_0_0j7
  · exact n10270_0_0j8
  · exact n10270_0_0j9
  · exact n10270_0_0j10
private theorem n10271_0_0j0 : SpanFeatureComponent (atomOwner ⟨10271,by decide⟩) 136 (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) (⟨17952503,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10271_0_0v (by simp) n10271_0_0t0
private theorem n10271_0_0j1 : SpanFeatureComponent (atomOwner ⟨10271,by decide⟩) 136 (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) (⟨17952503,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10271_0_0v (by simp) n10271_0_0t1
private theorem n10271_0_0j2 : SpanFeatureComponent (atomOwner ⟨10271,by decide⟩) 136 (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) (⟨17952503,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10271_0_0v (by simp) n10271_0_0t2
private theorem n10271_0_0j3 : SpanFeatureComponent (atomOwner ⟨10271,by decide⟩) 136 (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) (⟨17952503,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10271_0_0v (by simp) n10271_0_0t3
private theorem n10271_0_0j5 : SpanFeatureComponent (atomOwner ⟨10271,by decide⟩) 136 (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) (⟨17952503,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10271_0_0v (by simp) n10271_0_0t5
private theorem n10271_0_0j6 : SpanFeatureComponent (atomOwner ⟨10271,by decide⟩) 136 (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) (⟨17952503,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10271_0_0v (fun _ => activeSpan136) n10271_0_0t6
private theorem n10271_0_0j7 : SpanFeatureComponent (atomOwner ⟨10271,by decide⟩) 136 (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) (⟨17952503,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10271_0_0v (by simp) n10271_0_0t7
private theorem n10271_0_0j8 : SpanFeatureComponent (atomOwner ⟨10271,by decide⟩) 136 (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) (⟨17952503,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10271_0_0v (by simp) n10271_0_0t8
private theorem n10271_0_0j9 : SpanFeatureComponent (atomOwner ⟨10271,by decide⟩) 136 (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) (⟨17952503,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10271_0_0v (by simp) n10271_0_0t9
private theorem n10271_0_0j4 : SpanFeatureComponent (atomOwner ⟨10271,by decide⟩) 136 (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) (⟨17952503,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10271_valid endpointValue10272_valid endpointPass10271_4
private theorem n10271_0_0j10 : SpanFeatureComponent (atomOwner ⟨10271,by decide⟩) 136 (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) (⟨17952503,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10271_valid endpointValue10272_valid endpointPass10271_10
theorem atomReplay10271 : Numerics.SpanFeatureBounds (atomOwner ⟨10271,by decide⟩) (atomSpan ⟨10271,by decide⟩) (atomLeft ⟨10271,by decide⟩) (atomRight ⟨10271,by decide⟩) := by
  have hs : atomSpan ⟨10271,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10271,by decide⟩ = (⟨31021751917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10271,by decide⟩ = (⟨17952503,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10271_0_0j0
  · exact n10271_0_0j1
  · exact n10271_0_0j2
  · exact n10271_0_0j3
  · exact n10271_0_0j4
  · exact n10271_0_0j5
  · exact n10271_0_0j6
  · exact n10271_0_0j7
  · exact n10271_0_0j8
  · exact n10271_0_0j9
  · exact n10271_0_0j10

theorem replayPart320 : CoversIndices AtomReplayed 10240 10272 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10240 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10240
  · intro h
    exact atomReplay10241
  · intro h
    exact atomReplay10242
  · intro h
    exact atomReplay10243
  · intro h
    exact atomReplay10244
  · intro h
    exact atomReplay10245
  · intro h
    exact atomReplay10246
  · intro h
    exact atomReplay10247
  · intro h
    exact atomReplay10248
  · intro h
    exact atomReplay10249
  · intro h
    exact atomReplay10250
  · intro h
    exact atomReplay10251
  · intro h
    exact atomReplay10252
  · intro h
    exact atomReplay10253
  · intro h
    exact atomReplay10254
  · intro h
    exact atomReplay10255
  · intro h
    exact atomReplay10256
  · intro h
    exact atomReplay10257
  · intro h
    exact atomReplay10258
  · intro h
    exact atomReplay10259
  · intro h
    exact atomReplay10260
  · intro h
    exact atomReplay10261
  · intro h
    exact atomReplay10262
  · intro h
    exact atomReplay10263
  · intro h
    exact atomReplay10264
  · intro h
    exact atomReplay10265
  · intro h
    exact atomReplay10266
  · intro h
    exact atomReplay10267
  · intro h
    exact atomReplay10268
  · intro h
    exact atomReplay10269
  · intro h
    exact atomReplay10270
  · intro h
    exact atomReplay10271
end Frankl.CertificateFeature
