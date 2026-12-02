import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part064
import Frankl.CertificateFeatureReplay.Part062
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2048_0_0j0 : SpanFeatureComponent (atomOwner ⟨2048,by decide⟩) 123 (⟨435994937,707788800,by decide,by decide⟩ : ℚ) (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2048_0_0v (by simp) n2048_0_0t0
private theorem n2048_0_0j1 : SpanFeatureComponent (atomOwner ⟨2048,by decide⟩) 123 (⟨435994937,707788800,by decide,by decide⟩ : ℚ) (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2048_0_0v (by simp) n2048_0_0t1
private theorem n2048_0_0j2 : SpanFeatureComponent (atomOwner ⟨2048,by decide⟩) 123 (⟨435994937,707788800,by decide,by decide⟩ : ℚ) (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2048_0_0v (by simp) n2048_0_0t2
private theorem n2048_0_0j3 : SpanFeatureComponent (atomOwner ⟨2048,by decide⟩) 123 (⟨435994937,707788800,by decide,by decide⟩ : ℚ) (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2048_0_0v (by simp) n2048_0_0t3
private theorem n2048_0_0j5 : SpanFeatureComponent (atomOwner ⟨2048,by decide⟩) 123 (⟨435994937,707788800,by decide,by decide⟩ : ℚ) (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2048_0_0v (by simp) n2048_0_0t5
private theorem n2048_0_0j6 : SpanFeatureComponent (atomOwner ⟨2048,by decide⟩) 123 (⟨435994937,707788800,by decide,by decide⟩ : ℚ) (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2048_0_0v (fun _ => activeSpan123) n2048_0_0t6
private theorem n2048_0_0j7 : SpanFeatureComponent (atomOwner ⟨2048,by decide⟩) 123 (⟨435994937,707788800,by decide,by decide⟩ : ℚ) (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2048_0_0v (by simp) n2048_0_0t7
private theorem n2048_0_0j8 : SpanFeatureComponent (atomOwner ⟨2048,by decide⟩) 123 (⟨435994937,707788800,by decide,by decide⟩ : ℚ) (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2048_0_0v (by simp) n2048_0_0t8
private theorem n2048_0_0j9 : SpanFeatureComponent (atomOwner ⟨2048,by decide⟩) 123 (⟨435994937,707788800,by decide,by decide⟩ : ℚ) (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2048_0_0v (by simp) n2048_0_0t9
private theorem n2048_0_0j4 : SpanFeatureComponent (atomOwner ⟨2048,by decide⟩) 123 (⟨435994937,707788800,by decide,by decide⟩ : ℚ) (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2048_valid endpointValue2049_valid endpointPass2048_4
private theorem n2048_0_0j10 : SpanFeatureComponent (atomOwner ⟨2048,by decide⟩) 123 (⟨435994937,707788800,by decide,by decide⟩ : ℚ) (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2048_valid endpointValue2049_valid endpointPass2048_10
theorem atomReplay2048 : Numerics.SpanFeatureBounds (atomOwner ⟨2048,by decide⟩) (atomSpan ⟨2048,by decide⟩) (atomLeft ⟨2048,by decide⟩) (atomRight ⟨2048,by decide⟩) := by
  have hs : atomSpan ⟨2048,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2048,by decide⟩ = (⟨435994937,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2048,by decide⟩ = (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2048_0_0j0
  · exact n2048_0_0j1
  · exact n2048_0_0j2
  · exact n2048_0_0j3
  · exact n2048_0_0j4
  · exact n2048_0_0j5
  · exact n2048_0_0j6
  · exact n2048_0_0j7
  · exact n2048_0_0j8
  · exact n2048_0_0j9
  · exact n2048_0_0j10
private theorem n2049_0_0j0 : SpanFeatureComponent (atomOwner ⟨2049,by decide⟩) 123 (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) (⟨129187043,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2049_0_0v (by simp) n2049_0_0t0
private theorem n2049_0_0j1 : SpanFeatureComponent (atomOwner ⟨2049,by decide⟩) 123 (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) (⟨129187043,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2049_0_0v (by simp) n2049_0_0t1
private theorem n2049_0_0j2 : SpanFeatureComponent (atomOwner ⟨2049,by decide⟩) 123 (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) (⟨129187043,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2049_0_0v (by simp) n2049_0_0t2
private theorem n2049_0_0j3 : SpanFeatureComponent (atomOwner ⟨2049,by decide⟩) 123 (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) (⟨129187043,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2049_0_0v (by simp) n2049_0_0t3
private theorem n2049_0_0j5 : SpanFeatureComponent (atomOwner ⟨2049,by decide⟩) 123 (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) (⟨129187043,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2049_0_0v (by simp) n2049_0_0t5
private theorem n2049_0_0j6 : SpanFeatureComponent (atomOwner ⟨2049,by decide⟩) 123 (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) (⟨129187043,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2049_0_0v (fun _ => activeSpan123) n2049_0_0t6
private theorem n2049_0_0j7 : SpanFeatureComponent (atomOwner ⟨2049,by decide⟩) 123 (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) (⟨129187043,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2049_0_0v (by simp) n2049_0_0t7
private theorem n2049_0_0j8 : SpanFeatureComponent (atomOwner ⟨2049,by decide⟩) 123 (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) (⟨129187043,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2049_0_0v (by simp) n2049_0_0t8
private theorem n2049_0_0j9 : SpanFeatureComponent (atomOwner ⟨2049,by decide⟩) 123 (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) (⟨129187043,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2049_0_0v (by simp) n2049_0_0t9
private theorem n2049_0_0j4 : SpanFeatureComponent (atomOwner ⟨2049,by decide⟩) 123 (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) (⟨129187043,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2049_valid endpointValue2050_valid endpointPass2049_4
private theorem n2049_0_0j10 : SpanFeatureComponent (atomOwner ⟨2049,by decide⟩) 123 (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) (⟨129187043,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2049_valid endpointValue2050_valid endpointPass2049_10
theorem atomReplay2049 : Numerics.SpanFeatureBounds (atomOwner ⟨2049,by decide⟩) (atomSpan ⟨2049,by decide⟩) (atomLeft ⟨2049,by decide⟩) (atomRight ⟨2049,by decide⟩) := by
  have hs : atomSpan ⟨2049,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2049,by decide⟩ = (⟨27904038139,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2049,by decide⟩ = (⟨129187043,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2049_0_0j0
  · exact n2049_0_0j1
  · exact n2049_0_0j2
  · exact n2049_0_0j3
  · exact n2049_0_0j4
  · exact n2049_0_0j5
  · exact n2049_0_0j6
  · exact n2049_0_0j7
  · exact n2049_0_0j8
  · exact n2049_0_0j9
  · exact n2049_0_0j10
private theorem n2050_0_0j0 : SpanFeatureComponent (atomOwner ⟨2050,by decide⟩) 123 (⟨129187043,209715200,by decide,by decide⟩ : ℚ) (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2050_0_0v (by simp) n2050_0_0t0
private theorem n2050_0_0j1 : SpanFeatureComponent (atomOwner ⟨2050,by decide⟩) 123 (⟨129187043,209715200,by decide,by decide⟩ : ℚ) (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2050_0_0v (by simp) n2050_0_0t1
private theorem n2050_0_0j2 : SpanFeatureComponent (atomOwner ⟨2050,by decide⟩) 123 (⟨129187043,209715200,by decide,by decide⟩ : ℚ) (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2050_0_0v (by simp) n2050_0_0t2
private theorem n2050_0_0j3 : SpanFeatureComponent (atomOwner ⟨2050,by decide⟩) 123 (⟨129187043,209715200,by decide,by decide⟩ : ℚ) (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2050_0_0v (by simp) n2050_0_0t3
private theorem n2050_0_0j5 : SpanFeatureComponent (atomOwner ⟨2050,by decide⟩) 123 (⟨129187043,209715200,by decide,by decide⟩ : ℚ) (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2050_0_0v (by simp) n2050_0_0t5
private theorem n2050_0_0j6 : SpanFeatureComponent (atomOwner ⟨2050,by decide⟩) 123 (⟨129187043,209715200,by decide,by decide⟩ : ℚ) (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2050_0_0v (fun _ => activeSpan123) n2050_0_0t6
private theorem n2050_0_0j7 : SpanFeatureComponent (atomOwner ⟨2050,by decide⟩) 123 (⟨129187043,209715200,by decide,by decide⟩ : ℚ) (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2050_0_0v (by simp) n2050_0_0t7
private theorem n2050_0_0j8 : SpanFeatureComponent (atomOwner ⟨2050,by decide⟩) 123 (⟨129187043,209715200,by decide,by decide⟩ : ℚ) (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2050_0_0v (by simp) n2050_0_0t8
private theorem n2050_0_0j9 : SpanFeatureComponent (atomOwner ⟨2050,by decide⟩) 123 (⟨129187043,209715200,by decide,by decide⟩ : ℚ) (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2050_0_0v (by simp) n2050_0_0t9
private theorem n2050_0_0j4 : SpanFeatureComponent (atomOwner ⟨2050,by decide⟩) 123 (⟨129187043,209715200,by decide,by decide⟩ : ℚ) (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2050_valid endpointValue2051_valid endpointPass2050_4
private theorem n2050_0_0j10 : SpanFeatureComponent (atomOwner ⟨2050,by decide⟩) 123 (⟨129187043,209715200,by decide,by decide⟩ : ℚ) (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2050_valid endpointValue2051_valid endpointPass2050_10
theorem atomReplay2050 : Numerics.SpanFeatureBounds (atomOwner ⟨2050,by decide⟩) (atomSpan ⟨2050,by decide⟩) (atomLeft ⟨2050,by decide⟩) (atomRight ⟨2050,by decide⟩) := by
  have hs : atomSpan ⟨2050,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2050,by decide⟩ = (⟨129187043,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2050,by decide⟩ = (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2050_0_0j0
  · exact n2050_0_0j1
  · exact n2050_0_0j2
  · exact n2050_0_0j3
  · exact n2050_0_0j4
  · exact n2050_0_0j5
  · exact n2050_0_0j6
  · exact n2050_0_0j7
  · exact n2050_0_0j8
  · exact n2050_0_0j9
  · exact n2050_0_0j10
private theorem n2051_0_0j0 : SpanFeatureComponent (atomOwner ⟨2051,by decide⟩) 123 (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) (⟨851597,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2051_0_0v (by simp) n2051_0_0t0
private theorem n2051_0_0j1 : SpanFeatureComponent (atomOwner ⟨2051,by decide⟩) 123 (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) (⟨851597,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2051_0_0v (by simp) n2051_0_0t1
private theorem n2051_0_0j2 : SpanFeatureComponent (atomOwner ⟨2051,by decide⟩) 123 (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) (⟨851597,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2051_0_0v (by simp) n2051_0_0t2
private theorem n2051_0_0j3 : SpanFeatureComponent (atomOwner ⟨2051,by decide⟩) 123 (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) (⟨851597,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2051_0_0v (by simp) n2051_0_0t3
private theorem n2051_0_0j5 : SpanFeatureComponent (atomOwner ⟨2051,by decide⟩) 123 (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) (⟨851597,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2051_0_0v (by simp) n2051_0_0t5
private theorem n2051_0_0j6 : SpanFeatureComponent (atomOwner ⟨2051,by decide⟩) 123 (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) (⟨851597,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2051_0_0v (fun _ => activeSpan123) n2051_0_0t6
private theorem n2051_0_0j7 : SpanFeatureComponent (atomOwner ⟨2051,by decide⟩) 123 (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) (⟨851597,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2051_0_0v (by simp) n2051_0_0t7
private theorem n2051_0_0j8 : SpanFeatureComponent (atomOwner ⟨2051,by decide⟩) 123 (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) (⟨851597,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2051_0_0v (by simp) n2051_0_0t8
private theorem n2051_0_0j9 : SpanFeatureComponent (atomOwner ⟨2051,by decide⟩) 123 (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) (⟨851597,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2051_0_0v (by simp) n2051_0_0t9
private theorem n2051_0_0j4 : SpanFeatureComponent (atomOwner ⟨2051,by decide⟩) 123 (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) (⟨851597,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2051_valid endpointValue2052_valid endpointPass2051_4
private theorem n2051_0_0j10 : SpanFeatureComponent (atomOwner ⟨2051,by decide⟩) 123 (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) (⟨851597,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2051_valid endpointValue2052_valid endpointPass2051_10
theorem atomReplay2051 : Numerics.SpanFeatureBounds (atomOwner ⟨2051,by decide⟩) (atomSpan ⟨2051,by decide⟩) (atomLeft ⟨2051,by decide⟩) (atomRight ⟨2051,by decide⟩) := by
  have hs : atomSpan ⟨2051,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2051,by decide⟩ = (⟨27904765409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2051,by decide⟩ = (⟨851597,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2051_0_0j0
  · exact n2051_0_0j1
  · exact n2051_0_0j2
  · exact n2051_0_0j3
  · exact n2051_0_0j4
  · exact n2051_0_0j5
  · exact n2051_0_0j6
  · exact n2051_0_0j7
  · exact n2051_0_0j8
  · exact n2051_0_0j9
  · exact n2051_0_0j10
private theorem n2052_0_0j0 : SpanFeatureComponent (atomOwner ⟨2052,by decide⟩) 123 (⟨851597,1382400,by decide,by decide⟩ : ℚ) (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2052_0_0v (by simp) n2052_0_0t0
private theorem n2052_0_0j1 : SpanFeatureComponent (atomOwner ⟨2052,by decide⟩) 123 (⟨851597,1382400,by decide,by decide⟩ : ℚ) (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2052_0_0v (by simp) n2052_0_0t1
private theorem n2052_0_0j2 : SpanFeatureComponent (atomOwner ⟨2052,by decide⟩) 123 (⟨851597,1382400,by decide,by decide⟩ : ℚ) (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2052_0_0v (by simp) n2052_0_0t2
private theorem n2052_0_0j3 : SpanFeatureComponent (atomOwner ⟨2052,by decide⟩) 123 (⟨851597,1382400,by decide,by decide⟩ : ℚ) (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2052_0_0v (by simp) n2052_0_0t3
private theorem n2052_0_0j5 : SpanFeatureComponent (atomOwner ⟨2052,by decide⟩) 123 (⟨851597,1382400,by decide,by decide⟩ : ℚ) (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2052_0_0v (by simp) n2052_0_0t5
private theorem n2052_0_0j6 : SpanFeatureComponent (atomOwner ⟨2052,by decide⟩) 123 (⟨851597,1382400,by decide,by decide⟩ : ℚ) (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2052_0_0v (fun _ => activeSpan123) n2052_0_0t6
private theorem n2052_0_0j7 : SpanFeatureComponent (atomOwner ⟨2052,by decide⟩) 123 (⟨851597,1382400,by decide,by decide⟩ : ℚ) (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2052_0_0v (by simp) n2052_0_0t7
private theorem n2052_0_0j8 : SpanFeatureComponent (atomOwner ⟨2052,by decide⟩) 123 (⟨851597,1382400,by decide,by decide⟩ : ℚ) (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2052_0_0v (by simp) n2052_0_0t8
private theorem n2052_0_0j9 : SpanFeatureComponent (atomOwner ⟨2052,by decide⟩) 123 (⟨851597,1382400,by decide,by decide⟩ : ℚ) (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2052_0_0v (by simp) n2052_0_0t9
private theorem n2052_0_0j4 : SpanFeatureComponent (atomOwner ⟨2052,by decide⟩) 123 (⟨851597,1382400,by decide,by decide⟩ : ℚ) (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2052_valid endpointValue2053_valid endpointPass2052_4
private theorem n2052_0_0j10 : SpanFeatureComponent (atomOwner ⟨2052,by decide⟩) 123 (⟨851597,1382400,by decide,by decide⟩ : ℚ) (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2052_valid endpointValue2053_valid endpointPass2052_10
theorem atomReplay2052 : Numerics.SpanFeatureBounds (atomOwner ⟨2052,by decide⟩) (atomSpan ⟨2052,by decide⟩) (atomLeft ⟨2052,by decide⟩) (atomRight ⟨2052,by decide⟩) := by
  have hs : atomSpan ⟨2052,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2052,by decide⟩ = (⟨851597,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2052,by decide⟩ = (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2052_0_0j0
  · exact n2052_0_0j1
  · exact n2052_0_0j2
  · exact n2052_0_0j3
  · exact n2052_0_0j4
  · exact n2052_0_0j5
  · exact n2052_0_0j6
  · exact n2052_0_0j7
  · exact n2052_0_0j8
  · exact n2052_0_0j9
  · exact n2052_0_0j10
private theorem n2053_0_0j0 : SpanFeatureComponent (atomOwner ⟨2053,by decide⟩) 123 (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2053_0_0v (by simp) n2053_0_0t0
private theorem n2053_0_0j1 : SpanFeatureComponent (atomOwner ⟨2053,by decide⟩) 123 (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2053_0_0v (by simp) n2053_0_0t1
private theorem n2053_0_0j2 : SpanFeatureComponent (atomOwner ⟨2053,by decide⟩) 123 (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2053_0_0v (by simp) n2053_0_0t2
private theorem n2053_0_0j3 : SpanFeatureComponent (atomOwner ⟨2053,by decide⟩) 123 (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2053_0_0v (by simp) n2053_0_0t3
private theorem n2053_0_0j5 : SpanFeatureComponent (atomOwner ⟨2053,by decide⟩) 123 (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2053_0_0v (by simp) n2053_0_0t5
private theorem n2053_0_0j6 : SpanFeatureComponent (atomOwner ⟨2053,by decide⟩) 123 (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2053_0_0v (fun _ => activeSpan123) n2053_0_0t6
private theorem n2053_0_0j7 : SpanFeatureComponent (atomOwner ⟨2053,by decide⟩) 123 (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2053_0_0v (by simp) n2053_0_0t7
private theorem n2053_0_0j8 : SpanFeatureComponent (atomOwner ⟨2053,by decide⟩) 123 (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2053_0_0v (by simp) n2053_0_0t8
private theorem n2053_0_0j9 : SpanFeatureComponent (atomOwner ⟨2053,by decide⟩) 123 (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2053_0_0v (by simp) n2053_0_0t9
private theorem n2053_0_0j4 : SpanFeatureComponent (atomOwner ⟨2053,by decide⟩) 123 (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2053_valid endpointValue2054_valid endpointPass2053_4
private theorem n2053_0_0j10 : SpanFeatureComponent (atomOwner ⟨2053,by decide⟩) 123 (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2053_valid endpointValue2054_valid endpointPass2053_10
theorem atomReplay2053 : Numerics.SpanFeatureBounds (atomOwner ⟨2053,by decide⟩) (atomSpan ⟨2053,by decide⟩) (atomLeft ⟨2053,by decide⟩) (atomRight ⟨2053,by decide⟩) := by
  have hs : atomSpan ⟨2053,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2053,by decide⟩ = (⟨1033536909,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2053,by decide⟩ = (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2053_0_0j0
  · exact n2053_0_0j1
  · exact n2053_0_0j2
  · exact n2053_0_0j3
  · exact n2053_0_0j4
  · exact n2053_0_0j5
  · exact n2053_0_0j6
  · exact n2053_0_0j7
  · exact n2053_0_0j8
  · exact n2053_0_0j9
  · exact n2053_0_0j10
private theorem n2054_0_0j0 : SpanFeatureComponent (atomOwner ⟨2054,by decide⟩) 123 (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2054_0_0v (by simp) n2054_0_0t0
private theorem n2054_0_0j1 : SpanFeatureComponent (atomOwner ⟨2054,by decide⟩) 123 (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2054_0_0v (by simp) n2054_0_0t1
private theorem n2054_0_0j2 : SpanFeatureComponent (atomOwner ⟨2054,by decide⟩) 123 (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2054_0_0v (by simp) n2054_0_0t2
private theorem n2054_0_0j3 : SpanFeatureComponent (atomOwner ⟨2054,by decide⟩) 123 (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2054_0_0v (by simp) n2054_0_0t3
private theorem n2054_0_0j5 : SpanFeatureComponent (atomOwner ⟨2054,by decide⟩) 123 (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2054_0_0v (by simp) n2054_0_0t5
private theorem n2054_0_0j6 : SpanFeatureComponent (atomOwner ⟨2054,by decide⟩) 123 (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2054_0_0v (fun _ => activeSpan123) n2054_0_0t6
private theorem n2054_0_0j7 : SpanFeatureComponent (atomOwner ⟨2054,by decide⟩) 123 (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2054_0_0v (by simp) n2054_0_0t7
private theorem n2054_0_0j8 : SpanFeatureComponent (atomOwner ⟨2054,by decide⟩) 123 (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2054_0_0v (by simp) n2054_0_0t8
private theorem n2054_0_0j9 : SpanFeatureComponent (atomOwner ⟨2054,by decide⟩) 123 (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2054_0_0v (by simp) n2054_0_0t9
private theorem n2054_0_0j4 : SpanFeatureComponent (atomOwner ⟨2054,by decide⟩) 123 (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2054_valid endpointValue2055_valid endpointPass2054_4
private theorem n2054_0_0j10 : SpanFeatureComponent (atomOwner ⟨2054,by decide⟩) 123 (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2054_valid endpointValue2055_valid endpointPass2054_10
theorem atomReplay2054 : Numerics.SpanFeatureBounds (atomOwner ⟨2054,by decide⟩) (atomSpan ⟨2054,by decide⟩) (atomLeft ⟨2054,by decide⟩) (atomRight ⟨2054,by decide⟩) := by
  have hs : atomSpan ⟨2054,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2054,by decide⟩ = (⟨3488232943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2054,by decide⟩ = (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2054_0_0j0
  · exact n2054_0_0j1
  · exact n2054_0_0j2
  · exact n2054_0_0j3
  · exact n2054_0_0j4
  · exact n2054_0_0j5
  · exact n2054_0_0j6
  · exact n2054_0_0j7
  · exact n2054_0_0j8
  · exact n2054_0_0j9
  · exact n2054_0_0j10
private theorem n2055_0_0j0 : SpanFeatureComponent (atomOwner ⟨2055,by decide⟩) 123 (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) (⟨16149653,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2055_0_0v (by simp) n2055_0_0t0
private theorem n2055_0_0j1 : SpanFeatureComponent (atomOwner ⟨2055,by decide⟩) 123 (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) (⟨16149653,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2055_0_0v (by simp) n2055_0_0t1
private theorem n2055_0_0j2 : SpanFeatureComponent (atomOwner ⟨2055,by decide⟩) 123 (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) (⟨16149653,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2055_0_0v (by simp) n2055_0_0t2
private theorem n2055_0_0j3 : SpanFeatureComponent (atomOwner ⟨2055,by decide⟩) 123 (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) (⟨16149653,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2055_0_0v (by simp) n2055_0_0t3
private theorem n2055_0_0j5 : SpanFeatureComponent (atomOwner ⟨2055,by decide⟩) 123 (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) (⟨16149653,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2055_0_0v (by simp) n2055_0_0t5
private theorem n2055_0_0j6 : SpanFeatureComponent (atomOwner ⟨2055,by decide⟩) 123 (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) (⟨16149653,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2055_0_0v (fun _ => activeSpan123) n2055_0_0t6
private theorem n2055_0_0j7 : SpanFeatureComponent (atomOwner ⟨2055,by decide⟩) 123 (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) (⟨16149653,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2055_0_0v (by simp) n2055_0_0t7
private theorem n2055_0_0j8 : SpanFeatureComponent (atomOwner ⟨2055,by decide⟩) 123 (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) (⟨16149653,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2055_0_0v (by simp) n2055_0_0t8
private theorem n2055_0_0j9 : SpanFeatureComponent (atomOwner ⟨2055,by decide⟩) 123 (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) (⟨16149653,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2055_0_0v (by simp) n2055_0_0t9
private theorem n2055_0_0j4 : SpanFeatureComponent (atomOwner ⟨2055,by decide⟩) 123 (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) (⟨16149653,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2055_valid endpointValue2056_valid endpointPass2055_4
private theorem n2055_0_0j10 : SpanFeatureComponent (atomOwner ⟨2055,by decide⟩) 123 (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) (⟨16149653,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2055_valid endpointValue2056_valid endpointPass2055_10
theorem atomReplay2055 : Numerics.SpanFeatureBounds (atomOwner ⟨2055,by decide⟩) (atomSpan ⟨2055,by decide⟩) (atomLeft ⟨2055,by decide⟩) (atomRight ⟨2055,by decide⟩) := by
  have hs : atomSpan ⟨2055,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2055,by decide⟩ = (⟨27906231493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2055,by decide⟩ = (⟨16149653,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2055_0_0j0
  · exact n2055_0_0j1
  · exact n2055_0_0j2
  · exact n2055_0_0j3
  · exact n2055_0_0j4
  · exact n2055_0_0j5
  · exact n2055_0_0j6
  · exact n2055_0_0j7
  · exact n2055_0_0j8
  · exact n2055_0_0j9
  · exact n2055_0_0j10
private theorem n2056_0_0j0 : SpanFeatureComponent (atomOwner ⟨2056,by decide⟩) 123 (⟨16149653,26214400,by decide,by decide⟩ : ℚ) (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2056_0_0v (by simp) n2056_0_0t0
private theorem n2056_0_0j1 : SpanFeatureComponent (atomOwner ⟨2056,by decide⟩) 123 (⟨16149653,26214400,by decide,by decide⟩ : ℚ) (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2056_0_0v (by simp) n2056_0_0t1
private theorem n2056_0_0j2 : SpanFeatureComponent (atomOwner ⟨2056,by decide⟩) 123 (⟨16149653,26214400,by decide,by decide⟩ : ℚ) (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2056_0_0v (by simp) n2056_0_0t2
private theorem n2056_0_0j3 : SpanFeatureComponent (atomOwner ⟨2056,by decide⟩) 123 (⟨16149653,26214400,by decide,by decide⟩ : ℚ) (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2056_0_0v (by simp) n2056_0_0t3
private theorem n2056_0_0j5 : SpanFeatureComponent (atomOwner ⟨2056,by decide⟩) 123 (⟨16149653,26214400,by decide,by decide⟩ : ℚ) (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2056_0_0v (by simp) n2056_0_0t5
private theorem n2056_0_0j6 : SpanFeatureComponent (atomOwner ⟨2056,by decide⟩) 123 (⟨16149653,26214400,by decide,by decide⟩ : ℚ) (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2056_0_0v (fun _ => activeSpan123) n2056_0_0t6
private theorem n2056_0_0j7 : SpanFeatureComponent (atomOwner ⟨2056,by decide⟩) 123 (⟨16149653,26214400,by decide,by decide⟩ : ℚ) (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2056_0_0v (by simp) n2056_0_0t7
private theorem n2056_0_0j8 : SpanFeatureComponent (atomOwner ⟨2056,by decide⟩) 123 (⟨16149653,26214400,by decide,by decide⟩ : ℚ) (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2056_0_0v (by simp) n2056_0_0t8
private theorem n2056_0_0j9 : SpanFeatureComponent (atomOwner ⟨2056,by decide⟩) 123 (⟨16149653,26214400,by decide,by decide⟩ : ℚ) (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2056_0_0v (by simp) n2056_0_0t9
private theorem n2056_0_0j4 : SpanFeatureComponent (atomOwner ⟨2056,by decide⟩) 123 (⟨16149653,26214400,by decide,by decide⟩ : ℚ) (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2056_valid endpointValue2057_valid endpointPass2056_4
private theorem n2056_0_0j10 : SpanFeatureComponent (atomOwner ⟨2056,by decide⟩) 123 (⟨16149653,26214400,by decide,by decide⟩ : ℚ) (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2056_valid endpointValue2057_valid endpointPass2056_10
theorem atomReplay2056 : Numerics.SpanFeatureBounds (atomOwner ⟨2056,by decide⟩) (atomSpan ⟨2056,by decide⟩) (atomLeft ⟨2056,by decide⟩) (atomRight ⟨2056,by decide⟩) := by
  have hs : atomSpan ⟨2056,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2056,by decide⟩ = (⟨16149653,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2056,by decide⟩ = (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2056_0_0j0
  · exact n2056_0_0j1
  · exact n2056_0_0j2
  · exact n2056_0_0j3
  · exact n2056_0_0j4
  · exact n2056_0_0j5
  · exact n2056_0_0j6
  · exact n2056_0_0j7
  · exact n2056_0_0j8
  · exact n2056_0_0j9
  · exact n2056_0_0j10
private theorem n2057_0_0j0 : SpanFeatureComponent (atomOwner ⟨2057,by decide⟩) 123 (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2057_0_0v (by simp) n2057_0_0t0
private theorem n2057_0_0j1 : SpanFeatureComponent (atomOwner ⟨2057,by decide⟩) 123 (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2057_0_0v (by simp) n2057_0_0t1
private theorem n2057_0_0j2 : SpanFeatureComponent (atomOwner ⟨2057,by decide⟩) 123 (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2057_0_0v (by simp) n2057_0_0t2
private theorem n2057_0_0j3 : SpanFeatureComponent (atomOwner ⟨2057,by decide⟩) 123 (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2057_0_0v (by simp) n2057_0_0t3
private theorem n2057_0_0j5 : SpanFeatureComponent (atomOwner ⟨2057,by decide⟩) 123 (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2057_0_0v (by simp) n2057_0_0t5
private theorem n2057_0_0j6 : SpanFeatureComponent (atomOwner ⟨2057,by decide⟩) 123 (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2057_0_0v (fun _ => activeSpan123) n2057_0_0t6
private theorem n2057_0_0j7 : SpanFeatureComponent (atomOwner ⟨2057,by decide⟩) 123 (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2057_0_0v (by simp) n2057_0_0t7
private theorem n2057_0_0j8 : SpanFeatureComponent (atomOwner ⟨2057,by decide⟩) 123 (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2057_0_0v (by simp) n2057_0_0t8
private theorem n2057_0_0j9 : SpanFeatureComponent (atomOwner ⟨2057,by decide⟩) 123 (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2057_0_0v (by simp) n2057_0_0t9
private theorem n2057_0_0j4 : SpanFeatureComponent (atomOwner ⟨2057,by decide⟩) 123 (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2057_valid endpointValue2058_valid endpointPass2057_4
private theorem n2057_0_0j10 : SpanFeatureComponent (atomOwner ⟨2057,by decide⟩) 123 (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2057_valid endpointValue2058_valid endpointPass2057_10
theorem atomReplay2057 : Numerics.SpanFeatureBounds (atomOwner ⟨2057,by decide⟩) (atomSpan ⟨2057,by decide⟩) (atomLeft ⟨2057,by decide⟩) (atomRight ⟨2057,by decide⟩) := by
  have hs : atomSpan ⟨2057,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2057,by decide⟩ = (⟨27906970211,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2057,by decide⟩ = (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2057_0_0j0
  · exact n2057_0_0j1
  · exact n2057_0_0j2
  · exact n2057_0_0j3
  · exact n2057_0_0j4
  · exact n2057_0_0j5
  · exact n2057_0_0j6
  · exact n2057_0_0j7
  · exact n2057_0_0j8
  · exact n2057_0_0j9
  · exact n2057_0_0j10
private theorem n2058_0_0j0 : SpanFeatureComponent (atomOwner ⟨2058,by decide⟩) 123 (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2058_0_0v (by simp) n2058_0_0t0
private theorem n2058_0_0j1 : SpanFeatureComponent (atomOwner ⟨2058,by decide⟩) 123 (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2058_0_0v (by simp) n2058_0_0t1
private theorem n2058_0_0j2 : SpanFeatureComponent (atomOwner ⟨2058,by decide⟩) 123 (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2058_0_0v (by simp) n2058_0_0t2
private theorem n2058_0_0j3 : SpanFeatureComponent (atomOwner ⟨2058,by decide⟩) 123 (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2058_0_0v (by simp) n2058_0_0t3
private theorem n2058_0_0j5 : SpanFeatureComponent (atomOwner ⟨2058,by decide⟩) 123 (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2058_0_0v (by simp) n2058_0_0t5
private theorem n2058_0_0j6 : SpanFeatureComponent (atomOwner ⟨2058,by decide⟩) 123 (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2058_0_0v (fun _ => activeSpan123) n2058_0_0t6
private theorem n2058_0_0j7 : SpanFeatureComponent (atomOwner ⟨2058,by decide⟩) 123 (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2058_0_0v (by simp) n2058_0_0t7
private theorem n2058_0_0j8 : SpanFeatureComponent (atomOwner ⟨2058,by decide⟩) 123 (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2058_0_0v (by simp) n2058_0_0t8
private theorem n2058_0_0j9 : SpanFeatureComponent (atomOwner ⟨2058,by decide⟩) 123 (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2058_0_0v (by simp) n2058_0_0t9
private theorem n2058_0_0j4 : SpanFeatureComponent (atomOwner ⟨2058,by decide⟩) 123 (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2058_valid endpointValue2059_valid endpointPass2058_4
private theorem n2058_0_0j10 : SpanFeatureComponent (atomOwner ⟨2058,by decide⟩) 123 (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2058_valid endpointValue2059_valid endpointPass2058_10
theorem atomReplay2058 : Numerics.SpanFeatureBounds (atomOwner ⟨2058,by decide⟩) (atomSpan ⟨2058,by decide⟩) (atomLeft ⟨2058,by decide⟩) (atomRight ⟨2058,by decide⟩) := by
  have hs : atomSpan ⟨2058,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2058,by decide⟩ = (⟨3488417621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2058,by decide⟩ = (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2058_0_0j0
  · exact n2058_0_0j1
  · exact n2058_0_0j2
  · exact n2058_0_0j3
  · exact n2058_0_0j4
  · exact n2058_0_0j5
  · exact n2058_0_0j6
  · exact n2058_0_0j7
  · exact n2058_0_0j8
  · exact n2058_0_0j9
  · exact n2058_0_0j10
private theorem n2059_0_0j0 : SpanFeatureComponent (atomOwner ⟨2059,by decide⟩) 123 (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) (⟨54507979,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2059_0_0v (by simp) n2059_0_0t0
private theorem n2059_0_0j1 : SpanFeatureComponent (atomOwner ⟨2059,by decide⟩) 123 (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) (⟨54507979,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2059_0_0v (by simp) n2059_0_0t1
private theorem n2059_0_0j2 : SpanFeatureComponent (atomOwner ⟨2059,by decide⟩) 123 (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) (⟨54507979,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2059_0_0v (by simp) n2059_0_0t2
private theorem n2059_0_0j3 : SpanFeatureComponent (atomOwner ⟨2059,by decide⟩) 123 (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) (⟨54507979,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2059_0_0v (by simp) n2059_0_0t3
private theorem n2059_0_0j5 : SpanFeatureComponent (atomOwner ⟨2059,by decide⟩) 123 (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) (⟨54507979,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2059_0_0v (by simp) n2059_0_0t5
private theorem n2059_0_0j6 : SpanFeatureComponent (atomOwner ⟨2059,by decide⟩) 123 (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) (⟨54507979,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2059_0_0v (fun _ => activeSpan123) n2059_0_0t6
private theorem n2059_0_0j7 : SpanFeatureComponent (atomOwner ⟨2059,by decide⟩) 123 (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) (⟨54507979,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2059_0_0v (by simp) n2059_0_0t7
private theorem n2059_0_0j8 : SpanFeatureComponent (atomOwner ⟨2059,by decide⟩) 123 (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) (⟨54507979,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2059_0_0v (by simp) n2059_0_0t8
private theorem n2059_0_0j9 : SpanFeatureComponent (atomOwner ⟨2059,by decide⟩) 123 (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) (⟨54507979,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2059_0_0v (by simp) n2059_0_0t9
private theorem n2059_0_0j4 : SpanFeatureComponent (atomOwner ⟨2059,by decide⟩) 123 (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) (⟨54507979,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2059_valid endpointValue2060_valid endpointPass2059_4
private theorem n2059_0_0j10 : SpanFeatureComponent (atomOwner ⟨2059,by decide⟩) 123 (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) (⟨54507979,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2059_valid endpointValue2060_valid endpointPass2059_10
theorem atomReplay2059 : Numerics.SpanFeatureBounds (atomOwner ⟨2059,by decide⟩) (atomSpan ⟨2059,by decide⟩) (atomLeft ⟨2059,by decide⟩) (atomRight ⟨2059,by decide⟩) := by
  have hs : atomSpan ⟨2059,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2059,by decide⟩ = (⟨1033618987,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2059,by decide⟩ = (⟨54507979,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2059_0_0j0
  · exact n2059_0_0j1
  · exact n2059_0_0j2
  · exact n2059_0_0j3
  · exact n2059_0_0j4
  · exact n2059_0_0j5
  · exact n2059_0_0j6
  · exact n2059_0_0j7
  · exact n2059_0_0j8
  · exact n2059_0_0j9
  · exact n2059_0_0j10
private theorem n2060_0_0j0 : SpanFeatureComponent (atomOwner ⟨2060,by decide⟩) 123 (⟨54507979,88473600,by decide,by decide⟩ : ℚ) (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2060_0_0v (by simp) n2060_0_0t0
private theorem n2060_0_0j1 : SpanFeatureComponent (atomOwner ⟨2060,by decide⟩) 123 (⟨54507979,88473600,by decide,by decide⟩ : ℚ) (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2060_0_0v (by simp) n2060_0_0t1
private theorem n2060_0_0j2 : SpanFeatureComponent (atomOwner ⟨2060,by decide⟩) 123 (⟨54507979,88473600,by decide,by decide⟩ : ℚ) (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2060_0_0v (by simp) n2060_0_0t2
private theorem n2060_0_0j3 : SpanFeatureComponent (atomOwner ⟨2060,by decide⟩) 123 (⟨54507979,88473600,by decide,by decide⟩ : ℚ) (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2060_0_0v (by simp) n2060_0_0t3
private theorem n2060_0_0j5 : SpanFeatureComponent (atomOwner ⟨2060,by decide⟩) 123 (⟨54507979,88473600,by decide,by decide⟩ : ℚ) (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2060_0_0v (by simp) n2060_0_0t5
private theorem n2060_0_0j6 : SpanFeatureComponent (atomOwner ⟨2060,by decide⟩) 123 (⟨54507979,88473600,by decide,by decide⟩ : ℚ) (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2060_0_0v (fun _ => activeSpan123) n2060_0_0t6
private theorem n2060_0_0j7 : SpanFeatureComponent (atomOwner ⟨2060,by decide⟩) 123 (⟨54507979,88473600,by decide,by decide⟩ : ℚ) (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2060_0_0v (by simp) n2060_0_0t7
private theorem n2060_0_0j8 : SpanFeatureComponent (atomOwner ⟨2060,by decide⟩) 123 (⟨54507979,88473600,by decide,by decide⟩ : ℚ) (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2060_0_0v (by simp) n2060_0_0t8
private theorem n2060_0_0j9 : SpanFeatureComponent (atomOwner ⟨2060,by decide⟩) 123 (⟨54507979,88473600,by decide,by decide⟩ : ℚ) (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2060_0_0v (by simp) n2060_0_0t9
private theorem n2060_0_0j4 : SpanFeatureComponent (atomOwner ⟨2060,by decide⟩) 123 (⟨54507979,88473600,by decide,by decide⟩ : ℚ) (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2060_valid endpointValue2061_valid endpointPass2060_4
private theorem n2060_0_0j10 : SpanFeatureComponent (atomOwner ⟨2060,by decide⟩) 123 (⟨54507979,88473600,by decide,by decide⟩ : ℚ) (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2060_valid endpointValue2061_valid endpointPass2060_10
theorem atomReplay2060 : Numerics.SpanFeatureBounds (atomOwner ⟨2060,by decide⟩) (atomSpan ⟨2060,by decide⟩) (atomLeft ⟨2060,by decide⟩) (atomRight ⟨2060,by decide⟩) := by
  have hs : atomSpan ⟨2060,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2060,by decide⟩ = (⟨54507979,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2060,by decide⟩ = (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2060_0_0j0
  · exact n2060_0_0j1
  · exact n2060_0_0j2
  · exact n2060_0_0j3
  · exact n2060_0_0j4
  · exact n2060_0_0j5
  · exact n2060_0_0j6
  · exact n2060_0_0j7
  · exact n2060_0_0j8
  · exact n2060_0_0j9
  · exact n2060_0_0j10
private theorem n2061_0_0j0 : SpanFeatureComponent (atomOwner ⟨2061,by decide⟩) 123 (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) (⟨129207561,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2061_0_0v (by simp) n2061_0_0t0
private theorem n2061_0_0j1 : SpanFeatureComponent (atomOwner ⟨2061,by decide⟩) 123 (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) (⟨129207561,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2061_0_0v (by simp) n2061_0_0t1
private theorem n2061_0_0j2 : SpanFeatureComponent (atomOwner ⟨2061,by decide⟩) 123 (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) (⟨129207561,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2061_0_0v (by simp) n2061_0_0t2
private theorem n2061_0_0j3 : SpanFeatureComponent (atomOwner ⟨2061,by decide⟩) 123 (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) (⟨129207561,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2061_0_0v (by simp) n2061_0_0t3
private theorem n2061_0_0j5 : SpanFeatureComponent (atomOwner ⟨2061,by decide⟩) 123 (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) (⟨129207561,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2061_0_0v (by simp) n2061_0_0t5
private theorem n2061_0_0j6 : SpanFeatureComponent (atomOwner ⟨2061,by decide⟩) 123 (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) (⟨129207561,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2061_0_0v (fun _ => activeSpan123) n2061_0_0t6
private theorem n2061_0_0j7 : SpanFeatureComponent (atomOwner ⟨2061,by decide⟩) 123 (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) (⟨129207561,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2061_0_0v (by simp) n2061_0_0t7
private theorem n2061_0_0j8 : SpanFeatureComponent (atomOwner ⟨2061,by decide⟩) 123 (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) (⟨129207561,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2061_0_0v (by simp) n2061_0_0t8
private theorem n2061_0_0j9 : SpanFeatureComponent (atomOwner ⟨2061,by decide⟩) 123 (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) (⟨129207561,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2061_0_0v (by simp) n2061_0_0t9
private theorem n2061_0_0j4 : SpanFeatureComponent (atomOwner ⟨2061,by decide⟩) 123 (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) (⟨129207561,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2061_valid endpointValue2062_valid endpointPass2061_4
private theorem n2061_0_0j10 : SpanFeatureComponent (atomOwner ⟨2061,by decide⟩) 123 (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) (⟨129207561,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2061_valid endpointValue2062_valid endpointPass2061_10
theorem atomReplay2061 : Numerics.SpanFeatureBounds (atomOwner ⟨2061,by decide⟩) (atomSpan ⟨2061,by decide⟩) (atomLeft ⟨2061,by decide⟩) (atomRight ⟨2061,by decide⟩) := by
  have hs : atomSpan ⟨2061,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2061,by decide⟩ = (⟨27908458759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2061,by decide⟩ = (⟨129207561,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2061_0_0j0
  · exact n2061_0_0j1
  · exact n2061_0_0j2
  · exact n2061_0_0j3
  · exact n2061_0_0j4
  · exact n2061_0_0j5
  · exact n2061_0_0j6
  · exact n2061_0_0j7
  · exact n2061_0_0j8
  · exact n2061_0_0j9
  · exact n2061_0_0j10
private theorem n2062_0_0j0 : SpanFeatureComponent (atomOwner ⟨2062,by decide⟩) 123 (⟨129207561,209715200,by decide,by decide⟩ : ℚ) (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2062_0_0v (by simp) n2062_0_0t0
private theorem n2062_0_0j1 : SpanFeatureComponent (atomOwner ⟨2062,by decide⟩) 123 (⟨129207561,209715200,by decide,by decide⟩ : ℚ) (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2062_0_0v (by simp) n2062_0_0t1
private theorem n2062_0_0j2 : SpanFeatureComponent (atomOwner ⟨2062,by decide⟩) 123 (⟨129207561,209715200,by decide,by decide⟩ : ℚ) (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2062_0_0v (by simp) n2062_0_0t2
private theorem n2062_0_0j3 : SpanFeatureComponent (atomOwner ⟨2062,by decide⟩) 123 (⟨129207561,209715200,by decide,by decide⟩ : ℚ) (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2062_0_0v (by simp) n2062_0_0t3
private theorem n2062_0_0j5 : SpanFeatureComponent (atomOwner ⟨2062,by decide⟩) 123 (⟨129207561,209715200,by decide,by decide⟩ : ℚ) (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2062_0_0v (by simp) n2062_0_0t5
private theorem n2062_0_0j6 : SpanFeatureComponent (atomOwner ⟨2062,by decide⟩) 123 (⟨129207561,209715200,by decide,by decide⟩ : ℚ) (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2062_0_0v (fun _ => activeSpan123) n2062_0_0t6
private theorem n2062_0_0j7 : SpanFeatureComponent (atomOwner ⟨2062,by decide⟩) 123 (⟨129207561,209715200,by decide,by decide⟩ : ℚ) (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2062_0_0v (by simp) n2062_0_0t7
private theorem n2062_0_0j8 : SpanFeatureComponent (atomOwner ⟨2062,by decide⟩) 123 (⟨129207561,209715200,by decide,by decide⟩ : ℚ) (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2062_0_0v (by simp) n2062_0_0t8
private theorem n2062_0_0j9 : SpanFeatureComponent (atomOwner ⟨2062,by decide⟩) 123 (⟨129207561,209715200,by decide,by decide⟩ : ℚ) (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2062_0_0v (by simp) n2062_0_0t9
private theorem n2062_0_0j4 : SpanFeatureComponent (atomOwner ⟨2062,by decide⟩) 123 (⟨129207561,209715200,by decide,by decide⟩ : ℚ) (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2062_valid endpointValue2063_valid endpointPass2062_4
private theorem n2062_0_0j10 : SpanFeatureComponent (atomOwner ⟨2062,by decide⟩) 123 (⟨129207561,209715200,by decide,by decide⟩ : ℚ) (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2062_valid endpointValue2063_valid endpointPass2062_10
theorem atomReplay2062 : Numerics.SpanFeatureBounds (atomOwner ⟨2062,by decide⟩) (atomSpan ⟨2062,by decide⟩) (atomLeft ⟨2062,by decide⟩) (atomRight ⟨2062,by decide⟩) := by
  have hs : atomSpan ⟨2062,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2062,by decide⟩ = (⟨129207561,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2062,by decide⟩ = (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2062_0_0j0
  · exact n2062_0_0j1
  · exact n2062_0_0j2
  · exact n2062_0_0j3
  · exact n2062_0_0j4
  · exact n2062_0_0j5
  · exact n2062_0_0j6
  · exact n2062_0_0j7
  · exact n2062_0_0j8
  · exact n2062_0_0j9
  · exact n2062_0_0j10
private theorem n2063_0_0j0 : SpanFeatureComponent (atomOwner ⟨2063,by decide⟩) 123 (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) (⟨436087261,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2063_0_0v (by simp) n2063_0_0t0
private theorem n2063_0_0j1 : SpanFeatureComponent (atomOwner ⟨2063,by decide⟩) 123 (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) (⟨436087261,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2063_0_0v (by simp) n2063_0_0t1
private theorem n2063_0_0j2 : SpanFeatureComponent (atomOwner ⟨2063,by decide⟩) 123 (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) (⟨436087261,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2063_0_0v (by simp) n2063_0_0t2
private theorem n2063_0_0j3 : SpanFeatureComponent (atomOwner ⟨2063,by decide⟩) 123 (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) (⟨436087261,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2063_0_0v (by simp) n2063_0_0t3
private theorem n2063_0_0j5 : SpanFeatureComponent (atomOwner ⟨2063,by decide⟩) 123 (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) (⟨436087261,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2063_0_0v (by simp) n2063_0_0t5
private theorem n2063_0_0j6 : SpanFeatureComponent (atomOwner ⟨2063,by decide⟩) 123 (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) (⟨436087261,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2063_0_0v (fun _ => activeSpan123) n2063_0_0t6
private theorem n2063_0_0j7 : SpanFeatureComponent (atomOwner ⟨2063,by decide⟩) 123 (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) (⟨436087261,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2063_0_0v (by simp) n2063_0_0t7
private theorem n2063_0_0j8 : SpanFeatureComponent (atomOwner ⟨2063,by decide⟩) 123 (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) (⟨436087261,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2063_0_0v (by simp) n2063_0_0t8
private theorem n2063_0_0j9 : SpanFeatureComponent (atomOwner ⟨2063,by decide⟩) 123 (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) (⟨436087261,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2063_0_0v (by simp) n2063_0_0t9
private theorem n2063_0_0j4 : SpanFeatureComponent (atomOwner ⟨2063,by decide⟩) 123 (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) (⟨436087261,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2063_valid endpointValue2064_valid endpointPass2063_4
private theorem n2063_0_0j10 : SpanFeatureComponent (atomOwner ⟨2063,by decide⟩) 123 (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) (⟨436087261,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2063_valid endpointValue2064_valid endpointPass2063_10
theorem atomReplay2063 : Numerics.SpanFeatureBounds (atomOwner ⟨2063,by decide⟩) (atomSpan ⟨2063,by decide⟩) (atomLeft ⟨2063,by decide⟩) (atomRight ⟨2063,by decide⟩) := by
  have hs : atomSpan ⟨2063,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2063,by decide⟩ = (⟨27909208493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2063,by decide⟩ = (⟨436087261,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2063_0_0j0
  · exact n2063_0_0j1
  · exact n2063_0_0j2
  · exact n2063_0_0j3
  · exact n2063_0_0j4
  · exact n2063_0_0j5
  · exact n2063_0_0j6
  · exact n2063_0_0j7
  · exact n2063_0_0j8
  · exact n2063_0_0j9
  · exact n2063_0_0j10
private theorem n2064_0_0j0 : SpanFeatureComponent (atomOwner ⟨2064,by decide⟩) 123 (⟨436087261,707788800,by decide,by decide⟩ : ℚ) (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2064_0_0v (by simp) n2064_0_0t0
private theorem n2064_0_0j1 : SpanFeatureComponent (atomOwner ⟨2064,by decide⟩) 123 (⟨436087261,707788800,by decide,by decide⟩ : ℚ) (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2064_0_0v (by simp) n2064_0_0t1
private theorem n2064_0_0j2 : SpanFeatureComponent (atomOwner ⟨2064,by decide⟩) 123 (⟨436087261,707788800,by decide,by decide⟩ : ℚ) (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2064_0_0v (by simp) n2064_0_0t2
private theorem n2064_0_0j3 : SpanFeatureComponent (atomOwner ⟨2064,by decide⟩) 123 (⟨436087261,707788800,by decide,by decide⟩ : ℚ) (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2064_0_0v (by simp) n2064_0_0t3
private theorem n2064_0_0j5 : SpanFeatureComponent (atomOwner ⟨2064,by decide⟩) 123 (⟨436087261,707788800,by decide,by decide⟩ : ℚ) (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2064_0_0v (by simp) n2064_0_0t5
private theorem n2064_0_0j6 : SpanFeatureComponent (atomOwner ⟨2064,by decide⟩) 123 (⟨436087261,707788800,by decide,by decide⟩ : ℚ) (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2064_0_0v (fun _ => activeSpan123) n2064_0_0t6
private theorem n2064_0_0j7 : SpanFeatureComponent (atomOwner ⟨2064,by decide⟩) 123 (⟨436087261,707788800,by decide,by decide⟩ : ℚ) (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2064_0_0v (by simp) n2064_0_0t7
private theorem n2064_0_0j8 : SpanFeatureComponent (atomOwner ⟨2064,by decide⟩) 123 (⟨436087261,707788800,by decide,by decide⟩ : ℚ) (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2064_0_0v (by simp) n2064_0_0t8
private theorem n2064_0_0j9 : SpanFeatureComponent (atomOwner ⟨2064,by decide⟩) 123 (⟨436087261,707788800,by decide,by decide⟩ : ℚ) (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2064_0_0v (by simp) n2064_0_0t9
private theorem n2064_0_0j4 : SpanFeatureComponent (atomOwner ⟨2064,by decide⟩) 123 (⟨436087261,707788800,by decide,by decide⟩ : ℚ) (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2064_valid endpointValue2065_valid endpointPass2064_4
private theorem n2064_0_0j10 : SpanFeatureComponent (atomOwner ⟨2064,by decide⟩) 123 (⟨436087261,707788800,by decide,by decide⟩ : ℚ) (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2064_valid endpointValue2065_valid endpointPass2064_10
theorem atomReplay2064 : Numerics.SpanFeatureBounds (atomOwner ⟨2064,by decide⟩) (atomSpan ⟨2064,by decide⟩) (atomLeft ⟨2064,by decide⟩) (atomRight ⟨2064,by decide⟩) := by
  have hs : atomSpan ⟨2064,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2064,by decide⟩ = (⟨436087261,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2064,by decide⟩ = (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2064_0_0j0
  · exact n2064_0_0j1
  · exact n2064_0_0j2
  · exact n2064_0_0j3
  · exact n2064_0_0j4
  · exact n2064_0_0j5
  · exact n2064_0_0j6
  · exact n2064_0_0j7
  · exact n2064_0_0j8
  · exact n2064_0_0j9
  · exact n2064_0_0j10
private theorem n2065_0_0j0 : SpanFeatureComponent (atomOwner ⟨2065,by decide⟩) 123 (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2065_0_0v (by simp) n2065_0_0t0
private theorem n2065_0_0j1 : SpanFeatureComponent (atomOwner ⟨2065,by decide⟩) 123 (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2065_0_0v (by simp) n2065_0_0t1
private theorem n2065_0_0j2 : SpanFeatureComponent (atomOwner ⟨2065,by decide⟩) 123 (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2065_0_0v (by simp) n2065_0_0t2
private theorem n2065_0_0j3 : SpanFeatureComponent (atomOwner ⟨2065,by decide⟩) 123 (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2065_0_0v (by simp) n2065_0_0t3
private theorem n2065_0_0j5 : SpanFeatureComponent (atomOwner ⟨2065,by decide⟩) 123 (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2065_0_0v (by simp) n2065_0_0t5
private theorem n2065_0_0j6 : SpanFeatureComponent (atomOwner ⟨2065,by decide⟩) 123 (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2065_0_0v (fun _ => activeSpan123) n2065_0_0t6
private theorem n2065_0_0j7 : SpanFeatureComponent (atomOwner ⟨2065,by decide⟩) 123 (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2065_0_0v (by simp) n2065_0_0t7
private theorem n2065_0_0j8 : SpanFeatureComponent (atomOwner ⟨2065,by decide⟩) 123 (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2065_0_0v (by simp) n2065_0_0t8
private theorem n2065_0_0j9 : SpanFeatureComponent (atomOwner ⟨2065,by decide⟩) 123 (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2065_0_0v (by simp) n2065_0_0t9
private theorem n2065_0_0j4 : SpanFeatureComponent (atomOwner ⟨2065,by decide⟩) 123 (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2065_valid endpointValue2066_valid endpointPass2065_4
private theorem n2065_0_0j10 : SpanFeatureComponent (atomOwner ⟨2065,by decide⟩) 123 (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2065_valid endpointValue2066_valid endpointPass2065_10
theorem atomReplay2065 : Numerics.SpanFeatureBounds (atomOwner ⟨2065,by decide⟩) (atomSpan ⟨2065,by decide⟩) (atomLeft ⟨2065,by decide⟩) (atomRight ⟨2065,by decide⟩) := by
  have hs : atomSpan ⟨2065,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2065,by decide⟩ = (⟨1033702289,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2065,by decide⟩ = (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2065_0_0j0
  · exact n2065_0_0j1
  · exact n2065_0_0j2
  · exact n2065_0_0j3
  · exact n2065_0_0j4
  · exact n2065_0_0j5
  · exact n2065_0_0j6
  · exact n2065_0_0j7
  · exact n2065_0_0j8
  · exact n2065_0_0j9
  · exact n2065_0_0j10
private theorem n2066_0_0j0 : SpanFeatureComponent (atomOwner ⟨2066,by decide⟩) 123 (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2066_0_0v (by simp) n2066_0_0t0
private theorem n2066_0_0j1 : SpanFeatureComponent (atomOwner ⟨2066,by decide⟩) 123 (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2066_0_0v (by simp) n2066_0_0t1
private theorem n2066_0_0j2 : SpanFeatureComponent (atomOwner ⟨2066,by decide⟩) 123 (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2066_0_0v (by simp) n2066_0_0t2
private theorem n2066_0_0j3 : SpanFeatureComponent (atomOwner ⟨2066,by decide⟩) 123 (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2066_0_0v (by simp) n2066_0_0t3
private theorem n2066_0_0j5 : SpanFeatureComponent (atomOwner ⟨2066,by decide⟩) 123 (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2066_0_0v (by simp) n2066_0_0t5
private theorem n2066_0_0j6 : SpanFeatureComponent (atomOwner ⟨2066,by decide⟩) 123 (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2066_0_0v (fun _ => activeSpan123) n2066_0_0t6
private theorem n2066_0_0j7 : SpanFeatureComponent (atomOwner ⟨2066,by decide⟩) 123 (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2066_0_0v (by simp) n2066_0_0t7
private theorem n2066_0_0j8 : SpanFeatureComponent (atomOwner ⟨2066,by decide⟩) 123 (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2066_0_0v (by simp) n2066_0_0t8
private theorem n2066_0_0j9 : SpanFeatureComponent (atomOwner ⟨2066,by decide⟩) 123 (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2066_0_0v (by simp) n2066_0_0t9
private theorem n2066_0_0j4 : SpanFeatureComponent (atomOwner ⟨2066,by decide⟩) 123 (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2066_valid endpointValue2067_valid endpointPass2066_4
private theorem n2066_0_0j10 : SpanFeatureComponent (atomOwner ⟨2066,by decide⟩) 123 (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2066_valid endpointValue2067_valid endpointPass2066_10
theorem atomReplay2066 : Numerics.SpanFeatureBounds (atomOwner ⟨2066,by decide⟩) (atomSpan ⟨2066,by decide⟩) (atomLeft ⟨2066,by decide⟩) (atomRight ⟨2066,by decide⟩) := by
  have hs : atomSpan ⟨2066,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2066,by decide⟩ = (⟨3488792473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2066,by decide⟩ = (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2066_0_0j0
  · exact n2066_0_0j1
  · exact n2066_0_0j2
  · exact n2066_0_0j3
  · exact n2066_0_0j4
  · exact n2066_0_0j5
  · exact n2066_0_0j6
  · exact n2066_0_0j7
  · exact n2066_0_0j8
  · exact n2066_0_0j9
  · exact n2066_0_0j10
private theorem n2067_0_0j0 : SpanFeatureComponent (atomOwner ⟨2067,by decide⟩) 123 (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) (⟨252379,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2067_0_0v (by simp) n2067_0_0t0
private theorem n2067_0_0j1 : SpanFeatureComponent (atomOwner ⟨2067,by decide⟩) 123 (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) (⟨252379,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2067_0_0v (by simp) n2067_0_0t1
private theorem n2067_0_0j2 : SpanFeatureComponent (atomOwner ⟨2067,by decide⟩) 123 (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) (⟨252379,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2067_0_0v (by simp) n2067_0_0t2
private theorem n2067_0_0j3 : SpanFeatureComponent (atomOwner ⟨2067,by decide⟩) 123 (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) (⟨252379,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2067_0_0v (by simp) n2067_0_0t3
private theorem n2067_0_0j5 : SpanFeatureComponent (atomOwner ⟨2067,by decide⟩) 123 (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) (⟨252379,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2067_0_0v (by simp) n2067_0_0t5
private theorem n2067_0_0j6 : SpanFeatureComponent (atomOwner ⟨2067,by decide⟩) 123 (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) (⟨252379,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2067_0_0v (fun _ => activeSpan123) n2067_0_0t6
private theorem n2067_0_0j7 : SpanFeatureComponent (atomOwner ⟨2067,by decide⟩) 123 (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) (⟨252379,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2067_0_0v (by simp) n2067_0_0t7
private theorem n2067_0_0j8 : SpanFeatureComponent (atomOwner ⟨2067,by decide⟩) 123 (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) (⟨252379,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2067_0_0v (by simp) n2067_0_0t8
private theorem n2067_0_0j9 : SpanFeatureComponent (atomOwner ⟨2067,by decide⟩) 123 (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) (⟨252379,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2067_0_0v (by simp) n2067_0_0t9
private theorem n2067_0_0j4 : SpanFeatureComponent (atomOwner ⟨2067,by decide⟩) 123 (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) (⟨252379,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2067_valid endpointValue2068_valid endpointPass2067_4
private theorem n2067_0_0j10 : SpanFeatureComponent (atomOwner ⟨2067,by decide⟩) 123 (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) (⟨252379,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2067_valid endpointValue2068_valid endpointPass2067_10
theorem atomReplay2067 : Numerics.SpanFeatureBounds (atomOwner ⟨2067,by decide⟩) (atomSpan ⟨2067,by decide⟩) (atomLeft ⟨2067,by decide⟩) (atomRight ⟨2067,by decide⟩) := by
  have hs : atomSpan ⟨2067,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2067,by decide⟩ = (⟨27910718641,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2067,by decide⟩ = (⟨252379,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2067_0_0j0
  · exact n2067_0_0j1
  · exact n2067_0_0j2
  · exact n2067_0_0j3
  · exact n2067_0_0j4
  · exact n2067_0_0j5
  · exact n2067_0_0j6
  · exact n2067_0_0j7
  · exact n2067_0_0j8
  · exact n2067_0_0j9
  · exact n2067_0_0j10
private theorem n2068_0_0j0 : SpanFeatureComponent (atomOwner ⟨2068,by decide⟩) 123 (⟨252379,409600,by decide,by decide⟩ : ℚ) (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2068_0_0v (by simp) n2068_0_0t0
private theorem n2068_0_0j1 : SpanFeatureComponent (atomOwner ⟨2068,by decide⟩) 123 (⟨252379,409600,by decide,by decide⟩ : ℚ) (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2068_0_0v (by simp) n2068_0_0t1
private theorem n2068_0_0j2 : SpanFeatureComponent (atomOwner ⟨2068,by decide⟩) 123 (⟨252379,409600,by decide,by decide⟩ : ℚ) (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2068_0_0v (by simp) n2068_0_0t2
private theorem n2068_0_0j3 : SpanFeatureComponent (atomOwner ⟨2068,by decide⟩) 123 (⟨252379,409600,by decide,by decide⟩ : ℚ) (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2068_0_0v (by simp) n2068_0_0t3
private theorem n2068_0_0j5 : SpanFeatureComponent (atomOwner ⟨2068,by decide⟩) 123 (⟨252379,409600,by decide,by decide⟩ : ℚ) (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2068_0_0v (by simp) n2068_0_0t5
private theorem n2068_0_0j6 : SpanFeatureComponent (atomOwner ⟨2068,by decide⟩) 123 (⟨252379,409600,by decide,by decide⟩ : ℚ) (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2068_0_0v (fun _ => activeSpan123) n2068_0_0t6
private theorem n2068_0_0j7 : SpanFeatureComponent (atomOwner ⟨2068,by decide⟩) 123 (⟨252379,409600,by decide,by decide⟩ : ℚ) (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2068_0_0v (by simp) n2068_0_0t7
private theorem n2068_0_0j8 : SpanFeatureComponent (atomOwner ⟨2068,by decide⟩) 123 (⟨252379,409600,by decide,by decide⟩ : ℚ) (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2068_0_0v (by simp) n2068_0_0t8
private theorem n2068_0_0j9 : SpanFeatureComponent (atomOwner ⟨2068,by decide⟩) 123 (⟨252379,409600,by decide,by decide⟩ : ℚ) (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2068_0_0v (by simp) n2068_0_0t9
private theorem n2068_0_0j4 : SpanFeatureComponent (atomOwner ⟨2068,by decide⟩) 123 (⟨252379,409600,by decide,by decide⟩ : ℚ) (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2068_valid endpointValue2069_valid endpointPass2068_4
private theorem n2068_0_0j10 : SpanFeatureComponent (atomOwner ⟨2068,by decide⟩) 123 (⟨252379,409600,by decide,by decide⟩ : ℚ) (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2068_valid endpointValue2069_valid endpointPass2068_10
theorem atomReplay2068 : Numerics.SpanFeatureBounds (atomOwner ⟨2068,by decide⟩) (atomSpan ⟨2068,by decide⟩) (atomLeft ⟨2068,by decide⟩) (atomRight ⟨2068,by decide⟩) := by
  have hs : atomSpan ⟨2068,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2068,by decide⟩ = (⟨252379,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2068,by decide⟩ = (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2068_0_0j0
  · exact n2068_0_0j1
  · exact n2068_0_0j2
  · exact n2068_0_0j3
  · exact n2068_0_0j4
  · exact n2068_0_0j5
  · exact n2068_0_0j6
  · exact n2068_0_0j7
  · exact n2068_0_0j8
  · exact n2068_0_0j9
  · exact n2068_0_0j10
private theorem n2069_0_0j0 : SpanFeatureComponent (atomOwner ⟨2069,by decide⟩) 123 (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2069_0_0v (by simp) n2069_0_0t0
private theorem n2069_0_0j1 : SpanFeatureComponent (atomOwner ⟨2069,by decide⟩) 123 (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2069_0_0v (by simp) n2069_0_0t1
private theorem n2069_0_0j2 : SpanFeatureComponent (atomOwner ⟨2069,by decide⟩) 123 (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2069_0_0v (by simp) n2069_0_0t2
private theorem n2069_0_0j3 : SpanFeatureComponent (atomOwner ⟨2069,by decide⟩) 123 (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2069_0_0v (by simp) n2069_0_0t3
private theorem n2069_0_0j5 : SpanFeatureComponent (atomOwner ⟨2069,by decide⟩) 123 (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2069_0_0v (by simp) n2069_0_0t5
private theorem n2069_0_0j6 : SpanFeatureComponent (atomOwner ⟨2069,by decide⟩) 123 (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2069_0_0v (fun _ => activeSpan123) n2069_0_0t6
private theorem n2069_0_0j7 : SpanFeatureComponent (atomOwner ⟨2069,by decide⟩) 123 (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2069_0_0v (by simp) n2069_0_0t7
private theorem n2069_0_0j8 : SpanFeatureComponent (atomOwner ⟨2069,by decide⟩) 123 (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2069_0_0v (by simp) n2069_0_0t8
private theorem n2069_0_0j9 : SpanFeatureComponent (atomOwner ⟨2069,by decide⟩) 123 (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2069_0_0v (by simp) n2069_0_0t9
private theorem n2069_0_0j4 : SpanFeatureComponent (atomOwner ⟨2069,by decide⟩) 123 (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2069_valid endpointValue2070_valid endpointPass2069_4
private theorem n2069_0_0j10 : SpanFeatureComponent (atomOwner ⟨2069,by decide⟩) 123 (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2069_valid endpointValue2070_valid endpointPass2069_10
theorem atomReplay2069 : Numerics.SpanFeatureBounds (atomOwner ⟨2069,by decide⟩) (atomSpan ⟨2069,by decide⟩) (atomLeft ⟨2069,by decide⟩) (atomRight ⟨2069,by decide⟩) := by
  have hs : atomSpan ⟨2069,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2069,by decide⟩ = (⟨27911478959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2069,by decide⟩ = (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2069_0_0j0
  · exact n2069_0_0j1
  · exact n2069_0_0j2
  · exact n2069_0_0j3
  · exact n2069_0_0j4
  · exact n2069_0_0j5
  · exact n2069_0_0j6
  · exact n2069_0_0j7
  · exact n2069_0_0j8
  · exact n2069_0_0j9
  · exact n2069_0_0j10
private theorem n2070_0_0j0 : SpanFeatureComponent (atomOwner ⟨2070,by decide⟩) 123 (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2070_0_0v (by simp) n2070_0_0t0
private theorem n2070_0_0j1 : SpanFeatureComponent (atomOwner ⟨2070,by decide⟩) 123 (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2070_0_0v (by simp) n2070_0_0t1
private theorem n2070_0_0j2 : SpanFeatureComponent (atomOwner ⟨2070,by decide⟩) 123 (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2070_0_0v (by simp) n2070_0_0t2
private theorem n2070_0_0j3 : SpanFeatureComponent (atomOwner ⟨2070,by decide⟩) 123 (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2070_0_0v (by simp) n2070_0_0t3
private theorem n2070_0_0j5 : SpanFeatureComponent (atomOwner ⟨2070,by decide⟩) 123 (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2070_0_0v (by simp) n2070_0_0t5
private theorem n2070_0_0j6 : SpanFeatureComponent (atomOwner ⟨2070,by decide⟩) 123 (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2070_0_0v (fun _ => activeSpan123) n2070_0_0t6
private theorem n2070_0_0j7 : SpanFeatureComponent (atomOwner ⟨2070,by decide⟩) 123 (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2070_0_0v (by simp) n2070_0_0t7
private theorem n2070_0_0j8 : SpanFeatureComponent (atomOwner ⟨2070,by decide⟩) 123 (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2070_0_0v (by simp) n2070_0_0t8
private theorem n2070_0_0j9 : SpanFeatureComponent (atomOwner ⟨2070,by decide⟩) 123 (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2070_0_0v (by simp) n2070_0_0t9
private theorem n2070_0_0j4 : SpanFeatureComponent (atomOwner ⟨2070,by decide⟩) 123 (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2070_valid endpointValue2071_valid endpointPass2070_4
private theorem n2070_0_0j10 : SpanFeatureComponent (atomOwner ⟨2070,by decide⟩) 123 (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2070_valid endpointValue2071_valid endpointPass2070_10
theorem atomReplay2070 : Numerics.SpanFeatureBounds (atomOwner ⟨2070,by decide⟩) (atomSpan ⟨2070,by decide⟩) (atomLeft ⟨2070,by decide⟩) (atomRight ⟨2070,by decide⟩) := by
  have hs : atomSpan ⟨2070,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2070,by decide⟩ = (⟨3488982551,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2070,by decide⟩ = (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2070_0_0j0
  · exact n2070_0_0j1
  · exact n2070_0_0j2
  · exact n2070_0_0j3
  · exact n2070_0_0j4
  · exact n2070_0_0j5
  · exact n2070_0_0j6
  · exact n2070_0_0j7
  · exact n2070_0_0j8
  · exact n2070_0_0j9
  · exact n2070_0_0j10
private theorem n2071_0_0j0 : SpanFeatureComponent (atomOwner ⟨2071,by decide⟩) 123 (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) (⟨436134779,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2071_0_0v (by simp) n2071_0_0t0
private theorem n2071_0_0j1 : SpanFeatureComponent (atomOwner ⟨2071,by decide⟩) 123 (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) (⟨436134779,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2071_0_0v (by simp) n2071_0_0t1
private theorem n2071_0_0j2 : SpanFeatureComponent (atomOwner ⟨2071,by decide⟩) 123 (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) (⟨436134779,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2071_0_0v (by simp) n2071_0_0t2
private theorem n2071_0_0j3 : SpanFeatureComponent (atomOwner ⟨2071,by decide⟩) 123 (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) (⟨436134779,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2071_0_0v (by simp) n2071_0_0t3
private theorem n2071_0_0j5 : SpanFeatureComponent (atomOwner ⟨2071,by decide⟩) 123 (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) (⟨436134779,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2071_0_0v (by simp) n2071_0_0t5
private theorem n2071_0_0j6 : SpanFeatureComponent (atomOwner ⟨2071,by decide⟩) 123 (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) (⟨436134779,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2071_0_0v (fun _ => activeSpan123) n2071_0_0t6
private theorem n2071_0_0j7 : SpanFeatureComponent (atomOwner ⟨2071,by decide⟩) 123 (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) (⟨436134779,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2071_0_0v (by simp) n2071_0_0t7
private theorem n2071_0_0j8 : SpanFeatureComponent (atomOwner ⟨2071,by decide⟩) 123 (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) (⟨436134779,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2071_0_0v (by simp) n2071_0_0t8
private theorem n2071_0_0j9 : SpanFeatureComponent (atomOwner ⟨2071,by decide⟩) 123 (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) (⟨436134779,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2071_0_0v (by simp) n2071_0_0t9
private theorem n2071_0_0j4 : SpanFeatureComponent (atomOwner ⟨2071,by decide⟩) 123 (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) (⟨436134779,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2071_valid endpointValue2072_valid endpointPass2071_4
private theorem n2071_0_0j10 : SpanFeatureComponent (atomOwner ⟨2071,by decide⟩) 123 (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) (⟨436134779,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2071_valid endpointValue2072_valid endpointPass2071_10
theorem atomReplay2071 : Numerics.SpanFeatureBounds (atomOwner ⟨2071,by decide⟩) (atomSpan ⟨2071,by decide⟩) (atomLeft ⟨2071,by decide⟩) (atomRight ⟨2071,by decide⟩) := by
  have hs : atomSpan ⟨2071,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2071,by decide⟩ = (⟨1033786767,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2071,by decide⟩ = (⟨436134779,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2071_0_0j0
  · exact n2071_0_0j1
  · exact n2071_0_0j2
  · exact n2071_0_0j3
  · exact n2071_0_0j4
  · exact n2071_0_0j5
  · exact n2071_0_0j6
  · exact n2071_0_0j7
  · exact n2071_0_0j8
  · exact n2071_0_0j9
  · exact n2071_0_0j10
private theorem n2072_0_0j0 : SpanFeatureComponent (atomOwner ⟨2072,by decide⟩) 123 (⟨436134779,707788800,by decide,by decide⟩ : ℚ) (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2072_0_0v (by simp) n2072_0_0t0
private theorem n2072_0_0j1 : SpanFeatureComponent (atomOwner ⟨2072,by decide⟩) 123 (⟨436134779,707788800,by decide,by decide⟩ : ℚ) (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2072_0_0v (by simp) n2072_0_0t1
private theorem n2072_0_0j2 : SpanFeatureComponent (atomOwner ⟨2072,by decide⟩) 123 (⟨436134779,707788800,by decide,by decide⟩ : ℚ) (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2072_0_0v (by simp) n2072_0_0t2
private theorem n2072_0_0j3 : SpanFeatureComponent (atomOwner ⟨2072,by decide⟩) 123 (⟨436134779,707788800,by decide,by decide⟩ : ℚ) (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2072_0_0v (by simp) n2072_0_0t3
private theorem n2072_0_0j5 : SpanFeatureComponent (atomOwner ⟨2072,by decide⟩) 123 (⟨436134779,707788800,by decide,by decide⟩ : ℚ) (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2072_0_0v (by simp) n2072_0_0t5
private theorem n2072_0_0j6 : SpanFeatureComponent (atomOwner ⟨2072,by decide⟩) 123 (⟨436134779,707788800,by decide,by decide⟩ : ℚ) (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2072_0_0v (fun _ => activeSpan123) n2072_0_0t6
private theorem n2072_0_0j7 : SpanFeatureComponent (atomOwner ⟨2072,by decide⟩) 123 (⟨436134779,707788800,by decide,by decide⟩ : ℚ) (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2072_0_0v (by simp) n2072_0_0t7
private theorem n2072_0_0j8 : SpanFeatureComponent (atomOwner ⟨2072,by decide⟩) 123 (⟨436134779,707788800,by decide,by decide⟩ : ℚ) (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2072_0_0v (by simp) n2072_0_0t8
private theorem n2072_0_0j9 : SpanFeatureComponent (atomOwner ⟨2072,by decide⟩) 123 (⟨436134779,707788800,by decide,by decide⟩ : ℚ) (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2072_0_0v (by simp) n2072_0_0t9
private theorem n2072_0_0j4 : SpanFeatureComponent (atomOwner ⟨2072,by decide⟩) 123 (⟨436134779,707788800,by decide,by decide⟩ : ℚ) (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2072_valid endpointValue2073_valid endpointPass2072_4
private theorem n2072_0_0j10 : SpanFeatureComponent (atomOwner ⟨2072,by decide⟩) 123 (⟨436134779,707788800,by decide,by decide⟩ : ℚ) (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2072_valid endpointValue2073_valid endpointPass2072_10
theorem atomReplay2072 : Numerics.SpanFeatureBounds (atomOwner ⟨2072,by decide⟩) (atomSpan ⟨2072,by decide⟩) (atomLeft ⟨2072,by decide⟩) (atomRight ⟨2072,by decide⟩) := by
  have hs : atomSpan ⟨2072,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2072,by decide⟩ = (⟨436134779,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2072,by decide⟩ = (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2072_0_0j0
  · exact n2072_0_0j1
  · exact n2072_0_0j2
  · exact n2072_0_0j3
  · exact n2072_0_0j4
  · exact n2072_0_0j5
  · exact n2072_0_0j6
  · exact n2072_0_0j7
  · exact n2072_0_0j8
  · exact n2072_0_0j9
  · exact n2072_0_0j10
private theorem n2073_0_0j0 : SpanFeatureComponent (atomOwner ⟨2073,by decide⟩) 123 (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) (⟨129228679,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2073_0_0v (by simp) n2073_0_0t0
private theorem n2073_0_0j1 : SpanFeatureComponent (atomOwner ⟨2073,by decide⟩) 123 (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) (⟨129228679,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2073_0_0v (by simp) n2073_0_0t1
private theorem n2073_0_0j2 : SpanFeatureComponent (atomOwner ⟨2073,by decide⟩) 123 (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) (⟨129228679,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2073_0_0v (by simp) n2073_0_0t2
private theorem n2073_0_0j3 : SpanFeatureComponent (atomOwner ⟨2073,by decide⟩) 123 (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) (⟨129228679,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2073_0_0v (by simp) n2073_0_0t3
private theorem n2073_0_0j5 : SpanFeatureComponent (atomOwner ⟨2073,by decide⟩) 123 (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) (⟨129228679,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2073_0_0v (by simp) n2073_0_0t5
private theorem n2073_0_0j6 : SpanFeatureComponent (atomOwner ⟨2073,by decide⟩) 123 (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) (⟨129228679,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2073_0_0v (fun _ => activeSpan123) n2073_0_0t6
private theorem n2073_0_0j7 : SpanFeatureComponent (atomOwner ⟨2073,by decide⟩) 123 (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) (⟨129228679,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2073_0_0v (by simp) n2073_0_0t7
private theorem n2073_0_0j8 : SpanFeatureComponent (atomOwner ⟨2073,by decide⟩) 123 (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) (⟨129228679,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2073_0_0v (by simp) n2073_0_0t8
private theorem n2073_0_0j9 : SpanFeatureComponent (atomOwner ⟨2073,by decide⟩) 123 (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) (⟨129228679,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2073_0_0v (by simp) n2073_0_0t9
private theorem n2073_0_0j4 : SpanFeatureComponent (atomOwner ⟨2073,by decide⟩) 123 (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) (⟨129228679,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2073_valid endpointValue2074_valid endpointPass2073_4
private theorem n2073_0_0j10 : SpanFeatureComponent (atomOwner ⟨2073,by decide⟩) 123 (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) (⟨129228679,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2073_valid endpointValue2074_valid endpointPass2073_10
theorem atomReplay2073 : Numerics.SpanFeatureBounds (atomOwner ⟨2073,by decide⟩) (atomSpan ⟨2073,by decide⟩) (atomLeft ⟨2073,by decide⟩) (atomRight ⟨2073,by decide⟩) := by
  have hs : atomSpan ⟨2073,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2073,by decide⟩ = (⟨27913009843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2073,by decide⟩ = (⟨129228679,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2073_0_0j0
  · exact n2073_0_0j1
  · exact n2073_0_0j2
  · exact n2073_0_0j3
  · exact n2073_0_0j4
  · exact n2073_0_0j5
  · exact n2073_0_0j6
  · exact n2073_0_0j7
  · exact n2073_0_0j8
  · exact n2073_0_0j9
  · exact n2073_0_0j10
private theorem n2074_0_0j0 : SpanFeatureComponent (atomOwner ⟨2074,by decide⟩) 123 (⟨129228679,209715200,by decide,by decide⟩ : ℚ) (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2074_0_0v (by simp) n2074_0_0t0
private theorem n2074_0_0j1 : SpanFeatureComponent (atomOwner ⟨2074,by decide⟩) 123 (⟨129228679,209715200,by decide,by decide⟩ : ℚ) (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2074_0_0v (by simp) n2074_0_0t1
private theorem n2074_0_0j2 : SpanFeatureComponent (atomOwner ⟨2074,by decide⟩) 123 (⟨129228679,209715200,by decide,by decide⟩ : ℚ) (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2074_0_0v (by simp) n2074_0_0t2
private theorem n2074_0_0j3 : SpanFeatureComponent (atomOwner ⟨2074,by decide⟩) 123 (⟨129228679,209715200,by decide,by decide⟩ : ℚ) (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2074_0_0v (by simp) n2074_0_0t3
private theorem n2074_0_0j5 : SpanFeatureComponent (atomOwner ⟨2074,by decide⟩) 123 (⟨129228679,209715200,by decide,by decide⟩ : ℚ) (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2074_0_0v (by simp) n2074_0_0t5
private theorem n2074_0_0j6 : SpanFeatureComponent (atomOwner ⟨2074,by decide⟩) 123 (⟨129228679,209715200,by decide,by decide⟩ : ℚ) (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2074_0_0v (fun _ => activeSpan123) n2074_0_0t6
private theorem n2074_0_0j7 : SpanFeatureComponent (atomOwner ⟨2074,by decide⟩) 123 (⟨129228679,209715200,by decide,by decide⟩ : ℚ) (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2074_0_0v (by simp) n2074_0_0t7
private theorem n2074_0_0j8 : SpanFeatureComponent (atomOwner ⟨2074,by decide⟩) 123 (⟨129228679,209715200,by decide,by decide⟩ : ℚ) (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2074_0_0v (by simp) n2074_0_0t8
private theorem n2074_0_0j9 : SpanFeatureComponent (atomOwner ⟨2074,by decide⟩) 123 (⟨129228679,209715200,by decide,by decide⟩ : ℚ) (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2074_0_0v (by simp) n2074_0_0t9
private theorem n2074_0_0j4 : SpanFeatureComponent (atomOwner ⟨2074,by decide⟩) 123 (⟨129228679,209715200,by decide,by decide⟩ : ℚ) (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2074_valid endpointValue2075_valid endpointPass2074_4
private theorem n2074_0_0j10 : SpanFeatureComponent (atomOwner ⟨2074,by decide⟩) 123 (⟨129228679,209715200,by decide,by decide⟩ : ℚ) (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2074_valid endpointValue2075_valid endpointPass2074_10
theorem atomReplay2074 : Numerics.SpanFeatureBounds (atomOwner ⟨2074,by decide⟩) (atomSpan ⟨2074,by decide⟩) (atomLeft ⟨2074,by decide⟩) (atomRight ⟨2074,by decide⟩) := by
  have hs : atomSpan ⟨2074,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2074,by decide⟩ = (⟨129228679,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2074,by decide⟩ = (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2074_0_0j0
  · exact n2074_0_0j1
  · exact n2074_0_0j2
  · exact n2074_0_0j3
  · exact n2074_0_0j4
  · exact n2074_0_0j5
  · exact n2074_0_0j6
  · exact n2074_0_0j7
  · exact n2074_0_0j8
  · exact n2074_0_0j9
  · exact n2074_0_0j10
private theorem n2075_0_0j0 : SpanFeatureComponent (atomOwner ⟨2075,by decide⟩) 123 (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) (⟨54519857,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2075_0_0v (by simp) n2075_0_0t0
private theorem n2075_0_0j1 : SpanFeatureComponent (atomOwner ⟨2075,by decide⟩) 123 (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) (⟨54519857,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2075_0_0v (by simp) n2075_0_0t1
private theorem n2075_0_0j2 : SpanFeatureComponent (atomOwner ⟨2075,by decide⟩) 123 (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) (⟨54519857,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2075_0_0v (by simp) n2075_0_0t2
private theorem n2075_0_0j3 : SpanFeatureComponent (atomOwner ⟨2075,by decide⟩) 123 (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) (⟨54519857,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2075_0_0v (by simp) n2075_0_0t3
private theorem n2075_0_0j5 : SpanFeatureComponent (atomOwner ⟨2075,by decide⟩) 123 (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) (⟨54519857,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2075_0_0v (by simp) n2075_0_0t5
private theorem n2075_0_0j6 : SpanFeatureComponent (atomOwner ⟨2075,by decide⟩) 123 (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) (⟨54519857,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2075_0_0v (fun _ => activeSpan123) n2075_0_0t6
private theorem n2075_0_0j7 : SpanFeatureComponent (atomOwner ⟨2075,by decide⟩) 123 (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) (⟨54519857,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2075_0_0v (by simp) n2075_0_0t7
private theorem n2075_0_0j8 : SpanFeatureComponent (atomOwner ⟨2075,by decide⟩) 123 (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) (⟨54519857,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2075_0_0v (by simp) n2075_0_0t8
private theorem n2075_0_0j9 : SpanFeatureComponent (atomOwner ⟨2075,by decide⟩) 123 (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) (⟨54519857,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2075_0_0v (by simp) n2075_0_0t9
private theorem n2075_0_0j4 : SpanFeatureComponent (atomOwner ⟨2075,by decide⟩) 123 (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) (⟨54519857,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2075_valid endpointValue2076_valid endpointPass2075_4
private theorem n2075_0_0j10 : SpanFeatureComponent (atomOwner ⟨2075,by decide⟩) 123 (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) (⟨54519857,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2075_valid endpointValue2076_valid endpointPass2075_10
theorem atomReplay2075 : Numerics.SpanFeatureBounds (atomOwner ⟨2075,by decide⟩) (atomSpan ⟨2075,by decide⟩) (atomLeft ⟨2075,by decide⟩) (atomRight ⟨2075,by decide⟩) := by
  have hs : atomSpan ⟨2075,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2075,by decide⟩ = (⟨27913780313,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2075,by decide⟩ = (⟨54519857,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2075_0_0j0
  · exact n2075_0_0j1
  · exact n2075_0_0j2
  · exact n2075_0_0j3
  · exact n2075_0_0j4
  · exact n2075_0_0j5
  · exact n2075_0_0j6
  · exact n2075_0_0j7
  · exact n2075_0_0j8
  · exact n2075_0_0j9
  · exact n2075_0_0j10
private theorem n2076_0_0j0 : SpanFeatureComponent (atomOwner ⟨2076,by decide⟩) 123 (⟨54519857,88473600,by decide,by decide⟩ : ℚ) (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2076_0_0v (by simp) n2076_0_0t0
private theorem n2076_0_0j1 : SpanFeatureComponent (atomOwner ⟨2076,by decide⟩) 123 (⟨54519857,88473600,by decide,by decide⟩ : ℚ) (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2076_0_0v (by simp) n2076_0_0t1
private theorem n2076_0_0j2 : SpanFeatureComponent (atomOwner ⟨2076,by decide⟩) 123 (⟨54519857,88473600,by decide,by decide⟩ : ℚ) (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2076_0_0v (by simp) n2076_0_0t2
private theorem n2076_0_0j3 : SpanFeatureComponent (atomOwner ⟨2076,by decide⟩) 123 (⟨54519857,88473600,by decide,by decide⟩ : ℚ) (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2076_0_0v (by simp) n2076_0_0t3
private theorem n2076_0_0j5 : SpanFeatureComponent (atomOwner ⟨2076,by decide⟩) 123 (⟨54519857,88473600,by decide,by decide⟩ : ℚ) (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2076_0_0v (by simp) n2076_0_0t5
private theorem n2076_0_0j6 : SpanFeatureComponent (atomOwner ⟨2076,by decide⟩) 123 (⟨54519857,88473600,by decide,by decide⟩ : ℚ) (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2076_0_0v (fun _ => activeSpan123) n2076_0_0t6
private theorem n2076_0_0j7 : SpanFeatureComponent (atomOwner ⟨2076,by decide⟩) 123 (⟨54519857,88473600,by decide,by decide⟩ : ℚ) (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2076_0_0v (by simp) n2076_0_0t7
private theorem n2076_0_0j8 : SpanFeatureComponent (atomOwner ⟨2076,by decide⟩) 123 (⟨54519857,88473600,by decide,by decide⟩ : ℚ) (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2076_0_0v (by simp) n2076_0_0t8
private theorem n2076_0_0j9 : SpanFeatureComponent (atomOwner ⟨2076,by decide⟩) 123 (⟨54519857,88473600,by decide,by decide⟩ : ℚ) (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2076_0_0v (by simp) n2076_0_0t9
private theorem n2076_0_0j4 : SpanFeatureComponent (atomOwner ⟨2076,by decide⟩) 123 (⟨54519857,88473600,by decide,by decide⟩ : ℚ) (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2076_valid endpointValue2077_valid endpointPass2076_4
private theorem n2076_0_0j10 : SpanFeatureComponent (atomOwner ⟨2076,by decide⟩) 123 (⟨54519857,88473600,by decide,by decide⟩ : ℚ) (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2076_valid endpointValue2077_valid endpointPass2076_10
theorem atomReplay2076 : Numerics.SpanFeatureBounds (atomOwner ⟨2076,by decide⟩) (atomSpan ⟨2076,by decide⟩) (atomLeft ⟨2076,by decide⟩) (atomRight ⟨2076,by decide⟩) := by
  have hs : atomSpan ⟨2076,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2076,by decide⟩ = (⟨54519857,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2076,by decide⟩ = (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2076_0_0j0
  · exact n2076_0_0j1
  · exact n2076_0_0j2
  · exact n2076_0_0j3
  · exact n2076_0_0j4
  · exact n2076_0_0j5
  · exact n2076_0_0j6
  · exact n2076_0_0j7
  · exact n2076_0_0j8
  · exact n2076_0_0j9
  · exact n2076_0_0j10
private theorem n2077_0_0j0 : SpanFeatureComponent (atomOwner ⟨2077,by decide⟩) 123 (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2077_0_0v (by simp) n2077_0_0t0
private theorem n2077_0_0j1 : SpanFeatureComponent (atomOwner ⟨2077,by decide⟩) 123 (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2077_0_0v (by simp) n2077_0_0t1
private theorem n2077_0_0j2 : SpanFeatureComponent (atomOwner ⟨2077,by decide⟩) 123 (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2077_0_0v (by simp) n2077_0_0t2
private theorem n2077_0_0j3 : SpanFeatureComponent (atomOwner ⟨2077,by decide⟩) 123 (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2077_0_0v (by simp) n2077_0_0t3
private theorem n2077_0_0j5 : SpanFeatureComponent (atomOwner ⟨2077,by decide⟩) 123 (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2077_0_0v (by simp) n2077_0_0t5
private theorem n2077_0_0j6 : SpanFeatureComponent (atomOwner ⟨2077,by decide⟩) 123 (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2077_0_0v (fun _ => activeSpan123) n2077_0_0t6
private theorem n2077_0_0j7 : SpanFeatureComponent (atomOwner ⟨2077,by decide⟩) 123 (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2077_0_0v (by simp) n2077_0_0t7
private theorem n2077_0_0j8 : SpanFeatureComponent (atomOwner ⟨2077,by decide⟩) 123 (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2077_0_0v (by simp) n2077_0_0t8
private theorem n2077_0_0j9 : SpanFeatureComponent (atomOwner ⟨2077,by decide⟩) 123 (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2077_0_0v (by simp) n2077_0_0t9
private theorem n2077_0_0j4 : SpanFeatureComponent (atomOwner ⟨2077,by decide⟩) 123 (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2077_valid endpointValue2078_valid endpointPass2077_4
private theorem n2077_0_0j10 : SpanFeatureComponent (atomOwner ⟨2077,by decide⟩) 123 (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2077_valid endpointValue2078_valid endpointPass2077_10
theorem atomReplay2077 : Numerics.SpanFeatureBounds (atomOwner ⟨2077,by decide⟩) (atomSpan ⟨2077,by decide⟩) (atomLeft ⟨2077,by decide⟩) (atomRight ⟨2077,by decide⟩) := by
  have hs : atomSpan ⟨2077,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2077,by decide⟩ = (⟨1033872373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2077,by decide⟩ = (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2077_0_0j0
  · exact n2077_0_0j1
  · exact n2077_0_0j2
  · exact n2077_0_0j3
  · exact n2077_0_0j4
  · exact n2077_0_0j5
  · exact n2077_0_0j6
  · exact n2077_0_0j7
  · exact n2077_0_0j8
  · exact n2077_0_0j9
  · exact n2077_0_0j10
private theorem n2078_0_0j0 : SpanFeatureComponent (atomOwner ⟨2078,by decide⟩) 123 (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2078_0_0v (by simp) n2078_0_0t0
private theorem n2078_0_0j1 : SpanFeatureComponent (atomOwner ⟨2078,by decide⟩) 123 (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2078_0_0v (by simp) n2078_0_0t1
private theorem n2078_0_0j2 : SpanFeatureComponent (atomOwner ⟨2078,by decide⟩) 123 (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2078_0_0v (by simp) n2078_0_0t2
private theorem n2078_0_0j3 : SpanFeatureComponent (atomOwner ⟨2078,by decide⟩) 123 (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2078_0_0v (by simp) n2078_0_0t3
private theorem n2078_0_0j5 : SpanFeatureComponent (atomOwner ⟨2078,by decide⟩) 123 (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2078_0_0v (by simp) n2078_0_0t5
private theorem n2078_0_0j6 : SpanFeatureComponent (atomOwner ⟨2078,by decide⟩) 123 (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2078_0_0v (fun _ => activeSpan123) n2078_0_0t6
private theorem n2078_0_0j7 : SpanFeatureComponent (atomOwner ⟨2078,by decide⟩) 123 (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2078_0_0v (by simp) n2078_0_0t7
private theorem n2078_0_0j8 : SpanFeatureComponent (atomOwner ⟨2078,by decide⟩) 123 (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2078_0_0v (by simp) n2078_0_0t8
private theorem n2078_0_0j9 : SpanFeatureComponent (atomOwner ⟨2078,by decide⟩) 123 (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2078_0_0v (by simp) n2078_0_0t9
private theorem n2078_0_0j4 : SpanFeatureComponent (atomOwner ⟨2078,by decide⟩) 123 (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2078_valid endpointValue2079_valid endpointPass2078_4
private theorem n2078_0_0j10 : SpanFeatureComponent (atomOwner ⟨2078,by decide⟩) 123 (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2078_valid endpointValue2079_valid endpointPass2078_10
theorem atomReplay2078 : Numerics.SpanFeatureBounds (atomOwner ⟨2078,by decide⟩) (atomSpan ⟨2078,by decide⟩) (atomLeft ⟨2078,by decide⟩) (atomRight ⟨2078,by decide⟩) := by
  have hs : atomSpan ⟨2078,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2078,by decide⟩ = (⟨3489367771,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2078,by decide⟩ = (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2078_0_0j0
  · exact n2078_0_0j1
  · exact n2078_0_0j2
  · exact n2078_0_0j3
  · exact n2078_0_0j4
  · exact n2078_0_0j5
  · exact n2078_0_0j6
  · exact n2078_0_0j7
  · exact n2078_0_0j8
  · exact n2078_0_0j9
  · exact n2078_0_0j10
private theorem n2079_0_0j0 : SpanFeatureComponent (atomOwner ⟨2079,by decide⟩) 123 (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) (⟨16154931,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2079_0_0v (by simp) n2079_0_0t0
private theorem n2079_0_0j1 : SpanFeatureComponent (atomOwner ⟨2079,by decide⟩) 123 (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) (⟨16154931,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2079_0_0v (by simp) n2079_0_0t1
private theorem n2079_0_0j2 : SpanFeatureComponent (atomOwner ⟨2079,by decide⟩) 123 (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) (⟨16154931,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2079_0_0v (by simp) n2079_0_0t2
private theorem n2079_0_0j3 : SpanFeatureComponent (atomOwner ⟨2079,by decide⟩) 123 (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) (⟨16154931,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2079_0_0v (by simp) n2079_0_0t3
private theorem n2079_0_0j5 : SpanFeatureComponent (atomOwner ⟨2079,by decide⟩) 123 (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) (⟨16154931,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2079_0_0v (by simp) n2079_0_0t5
private theorem n2079_0_0j6 : SpanFeatureComponent (atomOwner ⟨2079,by decide⟩) 123 (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) (⟨16154931,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2079_0_0v (fun _ => activeSpan123) n2079_0_0t6
private theorem n2079_0_0j7 : SpanFeatureComponent (atomOwner ⟨2079,by decide⟩) 123 (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) (⟨16154931,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2079_0_0v (by simp) n2079_0_0t7
private theorem n2079_0_0j8 : SpanFeatureComponent (atomOwner ⟨2079,by decide⟩) 123 (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) (⟨16154931,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2079_0_0v (by simp) n2079_0_0t8
private theorem n2079_0_0j9 : SpanFeatureComponent (atomOwner ⟨2079,by decide⟩) 123 (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) (⟨16154931,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2079_0_0v (by simp) n2079_0_0t9
private theorem n2079_0_0j4 : SpanFeatureComponent (atomOwner ⟨2079,by decide⟩) 123 (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) (⟨16154931,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2079_valid endpointValue2080_valid endpointPass2079_4
private theorem n2079_0_0j10 : SpanFeatureComponent (atomOwner ⟨2079,by decide⟩) 123 (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) (⟨16154931,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2079_valid endpointValue2080_valid endpointPass2079_10
theorem atomReplay2079 : Numerics.SpanFeatureBounds (atomOwner ⟨2079,by decide⟩) (atomSpan ⟨2079,by decide⟩) (atomLeft ⟨2079,by decide⟩) (atomRight ⟨2079,by decide⟩) := by
  have hs : atomSpan ⟨2079,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2079,by decide⟩ = (⟨27915331069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2079,by decide⟩ = (⟨16154931,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2079_0_0j0
  · exact n2079_0_0j1
  · exact n2079_0_0j2
  · exact n2079_0_0j3
  · exact n2079_0_0j4
  · exact n2079_0_0j5
  · exact n2079_0_0j6
  · exact n2079_0_0j7
  · exact n2079_0_0j8
  · exact n2079_0_0j9
  · exact n2079_0_0j10

theorem replayPart64 : CoversIndices AtomReplayed 2048 2080 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2048 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2048
  · intro h
    exact atomReplay2049
  · intro h
    exact atomReplay2050
  · intro h
    exact atomReplay2051
  · intro h
    exact atomReplay2052
  · intro h
    exact atomReplay2053
  · intro h
    exact atomReplay2054
  · intro h
    exact atomReplay2055
  · intro h
    exact atomReplay2056
  · intro h
    exact atomReplay2057
  · intro h
    exact atomReplay2058
  · intro h
    exact atomReplay2059
  · intro h
    exact atomReplay2060
  · intro h
    exact atomReplay2061
  · intro h
    exact atomReplay2062
  · intro h
    exact atomReplay2063
  · intro h
    exact atomReplay2064
  · intro h
    exact atomReplay2065
  · intro h
    exact atomReplay2066
  · intro h
    exact atomReplay2067
  · intro h
    exact atomReplay2068
  · intro h
    exact atomReplay2069
  · intro h
    exact atomReplay2070
  · intro h
    exact atomReplay2071
  · intro h
    exact atomReplay2072
  · intro h
    exact atomReplay2073
  · intro h
    exact atomReplay2074
  · intro h
    exact atomReplay2075
  · intro h
    exact atomReplay2076
  · intro h
    exact atomReplay2077
  · intro h
    exact atomReplay2078
  · intro h
    exact atomReplay2079
end Frankl.CertificateFeature
