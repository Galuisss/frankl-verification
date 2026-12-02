import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part067
import Frankl.CertificateFeatureReplay.Part065
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2144_0_0j0 : SpanFeatureComponent (atomOwner ⟨2144,by decide⟩) 123 (⟨436594481,707788800,by decide,by decide⟩ : ℚ) (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2144_0_0v (by simp) n2144_0_0t0
private theorem n2144_0_0j1 : SpanFeatureComponent (atomOwner ⟨2144,by decide⟩) 123 (⟨436594481,707788800,by decide,by decide⟩ : ℚ) (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2144_0_0v (by simp) n2144_0_0t1
private theorem n2144_0_0j2 : SpanFeatureComponent (atomOwner ⟨2144,by decide⟩) 123 (⟨436594481,707788800,by decide,by decide⟩ : ℚ) (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2144_0_0v (by simp) n2144_0_0t2
private theorem n2144_0_0j3 : SpanFeatureComponent (atomOwner ⟨2144,by decide⟩) 123 (⟨436594481,707788800,by decide,by decide⟩ : ℚ) (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2144_0_0v (by simp) n2144_0_0t3
private theorem n2144_0_0j5 : SpanFeatureComponent (atomOwner ⟨2144,by decide⟩) 123 (⟨436594481,707788800,by decide,by decide⟩ : ℚ) (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2144_0_0v (by simp) n2144_0_0t5
private theorem n2144_0_0j6 : SpanFeatureComponent (atomOwner ⟨2144,by decide⟩) 123 (⟨436594481,707788800,by decide,by decide⟩ : ℚ) (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2144_0_0v (fun _ => activeSpan123) n2144_0_0t6
private theorem n2144_0_0j7 : SpanFeatureComponent (atomOwner ⟨2144,by decide⟩) 123 (⟨436594481,707788800,by decide,by decide⟩ : ℚ) (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2144_0_0v (by simp) n2144_0_0t7
private theorem n2144_0_0j8 : SpanFeatureComponent (atomOwner ⟨2144,by decide⟩) 123 (⟨436594481,707788800,by decide,by decide⟩ : ℚ) (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2144_0_0v (by simp) n2144_0_0t8
private theorem n2144_0_0j9 : SpanFeatureComponent (atomOwner ⟨2144,by decide⟩) 123 (⟨436594481,707788800,by decide,by decide⟩ : ℚ) (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2144_0_0v (by simp) n2144_0_0t9
private theorem n2144_0_0j4 : SpanFeatureComponent (atomOwner ⟨2144,by decide⟩) 123 (⟨436594481,707788800,by decide,by decide⟩ : ℚ) (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2144_valid endpointValue2145_valid endpointPass2144_4
private theorem n2144_0_0j10 : SpanFeatureComponent (atomOwner ⟨2144,by decide⟩) 123 (⟨436594481,707788800,by decide,by decide⟩ : ℚ) (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2144_valid endpointValue2145_valid endpointPass2144_10
theorem atomReplay2144 : Numerics.SpanFeatureBounds (atomOwner ⟨2144,by decide⟩) (atomSpan ⟨2144,by decide⟩) (atomLeft ⟨2144,by decide⟩) (atomRight ⟨2144,by decide⟩) := by
  have hs : atomSpan ⟨2144,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2144,by decide⟩ = (⟨436594481,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2144,by decide⟩ = (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2144_0_0j0
  · exact n2144_0_0j1
  · exact n2144_0_0j2
  · exact n2144_0_0j3
  · exact n2144_0_0j4
  · exact n2144_0_0j5
  · exact n2144_0_0j6
  · exact n2144_0_0j7
  · exact n2144_0_0j8
  · exact n2144_0_0j9
  · exact n2144_0_0j10
private theorem n2145_0_0j0 : SpanFeatureComponent (atomOwner ⟨2145,by decide⟩) 123 (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) (⟨129365299,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2145_0_0v (by simp) n2145_0_0t0
private theorem n2145_0_0j1 : SpanFeatureComponent (atomOwner ⟨2145,by decide⟩) 123 (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) (⟨129365299,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2145_0_0v (by simp) n2145_0_0t1
private theorem n2145_0_0j2 : SpanFeatureComponent (atomOwner ⟨2145,by decide⟩) 123 (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) (⟨129365299,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2145_0_0v (by simp) n2145_0_0t2
private theorem n2145_0_0j3 : SpanFeatureComponent (atomOwner ⟨2145,by decide⟩) 123 (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) (⟨129365299,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2145_0_0v (by simp) n2145_0_0t3
private theorem n2145_0_0j5 : SpanFeatureComponent (atomOwner ⟨2145,by decide⟩) 123 (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) (⟨129365299,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2145_0_0v (by simp) n2145_0_0t5
private theorem n2145_0_0j6 : SpanFeatureComponent (atomOwner ⟨2145,by decide⟩) 123 (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) (⟨129365299,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2145_0_0v (fun _ => activeSpan123) n2145_0_0t6
private theorem n2145_0_0j7 : SpanFeatureComponent (atomOwner ⟨2145,by decide⟩) 123 (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) (⟨129365299,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2145_0_0v (by simp) n2145_0_0t7
private theorem n2145_0_0j8 : SpanFeatureComponent (atomOwner ⟨2145,by decide⟩) 123 (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) (⟨129365299,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2145_0_0v (by simp) n2145_0_0t8
private theorem n2145_0_0j9 : SpanFeatureComponent (atomOwner ⟨2145,by decide⟩) 123 (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) (⟨129365299,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2145_0_0v (by simp) n2145_0_0t9
private theorem n2145_0_0j4 : SpanFeatureComponent (atomOwner ⟨2145,by decide⟩) 123 (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) (⟨129365299,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2145_valid endpointValue2146_valid endpointPass2145_4
private theorem n2145_0_0j10 : SpanFeatureComponent (atomOwner ⟨2145,by decide⟩) 123 (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) (⟨129365299,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2145_valid endpointValue2146_valid endpointPass2145_10
theorem atomReplay2145 : Numerics.SpanFeatureBounds (atomOwner ⟨2145,by decide⟩) (atomSpan ⟨2145,by decide⟩) (atomLeft ⟨2145,by decide⟩) (atomRight ⟨2145,by decide⟩) := by
  have hs : atomSpan ⟨2145,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2145,by decide⟩ = (⟨27942475483,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2145,by decide⟩ = (⟨129365299,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2145_0_0j0
  · exact n2145_0_0j1
  · exact n2145_0_0j2
  · exact n2145_0_0j3
  · exact n2145_0_0j4
  · exact n2145_0_0j5
  · exact n2145_0_0j6
  · exact n2145_0_0j7
  · exact n2145_0_0j8
  · exact n2145_0_0j9
  · exact n2145_0_0j10
private theorem n2146_0_0j0 : SpanFeatureComponent (atomOwner ⟨2146,by decide⟩) 123 (⟨129365299,209715200,by decide,by decide⟩ : ℚ) (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2146_0_0v (by simp) n2146_0_0t0
private theorem n2146_0_0j1 : SpanFeatureComponent (atomOwner ⟨2146,by decide⟩) 123 (⟨129365299,209715200,by decide,by decide⟩ : ℚ) (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2146_0_0v (by simp) n2146_0_0t1
private theorem n2146_0_0j2 : SpanFeatureComponent (atomOwner ⟨2146,by decide⟩) 123 (⟨129365299,209715200,by decide,by decide⟩ : ℚ) (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2146_0_0v (by simp) n2146_0_0t2
private theorem n2146_0_0j3 : SpanFeatureComponent (atomOwner ⟨2146,by decide⟩) 123 (⟨129365299,209715200,by decide,by decide⟩ : ℚ) (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2146_0_0v (by simp) n2146_0_0t3
private theorem n2146_0_0j5 : SpanFeatureComponent (atomOwner ⟨2146,by decide⟩) 123 (⟨129365299,209715200,by decide,by decide⟩ : ℚ) (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2146_0_0v (by simp) n2146_0_0t5
private theorem n2146_0_0j6 : SpanFeatureComponent (atomOwner ⟨2146,by decide⟩) 123 (⟨129365299,209715200,by decide,by decide⟩ : ℚ) (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2146_0_0v (fun _ => activeSpan123) n2146_0_0t6
private theorem n2146_0_0j7 : SpanFeatureComponent (atomOwner ⟨2146,by decide⟩) 123 (⟨129365299,209715200,by decide,by decide⟩ : ℚ) (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2146_0_0v (by simp) n2146_0_0t7
private theorem n2146_0_0j8 : SpanFeatureComponent (atomOwner ⟨2146,by decide⟩) 123 (⟨129365299,209715200,by decide,by decide⟩ : ℚ) (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2146_0_0v (by simp) n2146_0_0t8
private theorem n2146_0_0j9 : SpanFeatureComponent (atomOwner ⟨2146,by decide⟩) 123 (⟨129365299,209715200,by decide,by decide⟩ : ℚ) (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2146_0_0v (by simp) n2146_0_0t9
private theorem n2146_0_0j4 : SpanFeatureComponent (atomOwner ⟨2146,by decide⟩) 123 (⟨129365299,209715200,by decide,by decide⟩ : ℚ) (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2146_valid endpointValue2147_valid endpointPass2146_4
private theorem n2146_0_0j10 : SpanFeatureComponent (atomOwner ⟨2146,by decide⟩) 123 (⟨129365299,209715200,by decide,by decide⟩ : ℚ) (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2146_valid endpointValue2147_valid endpointPass2146_10
theorem atomReplay2146 : Numerics.SpanFeatureBounds (atomOwner ⟨2146,by decide⟩) (atomSpan ⟨2146,by decide⟩) (atomLeft ⟨2146,by decide⟩) (atomRight ⟨2146,by decide⟩) := by
  have hs : atomSpan ⟨2146,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2146,by decide⟩ = (⟨129365299,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2146,by decide⟩ = (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2146_0_0j0
  · exact n2146_0_0j1
  · exact n2146_0_0j2
  · exact n2146_0_0j3
  · exact n2146_0_0j4
  · exact n2146_0_0j5
  · exact n2146_0_0j6
  · exact n2146_0_0j7
  · exact n2146_0_0j8
  · exact n2146_0_0j9
  · exact n2146_0_0j10
private theorem n2147_0_0j0 : SpanFeatureComponent (atomOwner ⟨2147,by decide⟩) 123 (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) (⟨106597,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2147_0_0v (by simp) n2147_0_0t0
private theorem n2147_0_0j1 : SpanFeatureComponent (atomOwner ⟨2147,by decide⟩) 123 (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) (⟨106597,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2147_0_0v (by simp) n2147_0_0t1
private theorem n2147_0_0j2 : SpanFeatureComponent (atomOwner ⟨2147,by decide⟩) 123 (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) (⟨106597,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2147_0_0v (by simp) n2147_0_0t2
private theorem n2147_0_0j3 : SpanFeatureComponent (atomOwner ⟨2147,by decide⟩) 123 (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) (⟨106597,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2147_0_0v (by simp) n2147_0_0t3
private theorem n2147_0_0j5 : SpanFeatureComponent (atomOwner ⟨2147,by decide⟩) 123 (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) (⟨106597,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2147_0_0v (by simp) n2147_0_0t5
private theorem n2147_0_0j6 : SpanFeatureComponent (atomOwner ⟨2147,by decide⟩) 123 (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) (⟨106597,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2147_0_0v (fun _ => activeSpan123) n2147_0_0t6
private theorem n2147_0_0j7 : SpanFeatureComponent (atomOwner ⟨2147,by decide⟩) 123 (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) (⟨106597,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2147_0_0v (by simp) n2147_0_0t7
private theorem n2147_0_0j8 : SpanFeatureComponent (atomOwner ⟨2147,by decide⟩) 123 (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) (⟨106597,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2147_0_0v (by simp) n2147_0_0t8
private theorem n2147_0_0j9 : SpanFeatureComponent (atomOwner ⟨2147,by decide⟩) 123 (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) (⟨106597,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2147_0_0v (by simp) n2147_0_0t9
private theorem n2147_0_0j4 : SpanFeatureComponent (atomOwner ⟨2147,by decide⟩) 123 (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) (⟨106597,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2147_valid endpointValue2148_valid endpointPass2147_4
private theorem n2147_0_0j10 : SpanFeatureComponent (atomOwner ⟨2147,by decide⟩) 123 (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) (⟨106597,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2147_valid endpointValue2148_valid endpointPass2147_10
theorem atomReplay2147 : Numerics.SpanFeatureBounds (atomOwner ⟨2147,by decide⟩) (atomSpan ⟨2147,by decide⟩) (atomLeft ⟨2147,by decide⟩) (atomRight ⟨2147,by decide⟩) := by
  have hs : atomSpan ⟨2147,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2147,by decide⟩ = (⟨27943334081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2147,by decide⟩ = (⟨106597,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2147_0_0j0
  · exact n2147_0_0j1
  · exact n2147_0_0j2
  · exact n2147_0_0j3
  · exact n2147_0_0j4
  · exact n2147_0_0j5
  · exact n2147_0_0j6
  · exact n2147_0_0j7
  · exact n2147_0_0j8
  · exact n2147_0_0j9
  · exact n2147_0_0j10
private theorem n2148_0_0j0 : SpanFeatureComponent (atomOwner ⟨2148,by decide⟩) 123 (⟨106597,172800,by decide,by decide⟩ : ℚ) (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2148_0_0v (by simp) n2148_0_0t0
private theorem n2148_0_0j1 : SpanFeatureComponent (atomOwner ⟨2148,by decide⟩) 123 (⟨106597,172800,by decide,by decide⟩ : ℚ) (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2148_0_0v (by simp) n2148_0_0t1
private theorem n2148_0_0j2 : SpanFeatureComponent (atomOwner ⟨2148,by decide⟩) 123 (⟨106597,172800,by decide,by decide⟩ : ℚ) (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2148_0_0v (by simp) n2148_0_0t2
private theorem n2148_0_0j3 : SpanFeatureComponent (atomOwner ⟨2148,by decide⟩) 123 (⟨106597,172800,by decide,by decide⟩ : ℚ) (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2148_0_0v (by simp) n2148_0_0t3
private theorem n2148_0_0j5 : SpanFeatureComponent (atomOwner ⟨2148,by decide⟩) 123 (⟨106597,172800,by decide,by decide⟩ : ℚ) (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2148_0_0v (by simp) n2148_0_0t5
private theorem n2148_0_0j6 : SpanFeatureComponent (atomOwner ⟨2148,by decide⟩) 123 (⟨106597,172800,by decide,by decide⟩ : ℚ) (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2148_0_0v (fun _ => activeSpan123) n2148_0_0t6
private theorem n2148_0_0j7 : SpanFeatureComponent (atomOwner ⟨2148,by decide⟩) 123 (⟨106597,172800,by decide,by decide⟩ : ℚ) (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2148_0_0v (by simp) n2148_0_0t7
private theorem n2148_0_0j8 : SpanFeatureComponent (atomOwner ⟨2148,by decide⟩) 123 (⟨106597,172800,by decide,by decide⟩ : ℚ) (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2148_0_0v (by simp) n2148_0_0t8
private theorem n2148_0_0j9 : SpanFeatureComponent (atomOwner ⟨2148,by decide⟩) 123 (⟨106597,172800,by decide,by decide⟩ : ℚ) (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2148_0_0v (by simp) n2148_0_0t9
private theorem n2148_0_0j4 : SpanFeatureComponent (atomOwner ⟨2148,by decide⟩) 123 (⟨106597,172800,by decide,by decide⟩ : ℚ) (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2148_valid endpointValue2149_valid endpointPass2148_4
private theorem n2148_0_0j10 : SpanFeatureComponent (atomOwner ⟨2148,by decide⟩) 123 (⟨106597,172800,by decide,by decide⟩ : ℚ) (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2148_valid endpointValue2149_valid endpointPass2148_10
theorem atomReplay2148 : Numerics.SpanFeatureBounds (atomOwner ⟨2148,by decide⟩) (atomSpan ⟨2148,by decide⟩) (atomLeft ⟨2148,by decide⟩) (atomRight ⟨2148,by decide⟩) := by
  have hs : atomSpan ⟨2148,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2148,by decide⟩ = (⟨106597,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2148,by decide⟩ = (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2148_0_0j0
  · exact n2148_0_0j1
  · exact n2148_0_0j2
  · exact n2148_0_0j3
  · exact n2148_0_0j4
  · exact n2148_0_0j5
  · exact n2148_0_0j6
  · exact n2148_0_0j7
  · exact n2148_0_0j8
  · exact n2148_0_0j9
  · exact n2148_0_0j10
private theorem n2149_0_0j0 : SpanFeatureComponent (atomOwner ⟨2149,by decide⟩) 123 (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2149_0_0v (by simp) n2149_0_0t0
private theorem n2149_0_0j1 : SpanFeatureComponent (atomOwner ⟨2149,by decide⟩) 123 (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2149_0_0v (by simp) n2149_0_0t1
private theorem n2149_0_0j2 : SpanFeatureComponent (atomOwner ⟨2149,by decide⟩) 123 (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2149_0_0v (by simp) n2149_0_0t2
private theorem n2149_0_0j3 : SpanFeatureComponent (atomOwner ⟨2149,by decide⟩) 123 (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2149_0_0v (by simp) n2149_0_0t3
private theorem n2149_0_0j5 : SpanFeatureComponent (atomOwner ⟨2149,by decide⟩) 123 (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2149_0_0v (by simp) n2149_0_0t5
private theorem n2149_0_0j6 : SpanFeatureComponent (atomOwner ⟨2149,by decide⟩) 123 (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2149_0_0v (fun _ => activeSpan123) n2149_0_0t6
private theorem n2149_0_0j7 : SpanFeatureComponent (atomOwner ⟨2149,by decide⟩) 123 (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2149_0_0v (by simp) n2149_0_0t7
private theorem n2149_0_0j8 : SpanFeatureComponent (atomOwner ⟨2149,by decide⟩) 123 (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2149_0_0v (by simp) n2149_0_0t8
private theorem n2149_0_0j9 : SpanFeatureComponent (atomOwner ⟨2149,by decide⟩) 123 (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2149_0_0v (by simp) n2149_0_0t9
private theorem n2149_0_0j4 : SpanFeatureComponent (atomOwner ⟨2149,by decide⟩) 123 (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2149_valid endpointValue2150_valid endpointPass2149_4
private theorem n2149_0_0j10 : SpanFeatureComponent (atomOwner ⟨2149,by decide⟩) 123 (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2149_valid endpointValue2150_valid endpointPass2149_10
theorem atomReplay2149 : Numerics.SpanFeatureBounds (atomOwner ⟨2149,by decide⟩) (atomSpan ⟨2149,by decide⟩) (atomLeft ⟨2149,by decide⟩) (atomRight ⟨2149,by decide⟩) := by
  have hs : atomSpan ⟨2149,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2149,by decide⟩ = (⟨1034970157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2149,by decide⟩ = (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2149_0_0j0
  · exact n2149_0_0j1
  · exact n2149_0_0j2
  · exact n2149_0_0j3
  · exact n2149_0_0j4
  · exact n2149_0_0j5
  · exact n2149_0_0j6
  · exact n2149_0_0j7
  · exact n2149_0_0j8
  · exact n2149_0_0j9
  · exact n2149_0_0j10
private theorem n2150_0_0j0 : SpanFeatureComponent (atomOwner ⟨2150,by decide⟩) 123 (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2150_0_0v (by simp) n2150_0_0t0
private theorem n2150_0_0j1 : SpanFeatureComponent (atomOwner ⟨2150,by decide⟩) 123 (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2150_0_0v (by simp) n2150_0_0t1
private theorem n2150_0_0j2 : SpanFeatureComponent (atomOwner ⟨2150,by decide⟩) 123 (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2150_0_0v (by simp) n2150_0_0t2
private theorem n2150_0_0j3 : SpanFeatureComponent (atomOwner ⟨2150,by decide⟩) 123 (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2150_0_0v (by simp) n2150_0_0t3
private theorem n2150_0_0j5 : SpanFeatureComponent (atomOwner ⟨2150,by decide⟩) 123 (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2150_0_0v (by simp) n2150_0_0t5
private theorem n2150_0_0j6 : SpanFeatureComponent (atomOwner ⟨2150,by decide⟩) 123 (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2150_0_0v (fun _ => activeSpan123) n2150_0_0t6
private theorem n2150_0_0j7 : SpanFeatureComponent (atomOwner ⟨2150,by decide⟩) 123 (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2150_0_0v (by simp) n2150_0_0t7
private theorem n2150_0_0j8 : SpanFeatureComponent (atomOwner ⟨2150,by decide⟩) 123 (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2150_0_0v (by simp) n2150_0_0t8
private theorem n2150_0_0j9 : SpanFeatureComponent (atomOwner ⟨2150,by decide⟩) 123 (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2150_0_0v (by simp) n2150_0_0t9
private theorem n2150_0_0j4 : SpanFeatureComponent (atomOwner ⟨2150,by decide⟩) 123 (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2150_valid endpointValue2151_valid endpointPass2150_4
private theorem n2150_0_0j10 : SpanFeatureComponent (atomOwner ⟨2150,by decide⟩) 123 (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2150_valid endpointValue2151_valid endpointPass2150_10
theorem atomReplay2150 : Numerics.SpanFeatureBounds (atomOwner ⟨2150,by decide⟩) (atomSpan ⟨2150,by decide⟩) (atomLeft ⟨2150,by decide⟩) (atomRight ⟨2150,by decide⟩) := by
  have hs : atomSpan ⟨2150,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2150,by decide⟩ = (⟨3493078111,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2150,by decide⟩ = (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2150_0_0j0
  · exact n2150_0_0j1
  · exact n2150_0_0j2
  · exact n2150_0_0j3
  · exact n2150_0_0j4
  · exact n2150_0_0j5
  · exact n2150_0_0j6
  · exact n2150_0_0j7
  · exact n2150_0_0j8
  · exact n2150_0_0j9
  · exact n2150_0_0j10
private theorem n2151_0_0j0 : SpanFeatureComponent (atomOwner ⟨2151,by decide⟩) 123 (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) (⟨16172157,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2151_0_0v (by simp) n2151_0_0t0
private theorem n2151_0_0j1 : SpanFeatureComponent (atomOwner ⟨2151,by decide⟩) 123 (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) (⟨16172157,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2151_0_0v (by simp) n2151_0_0t1
private theorem n2151_0_0j2 : SpanFeatureComponent (atomOwner ⟨2151,by decide⟩) 123 (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) (⟨16172157,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2151_0_0v (by simp) n2151_0_0t2
private theorem n2151_0_0j3 : SpanFeatureComponent (atomOwner ⟨2151,by decide⟩) 123 (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) (⟨16172157,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2151_0_0v (by simp) n2151_0_0t3
private theorem n2151_0_0j5 : SpanFeatureComponent (atomOwner ⟨2151,by decide⟩) 123 (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) (⟨16172157,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2151_0_0v (by simp) n2151_0_0t5
private theorem n2151_0_0j6 : SpanFeatureComponent (atomOwner ⟨2151,by decide⟩) 123 (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) (⟨16172157,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2151_0_0v (fun _ => activeSpan123) n2151_0_0t6
private theorem n2151_0_0j7 : SpanFeatureComponent (atomOwner ⟨2151,by decide⟩) 123 (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) (⟨16172157,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2151_0_0v (by simp) n2151_0_0t7
private theorem n2151_0_0j8 : SpanFeatureComponent (atomOwner ⟨2151,by decide⟩) 123 (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) (⟨16172157,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2151_0_0v (by simp) n2151_0_0t8
private theorem n2151_0_0j9 : SpanFeatureComponent (atomOwner ⟨2151,by decide⟩) 123 (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) (⟨16172157,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2151_0_0v (by simp) n2151_0_0t9
private theorem n2151_0_0j4 : SpanFeatureComponent (atomOwner ⟨2151,by decide⟩) 123 (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) (⟨16172157,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2151_valid endpointValue2152_valid endpointPass2151_4
private theorem n2151_0_0j10 : SpanFeatureComponent (atomOwner ⟨2151,by decide⟩) 123 (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) (⟨16172157,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2151_valid endpointValue2152_valid endpointPass2151_10
theorem atomReplay2151 : Numerics.SpanFeatureBounds (atomOwner ⟨2151,by decide⟩) (atomSpan ⟨2151,by decide⟩) (atomLeft ⟨2151,by decide⟩) (atomRight ⟨2151,by decide⟩) := by
  have hs : atomSpan ⟨2151,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2151,by decide⟩ = (⟨27945055909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2151,by decide⟩ = (⟨16172157,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2151_0_0j0
  · exact n2151_0_0j1
  · exact n2151_0_0j2
  · exact n2151_0_0j3
  · exact n2151_0_0j4
  · exact n2151_0_0j5
  · exact n2151_0_0j6
  · exact n2151_0_0j7
  · exact n2151_0_0j8
  · exact n2151_0_0j9
  · exact n2151_0_0j10
private theorem n2152_0_0j0 : SpanFeatureComponent (atomOwner ⟨2152,by decide⟩) 123 (⟨16172157,26214400,by decide,by decide⟩ : ℚ) (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2152_0_0v (by simp) n2152_0_0t0
private theorem n2152_0_0j1 : SpanFeatureComponent (atomOwner ⟨2152,by decide⟩) 123 (⟨16172157,26214400,by decide,by decide⟩ : ℚ) (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2152_0_0v (by simp) n2152_0_0t1
private theorem n2152_0_0j2 : SpanFeatureComponent (atomOwner ⟨2152,by decide⟩) 123 (⟨16172157,26214400,by decide,by decide⟩ : ℚ) (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2152_0_0v (by simp) n2152_0_0t2
private theorem n2152_0_0j3 : SpanFeatureComponent (atomOwner ⟨2152,by decide⟩) 123 (⟨16172157,26214400,by decide,by decide⟩ : ℚ) (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2152_0_0v (by simp) n2152_0_0t3
private theorem n2152_0_0j5 : SpanFeatureComponent (atomOwner ⟨2152,by decide⟩) 123 (⟨16172157,26214400,by decide,by decide⟩ : ℚ) (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2152_0_0v (by simp) n2152_0_0t5
private theorem n2152_0_0j6 : SpanFeatureComponent (atomOwner ⟨2152,by decide⟩) 123 (⟨16172157,26214400,by decide,by decide⟩ : ℚ) (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2152_0_0v (fun _ => activeSpan123) n2152_0_0t6
private theorem n2152_0_0j7 : SpanFeatureComponent (atomOwner ⟨2152,by decide⟩) 123 (⟨16172157,26214400,by decide,by decide⟩ : ℚ) (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2152_0_0v (by simp) n2152_0_0t7
private theorem n2152_0_0j8 : SpanFeatureComponent (atomOwner ⟨2152,by decide⟩) 123 (⟨16172157,26214400,by decide,by decide⟩ : ℚ) (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2152_0_0v (by simp) n2152_0_0t8
private theorem n2152_0_0j9 : SpanFeatureComponent (atomOwner ⟨2152,by decide⟩) 123 (⟨16172157,26214400,by decide,by decide⟩ : ℚ) (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2152_0_0v (by simp) n2152_0_0t9
private theorem n2152_0_0j4 : SpanFeatureComponent (atomOwner ⟨2152,by decide⟩) 123 (⟨16172157,26214400,by decide,by decide⟩ : ℚ) (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2152_valid endpointValue2153_valid endpointPass2152_4
private theorem n2152_0_0j10 : SpanFeatureComponent (atomOwner ⟨2152,by decide⟩) 123 (⟨16172157,26214400,by decide,by decide⟩ : ℚ) (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2152_valid endpointValue2153_valid endpointPass2152_10
theorem atomReplay2152 : Numerics.SpanFeatureBounds (atomOwner ⟨2152,by decide⟩) (atomSpan ⟨2152,by decide⟩) (atomLeft ⟨2152,by decide⟩) (atomRight ⟨2152,by decide⟩) := by
  have hs : atomSpan ⟨2152,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2152,by decide⟩ = (⟨16172157,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2152,by decide⟩ = (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2152_0_0j0
  · exact n2152_0_0j1
  · exact n2152_0_0j2
  · exact n2152_0_0j3
  · exact n2152_0_0j4
  · exact n2152_0_0j5
  · exact n2152_0_0j6
  · exact n2152_0_0j7
  · exact n2152_0_0j8
  · exact n2152_0_0j9
  · exact n2152_0_0j10
private theorem n2153_0_0j0 : SpanFeatureComponent (atomOwner ⟨2153,by decide⟩) 123 (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2153_0_0v (by simp) n2153_0_0t0
private theorem n2153_0_0j1 : SpanFeatureComponent (atomOwner ⟨2153,by decide⟩) 123 (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2153_0_0v (by simp) n2153_0_0t1
private theorem n2153_0_0j2 : SpanFeatureComponent (atomOwner ⟨2153,by decide⟩) 123 (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2153_0_0v (by simp) n2153_0_0t2
private theorem n2153_0_0j3 : SpanFeatureComponent (atomOwner ⟨2153,by decide⟩) 123 (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2153_0_0v (by simp) n2153_0_0t3
private theorem n2153_0_0j5 : SpanFeatureComponent (atomOwner ⟨2153,by decide⟩) 123 (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2153_0_0v (by simp) n2153_0_0t5
private theorem n2153_0_0j6 : SpanFeatureComponent (atomOwner ⟨2153,by decide⟩) 123 (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2153_0_0v (fun _ => activeSpan123) n2153_0_0t6
private theorem n2153_0_0j7 : SpanFeatureComponent (atomOwner ⟨2153,by decide⟩) 123 (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2153_0_0v (by simp) n2153_0_0t7
private theorem n2153_0_0j8 : SpanFeatureComponent (atomOwner ⟨2153,by decide⟩) 123 (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2153_0_0v (by simp) n2153_0_0t8
private theorem n2153_0_0j9 : SpanFeatureComponent (atomOwner ⟨2153,by decide⟩) 123 (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2153_0_0v (by simp) n2153_0_0t9
private theorem n2153_0_0j4 : SpanFeatureComponent (atomOwner ⟨2153,by decide⟩) 123 (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2153_valid endpointValue2154_valid endpointPass2153_4
private theorem n2153_0_0j10 : SpanFeatureComponent (atomOwner ⟨2153,by decide⟩) 123 (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2153_valid endpointValue2154_valid endpointPass2153_10
theorem atomReplay2153 : Numerics.SpanFeatureBounds (atomOwner ⟨2153,by decide⟩) (atomSpan ⟨2153,by decide⟩) (atomLeft ⟨2153,by decide⟩) (atomRight ⟨2153,by decide⟩) := by
  have hs : atomSpan ⟨2153,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2153,by decide⟩ = (⟨27945919043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2153,by decide⟩ = (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2153_0_0j0
  · exact n2153_0_0j1
  · exact n2153_0_0j2
  · exact n2153_0_0j3
  · exact n2153_0_0j4
  · exact n2153_0_0j5
  · exact n2153_0_0j6
  · exact n2153_0_0j7
  · exact n2153_0_0j8
  · exact n2153_0_0j9
  · exact n2153_0_0j10
private theorem n2154_0_0j0 : SpanFeatureComponent (atomOwner ⟨2154,by decide⟩) 123 (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2154_0_0v (by simp) n2154_0_0t0
private theorem n2154_0_0j1 : SpanFeatureComponent (atomOwner ⟨2154,by decide⟩) 123 (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2154_0_0v (by simp) n2154_0_0t1
private theorem n2154_0_0j2 : SpanFeatureComponent (atomOwner ⟨2154,by decide⟩) 123 (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2154_0_0v (by simp) n2154_0_0t2
private theorem n2154_0_0j3 : SpanFeatureComponent (atomOwner ⟨2154,by decide⟩) 123 (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2154_0_0v (by simp) n2154_0_0t3
private theorem n2154_0_0j5 : SpanFeatureComponent (atomOwner ⟨2154,by decide⟩) 123 (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2154_0_0v (by simp) n2154_0_0t5
private theorem n2154_0_0j6 : SpanFeatureComponent (atomOwner ⟨2154,by decide⟩) 123 (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2154_0_0v (fun _ => activeSpan123) n2154_0_0t6
private theorem n2154_0_0j7 : SpanFeatureComponent (atomOwner ⟨2154,by decide⟩) 123 (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2154_0_0v (by simp) n2154_0_0t7
private theorem n2154_0_0j8 : SpanFeatureComponent (atomOwner ⟨2154,by decide⟩) 123 (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2154_0_0v (by simp) n2154_0_0t8
private theorem n2154_0_0j9 : SpanFeatureComponent (atomOwner ⟨2154,by decide⟩) 123 (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2154_0_0v (by simp) n2154_0_0t9
private theorem n2154_0_0j4 : SpanFeatureComponent (atomOwner ⟨2154,by decide⟩) 123 (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2154_valid endpointValue2155_valid endpointPass2154_4
private theorem n2154_0_0j10 : SpanFeatureComponent (atomOwner ⟨2154,by decide⟩) 123 (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2154_valid endpointValue2155_valid endpointPass2154_10
theorem atomReplay2154 : Numerics.SpanFeatureBounds (atomOwner ⟨2154,by decide⟩) (atomSpan ⟨2154,by decide⟩) (atomLeft ⟨2154,by decide⟩) (atomRight ⟨2154,by decide⟩) := by
  have hs : atomSpan ⟨2154,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2154,by decide⟩ = (⟨3493293893,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2154,by decide⟩ = (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2154_0_0j0
  · exact n2154_0_0j1
  · exact n2154_0_0j2
  · exact n2154_0_0j3
  · exact n2154_0_0j4
  · exact n2154_0_0j5
  · exact n2154_0_0j6
  · exact n2154_0_0j7
  · exact n2154_0_0j8
  · exact n2154_0_0j9
  · exact n2154_0_0j10
private theorem n2155_0_0j0 : SpanFeatureComponent (atomOwner ⟨2155,by decide⟩) 123 (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) (⟨54584407,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2155_0_0v (by simp) n2155_0_0t0
private theorem n2155_0_0j1 : SpanFeatureComponent (atomOwner ⟨2155,by decide⟩) 123 (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) (⟨54584407,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2155_0_0v (by simp) n2155_0_0t1
private theorem n2155_0_0j2 : SpanFeatureComponent (atomOwner ⟨2155,by decide⟩) 123 (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) (⟨54584407,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2155_0_0v (by simp) n2155_0_0t2
private theorem n2155_0_0j3 : SpanFeatureComponent (atomOwner ⟨2155,by decide⟩) 123 (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) (⟨54584407,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2155_0_0v (by simp) n2155_0_0t3
private theorem n2155_0_0j5 : SpanFeatureComponent (atomOwner ⟨2155,by decide⟩) 123 (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) (⟨54584407,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2155_0_0v (by simp) n2155_0_0t5
private theorem n2155_0_0j6 : SpanFeatureComponent (atomOwner ⟨2155,by decide⟩) 123 (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) (⟨54584407,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2155_0_0v (fun _ => activeSpan123) n2155_0_0t6
private theorem n2155_0_0j7 : SpanFeatureComponent (atomOwner ⟨2155,by decide⟩) 123 (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) (⟨54584407,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2155_0_0v (by simp) n2155_0_0t7
private theorem n2155_0_0j8 : SpanFeatureComponent (atomOwner ⟨2155,by decide⟩) 123 (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) (⟨54584407,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2155_0_0v (by simp) n2155_0_0t8
private theorem n2155_0_0j9 : SpanFeatureComponent (atomOwner ⟨2155,by decide⟩) 123 (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) (⟨54584407,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2155_0_0v (by simp) n2155_0_0t9
private theorem n2155_0_0j4 : SpanFeatureComponent (atomOwner ⟨2155,by decide⟩) 123 (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) (⟨54584407,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2155_valid endpointValue2156_valid endpointPass2155_4
private theorem n2155_0_0j10 : SpanFeatureComponent (atomOwner ⟨2155,by decide⟩) 123 (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) (⟨54584407,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2155_valid endpointValue2156_valid endpointPass2155_10
theorem atomReplay2155 : Numerics.SpanFeatureBounds (atomOwner ⟨2155,by decide⟩) (atomSpan ⟨2155,by decide⟩) (atomLeft ⟨2155,by decide⟩) (atomRight ⟨2155,by decide⟩) := by
  have hs : atomSpan ⟨2155,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2155,by decide⟩ = (⟨1035066059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2155,by decide⟩ = (⟨54584407,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2155_0_0j0
  · exact n2155_0_0j1
  · exact n2155_0_0j2
  · exact n2155_0_0j3
  · exact n2155_0_0j4
  · exact n2155_0_0j5
  · exact n2155_0_0j6
  · exact n2155_0_0j7
  · exact n2155_0_0j8
  · exact n2155_0_0j9
  · exact n2155_0_0j10
private theorem n2156_0_0j0 : SpanFeatureComponent (atomOwner ⟨2156,by decide⟩) 123 (⟨54584407,88473600,by decide,by decide⟩ : ℚ) (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2156_0_0v (by simp) n2156_0_0t0
private theorem n2156_0_0j1 : SpanFeatureComponent (atomOwner ⟨2156,by decide⟩) 123 (⟨54584407,88473600,by decide,by decide⟩ : ℚ) (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2156_0_0v (by simp) n2156_0_0t1
private theorem n2156_0_0j2 : SpanFeatureComponent (atomOwner ⟨2156,by decide⟩) 123 (⟨54584407,88473600,by decide,by decide⟩ : ℚ) (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2156_0_0v (by simp) n2156_0_0t2
private theorem n2156_0_0j3 : SpanFeatureComponent (atomOwner ⟨2156,by decide⟩) 123 (⟨54584407,88473600,by decide,by decide⟩ : ℚ) (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2156_0_0v (by simp) n2156_0_0t3
private theorem n2156_0_0j5 : SpanFeatureComponent (atomOwner ⟨2156,by decide⟩) 123 (⟨54584407,88473600,by decide,by decide⟩ : ℚ) (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2156_0_0v (by simp) n2156_0_0t5
private theorem n2156_0_0j6 : SpanFeatureComponent (atomOwner ⟨2156,by decide⟩) 123 (⟨54584407,88473600,by decide,by decide⟩ : ℚ) (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2156_0_0v (fun _ => activeSpan123) n2156_0_0t6
private theorem n2156_0_0j7 : SpanFeatureComponent (atomOwner ⟨2156,by decide⟩) 123 (⟨54584407,88473600,by decide,by decide⟩ : ℚ) (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2156_0_0v (by simp) n2156_0_0t7
private theorem n2156_0_0j8 : SpanFeatureComponent (atomOwner ⟨2156,by decide⟩) 123 (⟨54584407,88473600,by decide,by decide⟩ : ℚ) (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2156_0_0v (by simp) n2156_0_0t8
private theorem n2156_0_0j9 : SpanFeatureComponent (atomOwner ⟨2156,by decide⟩) 123 (⟨54584407,88473600,by decide,by decide⟩ : ℚ) (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2156_0_0v (by simp) n2156_0_0t9
private theorem n2156_0_0j4 : SpanFeatureComponent (atomOwner ⟨2156,by decide⟩) 123 (⟨54584407,88473600,by decide,by decide⟩ : ℚ) (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2156_valid endpointValue2157_valid endpointPass2156_4
private theorem n2156_0_0j10 : SpanFeatureComponent (atomOwner ⟨2156,by decide⟩) 123 (⟨54584407,88473600,by decide,by decide⟩ : ℚ) (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2156_valid endpointValue2157_valid endpointPass2156_10
theorem atomReplay2156 : Numerics.SpanFeatureBounds (atomOwner ⟨2156,by decide⟩) (atomSpan ⟨2156,by decide⟩) (atomLeft ⟨2156,by decide⟩) (atomRight ⟨2156,by decide⟩) := by
  have hs : atomSpan ⟨2156,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2156,by decide⟩ = (⟨54584407,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2156,by decide⟩ = (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2156_0_0j0
  · exact n2156_0_0j1
  · exact n2156_0_0j2
  · exact n2156_0_0j3
  · exact n2156_0_0j4
  · exact n2156_0_0j5
  · exact n2156_0_0j6
  · exact n2156_0_0j7
  · exact n2156_0_0j8
  · exact n2156_0_0j9
  · exact n2156_0_0j10
private theorem n2157_0_0j0 : SpanFeatureComponent (atomOwner ⟨2157,by decide⟩) 123 (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) (⟨129389273,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2157_0_0v (by simp) n2157_0_0t0
private theorem n2157_0_0j1 : SpanFeatureComponent (atomOwner ⟨2157,by decide⟩) 123 (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) (⟨129389273,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2157_0_0v (by simp) n2157_0_0t1
private theorem n2157_0_0j2 : SpanFeatureComponent (atomOwner ⟨2157,by decide⟩) 123 (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) (⟨129389273,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2157_0_0v (by simp) n2157_0_0t2
private theorem n2157_0_0j3 : SpanFeatureComponent (atomOwner ⟨2157,by decide⟩) 123 (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) (⟨129389273,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2157_0_0v (by simp) n2157_0_0t3
private theorem n2157_0_0j5 : SpanFeatureComponent (atomOwner ⟨2157,by decide⟩) 123 (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) (⟨129389273,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2157_0_0v (by simp) n2157_0_0t5
private theorem n2157_0_0j6 : SpanFeatureComponent (atomOwner ⟨2157,by decide⟩) 123 (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) (⟨129389273,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2157_0_0v (fun _ => activeSpan123) n2157_0_0t6
private theorem n2157_0_0j7 : SpanFeatureComponent (atomOwner ⟨2157,by decide⟩) 123 (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) (⟨129389273,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2157_0_0v (by simp) n2157_0_0t7
private theorem n2157_0_0j8 : SpanFeatureComponent (atomOwner ⟨2157,by decide⟩) 123 (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) (⟨129389273,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2157_0_0v (by simp) n2157_0_0t8
private theorem n2157_0_0j9 : SpanFeatureComponent (atomOwner ⟨2157,by decide⟩) 123 (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) (⟨129389273,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2157_0_0v (by simp) n2157_0_0t9
private theorem n2157_0_0j4 : SpanFeatureComponent (atomOwner ⟨2157,by decide⟩) 123 (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) (⟨129389273,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2157_valid endpointValue2158_valid endpointPass2157_4
private theorem n2157_0_0j10 : SpanFeatureComponent (atomOwner ⟨2157,by decide⟩) 123 (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) (⟨129389273,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2157_valid endpointValue2158_valid endpointPass2157_10
theorem atomReplay2157 : Numerics.SpanFeatureBounds (atomOwner ⟨2157,by decide⟩) (atomSpan ⟨2157,by decide⟩) (atomLeft ⟨2157,by decide⟩) (atomRight ⟨2157,by decide⟩) := by
  have hs : atomSpan ⟨2157,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2157,by decide⟩ = (⟨27947649511,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2157,by decide⟩ = (⟨129389273,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2157_0_0j0
  · exact n2157_0_0j1
  · exact n2157_0_0j2
  · exact n2157_0_0j3
  · exact n2157_0_0j4
  · exact n2157_0_0j5
  · exact n2157_0_0j6
  · exact n2157_0_0j7
  · exact n2157_0_0j8
  · exact n2157_0_0j9
  · exact n2157_0_0j10
private theorem n2158_0_0j0 : SpanFeatureComponent (atomOwner ⟨2158,by decide⟩) 123 (⟨129389273,209715200,by decide,by decide⟩ : ℚ) (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2158_0_0v (by simp) n2158_0_0t0
private theorem n2158_0_0j1 : SpanFeatureComponent (atomOwner ⟨2158,by decide⟩) 123 (⟨129389273,209715200,by decide,by decide⟩ : ℚ) (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2158_0_0v (by simp) n2158_0_0t1
private theorem n2158_0_0j2 : SpanFeatureComponent (atomOwner ⟨2158,by decide⟩) 123 (⟨129389273,209715200,by decide,by decide⟩ : ℚ) (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2158_0_0v (by simp) n2158_0_0t2
private theorem n2158_0_0j3 : SpanFeatureComponent (atomOwner ⟨2158,by decide⟩) 123 (⟨129389273,209715200,by decide,by decide⟩ : ℚ) (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2158_0_0v (by simp) n2158_0_0t3
private theorem n2158_0_0j5 : SpanFeatureComponent (atomOwner ⟨2158,by decide⟩) 123 (⟨129389273,209715200,by decide,by decide⟩ : ℚ) (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2158_0_0v (by simp) n2158_0_0t5
private theorem n2158_0_0j6 : SpanFeatureComponent (atomOwner ⟨2158,by decide⟩) 123 (⟨129389273,209715200,by decide,by decide⟩ : ℚ) (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2158_0_0v (fun _ => activeSpan123) n2158_0_0t6
private theorem n2158_0_0j7 : SpanFeatureComponent (atomOwner ⟨2158,by decide⟩) 123 (⟨129389273,209715200,by decide,by decide⟩ : ℚ) (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2158_0_0v (by simp) n2158_0_0t7
private theorem n2158_0_0j8 : SpanFeatureComponent (atomOwner ⟨2158,by decide⟩) 123 (⟨129389273,209715200,by decide,by decide⟩ : ℚ) (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2158_0_0v (by simp) n2158_0_0t8
private theorem n2158_0_0j9 : SpanFeatureComponent (atomOwner ⟨2158,by decide⟩) 123 (⟨129389273,209715200,by decide,by decide⟩ : ℚ) (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2158_0_0v (by simp) n2158_0_0t9
private theorem n2158_0_0j4 : SpanFeatureComponent (atomOwner ⟨2158,by decide⟩) 123 (⟨129389273,209715200,by decide,by decide⟩ : ℚ) (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2158_valid endpointValue2159_valid endpointPass2158_4
private theorem n2158_0_0j10 : SpanFeatureComponent (atomOwner ⟨2158,by decide⟩) 123 (⟨129389273,209715200,by decide,by decide⟩ : ℚ) (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2158_valid endpointValue2159_valid endpointPass2158_10
theorem atomReplay2158 : Numerics.SpanFeatureBounds (atomOwner ⟨2158,by decide⟩) (atomSpan ⟨2158,by decide⟩) (atomLeft ⟨2158,by decide⟩) (atomRight ⟨2158,by decide⟩) := by
  have hs : atomSpan ⟨2158,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2158,by decide⟩ = (⟨129389273,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2158,by decide⟩ = (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2158_0_0j0
  · exact n2158_0_0j1
  · exact n2158_0_0j2
  · exact n2158_0_0j3
  · exact n2158_0_0j4
  · exact n2158_0_0j5
  · exact n2158_0_0j6
  · exact n2158_0_0j7
  · exact n2158_0_0j8
  · exact n2158_0_0j9
  · exact n2158_0_0j10
private theorem n2159_0_0j0 : SpanFeatureComponent (atomOwner ⟨2159,by decide⟩) 123 (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) (⟨436702357,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2159_0_0v (by simp) n2159_0_0t0
private theorem n2159_0_0j1 : SpanFeatureComponent (atomOwner ⟨2159,by decide⟩) 123 (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) (⟨436702357,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2159_0_0v (by simp) n2159_0_0t1
private theorem n2159_0_0j2 : SpanFeatureComponent (atomOwner ⟨2159,by decide⟩) 123 (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) (⟨436702357,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2159_0_0v (by simp) n2159_0_0t2
private theorem n2159_0_0j3 : SpanFeatureComponent (atomOwner ⟨2159,by decide⟩) 123 (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) (⟨436702357,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2159_0_0v (by simp) n2159_0_0t3
private theorem n2159_0_0j5 : SpanFeatureComponent (atomOwner ⟨2159,by decide⟩) 123 (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) (⟨436702357,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2159_0_0v (by simp) n2159_0_0t5
private theorem n2159_0_0j6 : SpanFeatureComponent (atomOwner ⟨2159,by decide⟩) 123 (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) (⟨436702357,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2159_0_0v (fun _ => activeSpan123) n2159_0_0t6
private theorem n2159_0_0j7 : SpanFeatureComponent (atomOwner ⟨2159,by decide⟩) 123 (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) (⟨436702357,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2159_0_0v (by simp) n2159_0_0t7
private theorem n2159_0_0j8 : SpanFeatureComponent (atomOwner ⟨2159,by decide⟩) 123 (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) (⟨436702357,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2159_0_0v (by simp) n2159_0_0t8
private theorem n2159_0_0j9 : SpanFeatureComponent (atomOwner ⟨2159,by decide⟩) 123 (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) (⟨436702357,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2159_0_0v (by simp) n2159_0_0t9
private theorem n2159_0_0j4 : SpanFeatureComponent (atomOwner ⟨2159,by decide⟩) 123 (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) (⟨436702357,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2159_valid endpointValue2160_valid endpointPass2159_4
private theorem n2159_0_0j10 : SpanFeatureComponent (atomOwner ⟨2159,by decide⟩) 123 (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) (⟨436702357,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2159_valid endpointValue2160_valid endpointPass2159_10
theorem atomReplay2159 : Numerics.SpanFeatureBounds (atomOwner ⟨2159,by decide⟩) (atomSpan ⟨2159,by decide⟩) (atomLeft ⟨2159,by decide⟩) (atomRight ⟨2159,by decide⟩) := by
  have hs : atomSpan ⟨2159,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2159,by decide⟩ = (⟨27948516749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2159,by decide⟩ = (⟨436702357,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2159_0_0j0
  · exact n2159_0_0j1
  · exact n2159_0_0j2
  · exact n2159_0_0j3
  · exact n2159_0_0j4
  · exact n2159_0_0j5
  · exact n2159_0_0j6
  · exact n2159_0_0j7
  · exact n2159_0_0j8
  · exact n2159_0_0j9
  · exact n2159_0_0j10
private theorem n2160_0_0j0 : SpanFeatureComponent (atomOwner ⟨2160,by decide⟩) 123 (⟨436702357,707788800,by decide,by decide⟩ : ℚ) (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2160_0_0v (by simp) n2160_0_0t0
private theorem n2160_0_0j1 : SpanFeatureComponent (atomOwner ⟨2160,by decide⟩) 123 (⟨436702357,707788800,by decide,by decide⟩ : ℚ) (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2160_0_0v (by simp) n2160_0_0t1
private theorem n2160_0_0j2 : SpanFeatureComponent (atomOwner ⟨2160,by decide⟩) 123 (⟨436702357,707788800,by decide,by decide⟩ : ℚ) (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2160_0_0v (by simp) n2160_0_0t2
private theorem n2160_0_0j3 : SpanFeatureComponent (atomOwner ⟨2160,by decide⟩) 123 (⟨436702357,707788800,by decide,by decide⟩ : ℚ) (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2160_0_0v (by simp) n2160_0_0t3
private theorem n2160_0_0j5 : SpanFeatureComponent (atomOwner ⟨2160,by decide⟩) 123 (⟨436702357,707788800,by decide,by decide⟩ : ℚ) (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2160_0_0v (by simp) n2160_0_0t5
private theorem n2160_0_0j6 : SpanFeatureComponent (atomOwner ⟨2160,by decide⟩) 123 (⟨436702357,707788800,by decide,by decide⟩ : ℚ) (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2160_0_0v (fun _ => activeSpan123) n2160_0_0t6
private theorem n2160_0_0j7 : SpanFeatureComponent (atomOwner ⟨2160,by decide⟩) 123 (⟨436702357,707788800,by decide,by decide⟩ : ℚ) (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2160_0_0v (by simp) n2160_0_0t7
private theorem n2160_0_0j8 : SpanFeatureComponent (atomOwner ⟨2160,by decide⟩) 123 (⟨436702357,707788800,by decide,by decide⟩ : ℚ) (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2160_0_0v (by simp) n2160_0_0t8
private theorem n2160_0_0j9 : SpanFeatureComponent (atomOwner ⟨2160,by decide⟩) 123 (⟨436702357,707788800,by decide,by decide⟩ : ℚ) (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2160_0_0v (by simp) n2160_0_0t9
private theorem n2160_0_0j4 : SpanFeatureComponent (atomOwner ⟨2160,by decide⟩) 123 (⟨436702357,707788800,by decide,by decide⟩ : ℚ) (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2160_valid endpointValue2161_valid endpointPass2160_4
private theorem n2160_0_0j10 : SpanFeatureComponent (atomOwner ⟨2160,by decide⟩) 123 (⟨436702357,707788800,by decide,by decide⟩ : ℚ) (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2160_valid endpointValue2161_valid endpointPass2160_10
theorem atomReplay2160 : Numerics.SpanFeatureBounds (atomOwner ⟨2160,by decide⟩) (atomSpan ⟨2160,by decide⟩) (atomLeft ⟨2160,by decide⟩) (atomRight ⟨2160,by decide⟩) := by
  have hs : atomSpan ⟨2160,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2160,by decide⟩ = (⟨436702357,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2160,by decide⟩ = (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2160_0_0j0
  · exact n2160_0_0j1
  · exact n2160_0_0j2
  · exact n2160_0_0j3
  · exact n2160_0_0j4
  · exact n2160_0_0j5
  · exact n2160_0_0j6
  · exact n2160_0_0j7
  · exact n2160_0_0j8
  · exact n2160_0_0j9
  · exact n2160_0_0j10
private theorem n2161_0_0j0 : SpanFeatureComponent (atomOwner ⟨2161,by decide⟩) 123 (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2161_0_0v (by simp) n2161_0_0t0
private theorem n2161_0_0j1 : SpanFeatureComponent (atomOwner ⟨2161,by decide⟩) 123 (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2161_0_0v (by simp) n2161_0_0t1
private theorem n2161_0_0j2 : SpanFeatureComponent (atomOwner ⟨2161,by decide⟩) 123 (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2161_0_0v (by simp) n2161_0_0t2
private theorem n2161_0_0j3 : SpanFeatureComponent (atomOwner ⟨2161,by decide⟩) 123 (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2161_0_0v (by simp) n2161_0_0t3
private theorem n2161_0_0j5 : SpanFeatureComponent (atomOwner ⟨2161,by decide⟩) 123 (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2161_0_0v (by simp) n2161_0_0t5
private theorem n2161_0_0j6 : SpanFeatureComponent (atomOwner ⟨2161,by decide⟩) 123 (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2161_0_0v (fun _ => activeSpan123) n2161_0_0t6
private theorem n2161_0_0j7 : SpanFeatureComponent (atomOwner ⟨2161,by decide⟩) 123 (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2161_0_0v (by simp) n2161_0_0t7
private theorem n2161_0_0j8 : SpanFeatureComponent (atomOwner ⟨2161,by decide⟩) 123 (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2161_0_0v (by simp) n2161_0_0t8
private theorem n2161_0_0j9 : SpanFeatureComponent (atomOwner ⟨2161,by decide⟩) 123 (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2161_0_0v (by simp) n2161_0_0t9
private theorem n2161_0_0j4 : SpanFeatureComponent (atomOwner ⟨2161,by decide⟩) 123 (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2161_valid endpointValue2162_valid endpointPass2161_4
private theorem n2161_0_0j10 : SpanFeatureComponent (atomOwner ⟨2161,by decide⟩) 123 (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2161_valid endpointValue2162_valid endpointPass2161_10
theorem atomReplay2161 : Numerics.SpanFeatureBounds (atomOwner ⟨2161,by decide⟩) (atomSpan ⟨2161,by decide⟩) (atomLeft ⟨2161,by decide⟩) (atomRight ⟨2161,by decide⟩) := by
  have hs : atomSpan ⟨2161,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2161,by decide⟩ = (⟨1035162417,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2161,by decide⟩ = (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2161_0_0j0
  · exact n2161_0_0j1
  · exact n2161_0_0j2
  · exact n2161_0_0j3
  · exact n2161_0_0j4
  · exact n2161_0_0j5
  · exact n2161_0_0j6
  · exact n2161_0_0j7
  · exact n2161_0_0j8
  · exact n2161_0_0j9
  · exact n2161_0_0j10
private theorem n2162_0_0j0 : SpanFeatureComponent (atomOwner ⟨2162,by decide⟩) 123 (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2162_0_0v (by simp) n2162_0_0t0
private theorem n2162_0_0j1 : SpanFeatureComponent (atomOwner ⟨2162,by decide⟩) 123 (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2162_0_0v (by simp) n2162_0_0t1
private theorem n2162_0_0j2 : SpanFeatureComponent (atomOwner ⟨2162,by decide⟩) 123 (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2162_0_0v (by simp) n2162_0_0t2
private theorem n2162_0_0j3 : SpanFeatureComponent (atomOwner ⟨2162,by decide⟩) 123 (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2162_0_0v (by simp) n2162_0_0t3
private theorem n2162_0_0j5 : SpanFeatureComponent (atomOwner ⟨2162,by decide⟩) 123 (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2162_0_0v (by simp) n2162_0_0t5
private theorem n2162_0_0j6 : SpanFeatureComponent (atomOwner ⟨2162,by decide⟩) 123 (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2162_0_0v (fun _ => activeSpan123) n2162_0_0t6
private theorem n2162_0_0j7 : SpanFeatureComponent (atomOwner ⟨2162,by decide⟩) 123 (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2162_0_0v (by simp) n2162_0_0t7
private theorem n2162_0_0j8 : SpanFeatureComponent (atomOwner ⟨2162,by decide⟩) 123 (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2162_0_0v (by simp) n2162_0_0t8
private theorem n2162_0_0j9 : SpanFeatureComponent (atomOwner ⟨2162,by decide⟩) 123 (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2162_0_0v (by simp) n2162_0_0t9
private theorem n2162_0_0j4 : SpanFeatureComponent (atomOwner ⟨2162,by decide⟩) 123 (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2162_valid endpointValue2163_valid endpointPass2162_4
private theorem n2162_0_0j10 : SpanFeatureComponent (atomOwner ⟨2162,by decide⟩) 123 (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2162_valid endpointValue2163_valid endpointPass2162_10
theorem atomReplay2162 : Numerics.SpanFeatureBounds (atomOwner ⟨2162,by decide⟩) (atomSpan ⟨2162,by decide⟩) (atomLeft ⟨2162,by decide⟩) (atomRight ⟨2162,by decide⟩) := by
  have hs : atomSpan ⟨2162,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2162,by decide⟩ = (⟨3493727497,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2162,by decide⟩ = (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2162_0_0j0
  · exact n2162_0_0j1
  · exact n2162_0_0j2
  · exact n2162_0_0j3
  · exact n2162_0_0j4
  · exact n2162_0_0j5
  · exact n2162_0_0j6
  · exact n2162_0_0j7
  · exact n2162_0_0j8
  · exact n2162_0_0j9
  · exact n2162_0_0j10
private theorem n2163_0_0j0 : SpanFeatureComponent (atomOwner ⟨2163,by decide⟩) 123 (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) (⟨252737,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2163_0_0v (by simp) n2163_0_0t0
private theorem n2163_0_0j1 : SpanFeatureComponent (atomOwner ⟨2163,by decide⟩) 123 (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) (⟨252737,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2163_0_0v (by simp) n2163_0_0t1
private theorem n2163_0_0j2 : SpanFeatureComponent (atomOwner ⟨2163,by decide⟩) 123 (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) (⟨252737,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2163_0_0v (by simp) n2163_0_0t2
private theorem n2163_0_0j3 : SpanFeatureComponent (atomOwner ⟨2163,by decide⟩) 123 (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) (⟨252737,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2163_0_0v (by simp) n2163_0_0t3
private theorem n2163_0_0j5 : SpanFeatureComponent (atomOwner ⟨2163,by decide⟩) 123 (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) (⟨252737,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2163_0_0v (by simp) n2163_0_0t5
private theorem n2163_0_0j6 : SpanFeatureComponent (atomOwner ⟨2163,by decide⟩) 123 (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) (⟨252737,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2163_0_0v (fun _ => activeSpan123) n2163_0_0t6
private theorem n2163_0_0j7 : SpanFeatureComponent (atomOwner ⟨2163,by decide⟩) 123 (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) (⟨252737,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2163_0_0v (by simp) n2163_0_0t7
private theorem n2163_0_0j8 : SpanFeatureComponent (atomOwner ⟨2163,by decide⟩) 123 (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) (⟨252737,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2163_0_0v (by simp) n2163_0_0t8
private theorem n2163_0_0j9 : SpanFeatureComponent (atomOwner ⟨2163,by decide⟩) 123 (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) (⟨252737,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2163_0_0v (by simp) n2163_0_0t9
private theorem n2163_0_0j4 : SpanFeatureComponent (atomOwner ⟨2163,by decide⟩) 123 (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) (⟨252737,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2163_valid endpointValue2164_valid endpointPass2163_4
private theorem n2163_0_0j10 : SpanFeatureComponent (atomOwner ⟨2163,by decide⟩) 123 (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) (⟨252737,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2163_valid endpointValue2164_valid endpointPass2163_10
theorem atomReplay2163 : Numerics.SpanFeatureBounds (atomOwner ⟨2163,by decide⟩) (atomSpan ⟨2163,by decide⟩) (atomLeft ⟨2163,by decide⟩) (atomRight ⟨2163,by decide⟩) := by
  have hs : atomSpan ⟨2163,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2163,by decide⟩ = (⟨27950254993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2163,by decide⟩ = (⟨252737,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2163_0_0j0
  · exact n2163_0_0j1
  · exact n2163_0_0j2
  · exact n2163_0_0j3
  · exact n2163_0_0j4
  · exact n2163_0_0j5
  · exact n2163_0_0j6
  · exact n2163_0_0j7
  · exact n2163_0_0j8
  · exact n2163_0_0j9
  · exact n2163_0_0j10
private theorem n2164_0_0j0 : SpanFeatureComponent (atomOwner ⟨2164,by decide⟩) 123 (⟨252737,409600,by decide,by decide⟩ : ℚ) (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2164_0_0v (by simp) n2164_0_0t0
private theorem n2164_0_0j1 : SpanFeatureComponent (atomOwner ⟨2164,by decide⟩) 123 (⟨252737,409600,by decide,by decide⟩ : ℚ) (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2164_0_0v (by simp) n2164_0_0t1
private theorem n2164_0_0j2 : SpanFeatureComponent (atomOwner ⟨2164,by decide⟩) 123 (⟨252737,409600,by decide,by decide⟩ : ℚ) (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2164_0_0v (by simp) n2164_0_0t2
private theorem n2164_0_0j3 : SpanFeatureComponent (atomOwner ⟨2164,by decide⟩) 123 (⟨252737,409600,by decide,by decide⟩ : ℚ) (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2164_0_0v (by simp) n2164_0_0t3
private theorem n2164_0_0j5 : SpanFeatureComponent (atomOwner ⟨2164,by decide⟩) 123 (⟨252737,409600,by decide,by decide⟩ : ℚ) (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2164_0_0v (by simp) n2164_0_0t5
private theorem n2164_0_0j6 : SpanFeatureComponent (atomOwner ⟨2164,by decide⟩) 123 (⟨252737,409600,by decide,by decide⟩ : ℚ) (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2164_0_0v (fun _ => activeSpan123) n2164_0_0t6
private theorem n2164_0_0j7 : SpanFeatureComponent (atomOwner ⟨2164,by decide⟩) 123 (⟨252737,409600,by decide,by decide⟩ : ℚ) (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2164_0_0v (by simp) n2164_0_0t7
private theorem n2164_0_0j8 : SpanFeatureComponent (atomOwner ⟨2164,by decide⟩) 123 (⟨252737,409600,by decide,by decide⟩ : ℚ) (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2164_0_0v (by simp) n2164_0_0t8
private theorem n2164_0_0j9 : SpanFeatureComponent (atomOwner ⟨2164,by decide⟩) 123 (⟨252737,409600,by decide,by decide⟩ : ℚ) (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2164_0_0v (by simp) n2164_0_0t9
private theorem n2164_0_0j4 : SpanFeatureComponent (atomOwner ⟨2164,by decide⟩) 123 (⟨252737,409600,by decide,by decide⟩ : ℚ) (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2164_valid endpointValue2165_valid endpointPass2164_4
private theorem n2164_0_0j10 : SpanFeatureComponent (atomOwner ⟨2164,by decide⟩) 123 (⟨252737,409600,by decide,by decide⟩ : ℚ) (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2164_valid endpointValue2165_valid endpointPass2164_10
theorem atomReplay2164 : Numerics.SpanFeatureBounds (atomOwner ⟨2164,by decide⟩) (atomSpan ⟨2164,by decide⟩) (atomLeft ⟨2164,by decide⟩) (atomRight ⟨2164,by decide⟩) := by
  have hs : atomSpan ⟨2164,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2164,by decide⟩ = (⟨252737,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2164,by decide⟩ = (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2164_0_0j0
  · exact n2164_0_0j1
  · exact n2164_0_0j2
  · exact n2164_0_0j3
  · exact n2164_0_0j4
  · exact n2164_0_0j5
  · exact n2164_0_0j6
  · exact n2164_0_0j7
  · exact n2164_0_0j8
  · exact n2164_0_0j9
  · exact n2164_0_0j10
private theorem n2165_0_0j0 : SpanFeatureComponent (atomOwner ⟨2165,by decide⟩) 123 (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2165_0_0v (by simp) n2165_0_0t0
private theorem n2165_0_0j1 : SpanFeatureComponent (atomOwner ⟨2165,by decide⟩) 123 (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2165_0_0v (by simp) n2165_0_0t1
private theorem n2165_0_0j2 : SpanFeatureComponent (atomOwner ⟨2165,by decide⟩) 123 (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2165_0_0v (by simp) n2165_0_0t2
private theorem n2165_0_0j3 : SpanFeatureComponent (atomOwner ⟨2165,by decide⟩) 123 (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2165_0_0v (by simp) n2165_0_0t3
private theorem n2165_0_0j5 : SpanFeatureComponent (atomOwner ⟨2165,by decide⟩) 123 (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2165_0_0v (by simp) n2165_0_0t5
private theorem n2165_0_0j6 : SpanFeatureComponent (atomOwner ⟨2165,by decide⟩) 123 (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2165_0_0v (fun _ => activeSpan123) n2165_0_0t6
private theorem n2165_0_0j7 : SpanFeatureComponent (atomOwner ⟨2165,by decide⟩) 123 (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2165_0_0v (by simp) n2165_0_0t7
private theorem n2165_0_0j8 : SpanFeatureComponent (atomOwner ⟨2165,by decide⟩) 123 (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2165_0_0v (by simp) n2165_0_0t8
private theorem n2165_0_0j9 : SpanFeatureComponent (atomOwner ⟨2165,by decide⟩) 123 (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2165_0_0v (by simp) n2165_0_0t9
private theorem n2165_0_0j4 : SpanFeatureComponent (atomOwner ⟨2165,by decide⟩) 123 (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2165_valid endpointValue2166_valid endpointPass2165_4
private theorem n2165_0_0j10 : SpanFeatureComponent (atomOwner ⟨2165,by decide⟩) 123 (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2165_valid endpointValue2166_valid endpointPass2165_10
theorem atomReplay2165 : Numerics.SpanFeatureBounds (atomOwner ⟨2165,by decide⟩) (atomSpan ⟨2165,by decide⟩) (atomLeft ⟨2165,by decide⟩) (atomRight ⟨2165,by decide⟩) := by
  have hs : atomSpan ⟨2165,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2165,by decide⟩ = (⟨27951125903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2165,by decide⟩ = (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2165_0_0j0
  · exact n2165_0_0j1
  · exact n2165_0_0j2
  · exact n2165_0_0j3
  · exact n2165_0_0j4
  · exact n2165_0_0j5
  · exact n2165_0_0j6
  · exact n2165_0_0j7
  · exact n2165_0_0j8
  · exact n2165_0_0j9
  · exact n2165_0_0j10
private theorem n2166_0_0j0 : SpanFeatureComponent (atomOwner ⟨2166,by decide⟩) 123 (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2166_0_0v (by simp) n2166_0_0t0
private theorem n2166_0_0j1 : SpanFeatureComponent (atomOwner ⟨2166,by decide⟩) 123 (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2166_0_0v (by simp) n2166_0_0t1
private theorem n2166_0_0j2 : SpanFeatureComponent (atomOwner ⟨2166,by decide⟩) 123 (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2166_0_0v (by simp) n2166_0_0t2
private theorem n2166_0_0j3 : SpanFeatureComponent (atomOwner ⟨2166,by decide⟩) 123 (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2166_0_0v (by simp) n2166_0_0t3
private theorem n2166_0_0j5 : SpanFeatureComponent (atomOwner ⟨2166,by decide⟩) 123 (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2166_0_0v (by simp) n2166_0_0t5
private theorem n2166_0_0j6 : SpanFeatureComponent (atomOwner ⟨2166,by decide⟩) 123 (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2166_0_0v (fun _ => activeSpan123) n2166_0_0t6
private theorem n2166_0_0j7 : SpanFeatureComponent (atomOwner ⟨2166,by decide⟩) 123 (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2166_0_0v (by simp) n2166_0_0t7
private theorem n2166_0_0j8 : SpanFeatureComponent (atomOwner ⟨2166,by decide⟩) 123 (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2166_0_0v (by simp) n2166_0_0t8
private theorem n2166_0_0j9 : SpanFeatureComponent (atomOwner ⟨2166,by decide⟩) 123 (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2166_0_0v (by simp) n2166_0_0t9
private theorem n2166_0_0j4 : SpanFeatureComponent (atomOwner ⟨2166,by decide⟩) 123 (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2166_valid endpointValue2167_valid endpointPass2166_4
private theorem n2166_0_0j10 : SpanFeatureComponent (atomOwner ⟨2166,by decide⟩) 123 (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2166_valid endpointValue2167_valid endpointPass2166_10
theorem atomReplay2166 : Numerics.SpanFeatureBounds (atomOwner ⟨2166,by decide⟩) (atomSpan ⟨2166,by decide⟩) (atomLeft ⟨2166,by decide⟩) (atomRight ⟨2166,by decide⟩) := by
  have hs : atomSpan ⟨2166,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2166,by decide⟩ = (⟨3493945223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2166,by decide⟩ = (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2166_0_0j0
  · exact n2166_0_0j1
  · exact n2166_0_0j2
  · exact n2166_0_0j3
  · exact n2166_0_0j4
  · exact n2166_0_0j5
  · exact n2166_0_0j6
  · exact n2166_0_0j7
  · exact n2166_0_0j8
  · exact n2166_0_0j9
  · exact n2166_0_0j10
private theorem n2167_0_0j0 : SpanFeatureComponent (atomOwner ⟨2167,by decide⟩) 123 (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) (⟨436756787,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2167_0_0v (by simp) n2167_0_0t0
private theorem n2167_0_0j1 : SpanFeatureComponent (atomOwner ⟨2167,by decide⟩) 123 (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) (⟨436756787,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2167_0_0v (by simp) n2167_0_0t1
private theorem n2167_0_0j2 : SpanFeatureComponent (atomOwner ⟨2167,by decide⟩) 123 (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) (⟨436756787,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2167_0_0v (by simp) n2167_0_0t2
private theorem n2167_0_0j3 : SpanFeatureComponent (atomOwner ⟨2167,by decide⟩) 123 (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) (⟨436756787,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2167_0_0v (by simp) n2167_0_0t3
private theorem n2167_0_0j5 : SpanFeatureComponent (atomOwner ⟨2167,by decide⟩) 123 (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) (⟨436756787,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2167_0_0v (by simp) n2167_0_0t5
private theorem n2167_0_0j6 : SpanFeatureComponent (atomOwner ⟨2167,by decide⟩) 123 (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) (⟨436756787,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2167_0_0v (fun _ => activeSpan123) n2167_0_0t6
private theorem n2167_0_0j7 : SpanFeatureComponent (atomOwner ⟨2167,by decide⟩) 123 (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) (⟨436756787,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2167_0_0v (by simp) n2167_0_0t7
private theorem n2167_0_0j8 : SpanFeatureComponent (atomOwner ⟨2167,by decide⟩) 123 (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) (⟨436756787,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2167_0_0v (by simp) n2167_0_0t8
private theorem n2167_0_0j9 : SpanFeatureComponent (atomOwner ⟨2167,by decide⟩) 123 (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) (⟨436756787,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2167_0_0v (by simp) n2167_0_0t9
private theorem n2167_0_0j4 : SpanFeatureComponent (atomOwner ⟨2167,by decide⟩) 123 (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) (⟨436756787,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2167_valid endpointValue2168_valid endpointPass2167_4
private theorem n2167_0_0j10 : SpanFeatureComponent (atomOwner ⟨2167,by decide⟩) 123 (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) (⟨436756787,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2167_valid endpointValue2168_valid endpointPass2167_10
theorem atomReplay2167 : Numerics.SpanFeatureBounds (atomOwner ⟨2167,by decide⟩) (atomSpan ⟨2167,by decide⟩) (atomLeft ⟨2167,by decide⟩) (atomRight ⟨2167,by decide⟩) := by
  have hs : atomSpan ⟨2167,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2167,by decide⟩ = (⟨1035259183,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2167,by decide⟩ = (⟨436756787,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2167_0_0j0
  · exact n2167_0_0j1
  · exact n2167_0_0j2
  · exact n2167_0_0j3
  · exact n2167_0_0j4
  · exact n2167_0_0j5
  · exact n2167_0_0j6
  · exact n2167_0_0j7
  · exact n2167_0_0j8
  · exact n2167_0_0j9
  · exact n2167_0_0j10
private theorem n2168_0_0j0 : SpanFeatureComponent (atomOwner ⟨2168,by decide⟩) 123 (⟨436756787,707788800,by decide,by decide⟩ : ℚ) (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2168_0_0v (by simp) n2168_0_0t0
private theorem n2168_0_0j1 : SpanFeatureComponent (atomOwner ⟨2168,by decide⟩) 123 (⟨436756787,707788800,by decide,by decide⟩ : ℚ) (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2168_0_0v (by simp) n2168_0_0t1
private theorem n2168_0_0j2 : SpanFeatureComponent (atomOwner ⟨2168,by decide⟩) 123 (⟨436756787,707788800,by decide,by decide⟩ : ℚ) (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2168_0_0v (by simp) n2168_0_0t2
private theorem n2168_0_0j3 : SpanFeatureComponent (atomOwner ⟨2168,by decide⟩) 123 (⟨436756787,707788800,by decide,by decide⟩ : ℚ) (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2168_0_0v (by simp) n2168_0_0t3
private theorem n2168_0_0j5 : SpanFeatureComponent (atomOwner ⟨2168,by decide⟩) 123 (⟨436756787,707788800,by decide,by decide⟩ : ℚ) (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2168_0_0v (by simp) n2168_0_0t5
private theorem n2168_0_0j6 : SpanFeatureComponent (atomOwner ⟨2168,by decide⟩) 123 (⟨436756787,707788800,by decide,by decide⟩ : ℚ) (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2168_0_0v (fun _ => activeSpan123) n2168_0_0t6
private theorem n2168_0_0j7 : SpanFeatureComponent (atomOwner ⟨2168,by decide⟩) 123 (⟨436756787,707788800,by decide,by decide⟩ : ℚ) (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2168_0_0v (by simp) n2168_0_0t7
private theorem n2168_0_0j8 : SpanFeatureComponent (atomOwner ⟨2168,by decide⟩) 123 (⟨436756787,707788800,by decide,by decide⟩ : ℚ) (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2168_0_0v (by simp) n2168_0_0t8
private theorem n2168_0_0j9 : SpanFeatureComponent (atomOwner ⟨2168,by decide⟩) 123 (⟨436756787,707788800,by decide,by decide⟩ : ℚ) (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2168_0_0v (by simp) n2168_0_0t9
private theorem n2168_0_0j4 : SpanFeatureComponent (atomOwner ⟨2168,by decide⟩) 123 (⟨436756787,707788800,by decide,by decide⟩ : ℚ) (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2168_valid endpointValue2169_valid endpointPass2168_4
private theorem n2168_0_0j10 : SpanFeatureComponent (atomOwner ⟨2168,by decide⟩) 123 (⟨436756787,707788800,by decide,by decide⟩ : ℚ) (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2168_valid endpointValue2169_valid endpointPass2168_10
theorem atomReplay2168 : Numerics.SpanFeatureBounds (atomOwner ⟨2168,by decide⟩) (atomSpan ⟨2168,by decide⟩) (atomLeft ⟨2168,by decide⟩) (atomRight ⟨2168,by decide⟩) := by
  have hs : atomSpan ⟨2168,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2168,by decide⟩ = (⟨436756787,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2168,by decide⟩ = (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2168_0_0j0
  · exact n2168_0_0j1
  · exact n2168_0_0j2
  · exact n2168_0_0j3
  · exact n2168_0_0j4
  · exact n2168_0_0j5
  · exact n2168_0_0j6
  · exact n2168_0_0j7
  · exact n2168_0_0j8
  · exact n2168_0_0j9
  · exact n2168_0_0j10
private theorem n2169_0_0j0 : SpanFeatureComponent (atomOwner ⟨2169,by decide⟩) 123 (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) (⟨129413463,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2169_0_0v (by simp) n2169_0_0t0
private theorem n2169_0_0j1 : SpanFeatureComponent (atomOwner ⟨2169,by decide⟩) 123 (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) (⟨129413463,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2169_0_0v (by simp) n2169_0_0t1
private theorem n2169_0_0j2 : SpanFeatureComponent (atomOwner ⟨2169,by decide⟩) 123 (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) (⟨129413463,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2169_0_0v (by simp) n2169_0_0t2
private theorem n2169_0_0j3 : SpanFeatureComponent (atomOwner ⟨2169,by decide⟩) 123 (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) (⟨129413463,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2169_0_0v (by simp) n2169_0_0t3
private theorem n2169_0_0j5 : SpanFeatureComponent (atomOwner ⟨2169,by decide⟩) 123 (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) (⟨129413463,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2169_0_0v (by simp) n2169_0_0t5
private theorem n2169_0_0j6 : SpanFeatureComponent (atomOwner ⟨2169,by decide⟩) 123 (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) (⟨129413463,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2169_0_0v (fun _ => activeSpan123) n2169_0_0t6
private theorem n2169_0_0j7 : SpanFeatureComponent (atomOwner ⟨2169,by decide⟩) 123 (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) (⟨129413463,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2169_0_0v (by simp) n2169_0_0t7
private theorem n2169_0_0j8 : SpanFeatureComponent (atomOwner ⟨2169,by decide⟩) 123 (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) (⟨129413463,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2169_0_0v (by simp) n2169_0_0t8
private theorem n2169_0_0j9 : SpanFeatureComponent (atomOwner ⟨2169,by decide⟩) 123 (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) (⟨129413463,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2169_0_0v (by simp) n2169_0_0t9
private theorem n2169_0_0j4 : SpanFeatureComponent (atomOwner ⟨2169,by decide⟩) 123 (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) (⟨129413463,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2169_valid endpointValue2170_valid endpointPass2169_4
private theorem n2169_0_0j10 : SpanFeatureComponent (atomOwner ⟨2169,by decide⟩) 123 (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) (⟨129413463,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2169_valid endpointValue2170_valid endpointPass2169_10
theorem atomReplay2169 : Numerics.SpanFeatureBounds (atomOwner ⟨2169,by decide⟩) (atomSpan ⟨2169,by decide⟩) (atomLeft ⟨2169,by decide⟩) (atomRight ⟨2169,by decide⟩) := by
  have hs : atomSpan ⟨2169,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2169,by decide⟩ = (⟨27952871059,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2169,by decide⟩ = (⟨129413463,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2169_0_0j0
  · exact n2169_0_0j1
  · exact n2169_0_0j2
  · exact n2169_0_0j3
  · exact n2169_0_0j4
  · exact n2169_0_0j5
  · exact n2169_0_0j6
  · exact n2169_0_0j7
  · exact n2169_0_0j8
  · exact n2169_0_0j9
  · exact n2169_0_0j10
private theorem n2170_0_0j0 : SpanFeatureComponent (atomOwner ⟨2170,by decide⟩) 123 (⟨129413463,209715200,by decide,by decide⟩ : ℚ) (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2170_0_0v (by simp) n2170_0_0t0
private theorem n2170_0_0j1 : SpanFeatureComponent (atomOwner ⟨2170,by decide⟩) 123 (⟨129413463,209715200,by decide,by decide⟩ : ℚ) (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2170_0_0v (by simp) n2170_0_0t1
private theorem n2170_0_0j2 : SpanFeatureComponent (atomOwner ⟨2170,by decide⟩) 123 (⟨129413463,209715200,by decide,by decide⟩ : ℚ) (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2170_0_0v (by simp) n2170_0_0t2
private theorem n2170_0_0j3 : SpanFeatureComponent (atomOwner ⟨2170,by decide⟩) 123 (⟨129413463,209715200,by decide,by decide⟩ : ℚ) (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2170_0_0v (by simp) n2170_0_0t3
private theorem n2170_0_0j5 : SpanFeatureComponent (atomOwner ⟨2170,by decide⟩) 123 (⟨129413463,209715200,by decide,by decide⟩ : ℚ) (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2170_0_0v (by simp) n2170_0_0t5
private theorem n2170_0_0j6 : SpanFeatureComponent (atomOwner ⟨2170,by decide⟩) 123 (⟨129413463,209715200,by decide,by decide⟩ : ℚ) (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2170_0_0v (fun _ => activeSpan123) n2170_0_0t6
private theorem n2170_0_0j7 : SpanFeatureComponent (atomOwner ⟨2170,by decide⟩) 123 (⟨129413463,209715200,by decide,by decide⟩ : ℚ) (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2170_0_0v (by simp) n2170_0_0t7
private theorem n2170_0_0j8 : SpanFeatureComponent (atomOwner ⟨2170,by decide⟩) 123 (⟨129413463,209715200,by decide,by decide⟩ : ℚ) (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2170_0_0v (by simp) n2170_0_0t8
private theorem n2170_0_0j9 : SpanFeatureComponent (atomOwner ⟨2170,by decide⟩) 123 (⟨129413463,209715200,by decide,by decide⟩ : ℚ) (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2170_0_0v (by simp) n2170_0_0t9
private theorem n2170_0_0j4 : SpanFeatureComponent (atomOwner ⟨2170,by decide⟩) 123 (⟨129413463,209715200,by decide,by decide⟩ : ℚ) (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2170_valid endpointValue2171_valid endpointPass2170_4
private theorem n2170_0_0j10 : SpanFeatureComponent (atomOwner ⟨2170,by decide⟩) 123 (⟨129413463,209715200,by decide,by decide⟩ : ℚ) (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2170_valid endpointValue2171_valid endpointPass2170_10
theorem atomReplay2170 : Numerics.SpanFeatureBounds (atomOwner ⟨2170,by decide⟩) (atomSpan ⟨2170,by decide⟩) (atomLeft ⟨2170,by decide⟩) (atomRight ⟨2170,by decide⟩) := by
  have hs : atomSpan ⟨2170,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2170,by decide⟩ = (⟨129413463,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2170,by decide⟩ = (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2170_0_0j0
  · exact n2170_0_0j1
  · exact n2170_0_0j2
  · exact n2170_0_0j3
  · exact n2170_0_0j4
  · exact n2170_0_0j5
  · exact n2170_0_0j6
  · exact n2170_0_0j7
  · exact n2170_0_0j8
  · exact n2170_0_0j9
  · exact n2170_0_0j10
private theorem n2171_0_0j0 : SpanFeatureComponent (atomOwner ⟨2171,by decide⟩) 123 (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) (⟨54598013,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2171_0_0v (by simp) n2171_0_0t0
private theorem n2171_0_0j1 : SpanFeatureComponent (atomOwner ⟨2171,by decide⟩) 123 (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) (⟨54598013,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2171_0_0v (by simp) n2171_0_0t1
private theorem n2171_0_0j2 : SpanFeatureComponent (atomOwner ⟨2171,by decide⟩) 123 (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) (⟨54598013,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2171_0_0v (by simp) n2171_0_0t2
private theorem n2171_0_0j3 : SpanFeatureComponent (atomOwner ⟨2171,by decide⟩) 123 (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) (⟨54598013,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2171_0_0v (by simp) n2171_0_0t3
private theorem n2171_0_0j5 : SpanFeatureComponent (atomOwner ⟨2171,by decide⟩) 123 (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) (⟨54598013,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2171_0_0v (by simp) n2171_0_0t5
private theorem n2171_0_0j6 : SpanFeatureComponent (atomOwner ⟨2171,by decide⟩) 123 (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) (⟨54598013,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2171_0_0v (fun _ => activeSpan123) n2171_0_0t6
private theorem n2171_0_0j7 : SpanFeatureComponent (atomOwner ⟨2171,by decide⟩) 123 (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) (⟨54598013,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2171_0_0v (by simp) n2171_0_0t7
private theorem n2171_0_0j8 : SpanFeatureComponent (atomOwner ⟨2171,by decide⟩) 123 (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) (⟨54598013,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2171_0_0v (by simp) n2171_0_0t8
private theorem n2171_0_0j9 : SpanFeatureComponent (atomOwner ⟨2171,by decide⟩) 123 (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) (⟨54598013,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2171_0_0v (by simp) n2171_0_0t9
private theorem n2171_0_0j4 : SpanFeatureComponent (atomOwner ⟨2171,by decide⟩) 123 (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) (⟨54598013,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2171_valid endpointValue2172_valid endpointPass2171_4
private theorem n2171_0_0j10 : SpanFeatureComponent (atomOwner ⟨2171,by decide⟩) 123 (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) (⟨54598013,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2171_valid endpointValue2172_valid endpointPass2171_10
theorem atomReplay2171 : Numerics.SpanFeatureBounds (atomOwner ⟨2171,by decide⟩) (atomSpan ⟨2171,by decide⟩) (atomLeft ⟨2171,by decide⟩) (atomRight ⟨2171,by decide⟩) := by
  have hs : atomSpan ⟨2171,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2171,by decide⟩ = (⟨27953745209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2171,by decide⟩ = (⟨54598013,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2171_0_0j0
  · exact n2171_0_0j1
  · exact n2171_0_0j2
  · exact n2171_0_0j3
  · exact n2171_0_0j4
  · exact n2171_0_0j5
  · exact n2171_0_0j6
  · exact n2171_0_0j7
  · exact n2171_0_0j8
  · exact n2171_0_0j9
  · exact n2171_0_0j10
private theorem n2172_0_0j0 : SpanFeatureComponent (atomOwner ⟨2172,by decide⟩) 123 (⟨54598013,88473600,by decide,by decide⟩ : ℚ) (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2172_0_0v (by simp) n2172_0_0t0
private theorem n2172_0_0j1 : SpanFeatureComponent (atomOwner ⟨2172,by decide⟩) 123 (⟨54598013,88473600,by decide,by decide⟩ : ℚ) (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2172_0_0v (by simp) n2172_0_0t1
private theorem n2172_0_0j2 : SpanFeatureComponent (atomOwner ⟨2172,by decide⟩) 123 (⟨54598013,88473600,by decide,by decide⟩ : ℚ) (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2172_0_0v (by simp) n2172_0_0t2
private theorem n2172_0_0j3 : SpanFeatureComponent (atomOwner ⟨2172,by decide⟩) 123 (⟨54598013,88473600,by decide,by decide⟩ : ℚ) (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2172_0_0v (by simp) n2172_0_0t3
private theorem n2172_0_0j5 : SpanFeatureComponent (atomOwner ⟨2172,by decide⟩) 123 (⟨54598013,88473600,by decide,by decide⟩ : ℚ) (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2172_0_0v (by simp) n2172_0_0t5
private theorem n2172_0_0j6 : SpanFeatureComponent (atomOwner ⟨2172,by decide⟩) 123 (⟨54598013,88473600,by decide,by decide⟩ : ℚ) (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2172_0_0v (fun _ => activeSpan123) n2172_0_0t6
private theorem n2172_0_0j7 : SpanFeatureComponent (atomOwner ⟨2172,by decide⟩) 123 (⟨54598013,88473600,by decide,by decide⟩ : ℚ) (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2172_0_0v (by simp) n2172_0_0t7
private theorem n2172_0_0j8 : SpanFeatureComponent (atomOwner ⟨2172,by decide⟩) 123 (⟨54598013,88473600,by decide,by decide⟩ : ℚ) (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2172_0_0v (by simp) n2172_0_0t8
private theorem n2172_0_0j9 : SpanFeatureComponent (atomOwner ⟨2172,by decide⟩) 123 (⟨54598013,88473600,by decide,by decide⟩ : ℚ) (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2172_0_0v (by simp) n2172_0_0t9
private theorem n2172_0_0j4 : SpanFeatureComponent (atomOwner ⟨2172,by decide⟩) 123 (⟨54598013,88473600,by decide,by decide⟩ : ℚ) (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2172_valid endpointValue2173_valid endpointPass2172_4
private theorem n2172_0_0j10 : SpanFeatureComponent (atomOwner ⟨2172,by decide⟩) 123 (⟨54598013,88473600,by decide,by decide⟩ : ℚ) (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2172_valid endpointValue2173_valid endpointPass2172_10
theorem atomReplay2172 : Numerics.SpanFeatureBounds (atomOwner ⟨2172,by decide⟩) (atomSpan ⟨2172,by decide⟩) (atomLeft ⟨2172,by decide⟩) (atomRight ⟨2172,by decide⟩) := by
  have hs : atomSpan ⟨2172,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2172,by decide⟩ = (⟨54598013,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2172,by decide⟩ = (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2172_0_0j0
  · exact n2172_0_0j1
  · exact n2172_0_0j2
  · exact n2172_0_0j3
  · exact n2172_0_0j4
  · exact n2172_0_0j5
  · exact n2172_0_0j6
  · exact n2172_0_0j7
  · exact n2172_0_0j8
  · exact n2172_0_0j9
  · exact n2172_0_0j10
private theorem n2173_0_0j0 : SpanFeatureComponent (atomOwner ⟨2173,by decide⟩) 123 (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2173_0_0v (by simp) n2173_0_0t0
private theorem n2173_0_0j1 : SpanFeatureComponent (atomOwner ⟨2173,by decide⟩) 123 (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2173_0_0v (by simp) n2173_0_0t1
private theorem n2173_0_0j2 : SpanFeatureComponent (atomOwner ⟨2173,by decide⟩) 123 (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2173_0_0v (by simp) n2173_0_0t2
private theorem n2173_0_0j3 : SpanFeatureComponent (atomOwner ⟨2173,by decide⟩) 123 (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2173_0_0v (by simp) n2173_0_0t3
private theorem n2173_0_0j5 : SpanFeatureComponent (atomOwner ⟨2173,by decide⟩) 123 (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2173_0_0v (by simp) n2173_0_0t5
private theorem n2173_0_0j6 : SpanFeatureComponent (atomOwner ⟨2173,by decide⟩) 123 (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2173_0_0v (fun _ => activeSpan123) n2173_0_0t6
private theorem n2173_0_0j7 : SpanFeatureComponent (atomOwner ⟨2173,by decide⟩) 123 (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2173_0_0v (by simp) n2173_0_0t7
private theorem n2173_0_0j8 : SpanFeatureComponent (atomOwner ⟨2173,by decide⟩) 123 (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2173_0_0v (by simp) n2173_0_0t8
private theorem n2173_0_0j9 : SpanFeatureComponent (atomOwner ⟨2173,by decide⟩) 123 (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2173_0_0v (by simp) n2173_0_0t9
private theorem n2173_0_0j4 : SpanFeatureComponent (atomOwner ⟨2173,by decide⟩) 123 (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2173_valid endpointValue2174_valid endpointPass2173_4
private theorem n2173_0_0j10 : SpanFeatureComponent (atomOwner ⟨2173,by decide⟩) 123 (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2173_valid endpointValue2174_valid endpointPass2173_10
theorem atomReplay2173 : Numerics.SpanFeatureBounds (atomOwner ⟨2173,by decide⟩) (atomSpan ⟨2173,by decide⟩) (atomLeft ⟨2173,by decide⟩) (atomRight ⟨2173,by decide⟩) := by
  have hs : atomSpan ⟨2173,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2173,by decide⟩ = (⟨1035356309,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2173,by decide⟩ = (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2173_0_0j0
  · exact n2173_0_0j1
  · exact n2173_0_0j2
  · exact n2173_0_0j3
  · exact n2173_0_0j4
  · exact n2173_0_0j5
  · exact n2173_0_0j6
  · exact n2173_0_0j7
  · exact n2173_0_0j8
  · exact n2173_0_0j9
  · exact n2173_0_0j10
private theorem n2174_0_0j0 : SpanFeatureComponent (atomOwner ⟨2174,by decide⟩) 123 (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2174_0_0v (by simp) n2174_0_0t0
private theorem n2174_0_0j1 : SpanFeatureComponent (atomOwner ⟨2174,by decide⟩) 123 (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2174_0_0v (by simp) n2174_0_0t1
private theorem n2174_0_0j2 : SpanFeatureComponent (atomOwner ⟨2174,by decide⟩) 123 (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2174_0_0v (by simp) n2174_0_0t2
private theorem n2174_0_0j3 : SpanFeatureComponent (atomOwner ⟨2174,by decide⟩) 123 (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2174_0_0v (by simp) n2174_0_0t3
private theorem n2174_0_0j5 : SpanFeatureComponent (atomOwner ⟨2174,by decide⟩) 123 (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2174_0_0v (by simp) n2174_0_0t5
private theorem n2174_0_0j6 : SpanFeatureComponent (atomOwner ⟨2174,by decide⟩) 123 (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2174_0_0v (fun _ => activeSpan123) n2174_0_0t6
private theorem n2174_0_0j7 : SpanFeatureComponent (atomOwner ⟨2174,by decide⟩) 123 (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2174_0_0v (by simp) n2174_0_0t7
private theorem n2174_0_0j8 : SpanFeatureComponent (atomOwner ⟨2174,by decide⟩) 123 (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2174_0_0v (by simp) n2174_0_0t8
private theorem n2174_0_0j9 : SpanFeatureComponent (atomOwner ⟨2174,by decide⟩) 123 (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2174_0_0v (by simp) n2174_0_0t9
private theorem n2174_0_0j4 : SpanFeatureComponent (atomOwner ⟨2174,by decide⟩) 123 (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2174_valid endpointValue2175_valid endpointPass2174_4
private theorem n2174_0_0j10 : SpanFeatureComponent (atomOwner ⟨2174,by decide⟩) 123 (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2174_valid endpointValue2175_valid endpointPass2174_10
theorem atomReplay2174 : Numerics.SpanFeatureBounds (atomOwner ⟨2174,by decide⟩) (atomSpan ⟨2174,by decide⟩) (atomLeft ⟨2174,by decide⟩) (atomRight ⟨2174,by decide⟩) := by
  have hs : atomSpan ⟨2174,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2174,by decide⟩ = (⟨3494382283,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2174,by decide⟩ = (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2174_0_0j0
  · exact n2174_0_0j1
  · exact n2174_0_0j2
  · exact n2174_0_0j3
  · exact n2174_0_0j4
  · exact n2174_0_0j5
  · exact n2174_0_0j6
  · exact n2174_0_0j7
  · exact n2174_0_0j8
  · exact n2174_0_0j9
  · exact n2174_0_0j10
private theorem n2175_0_0j0 : SpanFeatureComponent (atomOwner ⟨2175,by decide⟩) 123 (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) (⟨16178203,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2175_0_0v (by simp) n2175_0_0t0
private theorem n2175_0_0j1 : SpanFeatureComponent (atomOwner ⟨2175,by decide⟩) 123 (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) (⟨16178203,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2175_0_0v (by simp) n2175_0_0t1
private theorem n2175_0_0j2 : SpanFeatureComponent (atomOwner ⟨2175,by decide⟩) 123 (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) (⟨16178203,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2175_0_0v (by simp) n2175_0_0t2
private theorem n2175_0_0j3 : SpanFeatureComponent (atomOwner ⟨2175,by decide⟩) 123 (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) (⟨16178203,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2175_0_0v (by simp) n2175_0_0t3
private theorem n2175_0_0j5 : SpanFeatureComponent (atomOwner ⟨2175,by decide⟩) 123 (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) (⟨16178203,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2175_0_0v (by simp) n2175_0_0t5
private theorem n2175_0_0j6 : SpanFeatureComponent (atomOwner ⟨2175,by decide⟩) 123 (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) (⟨16178203,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2175_0_0v (fun _ => activeSpan123) n2175_0_0t6
private theorem n2175_0_0j7 : SpanFeatureComponent (atomOwner ⟨2175,by decide⟩) 123 (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) (⟨16178203,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2175_0_0v (by simp) n2175_0_0t7
private theorem n2175_0_0j8 : SpanFeatureComponent (atomOwner ⟨2175,by decide⟩) 123 (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) (⟨16178203,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2175_0_0v (by simp) n2175_0_0t8
private theorem n2175_0_0j9 : SpanFeatureComponent (atomOwner ⟨2175,by decide⟩) 123 (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) (⟨16178203,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2175_0_0v (by simp) n2175_0_0t9
private theorem n2175_0_0j4 : SpanFeatureComponent (atomOwner ⟨2175,by decide⟩) 123 (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) (⟨16178203,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2175_valid endpointValue2176_valid endpointPass2175_4
private theorem n2175_0_0j10 : SpanFeatureComponent (atomOwner ⟨2175,by decide⟩) 123 (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) (⟨16178203,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2175_valid endpointValue2176_valid endpointPass2175_10
theorem atomReplay2175 : Numerics.SpanFeatureBounds (atomOwner ⟨2175,by decide⟩) (atomSpan ⟨2175,by decide⟩) (atomLeft ⟨2175,by decide⟩) (atomRight ⟨2175,by decide⟩) := by
  have hs : atomSpan ⟨2175,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2175,by decide⟩ = (⟨27955496413,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2175,by decide⟩ = (⟨16178203,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2175_0_0j0
  · exact n2175_0_0j1
  · exact n2175_0_0j2
  · exact n2175_0_0j3
  · exact n2175_0_0j4
  · exact n2175_0_0j5
  · exact n2175_0_0j6
  · exact n2175_0_0j7
  · exact n2175_0_0j8
  · exact n2175_0_0j9
  · exact n2175_0_0j10

theorem replayPart67 : CoversIndices AtomReplayed 2144 2176 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2144 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2144
  · intro h
    exact atomReplay2145
  · intro h
    exact atomReplay2146
  · intro h
    exact atomReplay2147
  · intro h
    exact atomReplay2148
  · intro h
    exact atomReplay2149
  · intro h
    exact atomReplay2150
  · intro h
    exact atomReplay2151
  · intro h
    exact atomReplay2152
  · intro h
    exact atomReplay2153
  · intro h
    exact atomReplay2154
  · intro h
    exact atomReplay2155
  · intro h
    exact atomReplay2156
  · intro h
    exact atomReplay2157
  · intro h
    exact atomReplay2158
  · intro h
    exact atomReplay2159
  · intro h
    exact atomReplay2160
  · intro h
    exact atomReplay2161
  · intro h
    exact atomReplay2162
  · intro h
    exact atomReplay2163
  · intro h
    exact atomReplay2164
  · intro h
    exact atomReplay2165
  · intro h
    exact atomReplay2166
  · intro h
    exact atomReplay2167
  · intro h
    exact atomReplay2168
  · intro h
    exact atomReplay2169
  · intro h
    exact atomReplay2170
  · intro h
    exact atomReplay2171
  · intro h
    exact atomReplay2172
  · intro h
    exact atomReplay2173
  · intro h
    exact atomReplay2174
  · intro h
    exact atomReplay2175
end Frankl.CertificateFeature
