import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part159
import Frankl.CertificateFeatureReplay.Part157
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5088_0_0j0 : SpanFeatureComponent (atomOwner ⟨5088,by decide⟩) 128 (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) (⟨134538033,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5088_0_0v (by simp) n5088_0_0t0
private theorem n5088_0_0j1 : SpanFeatureComponent (atomOwner ⟨5088,by decide⟩) 128 (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) (⟨134538033,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5088_0_0v (by simp) n5088_0_0t1
private theorem n5088_0_0j2 : SpanFeatureComponent (atomOwner ⟨5088,by decide⟩) 128 (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) (⟨134538033,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5088_0_0v (by simp) n5088_0_0t2
private theorem n5088_0_0j3 : SpanFeatureComponent (atomOwner ⟨5088,by decide⟩) 128 (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) (⟨134538033,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5088_0_0v (by simp) n5088_0_0t3
private theorem n5088_0_0j5 : SpanFeatureComponent (atomOwner ⟨5088,by decide⟩) 128 (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) (⟨134538033,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5088_0_0v (by simp) n5088_0_0t5
private theorem n5088_0_0j6 : SpanFeatureComponent (atomOwner ⟨5088,by decide⟩) 128 (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) (⟨134538033,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5088_0_0v (fun _ => activeSpan128) n5088_0_0t6
private theorem n5088_0_0j7 : SpanFeatureComponent (atomOwner ⟨5088,by decide⟩) 128 (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) (⟨134538033,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5088_0_0v (by simp) n5088_0_0t7
private theorem n5088_0_0j8 : SpanFeatureComponent (atomOwner ⟨5088,by decide⟩) 128 (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) (⟨134538033,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5088_0_0v (by simp) n5088_0_0t8
private theorem n5088_0_0j9 : SpanFeatureComponent (atomOwner ⟨5088,by decide⟩) 128 (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) (⟨134538033,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5088_0_0v (by simp) n5088_0_0t9
private theorem n5088_0_0j4 : SpanFeatureComponent (atomOwner ⟨5088,by decide⟩) 128 (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) (⟨134538033,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5088_valid endpointValue5089_valid endpointPass5088_4
private theorem n5088_0_0j10 : SpanFeatureComponent (atomOwner ⟨5088,by decide⟩) 128 (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) (⟨134538033,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5088_valid endpointValue5089_valid endpointPass5088_10
theorem atomReplay5088 : Numerics.SpanFeatureBounds (atomOwner ⟨5088,by decide⟩) (atomSpan ⟨5088,by decide⟩) (atomLeft ⟨5088,by decide⟩) (atomRight ⟨5088,by decide⟩) := by
  have hs : atomSpan ⟨5088,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5088,by decide⟩ = (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5088,by decide⟩ = (⟨134538033,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5088_0_0j0
  · exact n5088_0_0j1
  · exact n5088_0_0j2
  · exact n5088_0_0j3
  · exact n5088_0_0j4
  · exact n5088_0_0j5
  · exact n5088_0_0j6
  · exact n5088_0_0j7
  · exact n5088_0_0j8
  · exact n5088_0_0j9
  · exact n5088_0_0j10
private theorem n5089_0_0j0 : SpanFeatureComponent (atomOwner ⟨5089,by decide⟩) 128 (⟨134538033,209715200,by decide,by decide⟩ : ℚ) (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5089_0_0v (by simp) n5089_0_0t0
private theorem n5089_0_0j1 : SpanFeatureComponent (atomOwner ⟨5089,by decide⟩) 128 (⟨134538033,209715200,by decide,by decide⟩ : ℚ) (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5089_0_0v (by simp) n5089_0_0t1
private theorem n5089_0_0j2 : SpanFeatureComponent (atomOwner ⟨5089,by decide⟩) 128 (⟨134538033,209715200,by decide,by decide⟩ : ℚ) (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5089_0_0v (by simp) n5089_0_0t2
private theorem n5089_0_0j3 : SpanFeatureComponent (atomOwner ⟨5089,by decide⟩) 128 (⟨134538033,209715200,by decide,by decide⟩ : ℚ) (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5089_0_0v (by simp) n5089_0_0t3
private theorem n5089_0_0j5 : SpanFeatureComponent (atomOwner ⟨5089,by decide⟩) 128 (⟨134538033,209715200,by decide,by decide⟩ : ℚ) (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5089_0_0v (by simp) n5089_0_0t5
private theorem n5089_0_0j6 : SpanFeatureComponent (atomOwner ⟨5089,by decide⟩) 128 (⟨134538033,209715200,by decide,by decide⟩ : ℚ) (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5089_0_0v (fun _ => activeSpan128) n5089_0_0t6
private theorem n5089_0_0j7 : SpanFeatureComponent (atomOwner ⟨5089,by decide⟩) 128 (⟨134538033,209715200,by decide,by decide⟩ : ℚ) (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5089_0_0v (by simp) n5089_0_0t7
private theorem n5089_0_0j8 : SpanFeatureComponent (atomOwner ⟨5089,by decide⟩) 128 (⟨134538033,209715200,by decide,by decide⟩ : ℚ) (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5089_0_0v (by simp) n5089_0_0t8
private theorem n5089_0_0j9 : SpanFeatureComponent (atomOwner ⟨5089,by decide⟩) 128 (⟨134538033,209715200,by decide,by decide⟩ : ℚ) (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5089_0_0v (by simp) n5089_0_0t9
private theorem n5089_0_0j4 : SpanFeatureComponent (atomOwner ⟨5089,by decide⟩) 128 (⟨134538033,209715200,by decide,by decide⟩ : ℚ) (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5089_valid endpointValue5090_valid endpointPass5089_4
private theorem n5089_0_0j10 : SpanFeatureComponent (atomOwner ⟨5089,by decide⟩) 128 (⟨134538033,209715200,by decide,by decide⟩ : ℚ) (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5089_valid endpointValue5090_valid endpointPass5089_10
theorem atomReplay5089 : Numerics.SpanFeatureBounds (atomOwner ⟨5089,by decide⟩) (atomSpan ⟨5089,by decide⟩) (atomLeft ⟨5089,by decide⟩) (atomRight ⟨5089,by decide⟩) := by
  have hs : atomSpan ⟨5089,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5089,by decide⟩ = (⟨134538033,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5089,by decide⟩ = (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5089_0_0j0
  · exact n5089_0_0j1
  · exact n5089_0_0j2
  · exact n5089_0_0j3
  · exact n5089_0_0j4
  · exact n5089_0_0j5
  · exact n5089_0_0j6
  · exact n5089_0_0j7
  · exact n5089_0_0j8
  · exact n5089_0_0j9
  · exact n5089_0_0j10
private theorem n5090_0_0j0 : SpanFeatureComponent (atomOwner ⟨5090,by decide⟩) 128 (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) (⟨454078729,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5090_0_0v (by simp) n5090_0_0t0
private theorem n5090_0_0j1 : SpanFeatureComponent (atomOwner ⟨5090,by decide⟩) 128 (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) (⟨454078729,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5090_0_0v (by simp) n5090_0_0t1
private theorem n5090_0_0j2 : SpanFeatureComponent (atomOwner ⟨5090,by decide⟩) 128 (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) (⟨454078729,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5090_0_0v (by simp) n5090_0_0t2
private theorem n5090_0_0j3 : SpanFeatureComponent (atomOwner ⟨5090,by decide⟩) 128 (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) (⟨454078729,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5090_0_0v (by simp) n5090_0_0t3
private theorem n5090_0_0j5 : SpanFeatureComponent (atomOwner ⟨5090,by decide⟩) 128 (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) (⟨454078729,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5090_0_0v (by simp) n5090_0_0t5
private theorem n5090_0_0j6 : SpanFeatureComponent (atomOwner ⟨5090,by decide⟩) 128 (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) (⟨454078729,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5090_0_0v (fun _ => activeSpan128) n5090_0_0t6
private theorem n5090_0_0j7 : SpanFeatureComponent (atomOwner ⟨5090,by decide⟩) 128 (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) (⟨454078729,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5090_0_0v (by simp) n5090_0_0t7
private theorem n5090_0_0j8 : SpanFeatureComponent (atomOwner ⟨5090,by decide⟩) 128 (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) (⟨454078729,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5090_0_0v (by simp) n5090_0_0t8
private theorem n5090_0_0j9 : SpanFeatureComponent (atomOwner ⟨5090,by decide⟩) 128 (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) (⟨454078729,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5090_0_0v (by simp) n5090_0_0t9
private theorem n5090_0_0j4 : SpanFeatureComponent (atomOwner ⟨5090,by decide⟩) 128 (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) (⟨454078729,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5090_valid endpointValue5091_valid endpointPass5090_4
private theorem n5090_0_0j10 : SpanFeatureComponent (atomOwner ⟨5090,by decide⟩) 128 (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) (⟨454078729,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5090_valid endpointValue5091_valid endpointPass5090_10
theorem atomReplay5090 : Numerics.SpanFeatureBounds (atomOwner ⟨5090,by decide⟩) (atomSpan ⟨5090,by decide⟩) (atomLeft ⟨5090,by decide⟩) (atomRight ⟨5090,by decide⟩) := by
  have hs : atomSpan ⟨5090,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5090,by decide⟩ = (⟨29060626589,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5090,by decide⟩ = (⟨454078729,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5090_0_0j0
  · exact n5090_0_0j1
  · exact n5090_0_0j2
  · exact n5090_0_0j3
  · exact n5090_0_0j4
  · exact n5090_0_0j5
  · exact n5090_0_0j6
  · exact n5090_0_0j7
  · exact n5090_0_0j8
  · exact n5090_0_0j9
  · exact n5090_0_0j10
private theorem n5091_0_0j0 : SpanFeatureComponent (atomOwner ⟨5091,by decide⟩) 128 (⟨454078729,707788800,by decide,by decide⟩ : ℚ) (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5091_0_0v (by simp) n5091_0_0t0
private theorem n5091_0_0j1 : SpanFeatureComponent (atomOwner ⟨5091,by decide⟩) 128 (⟨454078729,707788800,by decide,by decide⟩ : ℚ) (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5091_0_0v (by simp) n5091_0_0t1
private theorem n5091_0_0j2 : SpanFeatureComponent (atomOwner ⟨5091,by decide⟩) 128 (⟨454078729,707788800,by decide,by decide⟩ : ℚ) (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5091_0_0v (by simp) n5091_0_0t2
private theorem n5091_0_0j3 : SpanFeatureComponent (atomOwner ⟨5091,by decide⟩) 128 (⟨454078729,707788800,by decide,by decide⟩ : ℚ) (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5091_0_0v (by simp) n5091_0_0t3
private theorem n5091_0_0j5 : SpanFeatureComponent (atomOwner ⟨5091,by decide⟩) 128 (⟨454078729,707788800,by decide,by decide⟩ : ℚ) (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5091_0_0v (by simp) n5091_0_0t5
private theorem n5091_0_0j6 : SpanFeatureComponent (atomOwner ⟨5091,by decide⟩) 128 (⟨454078729,707788800,by decide,by decide⟩ : ℚ) (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5091_0_0v (fun _ => activeSpan128) n5091_0_0t6
private theorem n5091_0_0j7 : SpanFeatureComponent (atomOwner ⟨5091,by decide⟩) 128 (⟨454078729,707788800,by decide,by decide⟩ : ℚ) (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5091_0_0v (by simp) n5091_0_0t7
private theorem n5091_0_0j8 : SpanFeatureComponent (atomOwner ⟨5091,by decide⟩) 128 (⟨454078729,707788800,by decide,by decide⟩ : ℚ) (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5091_0_0v (by simp) n5091_0_0t8
private theorem n5091_0_0j9 : SpanFeatureComponent (atomOwner ⟨5091,by decide⟩) 128 (⟨454078729,707788800,by decide,by decide⟩ : ℚ) (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5091_0_0v (by simp) n5091_0_0t9
private theorem n5091_0_0j4 : SpanFeatureComponent (atomOwner ⟨5091,by decide⟩) 128 (⟨454078729,707788800,by decide,by decide⟩ : ℚ) (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5091_valid endpointValue5092_valid endpointPass5091_4
private theorem n5091_0_0j10 : SpanFeatureComponent (atomOwner ⟨5091,by decide⟩) 128 (⟨454078729,707788800,by decide,by decide⟩ : ℚ) (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5091_valid endpointValue5092_valid endpointPass5091_10
theorem atomReplay5091 : Numerics.SpanFeatureBounds (atomOwner ⟨5091,by decide⟩) (atomSpan ⟨5091,by decide⟩) (atomLeft ⟨5091,by decide⟩) (atomRight ⟨5091,by decide⟩) := by
  have hs : atomSpan ⟨5091,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5091,by decide⟩ = (⟨454078729,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5091,by decide⟩ = (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5091_0_0j0
  · exact n5091_0_0j1
  · exact n5091_0_0j2
  · exact n5091_0_0j3
  · exact n5091_0_0j4
  · exact n5091_0_0j5
  · exact n5091_0_0j6
  · exact n5091_0_0j7
  · exact n5091_0_0j8
  · exact n5091_0_0j9
  · exact n5091_0_0j10
private theorem n5092_0_0j0 : SpanFeatureComponent (atomOwner ⟨5092,by decide⟩) 128 (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5092_0_0v (by simp) n5092_0_0t0
private theorem n5092_0_0j1 : SpanFeatureComponent (atomOwner ⟨5092,by decide⟩) 128 (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5092_0_0v (by simp) n5092_0_0t1
private theorem n5092_0_0j2 : SpanFeatureComponent (atomOwner ⟨5092,by decide⟩) 128 (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5092_0_0v (by simp) n5092_0_0t2
private theorem n5092_0_0j3 : SpanFeatureComponent (atomOwner ⟨5092,by decide⟩) 128 (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5092_0_0v (by simp) n5092_0_0t3
private theorem n5092_0_0j5 : SpanFeatureComponent (atomOwner ⟨5092,by decide⟩) 128 (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5092_0_0v (by simp) n5092_0_0t5
private theorem n5092_0_0j6 : SpanFeatureComponent (atomOwner ⟨5092,by decide⟩) 128 (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5092_0_0v (fun _ => activeSpan128) n5092_0_0t6
private theorem n5092_0_0j7 : SpanFeatureComponent (atomOwner ⟨5092,by decide⟩) 128 (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5092_0_0v (by simp) n5092_0_0t7
private theorem n5092_0_0j8 : SpanFeatureComponent (atomOwner ⟨5092,by decide⟩) 128 (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5092_0_0v (by simp) n5092_0_0t8
private theorem n5092_0_0j9 : SpanFeatureComponent (atomOwner ⟨5092,by decide⟩) 128 (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5092_0_0v (by simp) n5092_0_0t9
private theorem n5092_0_0j4 : SpanFeatureComponent (atomOwner ⟨5092,by decide⟩) 128 (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5092_valid endpointValue5093_valid endpointPass5092_4
private theorem n5092_0_0j10 : SpanFeatureComponent (atomOwner ⟨5092,by decide⟩) 128 (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5092_valid endpointValue5093_valid endpointPass5092_10
theorem atomReplay5092 : Numerics.SpanFeatureBounds (atomOwner ⟨5092,by decide⟩) (atomSpan ⟨5092,by decide⟩) (atomLeft ⟨5092,by decide⟩) (atomRight ⟨5092,by decide⟩) := by
  have hs : atomSpan ⟨5092,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5092,by decide⟩ = (⟨1076350049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5092,by decide⟩ = (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5092_0_0j0
  · exact n5092_0_0j1
  · exact n5092_0_0j2
  · exact n5092_0_0j3
  · exact n5092_0_0j4
  · exact n5092_0_0j5
  · exact n5092_0_0j6
  · exact n5092_0_0j7
  · exact n5092_0_0j8
  · exact n5092_0_0j9
  · exact n5092_0_0j10
private theorem n5093_0_0j0 : SpanFeatureComponent (atomOwner ⟨5093,by decide⟩) 128 (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5093_0_0v (by simp) n5093_0_0t0
private theorem n5093_0_0j1 : SpanFeatureComponent (atomOwner ⟨5093,by decide⟩) 128 (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5093_0_0v (by simp) n5093_0_0t1
private theorem n5093_0_0j2 : SpanFeatureComponent (atomOwner ⟨5093,by decide⟩) 128 (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5093_0_0v (by simp) n5093_0_0t2
private theorem n5093_0_0j3 : SpanFeatureComponent (atomOwner ⟨5093,by decide⟩) 128 (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5093_0_0v (by simp) n5093_0_0t3
private theorem n5093_0_0j5 : SpanFeatureComponent (atomOwner ⟨5093,by decide⟩) 128 (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5093_0_0v (by simp) n5093_0_0t5
private theorem n5093_0_0j6 : SpanFeatureComponent (atomOwner ⟨5093,by decide⟩) 128 (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5093_0_0v (fun _ => activeSpan128) n5093_0_0t6
private theorem n5093_0_0j7 : SpanFeatureComponent (atomOwner ⟨5093,by decide⟩) 128 (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5093_0_0v (by simp) n5093_0_0t7
private theorem n5093_0_0j8 : SpanFeatureComponent (atomOwner ⟨5093,by decide⟩) 128 (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5093_0_0v (by simp) n5093_0_0t8
private theorem n5093_0_0j9 : SpanFeatureComponent (atomOwner ⟨5093,by decide⟩) 128 (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5093_0_0v (by simp) n5093_0_0t9
private theorem n5093_0_0j4 : SpanFeatureComponent (atomOwner ⟨5093,by decide⟩) 128 (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5093_valid endpointValue5094_valid endpointPass5093_4
private theorem n5093_0_0j10 : SpanFeatureComponent (atomOwner ⟨5093,by decide⟩) 128 (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5093_valid endpointValue5094_valid endpointPass5093_10
theorem atomReplay5093 : Numerics.SpanFeatureBounds (atomOwner ⟨5093,by decide⟩) (atomSpan ⟨5093,by decide⟩) (atomLeft ⟨5093,by decide⟩) (atomRight ⟨5093,by decide⟩) := by
  have hs : atomSpan ⟨5093,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5093,by decide⟩ = (⟨3632733073,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5093,by decide⟩ = (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5093_0_0j0
  · exact n5093_0_0j1
  · exact n5093_0_0j2
  · exact n5093_0_0j3
  · exact n5093_0_0j4
  · exact n5093_0_0j5
  · exact n5093_0_0j6
  · exact n5093_0_0j7
  · exact n5093_0_0j8
  · exact n5093_0_0j9
  · exact n5093_0_0j10
private theorem n5094_0_0j0 : SpanFeatureComponent (atomOwner ⟨5094,by decide⟩) 128 (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) (⟨32849,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5094_0_0v (by simp) n5094_0_0t0
private theorem n5094_0_0j1 : SpanFeatureComponent (atomOwner ⟨5094,by decide⟩) 128 (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) (⟨32849,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5094_0_0v (by simp) n5094_0_0t1
private theorem n5094_0_0j2 : SpanFeatureComponent (atomOwner ⟨5094,by decide⟩) 128 (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) (⟨32849,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5094_0_0v (by simp) n5094_0_0t2
private theorem n5094_0_0j3 : SpanFeatureComponent (atomOwner ⟨5094,by decide⟩) 128 (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) (⟨32849,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5094_0_0v (by simp) n5094_0_0t3
private theorem n5094_0_0j5 : SpanFeatureComponent (atomOwner ⟨5094,by decide⟩) 128 (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) (⟨32849,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5094_0_0v (by simp) n5094_0_0t5
private theorem n5094_0_0j6 : SpanFeatureComponent (atomOwner ⟨5094,by decide⟩) 128 (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) (⟨32849,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5094_0_0v (fun _ => activeSpan128) n5094_0_0t6
private theorem n5094_0_0j7 : SpanFeatureComponent (atomOwner ⟨5094,by decide⟩) 128 (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) (⟨32849,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5094_0_0v (by simp) n5094_0_0t7
private theorem n5094_0_0j8 : SpanFeatureComponent (atomOwner ⟨5094,by decide⟩) 128 (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) (⟨32849,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5094_0_0v (by simp) n5094_0_0t8
private theorem n5094_0_0j9 : SpanFeatureComponent (atomOwner ⟨5094,by decide⟩) 128 (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) (⟨32849,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5094_0_0v (by simp) n5094_0_0t9
private theorem n5094_0_0j4 : SpanFeatureComponent (atomOwner ⟨5094,by decide⟩) 128 (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) (⟨32849,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5094_valid endpointValue5095_valid endpointPass5094_4
private theorem n5094_0_0j10 : SpanFeatureComponent (atomOwner ⟨5094,by decide⟩) 128 (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) (⟨32849,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5094_valid endpointValue5095_valid endpointPass5094_10
theorem atomReplay5094 : Numerics.SpanFeatureBounds (atomOwner ⟨5094,by decide⟩) (atomSpan ⟨5094,by decide⟩) (atomLeft ⟨5094,by decide⟩) (atomRight ⟨5094,by decide⟩) := by
  have hs : atomSpan ⟨5094,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5094,by decide⟩ = (⟨29062278433,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5094,by decide⟩ = (⟨32849,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5094_0_0j0
  · exact n5094_0_0j1
  · exact n5094_0_0j2
  · exact n5094_0_0j3
  · exact n5094_0_0j4
  · exact n5094_0_0j5
  · exact n5094_0_0j6
  · exact n5094_0_0j7
  · exact n5094_0_0j8
  · exact n5094_0_0j9
  · exact n5094_0_0j10
private theorem n5095_0_0j0 : SpanFeatureComponent (atomOwner ⟨5095,by decide⟩) 128 (⟨32849,51200,by decide,by decide⟩ : ℚ) (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5095_0_0v (by simp) n5095_0_0t0
private theorem n5095_0_0j1 : SpanFeatureComponent (atomOwner ⟨5095,by decide⟩) 128 (⟨32849,51200,by decide,by decide⟩ : ℚ) (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5095_0_0v (by simp) n5095_0_0t1
private theorem n5095_0_0j2 : SpanFeatureComponent (atomOwner ⟨5095,by decide⟩) 128 (⟨32849,51200,by decide,by decide⟩ : ℚ) (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5095_0_0v (by simp) n5095_0_0t2
private theorem n5095_0_0j3 : SpanFeatureComponent (atomOwner ⟨5095,by decide⟩) 128 (⟨32849,51200,by decide,by decide⟩ : ℚ) (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5095_0_0v (by simp) n5095_0_0t3
private theorem n5095_0_0j5 : SpanFeatureComponent (atomOwner ⟨5095,by decide⟩) 128 (⟨32849,51200,by decide,by decide⟩ : ℚ) (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5095_0_0v (by simp) n5095_0_0t5
private theorem n5095_0_0j6 : SpanFeatureComponent (atomOwner ⟨5095,by decide⟩) 128 (⟨32849,51200,by decide,by decide⟩ : ℚ) (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5095_0_0v (fun _ => activeSpan128) n5095_0_0t6
private theorem n5095_0_0j7 : SpanFeatureComponent (atomOwner ⟨5095,by decide⟩) 128 (⟨32849,51200,by decide,by decide⟩ : ℚ) (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5095_0_0v (by simp) n5095_0_0t7
private theorem n5095_0_0j8 : SpanFeatureComponent (atomOwner ⟨5095,by decide⟩) 128 (⟨32849,51200,by decide,by decide⟩ : ℚ) (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5095_0_0v (by simp) n5095_0_0t8
private theorem n5095_0_0j9 : SpanFeatureComponent (atomOwner ⟨5095,by decide⟩) 128 (⟨32849,51200,by decide,by decide⟩ : ℚ) (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5095_0_0v (by simp) n5095_0_0t9
private theorem n5095_0_0j4 : SpanFeatureComponent (atomOwner ⟨5095,by decide⟩) 128 (⟨32849,51200,by decide,by decide⟩ : ℚ) (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5095_valid endpointValue5096_valid endpointPass5095_4
private theorem n5095_0_0j10 : SpanFeatureComponent (atomOwner ⟨5095,by decide⟩) 128 (⟨32849,51200,by decide,by decide⟩ : ℚ) (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5095_valid endpointValue5096_valid endpointPass5095_10
theorem atomReplay5095 : Numerics.SpanFeatureBounds (atomOwner ⟨5095,by decide⟩) (atomSpan ⟨5095,by decide⟩) (atomLeft ⟨5095,by decide⟩) (atomRight ⟨5095,by decide⟩) := by
  have hs : atomSpan ⟨5095,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5095,by decide⟩ = (⟨32849,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5095,by decide⟩ = (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5095_0_0j0
  · exact n5095_0_0j1
  · exact n5095_0_0j2
  · exact n5095_0_0j3
  · exact n5095_0_0j4
  · exact n5095_0_0j5
  · exact n5095_0_0j6
  · exact n5095_0_0j7
  · exact n5095_0_0j8
  · exact n5095_0_0j9
  · exact n5095_0_0j10
private theorem n5096_0_0j0 : SpanFeatureComponent (atomOwner ⟨5096,by decide⟩) 128 (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5096_0_0v (by simp) n5096_0_0t0
private theorem n5096_0_0j1 : SpanFeatureComponent (atomOwner ⟨5096,by decide⟩) 128 (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5096_0_0v (by simp) n5096_0_0t1
private theorem n5096_0_0j2 : SpanFeatureComponent (atomOwner ⟨5096,by decide⟩) 128 (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5096_0_0v (by simp) n5096_0_0t2
private theorem n5096_0_0j3 : SpanFeatureComponent (atomOwner ⟨5096,by decide⟩) 128 (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5096_0_0v (by simp) n5096_0_0t3
private theorem n5096_0_0j5 : SpanFeatureComponent (atomOwner ⟨5096,by decide⟩) 128 (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5096_0_0v (by simp) n5096_0_0t5
private theorem n5096_0_0j6 : SpanFeatureComponent (atomOwner ⟨5096,by decide⟩) 128 (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5096_0_0v (fun _ => activeSpan128) n5096_0_0t6
private theorem n5096_0_0j7 : SpanFeatureComponent (atomOwner ⟨5096,by decide⟩) 128 (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5096_0_0v (by simp) n5096_0_0t7
private theorem n5096_0_0j8 : SpanFeatureComponent (atomOwner ⟨5096,by decide⟩) 128 (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5096_0_0v (by simp) n5096_0_0t8
private theorem n5096_0_0j9 : SpanFeatureComponent (atomOwner ⟨5096,by decide⟩) 128 (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5096_0_0v (by simp) n5096_0_0t9
private theorem n5096_0_0j4 : SpanFeatureComponent (atomOwner ⟨5096,by decide⟩) 128 (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5096_valid endpointValue5097_valid endpointPass5096_4
private theorem n5096_0_0j10 : SpanFeatureComponent (atomOwner ⟨5096,by decide⟩) 128 (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5096_valid endpointValue5097_valid endpointPass5096_10
theorem atomReplay5096 : Numerics.SpanFeatureBounds (atomOwner ⟨5096,by decide⟩) (atomSpan ⟨5096,by decide⟩) (atomLeft ⟨5096,by decide⟩) (atomRight ⟨5096,by decide⟩) := by
  have hs : atomSpan ⟨5096,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5096,by decide⟩ = (⟨29063107871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5096,by decide⟩ = (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5096_0_0j0
  · exact n5096_0_0j1
  · exact n5096_0_0j2
  · exact n5096_0_0j3
  · exact n5096_0_0j4
  · exact n5096_0_0j5
  · exact n5096_0_0j6
  · exact n5096_0_0j7
  · exact n5096_0_0j8
  · exact n5096_0_0j9
  · exact n5096_0_0j10
private theorem n5097_0_0j0 : SpanFeatureComponent (atomOwner ⟨5097,by decide⟩) 128 (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5097_0_0v (by simp) n5097_0_0t0
private theorem n5097_0_0j1 : SpanFeatureComponent (atomOwner ⟨5097,by decide⟩) 128 (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5097_0_0v (by simp) n5097_0_0t1
private theorem n5097_0_0j2 : SpanFeatureComponent (atomOwner ⟨5097,by decide⟩) 128 (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5097_0_0v (by simp) n5097_0_0t2
private theorem n5097_0_0j3 : SpanFeatureComponent (atomOwner ⟨5097,by decide⟩) 128 (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5097_0_0v (by simp) n5097_0_0t3
private theorem n5097_0_0j5 : SpanFeatureComponent (atomOwner ⟨5097,by decide⟩) 128 (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5097_0_0v (by simp) n5097_0_0t5
private theorem n5097_0_0j6 : SpanFeatureComponent (atomOwner ⟨5097,by decide⟩) 128 (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5097_0_0v (fun _ => activeSpan128) n5097_0_0t6
private theorem n5097_0_0j7 : SpanFeatureComponent (atomOwner ⟨5097,by decide⟩) 128 (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5097_0_0v (by simp) n5097_0_0t7
private theorem n5097_0_0j8 : SpanFeatureComponent (atomOwner ⟨5097,by decide⟩) 128 (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5097_0_0v (by simp) n5097_0_0t8
private theorem n5097_0_0j9 : SpanFeatureComponent (atomOwner ⟨5097,by decide⟩) 128 (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5097_0_0v (by simp) n5097_0_0t9
private theorem n5097_0_0j4 : SpanFeatureComponent (atomOwner ⟨5097,by decide⟩) 128 (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5097_valid endpointValue5098_valid endpointPass5097_4
private theorem n5097_0_0j10 : SpanFeatureComponent (atomOwner ⟨5097,by decide⟩) 128 (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5097_valid endpointValue5098_valid endpointPass5097_10
theorem atomReplay5097 : Numerics.SpanFeatureBounds (atomOwner ⟨5097,by decide⟩) (atomSpan ⟨5097,by decide⟩) (atomLeft ⟨5097,by decide⟩) (atomRight ⟨5097,by decide⟩) := by
  have hs : atomSpan ⟨5097,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5097,by decide⟩ = (⟨3632940431,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5097,by decide⟩ = (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5097_0_0j0
  · exact n5097_0_0j1
  · exact n5097_0_0j2
  · exact n5097_0_0j3
  · exact n5097_0_0j4
  · exact n5097_0_0j5
  · exact n5097_0_0j6
  · exact n5097_0_0j7
  · exact n5097_0_0j8
  · exact n5097_0_0j9
  · exact n5097_0_0j10
private theorem n5098_0_0j0 : SpanFeatureComponent (atomOwner ⟨5098,by decide⟩) 128 (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) (⟨454130567,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5098_0_0v (by simp) n5098_0_0t0
private theorem n5098_0_0j1 : SpanFeatureComponent (atomOwner ⟨5098,by decide⟩) 128 (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) (⟨454130567,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5098_0_0v (by simp) n5098_0_0t1
private theorem n5098_0_0j2 : SpanFeatureComponent (atomOwner ⟨5098,by decide⟩) 128 (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) (⟨454130567,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5098_0_0v (by simp) n5098_0_0t2
private theorem n5098_0_0j3 : SpanFeatureComponent (atomOwner ⟨5098,by decide⟩) 128 (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) (⟨454130567,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5098_0_0v (by simp) n5098_0_0t3
private theorem n5098_0_0j5 : SpanFeatureComponent (atomOwner ⟨5098,by decide⟩) 128 (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) (⟨454130567,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5098_0_0v (by simp) n5098_0_0t5
private theorem n5098_0_0j6 : SpanFeatureComponent (atomOwner ⟨5098,by decide⟩) 128 (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) (⟨454130567,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5098_0_0v (fun _ => activeSpan128) n5098_0_0t6
private theorem n5098_0_0j7 : SpanFeatureComponent (atomOwner ⟨5098,by decide⟩) 128 (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) (⟨454130567,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5098_0_0v (by simp) n5098_0_0t7
private theorem n5098_0_0j8 : SpanFeatureComponent (atomOwner ⟨5098,by decide⟩) 128 (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) (⟨454130567,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5098_0_0v (by simp) n5098_0_0t8
private theorem n5098_0_0j9 : SpanFeatureComponent (atomOwner ⟨5098,by decide⟩) 128 (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) (⟨454130567,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5098_0_0v (by simp) n5098_0_0t9
private theorem n5098_0_0j4 : SpanFeatureComponent (atomOwner ⟨5098,by decide⟩) 128 (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) (⟨454130567,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5098_valid endpointValue5099_valid endpointPass5098_4
private theorem n5098_0_0j10 : SpanFeatureComponent (atomOwner ⟨5098,by decide⟩) 128 (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) (⟨454130567,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5098_valid endpointValue5099_valid endpointPass5098_10
theorem atomReplay5098 : Numerics.SpanFeatureBounds (atomOwner ⟨5098,by decide⟩) (atomSpan ⟨5098,by decide⟩) (atomLeft ⟨5098,by decide⟩) (atomRight ⟨5098,by decide⟩) := by
  have hs : atomSpan ⟨5098,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5098,by decide⟩ = (⟨1076442207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5098,by decide⟩ = (⟨454130567,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5098_0_0j0
  · exact n5098_0_0j1
  · exact n5098_0_0j2
  · exact n5098_0_0j3
  · exact n5098_0_0j4
  · exact n5098_0_0j5
  · exact n5098_0_0j6
  · exact n5098_0_0j7
  · exact n5098_0_0j8
  · exact n5098_0_0j9
  · exact n5098_0_0j10
private theorem n5099_0_0j0 : SpanFeatureComponent (atomOwner ⟨5099,by decide⟩) 128 (⟨454130567,707788800,by decide,by decide⟩ : ℚ) (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5099_0_0v (by simp) n5099_0_0t0
private theorem n5099_0_0j1 : SpanFeatureComponent (atomOwner ⟨5099,by decide⟩) 128 (⟨454130567,707788800,by decide,by decide⟩ : ℚ) (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5099_0_0v (by simp) n5099_0_0t1
private theorem n5099_0_0j2 : SpanFeatureComponent (atomOwner ⟨5099,by decide⟩) 128 (⟨454130567,707788800,by decide,by decide⟩ : ℚ) (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5099_0_0v (by simp) n5099_0_0t2
private theorem n5099_0_0j3 : SpanFeatureComponent (atomOwner ⟨5099,by decide⟩) 128 (⟨454130567,707788800,by decide,by decide⟩ : ℚ) (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5099_0_0v (by simp) n5099_0_0t3
private theorem n5099_0_0j5 : SpanFeatureComponent (atomOwner ⟨5099,by decide⟩) 128 (⟨454130567,707788800,by decide,by decide⟩ : ℚ) (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5099_0_0v (by simp) n5099_0_0t5
private theorem n5099_0_0j6 : SpanFeatureComponent (atomOwner ⟨5099,by decide⟩) 128 (⟨454130567,707788800,by decide,by decide⟩ : ℚ) (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5099_0_0v (fun _ => activeSpan128) n5099_0_0t6
private theorem n5099_0_0j7 : SpanFeatureComponent (atomOwner ⟨5099,by decide⟩) 128 (⟨454130567,707788800,by decide,by decide⟩ : ℚ) (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5099_0_0v (by simp) n5099_0_0t7
private theorem n5099_0_0j8 : SpanFeatureComponent (atomOwner ⟨5099,by decide⟩) 128 (⟨454130567,707788800,by decide,by decide⟩ : ℚ) (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5099_0_0v (by simp) n5099_0_0t8
private theorem n5099_0_0j9 : SpanFeatureComponent (atomOwner ⟨5099,by decide⟩) 128 (⟨454130567,707788800,by decide,by decide⟩ : ℚ) (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5099_0_0v (by simp) n5099_0_0t9
private theorem n5099_0_0j4 : SpanFeatureComponent (atomOwner ⟨5099,by decide⟩) 128 (⟨454130567,707788800,by decide,by decide⟩ : ℚ) (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5099_valid endpointValue5100_valid endpointPass5099_4
private theorem n5099_0_0j10 : SpanFeatureComponent (atomOwner ⟨5099,by decide⟩) 128 (⟨454130567,707788800,by decide,by decide⟩ : ℚ) (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5099_valid endpointValue5100_valid endpointPass5099_10
theorem atomReplay5099 : Numerics.SpanFeatureBounds (atomOwner ⟨5099,by decide⟩) (atomSpan ⟨5099,by decide⟩) (atomLeft ⟨5099,by decide⟩) (atomRight ⟨5099,by decide⟩) := by
  have hs : atomSpan ⟨5099,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5099,by decide⟩ = (⟨454130567,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5099,by decide⟩ = (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5099_0_0j0
  · exact n5099_0_0j1
  · exact n5099_0_0j2
  · exact n5099_0_0j3
  · exact n5099_0_0j4
  · exact n5099_0_0j5
  · exact n5099_0_0j6
  · exact n5099_0_0j7
  · exact n5099_0_0j8
  · exact n5099_0_0j9
  · exact n5099_0_0j10
private theorem n5100_0_0j0 : SpanFeatureComponent (atomOwner ⟨5100,by decide⟩) 128 (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) (⟨134561071,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5100_0_0v (by simp) n5100_0_0t0
private theorem n5100_0_0j1 : SpanFeatureComponent (atomOwner ⟨5100,by decide⟩) 128 (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) (⟨134561071,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5100_0_0v (by simp) n5100_0_0t1
private theorem n5100_0_0j2 : SpanFeatureComponent (atomOwner ⟨5100,by decide⟩) 128 (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) (⟨134561071,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5100_0_0v (by simp) n5100_0_0t2
private theorem n5100_0_0j3 : SpanFeatureComponent (atomOwner ⟨5100,by decide⟩) 128 (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) (⟨134561071,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5100_0_0v (by simp) n5100_0_0t3
private theorem n5100_0_0j5 : SpanFeatureComponent (atomOwner ⟨5100,by decide⟩) 128 (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) (⟨134561071,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5100_0_0v (by simp) n5100_0_0t5
private theorem n5100_0_0j6 : SpanFeatureComponent (atomOwner ⟨5100,by decide⟩) 128 (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) (⟨134561071,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5100_0_0v (fun _ => activeSpan128) n5100_0_0t6
private theorem n5100_0_0j7 : SpanFeatureComponent (atomOwner ⟨5100,by decide⟩) 128 (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) (⟨134561071,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5100_0_0v (by simp) n5100_0_0t7
private theorem n5100_0_0j8 : SpanFeatureComponent (atomOwner ⟨5100,by decide⟩) 128 (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) (⟨134561071,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5100_0_0v (by simp) n5100_0_0t8
private theorem n5100_0_0j9 : SpanFeatureComponent (atomOwner ⟨5100,by decide⟩) 128 (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) (⟨134561071,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5100_0_0v (by simp) n5100_0_0t9
private theorem n5100_0_0j4 : SpanFeatureComponent (atomOwner ⟨5100,by decide⟩) 128 (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) (⟨134561071,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5100_valid endpointValue5101_valid endpointPass5100_4
private theorem n5100_0_0j10 : SpanFeatureComponent (atomOwner ⟨5100,by decide⟩) 128 (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) (⟨134561071,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5100_valid endpointValue5101_valid endpointPass5100_10
theorem atomReplay5100 : Numerics.SpanFeatureBounds (atomOwner ⟨5100,by decide⟩) (atomSpan ⟨5100,by decide⟩) (atomLeft ⟨5100,by decide⟩) (atomRight ⟨5100,by decide⟩) := by
  have hs : atomSpan ⟨5100,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5100,by decide⟩ = (⟨29064773539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5100,by decide⟩ = (⟨134561071,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5100_0_0j0
  · exact n5100_0_0j1
  · exact n5100_0_0j2
  · exact n5100_0_0j3
  · exact n5100_0_0j4
  · exact n5100_0_0j5
  · exact n5100_0_0j6
  · exact n5100_0_0j7
  · exact n5100_0_0j8
  · exact n5100_0_0j9
  · exact n5100_0_0j10
private theorem n5101_0_0j0 : SpanFeatureComponent (atomOwner ⟨5101,by decide⟩) 128 (⟨134561071,209715200,by decide,by decide⟩ : ℚ) (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5101_0_0v (by simp) n5101_0_0t0
private theorem n5101_0_0j1 : SpanFeatureComponent (atomOwner ⟨5101,by decide⟩) 128 (⟨134561071,209715200,by decide,by decide⟩ : ℚ) (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5101_0_0v (by simp) n5101_0_0t1
private theorem n5101_0_0j2 : SpanFeatureComponent (atomOwner ⟨5101,by decide⟩) 128 (⟨134561071,209715200,by decide,by decide⟩ : ℚ) (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5101_0_0v (by simp) n5101_0_0t2
private theorem n5101_0_0j3 : SpanFeatureComponent (atomOwner ⟨5101,by decide⟩) 128 (⟨134561071,209715200,by decide,by decide⟩ : ℚ) (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5101_0_0v (by simp) n5101_0_0t3
private theorem n5101_0_0j5 : SpanFeatureComponent (atomOwner ⟨5101,by decide⟩) 128 (⟨134561071,209715200,by decide,by decide⟩ : ℚ) (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5101_0_0v (by simp) n5101_0_0t5
private theorem n5101_0_0j6 : SpanFeatureComponent (atomOwner ⟨5101,by decide⟩) 128 (⟨134561071,209715200,by decide,by decide⟩ : ℚ) (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5101_0_0v (fun _ => activeSpan128) n5101_0_0t6
private theorem n5101_0_0j7 : SpanFeatureComponent (atomOwner ⟨5101,by decide⟩) 128 (⟨134561071,209715200,by decide,by decide⟩ : ℚ) (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5101_0_0v (by simp) n5101_0_0t7
private theorem n5101_0_0j8 : SpanFeatureComponent (atomOwner ⟨5101,by decide⟩) 128 (⟨134561071,209715200,by decide,by decide⟩ : ℚ) (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5101_0_0v (by simp) n5101_0_0t8
private theorem n5101_0_0j9 : SpanFeatureComponent (atomOwner ⟨5101,by decide⟩) 128 (⟨134561071,209715200,by decide,by decide⟩ : ℚ) (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5101_0_0v (by simp) n5101_0_0t9
private theorem n5101_0_0j4 : SpanFeatureComponent (atomOwner ⟨5101,by decide⟩) 128 (⟨134561071,209715200,by decide,by decide⟩ : ℚ) (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5101_valid endpointValue5102_valid endpointPass5101_4
private theorem n5101_0_0j10 : SpanFeatureComponent (atomOwner ⟨5101,by decide⟩) 128 (⟨134561071,209715200,by decide,by decide⟩ : ℚ) (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5101_valid endpointValue5102_valid endpointPass5101_10
theorem atomReplay5101 : Numerics.SpanFeatureBounds (atomOwner ⟨5101,by decide⟩) (atomSpan ⟨5101,by decide⟩) (atomLeft ⟨5101,by decide⟩) (atomRight ⟨5101,by decide⟩) := by
  have hs : atomSpan ⟨5101,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5101,by decide⟩ = (⟨134561071,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5101,by decide⟩ = (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5101_0_0j0
  · exact n5101_0_0j1
  · exact n5101_0_0j2
  · exact n5101_0_0j3
  · exact n5101_0_0j4
  · exact n5101_0_0j5
  · exact n5101_0_0j6
  · exact n5101_0_0j7
  · exact n5101_0_0j8
  · exact n5101_0_0j9
  · exact n5101_0_0j10
private theorem n5102_0_0j0 : SpanFeatureComponent (atomOwner ⟨5102,by decide⟩) 128 (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) (⟨56769587,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5102_0_0v (by simp) n5102_0_0t0
private theorem n5102_0_0j1 : SpanFeatureComponent (atomOwner ⟨5102,by decide⟩) 128 (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) (⟨56769587,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5102_0_0v (by simp) n5102_0_0t1
private theorem n5102_0_0j2 : SpanFeatureComponent (atomOwner ⟨5102,by decide⟩) 128 (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) (⟨56769587,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5102_0_0v (by simp) n5102_0_0t2
private theorem n5102_0_0j3 : SpanFeatureComponent (atomOwner ⟨5102,by decide⟩) 128 (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) (⟨56769587,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5102_0_0v (by simp) n5102_0_0t3
private theorem n5102_0_0j5 : SpanFeatureComponent (atomOwner ⟨5102,by decide⟩) 128 (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) (⟨56769587,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5102_0_0v (by simp) n5102_0_0t5
private theorem n5102_0_0j6 : SpanFeatureComponent (atomOwner ⟨5102,by decide⟩) 128 (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) (⟨56769587,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5102_0_0v (fun _ => activeSpan128) n5102_0_0t6
private theorem n5102_0_0j7 : SpanFeatureComponent (atomOwner ⟨5102,by decide⟩) 128 (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) (⟨56769587,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5102_0_0v (by simp) n5102_0_0t7
private theorem n5102_0_0j8 : SpanFeatureComponent (atomOwner ⟨5102,by decide⟩) 128 (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) (⟨56769587,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5102_0_0v (by simp) n5102_0_0t8
private theorem n5102_0_0j9 : SpanFeatureComponent (atomOwner ⟨5102,by decide⟩) 128 (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) (⟨56769587,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5102_0_0v (by simp) n5102_0_0t9
private theorem n5102_0_0j4 : SpanFeatureComponent (atomOwner ⟨5102,by decide⟩) 128 (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) (⟨56769587,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5102_valid endpointValue5103_valid endpointPass5102_4
private theorem n5102_0_0j10 : SpanFeatureComponent (atomOwner ⟨5102,by decide⟩) 128 (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) (⟨56769587,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5102_valid endpointValue5103_valid endpointPass5102_10
theorem atomReplay5102 : Numerics.SpanFeatureBounds (atomOwner ⟨5102,by decide⟩) (atomSpan ⟨5102,by decide⟩) (atomLeft ⟨5102,by decide⟩) (atomRight ⟨5102,by decide⟩) := by
  have hs : atomSpan ⟨5102,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5102,by decide⟩ = (⟨29065609673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5102,by decide⟩ = (⟨56769587,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5102_0_0j0
  · exact n5102_0_0j1
  · exact n5102_0_0j2
  · exact n5102_0_0j3
  · exact n5102_0_0j4
  · exact n5102_0_0j5
  · exact n5102_0_0j6
  · exact n5102_0_0j7
  · exact n5102_0_0j8
  · exact n5102_0_0j9
  · exact n5102_0_0j10
private theorem n5103_0_0j0 : SpanFeatureComponent (atomOwner ⟨5103,by decide⟩) 128 (⟨56769587,88473600,by decide,by decide⟩ : ℚ) (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5103_0_0v (by simp) n5103_0_0t0
private theorem n5103_0_0j1 : SpanFeatureComponent (atomOwner ⟨5103,by decide⟩) 128 (⟨56769587,88473600,by decide,by decide⟩ : ℚ) (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5103_0_0v (by simp) n5103_0_0t1
private theorem n5103_0_0j2 : SpanFeatureComponent (atomOwner ⟨5103,by decide⟩) 128 (⟨56769587,88473600,by decide,by decide⟩ : ℚ) (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5103_0_0v (by simp) n5103_0_0t2
private theorem n5103_0_0j3 : SpanFeatureComponent (atomOwner ⟨5103,by decide⟩) 128 (⟨56769587,88473600,by decide,by decide⟩ : ℚ) (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5103_0_0v (by simp) n5103_0_0t3
private theorem n5103_0_0j5 : SpanFeatureComponent (atomOwner ⟨5103,by decide⟩) 128 (⟨56769587,88473600,by decide,by decide⟩ : ℚ) (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5103_0_0v (by simp) n5103_0_0t5
private theorem n5103_0_0j6 : SpanFeatureComponent (atomOwner ⟨5103,by decide⟩) 128 (⟨56769587,88473600,by decide,by decide⟩ : ℚ) (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5103_0_0v (fun _ => activeSpan128) n5103_0_0t6
private theorem n5103_0_0j7 : SpanFeatureComponent (atomOwner ⟨5103,by decide⟩) 128 (⟨56769587,88473600,by decide,by decide⟩ : ℚ) (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5103_0_0v (by simp) n5103_0_0t7
private theorem n5103_0_0j8 : SpanFeatureComponent (atomOwner ⟨5103,by decide⟩) 128 (⟨56769587,88473600,by decide,by decide⟩ : ℚ) (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5103_0_0v (by simp) n5103_0_0t8
private theorem n5103_0_0j9 : SpanFeatureComponent (atomOwner ⟨5103,by decide⟩) 128 (⟨56769587,88473600,by decide,by decide⟩ : ℚ) (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5103_0_0v (by simp) n5103_0_0t9
private theorem n5103_0_0j4 : SpanFeatureComponent (atomOwner ⟨5103,by decide⟩) 128 (⟨56769587,88473600,by decide,by decide⟩ : ℚ) (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5103_valid endpointValue5104_valid endpointPass5103_4
private theorem n5103_0_0j10 : SpanFeatureComponent (atomOwner ⟨5103,by decide⟩) 128 (⟨56769587,88473600,by decide,by decide⟩ : ℚ) (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5103_valid endpointValue5104_valid endpointPass5103_10
theorem atomReplay5103 : Numerics.SpanFeatureBounds (atomOwner ⟨5103,by decide⟩) (atomSpan ⟨5103,by decide⟩) (atomLeft ⟨5103,by decide⟩) (atomRight ⟨5103,by decide⟩) := by
  have hs : atomSpan ⟨5103,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5103,by decide⟩ = (⟨56769587,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5103,by decide⟩ = (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5103_0_0j0
  · exact n5103_0_0j1
  · exact n5103_0_0j2
  · exact n5103_0_0j3
  · exact n5103_0_0j4
  · exact n5103_0_0j5
  · exact n5103_0_0j6
  · exact n5103_0_0j7
  · exact n5103_0_0j8
  · exact n5103_0_0j9
  · exact n5103_0_0j10
private theorem n5104_0_0j0 : SpanFeatureComponent (atomOwner ⟨5104,by decide⟩) 128 (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5104_0_0v (by simp) n5104_0_0t0
private theorem n5104_0_0j1 : SpanFeatureComponent (atomOwner ⟨5104,by decide⟩) 128 (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5104_0_0v (by simp) n5104_0_0t1
private theorem n5104_0_0j2 : SpanFeatureComponent (atomOwner ⟨5104,by decide⟩) 128 (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5104_0_0v (by simp) n5104_0_0t2
private theorem n5104_0_0j3 : SpanFeatureComponent (atomOwner ⟨5104,by decide⟩) 128 (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5104_0_0v (by simp) n5104_0_0t3
private theorem n5104_0_0j5 : SpanFeatureComponent (atomOwner ⟨5104,by decide⟩) 128 (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5104_0_0v (by simp) n5104_0_0t5
private theorem n5104_0_0j6 : SpanFeatureComponent (atomOwner ⟨5104,by decide⟩) 128 (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5104_0_0v (fun _ => activeSpan128) n5104_0_0t6
private theorem n5104_0_0j7 : SpanFeatureComponent (atomOwner ⟨5104,by decide⟩) 128 (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5104_0_0v (by simp) n5104_0_0t7
private theorem n5104_0_0j8 : SpanFeatureComponent (atomOwner ⟨5104,by decide⟩) 128 (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5104_0_0v (by simp) n5104_0_0t8
private theorem n5104_0_0j9 : SpanFeatureComponent (atomOwner ⟨5104,by decide⟩) 128 (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5104_0_0v (by simp) n5104_0_0t9
private theorem n5104_0_0j4 : SpanFeatureComponent (atomOwner ⟨5104,by decide⟩) 128 (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5104_valid endpointValue5105_valid endpointPass5104_4
private theorem n5104_0_0j10 : SpanFeatureComponent (atomOwner ⟨5104,by decide⟩) 128 (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5104_valid endpointValue5105_valid endpointPass5104_10
theorem atomReplay5104 : Numerics.SpanFeatureBounds (atomOwner ⟨5104,by decide⟩) (atomSpan ⟨5104,by decide⟩) (atomLeft ⟨5104,by decide⟩) (atomRight ⟨5104,by decide⟩) := by
  have hs : atomSpan ⟨5104,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5104,by decide⟩ = (⟨1076535109,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5104,by decide⟩ = (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5104_0_0j0
  · exact n5104_0_0j1
  · exact n5104_0_0j2
  · exact n5104_0_0j3
  · exact n5104_0_0j4
  · exact n5104_0_0j5
  · exact n5104_0_0j6
  · exact n5104_0_0j7
  · exact n5104_0_0j8
  · exact n5104_0_0j9
  · exact n5104_0_0j10
private theorem n5105_0_0j0 : SpanFeatureComponent (atomOwner ⟨5105,by decide⟩) 128 (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5105_0_0v (by simp) n5105_0_0t0
private theorem n5105_0_0j1 : SpanFeatureComponent (atomOwner ⟨5105,by decide⟩) 128 (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5105_0_0v (by simp) n5105_0_0t1
private theorem n5105_0_0j2 : SpanFeatureComponent (atomOwner ⟨5105,by decide⟩) 128 (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5105_0_0v (by simp) n5105_0_0t2
private theorem n5105_0_0j3 : SpanFeatureComponent (atomOwner ⟨5105,by decide⟩) 128 (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5105_0_0v (by simp) n5105_0_0t3
private theorem n5105_0_0j5 : SpanFeatureComponent (atomOwner ⟨5105,by decide⟩) 128 (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5105_0_0v (by simp) n5105_0_0t5
private theorem n5105_0_0j6 : SpanFeatureComponent (atomOwner ⟨5105,by decide⟩) 128 (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5105_0_0v (fun _ => activeSpan128) n5105_0_0t6
private theorem n5105_0_0j7 : SpanFeatureComponent (atomOwner ⟨5105,by decide⟩) 128 (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5105_0_0v (by simp) n5105_0_0t7
private theorem n5105_0_0j8 : SpanFeatureComponent (atomOwner ⟨5105,by decide⟩) 128 (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5105_0_0v (by simp) n5105_0_0t8
private theorem n5105_0_0j9 : SpanFeatureComponent (atomOwner ⟨5105,by decide⟩) 128 (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5105_0_0v (by simp) n5105_0_0t9
private theorem n5105_0_0j4 : SpanFeatureComponent (atomOwner ⟨5105,by decide⟩) 128 (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5105_valid endpointValue5106_valid endpointPass5105_4
private theorem n5105_0_0j10 : SpanFeatureComponent (atomOwner ⟨5105,by decide⟩) 128 (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5105_valid endpointValue5106_valid endpointPass5105_10
theorem atomReplay5105 : Numerics.SpanFeatureBounds (atomOwner ⟨5105,by decide⟩) (atomSpan ⟨5105,by decide⟩) (atomLeft ⟨5105,by decide⟩) (atomRight ⟨5105,by decide⟩) := by
  have hs : atomSpan ⟨5105,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5105,by decide⟩ = (⟨3633358483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5105,by decide⟩ = (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5105_0_0j0
  · exact n5105_0_0j1
  · exact n5105_0_0j2
  · exact n5105_0_0j3
  · exact n5105_0_0j4
  · exact n5105_0_0j5
  · exact n5105_0_0j6
  · exact n5105_0_0j7
  · exact n5105_0_0j8
  · exact n5105_0_0j9
  · exact n5105_0_0j10
private theorem n5106_0_0j0 : SpanFeatureComponent (atomOwner ⟨5106,by decide⟩) 128 (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) (⟨16821591,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5106_0_0v (by simp) n5106_0_0t0
private theorem n5106_0_0j1 : SpanFeatureComponent (atomOwner ⟨5106,by decide⟩) 128 (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) (⟨16821591,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5106_0_0v (by simp) n5106_0_0t1
private theorem n5106_0_0j2 : SpanFeatureComponent (atomOwner ⟨5106,by decide⟩) 128 (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) (⟨16821591,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5106_0_0v (by simp) n5106_0_0t2
private theorem n5106_0_0j3 : SpanFeatureComponent (atomOwner ⟨5106,by decide⟩) 128 (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) (⟨16821591,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5106_0_0v (by simp) n5106_0_0t3
private theorem n5106_0_0j5 : SpanFeatureComponent (atomOwner ⟨5106,by decide⟩) 128 (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) (⟨16821591,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5106_0_0v (by simp) n5106_0_0t5
private theorem n5106_0_0j6 : SpanFeatureComponent (atomOwner ⟨5106,by decide⟩) 128 (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) (⟨16821591,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5106_0_0v (fun _ => activeSpan128) n5106_0_0t6
private theorem n5106_0_0j7 : SpanFeatureComponent (atomOwner ⟨5106,by decide⟩) 128 (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) (⟨16821591,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5106_0_0v (by simp) n5106_0_0t7
private theorem n5106_0_0j8 : SpanFeatureComponent (atomOwner ⟨5106,by decide⟩) 128 (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) (⟨16821591,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5106_0_0v (by simp) n5106_0_0t8
private theorem n5106_0_0j9 : SpanFeatureComponent (atomOwner ⟨5106,by decide⟩) 128 (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) (⟨16821591,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5106_0_0v (by simp) n5106_0_0t9
private theorem n5106_0_0j4 : SpanFeatureComponent (atomOwner ⟨5106,by decide⟩) 128 (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) (⟨16821591,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5106_valid endpointValue5107_valid endpointPass5106_4
private theorem n5106_0_0j10 : SpanFeatureComponent (atomOwner ⟨5106,by decide⟩) 128 (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) (⟨16821591,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5106_valid endpointValue5107_valid endpointPass5106_10
theorem atomReplay5106 : Numerics.SpanFeatureBounds (atomOwner ⟨5106,by decide⟩) (atomSpan ⟨5106,by decide⟩) (atomLeft ⟨5106,by decide⟩) (atomRight ⟨5106,by decide⟩) := by
  have hs : atomSpan ⟨5106,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5106,by decide⟩ = (⟨29067288301,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5106,by decide⟩ = (⟨16821591,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5106_0_0j0
  · exact n5106_0_0j1
  · exact n5106_0_0j2
  · exact n5106_0_0j3
  · exact n5106_0_0j4
  · exact n5106_0_0j5
  · exact n5106_0_0j6
  · exact n5106_0_0j7
  · exact n5106_0_0j8
  · exact n5106_0_0j9
  · exact n5106_0_0j10
private theorem n5107_0_0j0 : SpanFeatureComponent (atomOwner ⟨5107,by decide⟩) 128 (⟨16821591,26214400,by decide,by decide⟩ : ℚ) (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5107_0_0v (by simp) n5107_0_0t0
private theorem n5107_0_0j1 : SpanFeatureComponent (atomOwner ⟨5107,by decide⟩) 128 (⟨16821591,26214400,by decide,by decide⟩ : ℚ) (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5107_0_0v (by simp) n5107_0_0t1
private theorem n5107_0_0j2 : SpanFeatureComponent (atomOwner ⟨5107,by decide⟩) 128 (⟨16821591,26214400,by decide,by decide⟩ : ℚ) (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5107_0_0v (by simp) n5107_0_0t2
private theorem n5107_0_0j3 : SpanFeatureComponent (atomOwner ⟨5107,by decide⟩) 128 (⟨16821591,26214400,by decide,by decide⟩ : ℚ) (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5107_0_0v (by simp) n5107_0_0t3
private theorem n5107_0_0j5 : SpanFeatureComponent (atomOwner ⟨5107,by decide⟩) 128 (⟨16821591,26214400,by decide,by decide⟩ : ℚ) (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5107_0_0v (by simp) n5107_0_0t5
private theorem n5107_0_0j6 : SpanFeatureComponent (atomOwner ⟨5107,by decide⟩) 128 (⟨16821591,26214400,by decide,by decide⟩ : ℚ) (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5107_0_0v (fun _ => activeSpan128) n5107_0_0t6
private theorem n5107_0_0j7 : SpanFeatureComponent (atomOwner ⟨5107,by decide⟩) 128 (⟨16821591,26214400,by decide,by decide⟩ : ℚ) (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5107_0_0v (by simp) n5107_0_0t7
private theorem n5107_0_0j8 : SpanFeatureComponent (atomOwner ⟨5107,by decide⟩) 128 (⟨16821591,26214400,by decide,by decide⟩ : ℚ) (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5107_0_0v (by simp) n5107_0_0t8
private theorem n5107_0_0j9 : SpanFeatureComponent (atomOwner ⟨5107,by decide⟩) 128 (⟨16821591,26214400,by decide,by decide⟩ : ℚ) (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5107_0_0v (by simp) n5107_0_0t9
private theorem n5107_0_0j4 : SpanFeatureComponent (atomOwner ⟨5107,by decide⟩) 128 (⟨16821591,26214400,by decide,by decide⟩ : ℚ) (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5107_valid endpointValue5108_valid endpointPass5107_4
private theorem n5107_0_0j10 : SpanFeatureComponent (atomOwner ⟨5107,by decide⟩) 128 (⟨16821591,26214400,by decide,by decide⟩ : ℚ) (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5107_valid endpointValue5108_valid endpointPass5107_10
theorem atomReplay5107 : Numerics.SpanFeatureBounds (atomOwner ⟨5107,by decide⟩) (atomSpan ⟨5107,by decide⟩) (atomLeft ⟨5107,by decide⟩) (atomRight ⟨5107,by decide⟩) := by
  have hs : atomSpan ⟨5107,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5107,by decide⟩ = (⟨16821591,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5107,by decide⟩ = (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5107_0_0j0
  · exact n5107_0_0j1
  · exact n5107_0_0j2
  · exact n5107_0_0j3
  · exact n5107_0_0j4
  · exact n5107_0_0j5
  · exact n5107_0_0j6
  · exact n5107_0_0j7
  · exact n5107_0_0j8
  · exact n5107_0_0j9
  · exact n5107_0_0j10
private theorem n5108_0_0j0 : SpanFeatureComponent (atomOwner ⟨5108,by decide⟩) 128 (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5108_0_0v (by simp) n5108_0_0t0
private theorem n5108_0_0j1 : SpanFeatureComponent (atomOwner ⟨5108,by decide⟩) 128 (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5108_0_0v (by simp) n5108_0_0t1
private theorem n5108_0_0j2 : SpanFeatureComponent (atomOwner ⟨5108,by decide⟩) 128 (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5108_0_0v (by simp) n5108_0_0t2
private theorem n5108_0_0j3 : SpanFeatureComponent (atomOwner ⟨5108,by decide⟩) 128 (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5108_0_0v (by simp) n5108_0_0t3
private theorem n5108_0_0j5 : SpanFeatureComponent (atomOwner ⟨5108,by decide⟩) 128 (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5108_0_0v (by simp) n5108_0_0t5
private theorem n5108_0_0j6 : SpanFeatureComponent (atomOwner ⟨5108,by decide⟩) 128 (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5108_0_0v (fun _ => activeSpan128) n5108_0_0t6
private theorem n5108_0_0j7 : SpanFeatureComponent (atomOwner ⟨5108,by decide⟩) 128 (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5108_0_0v (by simp) n5108_0_0t7
private theorem n5108_0_0j8 : SpanFeatureComponent (atomOwner ⟨5108,by decide⟩) 128 (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5108_0_0v (by simp) n5108_0_0t8
private theorem n5108_0_0j9 : SpanFeatureComponent (atomOwner ⟨5108,by decide⟩) 128 (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5108_0_0v (by simp) n5108_0_0t9
private theorem n5108_0_0j4 : SpanFeatureComponent (atomOwner ⟨5108,by decide⟩) 128 (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5108_valid endpointValue5109_valid endpointPass5108_4
private theorem n5108_0_0j10 : SpanFeatureComponent (atomOwner ⟨5108,by decide⟩) 128 (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5108_valid endpointValue5109_valid endpointPass5108_10
theorem atomReplay5108 : Numerics.SpanFeatureBounds (atomOwner ⟨5108,by decide⟩) (atomSpan ⟨5108,by decide⟩) (atomLeft ⟨5108,by decide⟩) (atomRight ⟨5108,by decide⟩) := by
  have hs : atomSpan ⟨5108,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5108,by decide⟩ = (⟨29068130699,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5108,by decide⟩ = (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5108_0_0j0
  · exact n5108_0_0j1
  · exact n5108_0_0j2
  · exact n5108_0_0j3
  · exact n5108_0_0j4
  · exact n5108_0_0j5
  · exact n5108_0_0j6
  · exact n5108_0_0j7
  · exact n5108_0_0j8
  · exact n5108_0_0j9
  · exact n5108_0_0j10
private theorem n5109_0_0j0 : SpanFeatureComponent (atomOwner ⟨5109,by decide⟩) 128 (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5109_0_0v (by simp) n5109_0_0t0
private theorem n5109_0_0j1 : SpanFeatureComponent (atomOwner ⟨5109,by decide⟩) 128 (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5109_0_0v (by simp) n5109_0_0t1
private theorem n5109_0_0j2 : SpanFeatureComponent (atomOwner ⟨5109,by decide⟩) 128 (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5109_0_0v (by simp) n5109_0_0t2
private theorem n5109_0_0j3 : SpanFeatureComponent (atomOwner ⟨5109,by decide⟩) 128 (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5109_0_0v (by simp) n5109_0_0t3
private theorem n5109_0_0j5 : SpanFeatureComponent (atomOwner ⟨5109,by decide⟩) 128 (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5109_0_0v (by simp) n5109_0_0t5
private theorem n5109_0_0j6 : SpanFeatureComponent (atomOwner ⟨5109,by decide⟩) 128 (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5109_0_0v (fun _ => activeSpan128) n5109_0_0t6
private theorem n5109_0_0j7 : SpanFeatureComponent (atomOwner ⟨5109,by decide⟩) 128 (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5109_0_0v (by simp) n5109_0_0t7
private theorem n5109_0_0j8 : SpanFeatureComponent (atomOwner ⟨5109,by decide⟩) 128 (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5109_0_0v (by simp) n5109_0_0t8
private theorem n5109_0_0j9 : SpanFeatureComponent (atomOwner ⟨5109,by decide⟩) 128 (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5109_0_0v (by simp) n5109_0_0t9
private theorem n5109_0_0j4 : SpanFeatureComponent (atomOwner ⟨5109,by decide⟩) 128 (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5109_valid endpointValue5110_valid endpointPass5109_4
private theorem n5109_0_0j10 : SpanFeatureComponent (atomOwner ⟨5109,by decide⟩) 128 (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5109_valid endpointValue5110_valid endpointPass5109_10
theorem atomReplay5109 : Numerics.SpanFeatureBounds (atomOwner ⟨5109,by decide⟩) (atomSpan ⟨5109,by decide⟩) (atomLeft ⟨5109,by decide⟩) (atomRight ⟨5109,by decide⟩) := by
  have hs : atomSpan ⟨5109,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5109,by decide⟩ = (⟨3633569081,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5109,by decide⟩ = (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5109_0_0j0
  · exact n5109_0_0j1
  · exact n5109_0_0j2
  · exact n5109_0_0j3
  · exact n5109_0_0j4
  · exact n5109_0_0j5
  · exact n5109_0_0j6
  · exact n5109_0_0j7
  · exact n5109_0_0j8
  · exact n5109_0_0j9
  · exact n5109_0_0j10
private theorem n5110_0_0j0 : SpanFeatureComponent (atomOwner ⟨5110,by decide⟩) 128 (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) (⟨7097021,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5110_0_0v (by simp) n5110_0_0t0
private theorem n5110_0_0j1 : SpanFeatureComponent (atomOwner ⟨5110,by decide⟩) 128 (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) (⟨7097021,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5110_0_0v (by simp) n5110_0_0t1
private theorem n5110_0_0j2 : SpanFeatureComponent (atomOwner ⟨5110,by decide⟩) 128 (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) (⟨7097021,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5110_0_0v (by simp) n5110_0_0t2
private theorem n5110_0_0j3 : SpanFeatureComponent (atomOwner ⟨5110,by decide⟩) 128 (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) (⟨7097021,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5110_0_0v (by simp) n5110_0_0t3
private theorem n5110_0_0j5 : SpanFeatureComponent (atomOwner ⟨5110,by decide⟩) 128 (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) (⟨7097021,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5110_0_0v (by simp) n5110_0_0t5
private theorem n5110_0_0j6 : SpanFeatureComponent (atomOwner ⟨5110,by decide⟩) 128 (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) (⟨7097021,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5110_0_0v (fun _ => activeSpan128) n5110_0_0t6
private theorem n5110_0_0j7 : SpanFeatureComponent (atomOwner ⟨5110,by decide⟩) 128 (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) (⟨7097021,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5110_0_0v (by simp) n5110_0_0t7
private theorem n5110_0_0j8 : SpanFeatureComponent (atomOwner ⟨5110,by decide⟩) 128 (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) (⟨7097021,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5110_0_0v (by simp) n5110_0_0t8
private theorem n5110_0_0j9 : SpanFeatureComponent (atomOwner ⟨5110,by decide⟩) 128 (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) (⟨7097021,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5110_0_0v (by simp) n5110_0_0t9
private theorem n5110_0_0j4 : SpanFeatureComponent (atomOwner ⟨5110,by decide⟩) 128 (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) (⟨7097021,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5110_valid endpointValue5111_valid endpointPass5110_4
private theorem n5110_0_0j10 : SpanFeatureComponent (atomOwner ⟨5110,by decide⟩) 128 (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) (⟨7097021,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5110_valid endpointValue5111_valid endpointPass5110_10
theorem atomReplay5110 : Numerics.SpanFeatureBounds (atomOwner ⟨5110,by decide⟩) (atomSpan ⟨5110,by decide⟩) (atomLeft ⟨5110,by decide⟩) (atomRight ⟨5110,by decide⟩) := by
  have hs : atomSpan ⟨5110,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5110,by decide⟩ = (⟨1076628707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5110,by decide⟩ = (⟨7097021,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5110_0_0j0
  · exact n5110_0_0j1
  · exact n5110_0_0j2
  · exact n5110_0_0j3
  · exact n5110_0_0j4
  · exact n5110_0_0j5
  · exact n5110_0_0j6
  · exact n5110_0_0j7
  · exact n5110_0_0j8
  · exact n5110_0_0j9
  · exact n5110_0_0j10
private theorem n5111_0_0j0 : SpanFeatureComponent (atomOwner ⟨5111,by decide⟩) 128 (⟨7097021,11059200,by decide,by decide⟩ : ℚ) (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5111_0_0v (by simp) n5111_0_0t0
private theorem n5111_0_0j1 : SpanFeatureComponent (atomOwner ⟨5111,by decide⟩) 128 (⟨7097021,11059200,by decide,by decide⟩ : ℚ) (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5111_0_0v (by simp) n5111_0_0t1
private theorem n5111_0_0j2 : SpanFeatureComponent (atomOwner ⟨5111,by decide⟩) 128 (⟨7097021,11059200,by decide,by decide⟩ : ℚ) (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5111_0_0v (by simp) n5111_0_0t2
private theorem n5111_0_0j3 : SpanFeatureComponent (atomOwner ⟨5111,by decide⟩) 128 (⟨7097021,11059200,by decide,by decide⟩ : ℚ) (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5111_0_0v (by simp) n5111_0_0t3
private theorem n5111_0_0j5 : SpanFeatureComponent (atomOwner ⟨5111,by decide⟩) 128 (⟨7097021,11059200,by decide,by decide⟩ : ℚ) (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5111_0_0v (by simp) n5111_0_0t5
private theorem n5111_0_0j6 : SpanFeatureComponent (atomOwner ⟨5111,by decide⟩) 128 (⟨7097021,11059200,by decide,by decide⟩ : ℚ) (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5111_0_0v (fun _ => activeSpan128) n5111_0_0t6
private theorem n5111_0_0j7 : SpanFeatureComponent (atomOwner ⟨5111,by decide⟩) 128 (⟨7097021,11059200,by decide,by decide⟩ : ℚ) (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5111_0_0v (by simp) n5111_0_0t7
private theorem n5111_0_0j8 : SpanFeatureComponent (atomOwner ⟨5111,by decide⟩) 128 (⟨7097021,11059200,by decide,by decide⟩ : ℚ) (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5111_0_0v (by simp) n5111_0_0t8
private theorem n5111_0_0j9 : SpanFeatureComponent (atomOwner ⟨5111,by decide⟩) 128 (⟨7097021,11059200,by decide,by decide⟩ : ℚ) (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5111_0_0v (by simp) n5111_0_0t9
private theorem n5111_0_0j4 : SpanFeatureComponent (atomOwner ⟨5111,by decide⟩) 128 (⟨7097021,11059200,by decide,by decide⟩ : ℚ) (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5111_valid endpointValue5112_valid endpointPass5111_4
private theorem n5111_0_0j10 : SpanFeatureComponent (atomOwner ⟨5111,by decide⟩) 128 (⟨7097021,11059200,by decide,by decide⟩ : ℚ) (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5111_valid endpointValue5112_valid endpointPass5111_10
theorem atomReplay5111 : Numerics.SpanFeatureBounds (atomOwner ⟨5111,by decide⟩) (atomSpan ⟨5111,by decide⟩) (atomLeft ⟨5111,by decide⟩) (atomRight ⟨5111,by decide⟩) := by
  have hs : atomSpan ⟨5111,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5111,by decide⟩ = (⟨7097021,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5111,by decide⟩ = (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5111_0_0j0
  · exact n5111_0_0j1
  · exact n5111_0_0j2
  · exact n5111_0_0j3
  · exact n5111_0_0j4
  · exact n5111_0_0j5
  · exact n5111_0_0j6
  · exact n5111_0_0j7
  · exact n5111_0_0j8
  · exact n5111_0_0j9
  · exact n5111_0_0j10
private theorem n5112_0_0j0 : SpanFeatureComponent (atomOwner ⟨5112,by decide⟩) 128 (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) (⟨134584469,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5112_0_0v (by simp) n5112_0_0t0
private theorem n5112_0_0j1 : SpanFeatureComponent (atomOwner ⟨5112,by decide⟩) 128 (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) (⟨134584469,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5112_0_0v (by simp) n5112_0_0t1
private theorem n5112_0_0j2 : SpanFeatureComponent (atomOwner ⟨5112,by decide⟩) 128 (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) (⟨134584469,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5112_0_0v (by simp) n5112_0_0t2
private theorem n5112_0_0j3 : SpanFeatureComponent (atomOwner ⟨5112,by decide⟩) 128 (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) (⟨134584469,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5112_0_0v (by simp) n5112_0_0t3
private theorem n5112_0_0j5 : SpanFeatureComponent (atomOwner ⟨5112,by decide⟩) 128 (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) (⟨134584469,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5112_0_0v (by simp) n5112_0_0t5
private theorem n5112_0_0j6 : SpanFeatureComponent (atomOwner ⟨5112,by decide⟩) 128 (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) (⟨134584469,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5112_0_0v (fun _ => activeSpan128) n5112_0_0t6
private theorem n5112_0_0j7 : SpanFeatureComponent (atomOwner ⟨5112,by decide⟩) 128 (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) (⟨134584469,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5112_0_0v (by simp) n5112_0_0t7
private theorem n5112_0_0j8 : SpanFeatureComponent (atomOwner ⟨5112,by decide⟩) 128 (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) (⟨134584469,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5112_0_0v (by simp) n5112_0_0t8
private theorem n5112_0_0j9 : SpanFeatureComponent (atomOwner ⟨5112,by decide⟩) 128 (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) (⟨134584469,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5112_0_0v (by simp) n5112_0_0t9
private theorem n5112_0_0j4 : SpanFeatureComponent (atomOwner ⟨5112,by decide⟩) 128 (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) (⟨134584469,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5112_valid endpointValue5113_valid endpointPass5112_4
private theorem n5112_0_0j10 : SpanFeatureComponent (atomOwner ⟨5112,by decide⟩) 128 (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) (⟨134584469,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5112_valid endpointValue5113_valid endpointPass5112_10
theorem atomReplay5112 : Numerics.SpanFeatureBounds (atomOwner ⟨5112,by decide⟩) (atomSpan ⟨5112,by decide⟩) (atomLeft ⟨5112,by decide⟩) (atomRight ⟨5112,by decide⟩) := by
  have hs : atomSpan ⟨5112,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5112,by decide⟩ = (⟨29069821423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5112,by decide⟩ = (⟨134584469,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5112_0_0j0
  · exact n5112_0_0j1
  · exact n5112_0_0j2
  · exact n5112_0_0j3
  · exact n5112_0_0j4
  · exact n5112_0_0j5
  · exact n5112_0_0j6
  · exact n5112_0_0j7
  · exact n5112_0_0j8
  · exact n5112_0_0j9
  · exact n5112_0_0j10
private theorem n5113_0_0j0 : SpanFeatureComponent (atomOwner ⟨5113,by decide⟩) 128 (⟨134584469,209715200,by decide,by decide⟩ : ℚ) (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5113_0_0v (by simp) n5113_0_0t0
private theorem n5113_0_0j1 : SpanFeatureComponent (atomOwner ⟨5113,by decide⟩) 128 (⟨134584469,209715200,by decide,by decide⟩ : ℚ) (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5113_0_0v (by simp) n5113_0_0t1
private theorem n5113_0_0j2 : SpanFeatureComponent (atomOwner ⟨5113,by decide⟩) 128 (⟨134584469,209715200,by decide,by decide⟩ : ℚ) (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5113_0_0v (by simp) n5113_0_0t2
private theorem n5113_0_0j3 : SpanFeatureComponent (atomOwner ⟨5113,by decide⟩) 128 (⟨134584469,209715200,by decide,by decide⟩ : ℚ) (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5113_0_0v (by simp) n5113_0_0t3
private theorem n5113_0_0j5 : SpanFeatureComponent (atomOwner ⟨5113,by decide⟩) 128 (⟨134584469,209715200,by decide,by decide⟩ : ℚ) (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5113_0_0v (by simp) n5113_0_0t5
private theorem n5113_0_0j6 : SpanFeatureComponent (atomOwner ⟨5113,by decide⟩) 128 (⟨134584469,209715200,by decide,by decide⟩ : ℚ) (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5113_0_0v (fun _ => activeSpan128) n5113_0_0t6
private theorem n5113_0_0j7 : SpanFeatureComponent (atomOwner ⟨5113,by decide⟩) 128 (⟨134584469,209715200,by decide,by decide⟩ : ℚ) (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5113_0_0v (by simp) n5113_0_0t7
private theorem n5113_0_0j8 : SpanFeatureComponent (atomOwner ⟨5113,by decide⟩) 128 (⟨134584469,209715200,by decide,by decide⟩ : ℚ) (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5113_0_0v (by simp) n5113_0_0t8
private theorem n5113_0_0j9 : SpanFeatureComponent (atomOwner ⟨5113,by decide⟩) 128 (⟨134584469,209715200,by decide,by decide⟩ : ℚ) (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5113_0_0v (by simp) n5113_0_0t9
private theorem n5113_0_0j4 : SpanFeatureComponent (atomOwner ⟨5113,by decide⟩) 128 (⟨134584469,209715200,by decide,by decide⟩ : ℚ) (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5113_valid endpointValue5114_valid endpointPass5113_4
private theorem n5113_0_0j10 : SpanFeatureComponent (atomOwner ⟨5113,by decide⟩) 128 (⟨134584469,209715200,by decide,by decide⟩ : ℚ) (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5113_valid endpointValue5114_valid endpointPass5113_10
theorem atomReplay5113 : Numerics.SpanFeatureBounds (atomOwner ⟨5113,by decide⟩) (atomSpan ⟨5113,by decide⟩) (atomLeft ⟨5113,by decide⟩) (atomRight ⟨5113,by decide⟩) := by
  have hs : atomSpan ⟨5113,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5113,by decide⟩ = (⟨134584469,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5113,by decide⟩ = (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5113_0_0j0
  · exact n5113_0_0j1
  · exact n5113_0_0j2
  · exact n5113_0_0j3
  · exact n5113_0_0j4
  · exact n5113_0_0j5
  · exact n5113_0_0j6
  · exact n5113_0_0j7
  · exact n5113_0_0j8
  · exact n5113_0_0j9
  · exact n5113_0_0j10
private theorem n5114_0_0j0 : SpanFeatureComponent (atomOwner ⟨5114,by decide⟩) 128 (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) (⟨454235851,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5114_0_0v (by simp) n5114_0_0t0
private theorem n5114_0_0j1 : SpanFeatureComponent (atomOwner ⟨5114,by decide⟩) 128 (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) (⟨454235851,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5114_0_0v (by simp) n5114_0_0t1
private theorem n5114_0_0j2 : SpanFeatureComponent (atomOwner ⟨5114,by decide⟩) 128 (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) (⟨454235851,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5114_0_0v (by simp) n5114_0_0t2
private theorem n5114_0_0j3 : SpanFeatureComponent (atomOwner ⟨5114,by decide⟩) 128 (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) (⟨454235851,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5114_0_0v (by simp) n5114_0_0t3
private theorem n5114_0_0j5 : SpanFeatureComponent (atomOwner ⟨5114,by decide⟩) 128 (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) (⟨454235851,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5114_0_0v (by simp) n5114_0_0t5
private theorem n5114_0_0j6 : SpanFeatureComponent (atomOwner ⟨5114,by decide⟩) 128 (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) (⟨454235851,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5114_0_0v (fun _ => activeSpan128) n5114_0_0t6
private theorem n5114_0_0j7 : SpanFeatureComponent (atomOwner ⟨5114,by decide⟩) 128 (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) (⟨454235851,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5114_0_0v (by simp) n5114_0_0t7
private theorem n5114_0_0j8 : SpanFeatureComponent (atomOwner ⟨5114,by decide⟩) 128 (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) (⟨454235851,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5114_0_0v (by simp) n5114_0_0t8
private theorem n5114_0_0j9 : SpanFeatureComponent (atomOwner ⟨5114,by decide⟩) 128 (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) (⟨454235851,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5114_0_0v (by simp) n5114_0_0t9
private theorem n5114_0_0j4 : SpanFeatureComponent (atomOwner ⟨5114,by decide⟩) 128 (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) (⟨454235851,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5114_valid endpointValue5115_valid endpointPass5114_4
private theorem n5114_0_0j10 : SpanFeatureComponent (atomOwner ⟨5114,by decide⟩) 128 (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) (⟨454235851,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5114_valid endpointValue5115_valid endpointPass5114_10
theorem atomReplay5114 : Numerics.SpanFeatureBounds (atomOwner ⟨5114,by decide⟩) (atomSpan ⟨5114,by decide⟩) (atomLeft ⟨5114,by decide⟩) (atomRight ⟨5114,by decide⟩) := by
  have hs : atomSpan ⟨5114,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5114,by decide⟩ = (⟨29070669653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5114,by decide⟩ = (⟨454235851,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5114_0_0j0
  · exact n5114_0_0j1
  · exact n5114_0_0j2
  · exact n5114_0_0j3
  · exact n5114_0_0j4
  · exact n5114_0_0j5
  · exact n5114_0_0j6
  · exact n5114_0_0j7
  · exact n5114_0_0j8
  · exact n5114_0_0j9
  · exact n5114_0_0j10
private theorem n5115_0_0j0 : SpanFeatureComponent (atomOwner ⟨5115,by decide⟩) 128 (⟨454235851,707788800,by decide,by decide⟩ : ℚ) (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5115_0_0v (by simp) n5115_0_0t0
private theorem n5115_0_0j1 : SpanFeatureComponent (atomOwner ⟨5115,by decide⟩) 128 (⟨454235851,707788800,by decide,by decide⟩ : ℚ) (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5115_0_0v (by simp) n5115_0_0t1
private theorem n5115_0_0j2 : SpanFeatureComponent (atomOwner ⟨5115,by decide⟩) 128 (⟨454235851,707788800,by decide,by decide⟩ : ℚ) (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5115_0_0v (by simp) n5115_0_0t2
private theorem n5115_0_0j3 : SpanFeatureComponent (atomOwner ⟨5115,by decide⟩) 128 (⟨454235851,707788800,by decide,by decide⟩ : ℚ) (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5115_0_0v (by simp) n5115_0_0t3
private theorem n5115_0_0j5 : SpanFeatureComponent (atomOwner ⟨5115,by decide⟩) 128 (⟨454235851,707788800,by decide,by decide⟩ : ℚ) (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5115_0_0v (by simp) n5115_0_0t5
private theorem n5115_0_0j6 : SpanFeatureComponent (atomOwner ⟨5115,by decide⟩) 128 (⟨454235851,707788800,by decide,by decide⟩ : ℚ) (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5115_0_0v (fun _ => activeSpan128) n5115_0_0t6
private theorem n5115_0_0j7 : SpanFeatureComponent (atomOwner ⟨5115,by decide⟩) 128 (⟨454235851,707788800,by decide,by decide⟩ : ℚ) (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5115_0_0v (by simp) n5115_0_0t7
private theorem n5115_0_0j8 : SpanFeatureComponent (atomOwner ⟨5115,by decide⟩) 128 (⟨454235851,707788800,by decide,by decide⟩ : ℚ) (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5115_0_0v (by simp) n5115_0_0t8
private theorem n5115_0_0j9 : SpanFeatureComponent (atomOwner ⟨5115,by decide⟩) 128 (⟨454235851,707788800,by decide,by decide⟩ : ℚ) (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5115_0_0v (by simp) n5115_0_0t9
private theorem n5115_0_0j4 : SpanFeatureComponent (atomOwner ⟨5115,by decide⟩) 128 (⟨454235851,707788800,by decide,by decide⟩ : ℚ) (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5115_valid endpointValue5116_valid endpointPass5115_4
private theorem n5115_0_0j10 : SpanFeatureComponent (atomOwner ⟨5115,by decide⟩) 128 (⟨454235851,707788800,by decide,by decide⟩ : ℚ) (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5115_valid endpointValue5116_valid endpointPass5115_10
theorem atomReplay5115 : Numerics.SpanFeatureBounds (atomOwner ⟨5115,by decide⟩) (atomSpan ⟨5115,by decide⟩) (atomLeft ⟨5115,by decide⟩) (atomRight ⟨5115,by decide⟩) := by
  have hs : atomSpan ⟨5115,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5115,by decide⟩ = (⟨454235851,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5115,by decide⟩ = (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5115_0_0j0
  · exact n5115_0_0j1
  · exact n5115_0_0j2
  · exact n5115_0_0j3
  · exact n5115_0_0j4
  · exact n5115_0_0j5
  · exact n5115_0_0j6
  · exact n5115_0_0j7
  · exact n5115_0_0j8
  · exact n5115_0_0j9
  · exact n5115_0_0j10
private theorem n5116_0_0j0 : SpanFeatureComponent (atomOwner ⟨5116,by decide⟩) 128 (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5116_0_0v (by simp) n5116_0_0t0
private theorem n5116_0_0j1 : SpanFeatureComponent (atomOwner ⟨5116,by decide⟩) 128 (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5116_0_0v (by simp) n5116_0_0t1
private theorem n5116_0_0j2 : SpanFeatureComponent (atomOwner ⟨5116,by decide⟩) 128 (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5116_0_0v (by simp) n5116_0_0t2
private theorem n5116_0_0j3 : SpanFeatureComponent (atomOwner ⟨5116,by decide⟩) 128 (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5116_0_0v (by simp) n5116_0_0t3
private theorem n5116_0_0j5 : SpanFeatureComponent (atomOwner ⟨5116,by decide⟩) 128 (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5116_0_0v (by simp) n5116_0_0t5
private theorem n5116_0_0j6 : SpanFeatureComponent (atomOwner ⟨5116,by decide⟩) 128 (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5116_0_0v (fun _ => activeSpan128) n5116_0_0t6
private theorem n5116_0_0j7 : SpanFeatureComponent (atomOwner ⟨5116,by decide⟩) 128 (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5116_0_0v (by simp) n5116_0_0t7
private theorem n5116_0_0j8 : SpanFeatureComponent (atomOwner ⟨5116,by decide⟩) 128 (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5116_0_0v (by simp) n5116_0_0t8
private theorem n5116_0_0j9 : SpanFeatureComponent (atomOwner ⟨5116,by decide⟩) 128 (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5116_0_0v (by simp) n5116_0_0t9
private theorem n5116_0_0j4 : SpanFeatureComponent (atomOwner ⟨5116,by decide⟩) 128 (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5116_valid endpointValue5117_valid endpointPass5116_4
private theorem n5116_0_0j10 : SpanFeatureComponent (atomOwner ⟨5116,by decide⟩) 128 (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5116_valid endpointValue5117_valid endpointPass5116_10
theorem atomReplay5116 : Numerics.SpanFeatureBounds (atomOwner ⟨5116,by decide⟩) (atomSpan ⟨5116,by decide⟩) (atomLeft ⟨5116,by decide⟩) (atomRight ⟨5116,by decide⟩) := by
  have hs : atomSpan ⟨5116,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5116,by decide⟩ = (⟨1076722953,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5116,by decide⟩ = (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5116_0_0j0
  · exact n5116_0_0j1
  · exact n5116_0_0j2
  · exact n5116_0_0j3
  · exact n5116_0_0j4
  · exact n5116_0_0j5
  · exact n5116_0_0j6
  · exact n5116_0_0j7
  · exact n5116_0_0j8
  · exact n5116_0_0j9
  · exact n5116_0_0j10
private theorem n5117_0_0j0 : SpanFeatureComponent (atomOwner ⟨5117,by decide⟩) 128 (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5117_0_0v (by simp) n5117_0_0t0
private theorem n5117_0_0j1 : SpanFeatureComponent (atomOwner ⟨5117,by decide⟩) 128 (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5117_0_0v (by simp) n5117_0_0t1
private theorem n5117_0_0j2 : SpanFeatureComponent (atomOwner ⟨5117,by decide⟩) 128 (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5117_0_0v (by simp) n5117_0_0t2
private theorem n5117_0_0j3 : SpanFeatureComponent (atomOwner ⟨5117,by decide⟩) 128 (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5117_0_0v (by simp) n5117_0_0t3
private theorem n5117_0_0j5 : SpanFeatureComponent (atomOwner ⟨5117,by decide⟩) 128 (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5117_0_0v (by simp) n5117_0_0t5
private theorem n5117_0_0j6 : SpanFeatureComponent (atomOwner ⟨5117,by decide⟩) 128 (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5117_0_0v (fun _ => activeSpan128) n5117_0_0t6
private theorem n5117_0_0j7 : SpanFeatureComponent (atomOwner ⟨5117,by decide⟩) 128 (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5117_0_0v (by simp) n5117_0_0t7
private theorem n5117_0_0j8 : SpanFeatureComponent (atomOwner ⟨5117,by decide⟩) 128 (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5117_0_0v (by simp) n5117_0_0t8
private theorem n5117_0_0j9 : SpanFeatureComponent (atomOwner ⟨5117,by decide⟩) 128 (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5117_0_0v (by simp) n5117_0_0t9
private theorem n5117_0_0j4 : SpanFeatureComponent (atomOwner ⟨5117,by decide⟩) 128 (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5117_valid endpointValue5118_valid endpointPass5117_4
private theorem n5117_0_0j10 : SpanFeatureComponent (atomOwner ⟨5117,by decide⟩) 128 (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5117_valid endpointValue5118_valid endpointPass5117_10
theorem atomReplay5117 : Numerics.SpanFeatureBounds (atomOwner ⟨5117,by decide⟩) (atomSpan ⟨5117,by decide⟩) (atomLeft ⟨5117,by decide⟩) (atomRight ⟨5117,by decide⟩) := by
  have hs : atomSpan ⟨5117,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5117,by decide⟩ = (⟨3633993181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5117,by decide⟩ = (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5117_0_0j0
  · exact n5117_0_0j1
  · exact n5117_0_0j2
  · exact n5117_0_0j3
  · exact n5117_0_0j4
  · exact n5117_0_0j5
  · exact n5117_0_0j6
  · exact n5117_0_0j7
  · exact n5117_0_0j8
  · exact n5117_0_0j9
  · exact n5117_0_0j10
private theorem n5118_0_0j0 : SpanFeatureComponent (atomOwner ⟨5118,by decide⟩) 128 (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) (⟨2103067,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5118_0_0v (by simp) n5118_0_0t0
private theorem n5118_0_0j1 : SpanFeatureComponent (atomOwner ⟨5118,by decide⟩) 128 (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) (⟨2103067,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5118_0_0v (by simp) n5118_0_0t1
private theorem n5118_0_0j2 : SpanFeatureComponent (atomOwner ⟨5118,by decide⟩) 128 (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) (⟨2103067,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5118_0_0v (by simp) n5118_0_0t2
private theorem n5118_0_0j3 : SpanFeatureComponent (atomOwner ⟨5118,by decide⟩) 128 (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) (⟨2103067,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5118_0_0v (by simp) n5118_0_0t3
private theorem n5118_0_0j5 : SpanFeatureComponent (atomOwner ⟨5118,by decide⟩) 128 (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) (⟨2103067,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5118_0_0v (by simp) n5118_0_0t5
private theorem n5118_0_0j6 : SpanFeatureComponent (atomOwner ⟨5118,by decide⟩) 128 (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) (⟨2103067,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5118_0_0v (fun _ => activeSpan128) n5118_0_0t6
private theorem n5118_0_0j7 : SpanFeatureComponent (atomOwner ⟨5118,by decide⟩) 128 (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) (⟨2103067,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5118_0_0v (by simp) n5118_0_0t7
private theorem n5118_0_0j8 : SpanFeatureComponent (atomOwner ⟨5118,by decide⟩) 128 (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) (⟨2103067,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5118_0_0v (by simp) n5118_0_0t8
private theorem n5118_0_0j9 : SpanFeatureComponent (atomOwner ⟨5118,by decide⟩) 128 (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) (⟨2103067,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5118_0_0v (by simp) n5118_0_0t9
private theorem n5118_0_0j4 : SpanFeatureComponent (atomOwner ⟨5118,by decide⟩) 128 (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) (⟨2103067,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5118_valid endpointValue5119_valid endpointPass5118_4
private theorem n5118_0_0j10 : SpanFeatureComponent (atomOwner ⟨5118,by decide⟩) 128 (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) (⟨2103067,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5118_valid endpointValue5119_valid endpointPass5118_10
theorem atomReplay5118 : Numerics.SpanFeatureBounds (atomOwner ⟨5118,by decide⟩) (atomSpan ⟨5118,by decide⟩) (atomLeft ⟨5118,by decide⟩) (atomRight ⟨5118,by decide⟩) := by
  have hs : atomSpan ⟨5118,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5118,by decide⟩ = (⟨29072371609,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5118,by decide⟩ = (⟨2103067,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5118_0_0j0
  · exact n5118_0_0j1
  · exact n5118_0_0j2
  · exact n5118_0_0j3
  · exact n5118_0_0j4
  · exact n5118_0_0j5
  · exact n5118_0_0j6
  · exact n5118_0_0j7
  · exact n5118_0_0j8
  · exact n5118_0_0j9
  · exact n5118_0_0j10
private theorem n5119_0_0j0 : SpanFeatureComponent (atomOwner ⟨5119,by decide⟩) 128 (⟨2103067,3276800,by decide,by decide⟩ : ℚ) (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5119_0_0v (by simp) n5119_0_0t0
private theorem n5119_0_0j1 : SpanFeatureComponent (atomOwner ⟨5119,by decide⟩) 128 (⟨2103067,3276800,by decide,by decide⟩ : ℚ) (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5119_0_0v (by simp) n5119_0_0t1
private theorem n5119_0_0j2 : SpanFeatureComponent (atomOwner ⟨5119,by decide⟩) 128 (⟨2103067,3276800,by decide,by decide⟩ : ℚ) (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5119_0_0v (by simp) n5119_0_0t2
private theorem n5119_0_0j3 : SpanFeatureComponent (atomOwner ⟨5119,by decide⟩) 128 (⟨2103067,3276800,by decide,by decide⟩ : ℚ) (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5119_0_0v (by simp) n5119_0_0t3
private theorem n5119_0_0j5 : SpanFeatureComponent (atomOwner ⟨5119,by decide⟩) 128 (⟨2103067,3276800,by decide,by decide⟩ : ℚ) (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5119_0_0v (by simp) n5119_0_0t5
private theorem n5119_0_0j6 : SpanFeatureComponent (atomOwner ⟨5119,by decide⟩) 128 (⟨2103067,3276800,by decide,by decide⟩ : ℚ) (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5119_0_0v (fun _ => activeSpan128) n5119_0_0t6
private theorem n5119_0_0j7 : SpanFeatureComponent (atomOwner ⟨5119,by decide⟩) 128 (⟨2103067,3276800,by decide,by decide⟩ : ℚ) (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5119_0_0v (by simp) n5119_0_0t7
private theorem n5119_0_0j8 : SpanFeatureComponent (atomOwner ⟨5119,by decide⟩) 128 (⟨2103067,3276800,by decide,by decide⟩ : ℚ) (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5119_0_0v (by simp) n5119_0_0t8
private theorem n5119_0_0j9 : SpanFeatureComponent (atomOwner ⟨5119,by decide⟩) 128 (⟨2103067,3276800,by decide,by decide⟩ : ℚ) (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5119_0_0v (by simp) n5119_0_0t9
private theorem n5119_0_0j4 : SpanFeatureComponent (atomOwner ⟨5119,by decide⟩) 128 (⟨2103067,3276800,by decide,by decide⟩ : ℚ) (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5119_valid endpointValue5120_valid endpointPass5119_4
private theorem n5119_0_0j10 : SpanFeatureComponent (atomOwner ⟨5119,by decide⟩) 128 (⟨2103067,3276800,by decide,by decide⟩ : ℚ) (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5119_valid endpointValue5120_valid endpointPass5119_10
theorem atomReplay5119 : Numerics.SpanFeatureBounds (atomOwner ⟨5119,by decide⟩) (atomSpan ⟨5119,by decide⟩) (atomLeft ⟨5119,by decide⟩) (atomRight ⟨5119,by decide⟩) := by
  have hs : atomSpan ⟨5119,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5119,by decide⟩ = (⟨2103067,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5119,by decide⟩ = (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5119_0_0j0
  · exact n5119_0_0j1
  · exact n5119_0_0j2
  · exact n5119_0_0j3
  · exact n5119_0_0j4
  · exact n5119_0_0j5
  · exact n5119_0_0j6
  · exact n5119_0_0j7
  · exact n5119_0_0j8
  · exact n5119_0_0j9
  · exact n5119_0_0j10

theorem replayPart159 : CoversIndices AtomReplayed 5088 5120 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5088 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5088
  · intro h
    exact atomReplay5089
  · intro h
    exact atomReplay5090
  · intro h
    exact atomReplay5091
  · intro h
    exact atomReplay5092
  · intro h
    exact atomReplay5093
  · intro h
    exact atomReplay5094
  · intro h
    exact atomReplay5095
  · intro h
    exact atomReplay5096
  · intro h
    exact atomReplay5097
  · intro h
    exact atomReplay5098
  · intro h
    exact atomReplay5099
  · intro h
    exact atomReplay5100
  · intro h
    exact atomReplay5101
  · intro h
    exact atomReplay5102
  · intro h
    exact atomReplay5103
  · intro h
    exact atomReplay5104
  · intro h
    exact atomReplay5105
  · intro h
    exact atomReplay5106
  · intro h
    exact atomReplay5107
  · intro h
    exact atomReplay5108
  · intro h
    exact atomReplay5109
  · intro h
    exact atomReplay5110
  · intro h
    exact atomReplay5111
  · intro h
    exact atomReplay5112
  · intro h
    exact atomReplay5113
  · intro h
    exact atomReplay5114
  · intro h
    exact atomReplay5115
  · intro h
    exact atomReplay5116
  · intro h
    exact atomReplay5117
  · intro h
    exact atomReplay5118
  · intro h
    exact atomReplay5119
end Frankl.CertificateFeature
