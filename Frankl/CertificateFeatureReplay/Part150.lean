import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part150
import Frankl.CertificateFeatureReplay.Part148
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4800_0_0j0 : SpanFeatureComponent (atomOwner ⟨4800,by decide⟩) 127 (⟨134097443,209715200,by decide,by decide⟩ : ℚ) (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4800_0_0v (by simp) n4800_0_0t0
private theorem n4800_0_0j1 : SpanFeatureComponent (atomOwner ⟨4800,by decide⟩) 127 (⟨134097443,209715200,by decide,by decide⟩ : ℚ) (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4800_0_0v (by simp) n4800_0_0t1
private theorem n4800_0_0j2 : SpanFeatureComponent (atomOwner ⟨4800,by decide⟩) 127 (⟨134097443,209715200,by decide,by decide⟩ : ℚ) (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4800_0_0v (by simp) n4800_0_0t2
private theorem n4800_0_0j3 : SpanFeatureComponent (atomOwner ⟨4800,by decide⟩) 127 (⟨134097443,209715200,by decide,by decide⟩ : ℚ) (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4800_0_0v (by simp) n4800_0_0t3
private theorem n4800_0_0j5 : SpanFeatureComponent (atomOwner ⟨4800,by decide⟩) 127 (⟨134097443,209715200,by decide,by decide⟩ : ℚ) (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4800_0_0v (by simp) n4800_0_0t5
private theorem n4800_0_0j6 : SpanFeatureComponent (atomOwner ⟨4800,by decide⟩) 127 (⟨134097443,209715200,by decide,by decide⟩ : ℚ) (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4800_0_0v (fun _ => activeSpan127) n4800_0_0t6
private theorem n4800_0_0j7 : SpanFeatureComponent (atomOwner ⟨4800,by decide⟩) 127 (⟨134097443,209715200,by decide,by decide⟩ : ℚ) (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4800_0_0v (by simp) n4800_0_0t7
private theorem n4800_0_0j8 : SpanFeatureComponent (atomOwner ⟨4800,by decide⟩) 127 (⟨134097443,209715200,by decide,by decide⟩ : ℚ) (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4800_0_0v (by simp) n4800_0_0t8
private theorem n4800_0_0j9 : SpanFeatureComponent (atomOwner ⟨4800,by decide⟩) 127 (⟨134097443,209715200,by decide,by decide⟩ : ℚ) (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4800_0_0v (by simp) n4800_0_0t9
private theorem n4800_0_0j4 : SpanFeatureComponent (atomOwner ⟨4800,by decide⟩) 127 (⟨134097443,209715200,by decide,by decide⟩ : ℚ) (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4800_valid endpointValue4801_valid endpointPass4800_4
private theorem n4800_0_0j10 : SpanFeatureComponent (atomOwner ⟨4800,by decide⟩) 127 (⟨134097443,209715200,by decide,by decide⟩ : ℚ) (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4800_valid endpointValue4801_valid endpointPass4800_10
theorem atomReplay4800 : Numerics.SpanFeatureBounds (atomOwner ⟨4800,by decide⟩) (atomSpan ⟨4800,by decide⟩) (atomLeft ⟨4800,by decide⟩) (atomRight ⟨4800,by decide⟩) := by
  have hs : atomSpan ⟨4800,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4800,by decide⟩ = (⟨134097443,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4800,by decide⟩ = (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4800_0_0j0
  · exact n4800_0_0j1
  · exact n4800_0_0j2
  · exact n4800_0_0j3
  · exact n4800_0_0j4
  · exact n4800_0_0j5
  · exact n4800_0_0j6
  · exact n4800_0_0j7
  · exact n4800_0_0j8
  · exact n4800_0_0j9
  · exact n4800_0_0j10
private theorem n4801_0_0j0 : SpanFeatureComponent (atomOwner ⟨4801,by decide⟩) 127 (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) (⟨883961,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4801_0_0v (by simp) n4801_0_0t0
private theorem n4801_0_0j1 : SpanFeatureComponent (atomOwner ⟨4801,by decide⟩) 127 (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) (⟨883961,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4801_0_0v (by simp) n4801_0_0t1
private theorem n4801_0_0j2 : SpanFeatureComponent (atomOwner ⟨4801,by decide⟩) 127 (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) (⟨883961,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4801_0_0v (by simp) n4801_0_0t2
private theorem n4801_0_0j3 : SpanFeatureComponent (atomOwner ⟨4801,by decide⟩) 127 (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) (⟨883961,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4801_0_0v (by simp) n4801_0_0t3
private theorem n4801_0_0j5 : SpanFeatureComponent (atomOwner ⟨4801,by decide⟩) 127 (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) (⟨883961,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4801_0_0v (by simp) n4801_0_0t5
private theorem n4801_0_0j6 : SpanFeatureComponent (atomOwner ⟨4801,by decide⟩) 127 (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) (⟨883961,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4801_0_0v (fun _ => activeSpan127) n4801_0_0t6
private theorem n4801_0_0j7 : SpanFeatureComponent (atomOwner ⟨4801,by decide⟩) 127 (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) (⟨883961,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4801_0_0v (by simp) n4801_0_0t7
private theorem n4801_0_0j8 : SpanFeatureComponent (atomOwner ⟨4801,by decide⟩) 127 (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) (⟨883961,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4801_0_0v (by simp) n4801_0_0t8
private theorem n4801_0_0j9 : SpanFeatureComponent (atomOwner ⟨4801,by decide⟩) 127 (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) (⟨883961,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4801_0_0v (by simp) n4801_0_0t9
private theorem n4801_0_0j4 : SpanFeatureComponent (atomOwner ⟨4801,by decide⟩) 127 (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) (⟨883961,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4801_valid endpointValue4802_valid endpointPass4801_4
private theorem n4801_0_0j10 : SpanFeatureComponent (atomOwner ⟨4801,by decide⟩) 127 (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) (⟨883961,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4801_valid endpointValue4802_valid endpointPass4801_10
theorem atomReplay4801 : Numerics.SpanFeatureBounds (atomOwner ⟨4801,by decide⟩) (atomSpan ⟨4801,by decide⟩) (atomLeft ⟨4801,by decide⟩) (atomRight ⟨4801,by decide⟩) := by
  have hs : atomSpan ⟨4801,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4801,by decide⟩ = (⟨28965341537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4801,by decide⟩ = (⟨883961,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4801_0_0j0
  · exact n4801_0_0j1
  · exact n4801_0_0j2
  · exact n4801_0_0j3
  · exact n4801_0_0j4
  · exact n4801_0_0j5
  · exact n4801_0_0j6
  · exact n4801_0_0j7
  · exact n4801_0_0j8
  · exact n4801_0_0j9
  · exact n4801_0_0j10
private theorem n4802_0_0j0 : SpanFeatureComponent (atomOwner ⟨4802,by decide⟩) 127 (⟨883961,1382400,by decide,by decide⟩ : ℚ) (⟨214562409,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4802_0_0v (by simp) n4802_0_0t0
private theorem n4802_0_0j1 : SpanFeatureComponent (atomOwner ⟨4802,by decide⟩) 127 (⟨883961,1382400,by decide,by decide⟩ : ℚ) (⟨214562409,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4802_0_0v (by simp) n4802_0_0t1
private theorem n4802_0_0j2 : SpanFeatureComponent (atomOwner ⟨4802,by decide⟩) 127 (⟨883961,1382400,by decide,by decide⟩ : ℚ) (⟨214562409,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4802_0_0v (by simp) n4802_0_0t2
private theorem n4802_0_0j3 : SpanFeatureComponent (atomOwner ⟨4802,by decide⟩) 127 (⟨883961,1382400,by decide,by decide⟩ : ℚ) (⟨214562409,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4802_0_0v (by simp) n4802_0_0t3
private theorem n4802_0_0j5 : SpanFeatureComponent (atomOwner ⟨4802,by decide⟩) 127 (⟨883961,1382400,by decide,by decide⟩ : ℚ) (⟨214562409,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4802_0_0v (by simp) n4802_0_0t5
private theorem n4802_0_0j6 : SpanFeatureComponent (atomOwner ⟨4802,by decide⟩) 127 (⟨883961,1382400,by decide,by decide⟩ : ℚ) (⟨214562409,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4802_0_0v (fun _ => activeSpan127) n4802_0_0t6
private theorem n4802_0_0j7 : SpanFeatureComponent (atomOwner ⟨4802,by decide⟩) 127 (⟨883961,1382400,by decide,by decide⟩ : ℚ) (⟨214562409,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4802_0_0v (by simp) n4802_0_0t7
private theorem n4802_0_0j8 : SpanFeatureComponent (atomOwner ⟨4802,by decide⟩) 127 (⟨883961,1382400,by decide,by decide⟩ : ℚ) (⟨214562409,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4802_0_0v (by simp) n4802_0_0t8
private theorem n4802_0_0j9 : SpanFeatureComponent (atomOwner ⟨4802,by decide⟩) 127 (⟨883961,1382400,by decide,by decide⟩ : ℚ) (⟨214562409,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4802_0_0v (by simp) n4802_0_0t9
private theorem n4802_0_0j4 : SpanFeatureComponent (atomOwner ⟨4802,by decide⟩) 127 (⟨883961,1382400,by decide,by decide⟩ : ℚ) (⟨214562409,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4802_valid endpointValue4803_valid endpointPass4802_4
private theorem n4802_0_0j10 : SpanFeatureComponent (atomOwner ⟨4802,by decide⟩) 127 (⟨883961,1382400,by decide,by decide⟩ : ℚ) (⟨214562409,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4802_valid endpointValue4803_valid endpointPass4802_10
theorem atomReplay4802 : Numerics.SpanFeatureBounds (atomOwner ⟨4802,by decide⟩) (atomSpan ⟨4802,by decide⟩) (atomLeft ⟨4802,by decide⟩) (atomRight ⟨4802,by decide⟩) := by
  have hs : atomSpan ⟨4802,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4802,by decide⟩ = (⟨883961,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4802,by decide⟩ = (⟨214562409,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4802_0_0j0
  · exact n4802_0_0j1
  · exact n4802_0_0j2
  · exact n4802_0_0j3
  · exact n4802_0_0j4
  · exact n4802_0_0j5
  · exact n4802_0_0j6
  · exact n4802_0_0j7
  · exact n4802_0_0j8
  · exact n4802_0_0j9
  · exact n4802_0_0j10
private theorem n4803_0_0j0 : SpanFeatureComponent (atomOwner ⟨4803,by decide⟩) 127 (⟨214562409,335544320,by decide,by decide⟩ : ℚ) (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4803_0_0v (by simp) n4803_0_0t0
private theorem n4803_0_0j1 : SpanFeatureComponent (atomOwner ⟨4803,by decide⟩) 127 (⟨214562409,335544320,by decide,by decide⟩ : ℚ) (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4803_0_0v (by simp) n4803_0_0t1
private theorem n4803_0_0j2 : SpanFeatureComponent (atomOwner ⟨4803,by decide⟩) 127 (⟨214562409,335544320,by decide,by decide⟩ : ℚ) (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4803_0_0v (by simp) n4803_0_0t2
private theorem n4803_0_0j3 : SpanFeatureComponent (atomOwner ⟨4803,by decide⟩) 127 (⟨214562409,335544320,by decide,by decide⟩ : ℚ) (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4803_0_0v (by simp) n4803_0_0t3
private theorem n4803_0_0j5 : SpanFeatureComponent (atomOwner ⟨4803,by decide⟩) 127 (⟨214562409,335544320,by decide,by decide⟩ : ℚ) (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4803_0_0v (by simp) n4803_0_0t5
private theorem n4803_0_0j6 : SpanFeatureComponent (atomOwner ⟨4803,by decide⟩) 127 (⟨214562409,335544320,by decide,by decide⟩ : ℚ) (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4803_0_0v (fun _ => activeSpan127) n4803_0_0t6
private theorem n4803_0_0j7 : SpanFeatureComponent (atomOwner ⟨4803,by decide⟩) 127 (⟨214562409,335544320,by decide,by decide⟩ : ℚ) (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4803_0_0v (by simp) n4803_0_0t7
private theorem n4803_0_0j8 : SpanFeatureComponent (atomOwner ⟨4803,by decide⟩) 127 (⟨214562409,335544320,by decide,by decide⟩ : ℚ) (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4803_0_0v (by simp) n4803_0_0t8
private theorem n4803_0_0j9 : SpanFeatureComponent (atomOwner ⟨4803,by decide⟩) 127 (⟨214562409,335544320,by decide,by decide⟩ : ℚ) (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4803_0_0v (by simp) n4803_0_0t9
private theorem n4803_0_0j4 : SpanFeatureComponent (atomOwner ⟨4803,by decide⟩) 127 (⟨214562409,335544320,by decide,by decide⟩ : ℚ) (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4803_valid endpointValue4804_valid endpointPass4803_4
private theorem n4803_0_0j10 : SpanFeatureComponent (atomOwner ⟨4803,by decide⟩) 127 (⟨214562409,335544320,by decide,by decide⟩ : ℚ) (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4803_valid endpointValue4804_valid endpointPass4803_10
theorem atomReplay4803 : Numerics.SpanFeatureBounds (atomOwner ⟨4803,by decide⟩) (atomSpan ⟨4803,by decide⟩) (atomLeft ⟨4803,by decide⟩) (atomRight ⟨4803,by decide⟩) := by
  have hs : atomSpan ⟨4803,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4803,by decide⟩ = (⟨214562409,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4803,by decide⟩ = (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4803_0_0j0
  · exact n4803_0_0j1
  · exact n4803_0_0j2
  · exact n4803_0_0j3
  · exact n4803_0_0j4
  · exact n4803_0_0j5
  · exact n4803_0_0j6
  · exact n4803_0_0j7
  · exact n4803_0_0j8
  · exact n4803_0_0j9
  · exact n4803_0_0j10
private theorem n4804_0_0j0 : SpanFeatureComponent (atomOwner ⟨4804,by decide⟩) 127 (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4804_0_0v (by simp) n4804_0_0t0
private theorem n4804_0_0j1 : SpanFeatureComponent (atomOwner ⟨4804,by decide⟩) 127 (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4804_0_0v (by simp) n4804_0_0t1
private theorem n4804_0_0j2 : SpanFeatureComponent (atomOwner ⟨4804,by decide⟩) 127 (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4804_0_0v (by simp) n4804_0_0t2
private theorem n4804_0_0j3 : SpanFeatureComponent (atomOwner ⟨4804,by decide⟩) 127 (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4804_0_0v (by simp) n4804_0_0t3
private theorem n4804_0_0j5 : SpanFeatureComponent (atomOwner ⟨4804,by decide⟩) 127 (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4804_0_0v (by simp) n4804_0_0t5
private theorem n4804_0_0j6 : SpanFeatureComponent (atomOwner ⟨4804,by decide⟩) 127 (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4804_0_0v (fun _ => activeSpan127) n4804_0_0t6
private theorem n4804_0_0j7 : SpanFeatureComponent (atomOwner ⟨4804,by decide⟩) 127 (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4804_0_0v (by simp) n4804_0_0t7
private theorem n4804_0_0j8 : SpanFeatureComponent (atomOwner ⟨4804,by decide⟩) 127 (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4804_0_0v (by simp) n4804_0_0t8
private theorem n4804_0_0j9 : SpanFeatureComponent (atomOwner ⟨4804,by decide⟩) 127 (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4804_0_0v (by simp) n4804_0_0t9
private theorem n4804_0_0j4 : SpanFeatureComponent (atomOwner ⟨4804,by decide⟩) 127 (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4804_valid endpointValue4805_valid endpointPass4804_4
private theorem n4804_0_0j10 : SpanFeatureComponent (atomOwner ⟨4804,by decide⟩) 127 (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4804_valid endpointValue4805_valid endpointPass4804_10
theorem atomReplay4804 : Numerics.SpanFeatureBounds (atomOwner ⟨4804,by decide⟩) (atomSpan ⟨4804,by decide⟩) (atomLeft ⟨4804,by decide⟩) (atomRight ⟨4804,by decide⟩) := by
  have hs : atomSpan ⟨4804,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4804,by decide⟩ = (⟨3620776879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4804,by decide⟩ = (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4804_0_0j0
  · exact n4804_0_0j1
  · exact n4804_0_0j2
  · exact n4804_0_0j3
  · exact n4804_0_0j4
  · exact n4804_0_0j5
  · exact n4804_0_0j6
  · exact n4804_0_0j7
  · exact n4804_0_0j8
  · exact n4804_0_0j9
  · exact n4804_0_0j10
private theorem n4805_0_0j0 : SpanFeatureComponent (atomOwner ⟨4805,by decide⟩) 127 (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) (⟨16763189,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4805_0_0v (by simp) n4805_0_0t0
private theorem n4805_0_0j1 : SpanFeatureComponent (atomOwner ⟨4805,by decide⟩) 127 (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) (⟨16763189,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4805_0_0v (by simp) n4805_0_0t1
private theorem n4805_0_0j2 : SpanFeatureComponent (atomOwner ⟨4805,by decide⟩) 127 (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) (⟨16763189,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4805_0_0v (by simp) n4805_0_0t2
private theorem n4805_0_0j3 : SpanFeatureComponent (atomOwner ⟨4805,by decide⟩) 127 (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) (⟨16763189,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4805_0_0v (by simp) n4805_0_0t3
private theorem n4805_0_0j5 : SpanFeatureComponent (atomOwner ⟨4805,by decide⟩) 127 (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) (⟨16763189,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4805_0_0v (by simp) n4805_0_0t5
private theorem n4805_0_0j6 : SpanFeatureComponent (atomOwner ⟨4805,by decide⟩) 127 (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) (⟨16763189,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4805_0_0v (fun _ => activeSpan127) n4805_0_0t6
private theorem n4805_0_0j7 : SpanFeatureComponent (atomOwner ⟨4805,by decide⟩) 127 (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) (⟨16763189,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4805_0_0v (by simp) n4805_0_0t7
private theorem n4805_0_0j8 : SpanFeatureComponent (atomOwner ⟨4805,by decide⟩) 127 (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) (⟨16763189,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4805_0_0v (by simp) n4805_0_0t8
private theorem n4805_0_0j9 : SpanFeatureComponent (atomOwner ⟨4805,by decide⟩) 127 (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) (⟨16763189,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4805_0_0v (by simp) n4805_0_0t9
private theorem n4805_0_0j4 : SpanFeatureComponent (atomOwner ⟨4805,by decide⟩) 127 (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) (⟨16763189,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4805_valid endpointValue4806_valid endpointPass4805_4
private theorem n4805_0_0j10 : SpanFeatureComponent (atomOwner ⟨4805,by decide⟩) 127 (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) (⟨16763189,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4805_valid endpointValue4806_valid endpointPass4805_10
theorem atomReplay4805 : Numerics.SpanFeatureBounds (atomOwner ⟨4805,by decide⟩) (atomSpan ⟨4805,by decide⟩) (atomLeft ⟨4805,by decide⟩) (atomRight ⟨4805,by decide⟩) := by
  have hs : atomSpan ⟨4805,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4805,by decide⟩ = (⟨28966503493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4805,by decide⟩ = (⟨16763189,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4805_0_0j0
  · exact n4805_0_0j1
  · exact n4805_0_0j2
  · exact n4805_0_0j3
  · exact n4805_0_0j4
  · exact n4805_0_0j5
  · exact n4805_0_0j6
  · exact n4805_0_0j7
  · exact n4805_0_0j8
  · exact n4805_0_0j9
  · exact n4805_0_0j10
private theorem n4806_0_0j0 : SpanFeatureComponent (atomOwner ⟨4806,by decide⟩) 127 (⟨16763189,26214400,by decide,by decide⟩ : ℚ) (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4806_0_0v (by simp) n4806_0_0t0
private theorem n4806_0_0j1 : SpanFeatureComponent (atomOwner ⟨4806,by decide⟩) 127 (⟨16763189,26214400,by decide,by decide⟩ : ℚ) (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4806_0_0v (by simp) n4806_0_0t1
private theorem n4806_0_0j2 : SpanFeatureComponent (atomOwner ⟨4806,by decide⟩) 127 (⟨16763189,26214400,by decide,by decide⟩ : ℚ) (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4806_0_0v (by simp) n4806_0_0t2
private theorem n4806_0_0j3 : SpanFeatureComponent (atomOwner ⟨4806,by decide⟩) 127 (⟨16763189,26214400,by decide,by decide⟩ : ℚ) (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4806_0_0v (by simp) n4806_0_0t3
private theorem n4806_0_0j5 : SpanFeatureComponent (atomOwner ⟨4806,by decide⟩) 127 (⟨16763189,26214400,by decide,by decide⟩ : ℚ) (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4806_0_0v (by simp) n4806_0_0t5
private theorem n4806_0_0j6 : SpanFeatureComponent (atomOwner ⟨4806,by decide⟩) 127 (⟨16763189,26214400,by decide,by decide⟩ : ℚ) (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4806_0_0v (fun _ => activeSpan127) n4806_0_0t6
private theorem n4806_0_0j7 : SpanFeatureComponent (atomOwner ⟨4806,by decide⟩) 127 (⟨16763189,26214400,by decide,by decide⟩ : ℚ) (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4806_0_0v (by simp) n4806_0_0t7
private theorem n4806_0_0j8 : SpanFeatureComponent (atomOwner ⟨4806,by decide⟩) 127 (⟨16763189,26214400,by decide,by decide⟩ : ℚ) (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4806_0_0v (by simp) n4806_0_0t8
private theorem n4806_0_0j9 : SpanFeatureComponent (atomOwner ⟨4806,by decide⟩) 127 (⟨16763189,26214400,by decide,by decide⟩ : ℚ) (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4806_0_0v (by simp) n4806_0_0t9
private theorem n4806_0_0j4 : SpanFeatureComponent (atomOwner ⟨4806,by decide⟩) 127 (⟨16763189,26214400,by decide,by decide⟩ : ℚ) (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4806_valid endpointValue4807_valid endpointPass4806_4
private theorem n4806_0_0j10 : SpanFeatureComponent (atomOwner ⟨4806,by decide⟩) 127 (⟨16763189,26214400,by decide,by decide⟩ : ℚ) (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4806_valid endpointValue4807_valid endpointPass4806_10
theorem atomReplay4806 : Numerics.SpanFeatureBounds (atomOwner ⟨4806,by decide⟩) (atomSpan ⟨4806,by decide⟩) (atomLeft ⟨4806,by decide⟩) (atomRight ⟨4806,by decide⟩) := by
  have hs : atomSpan ⟨4806,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4806,by decide⟩ = (⟨16763189,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4806,by decide⟩ = (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4806_0_0j0
  · exact n4806_0_0j1
  · exact n4806_0_0j2
  · exact n4806_0_0j3
  · exact n4806_0_0j4
  · exact n4806_0_0j5
  · exact n4806_0_0j6
  · exact n4806_0_0j7
  · exact n4806_0_0j8
  · exact n4806_0_0j9
  · exact n4806_0_0j10
private theorem n4807_0_0j0 : SpanFeatureComponent (atomOwner ⟨4807,by decide⟩) 127 (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4807_0_0v (by simp) n4807_0_0t0
private theorem n4807_0_0j1 : SpanFeatureComponent (atomOwner ⟨4807,by decide⟩) 127 (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4807_0_0v (by simp) n4807_0_0t1
private theorem n4807_0_0j2 : SpanFeatureComponent (atomOwner ⟨4807,by decide⟩) 127 (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4807_0_0v (by simp) n4807_0_0t2
private theorem n4807_0_0j3 : SpanFeatureComponent (atomOwner ⟨4807,by decide⟩) 127 (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4807_0_0v (by simp) n4807_0_0t3
private theorem n4807_0_0j5 : SpanFeatureComponent (atomOwner ⟨4807,by decide⟩) 127 (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4807_0_0v (by simp) n4807_0_0t5
private theorem n4807_0_0j6 : SpanFeatureComponent (atomOwner ⟨4807,by decide⟩) 127 (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4807_0_0v (fun _ => activeSpan127) n4807_0_0t6
private theorem n4807_0_0j7 : SpanFeatureComponent (atomOwner ⟨4807,by decide⟩) 127 (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4807_0_0v (by simp) n4807_0_0t7
private theorem n4807_0_0j8 : SpanFeatureComponent (atomOwner ⟨4807,by decide⟩) 127 (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4807_0_0v (by simp) n4807_0_0t8
private theorem n4807_0_0j9 : SpanFeatureComponent (atomOwner ⟨4807,by decide⟩) 127 (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4807_0_0v (by simp) n4807_0_0t9
private theorem n4807_0_0j4 : SpanFeatureComponent (atomOwner ⟨4807,by decide⟩) 127 (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4807_valid endpointValue4808_valid endpointPass4807_4
private theorem n4807_0_0j10 : SpanFeatureComponent (atomOwner ⟨4807,by decide⟩) 127 (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4807_valid endpointValue4808_valid endpointPass4807_10
theorem atomReplay4807 : Numerics.SpanFeatureBounds (atomOwner ⟨4807,by decide⟩) (atomSpan ⟨4807,by decide⟩) (atomLeft ⟨4807,by decide⟩) (atomRight ⟨4807,by decide⟩) := by
  have hs : atomSpan ⟨4807,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4807,by decide⟩ = (⟨28967076323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4807,by decide⟩ = (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4807_0_0j0
  · exact n4807_0_0j1
  · exact n4807_0_0j2
  · exact n4807_0_0j3
  · exact n4807_0_0j4
  · exact n4807_0_0j5
  · exact n4807_0_0j6
  · exact n4807_0_0j7
  · exact n4807_0_0j8
  · exact n4807_0_0j9
  · exact n4807_0_0j10
private theorem n4808_0_0j0 : SpanFeatureComponent (atomOwner ⟨4808,by decide⟩) 127 (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4808_0_0v (by simp) n4808_0_0t0
private theorem n4808_0_0j1 : SpanFeatureComponent (atomOwner ⟨4808,by decide⟩) 127 (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4808_0_0v (by simp) n4808_0_0t1
private theorem n4808_0_0j2 : SpanFeatureComponent (atomOwner ⟨4808,by decide⟩) 127 (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4808_0_0v (by simp) n4808_0_0t2
private theorem n4808_0_0j3 : SpanFeatureComponent (atomOwner ⟨4808,by decide⟩) 127 (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4808_0_0v (by simp) n4808_0_0t3
private theorem n4808_0_0j5 : SpanFeatureComponent (atomOwner ⟨4808,by decide⟩) 127 (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4808_0_0v (by simp) n4808_0_0t5
private theorem n4808_0_0j6 : SpanFeatureComponent (atomOwner ⟨4808,by decide⟩) 127 (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4808_0_0v (fun _ => activeSpan127) n4808_0_0t6
private theorem n4808_0_0j7 : SpanFeatureComponent (atomOwner ⟨4808,by decide⟩) 127 (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4808_0_0v (by simp) n4808_0_0t7
private theorem n4808_0_0j8 : SpanFeatureComponent (atomOwner ⟨4808,by decide⟩) 127 (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4808_0_0v (by simp) n4808_0_0t8
private theorem n4808_0_0j9 : SpanFeatureComponent (atomOwner ⟨4808,by decide⟩) 127 (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4808_0_0v (by simp) n4808_0_0t9
private theorem n4808_0_0j4 : SpanFeatureComponent (atomOwner ⟨4808,by decide⟩) 127 (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4808_valid endpointValue4809_valid endpointPass4808_4
private theorem n4808_0_0j10 : SpanFeatureComponent (atomOwner ⟨4808,by decide⟩) 127 (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4808_valid endpointValue4809_valid endpointPass4808_10
theorem atomReplay4808 : Numerics.SpanFeatureBounds (atomOwner ⟨4808,by decide⟩) (atomSpan ⟨4808,by decide⟩) (atomLeft ⟨4808,by decide⟩) (atomRight ⟨4808,by decide⟩) := by
  have hs : atomSpan ⟨4808,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4808,by decide⟩ = (⟨724184017,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4808,by decide⟩ = (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4808_0_0j0
  · exact n4808_0_0j1
  · exact n4808_0_0j2
  · exact n4808_0_0j3
  · exact n4808_0_0j4
  · exact n4808_0_0j5
  · exact n4808_0_0j6
  · exact n4808_0_0j7
  · exact n4808_0_0j8
  · exact n4808_0_0j9
  · exact n4808_0_0j10
private theorem n4809_0_0j0 : SpanFeatureComponent (atomOwner ⟨4809,by decide⟩) 127 (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) (⟨56577979,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4809_0_0v (by simp) n4809_0_0t0
private theorem n4809_0_0j1 : SpanFeatureComponent (atomOwner ⟨4809,by decide⟩) 127 (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) (⟨56577979,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4809_0_0v (by simp) n4809_0_0t1
private theorem n4809_0_0j2 : SpanFeatureComponent (atomOwner ⟨4809,by decide⟩) 127 (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) (⟨56577979,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4809_0_0v (by simp) n4809_0_0t2
private theorem n4809_0_0j3 : SpanFeatureComponent (atomOwner ⟨4809,by decide⟩) 127 (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) (⟨56577979,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4809_0_0v (by simp) n4809_0_0t3
private theorem n4809_0_0j5 : SpanFeatureComponent (atomOwner ⟨4809,by decide⟩) 127 (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) (⟨56577979,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4809_0_0v (by simp) n4809_0_0t5
private theorem n4809_0_0j6 : SpanFeatureComponent (atomOwner ⟨4809,by decide⟩) 127 (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) (⟨56577979,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4809_0_0v (fun _ => activeSpan127) n4809_0_0t6
private theorem n4809_0_0j7 : SpanFeatureComponent (atomOwner ⟨4809,by decide⟩) 127 (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) (⟨56577979,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4809_0_0v (by simp) n4809_0_0t7
private theorem n4809_0_0j8 : SpanFeatureComponent (atomOwner ⟨4809,by decide⟩) 127 (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) (⟨56577979,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4809_0_0v (by simp) n4809_0_0t8
private theorem n4809_0_0j9 : SpanFeatureComponent (atomOwner ⟨4809,by decide⟩) 127 (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) (⟨56577979,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4809_0_0v (by simp) n4809_0_0t9
private theorem n4809_0_0j4 : SpanFeatureComponent (atomOwner ⟨4809,by decide⟩) 127 (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) (⟨56577979,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4809_valid endpointValue4810_valid endpointPass4809_4
private theorem n4809_0_0j10 : SpanFeatureComponent (atomOwner ⟨4809,by decide⟩) 127 (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) (⟨56577979,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4809_valid endpointValue4810_valid endpointPass4809_10
theorem atomReplay4809 : Numerics.SpanFeatureBounds (atomOwner ⟨4809,by decide⟩) (atomSpan ⟨4809,by decide⟩) (atomLeft ⟨4809,by decide⟩) (atomRight ⟨4809,by decide⟩) := by
  have hs : atomSpan ⟨4809,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4809,by decide⟩ = (⟨1072875691,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4809,by decide⟩ = (⟨56577979,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4809_0_0j0
  · exact n4809_0_0j1
  · exact n4809_0_0j2
  · exact n4809_0_0j3
  · exact n4809_0_0j4
  · exact n4809_0_0j5
  · exact n4809_0_0j6
  · exact n4809_0_0j7
  · exact n4809_0_0j8
  · exact n4809_0_0j9
  · exact n4809_0_0j10
private theorem n4810_0_0j0 : SpanFeatureComponent (atomOwner ⟨4810,by decide⟩) 127 (⟨56577979,88473600,by decide,by decide⟩ : ℚ) (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4810_0_0v (by simp) n4810_0_0t0
private theorem n4810_0_0j1 : SpanFeatureComponent (atomOwner ⟨4810,by decide⟩) 127 (⟨56577979,88473600,by decide,by decide⟩ : ℚ) (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4810_0_0v (by simp) n4810_0_0t1
private theorem n4810_0_0j2 : SpanFeatureComponent (atomOwner ⟨4810,by decide⟩) 127 (⟨56577979,88473600,by decide,by decide⟩ : ℚ) (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4810_0_0v (by simp) n4810_0_0t2
private theorem n4810_0_0j3 : SpanFeatureComponent (atomOwner ⟨4810,by decide⟩) 127 (⟨56577979,88473600,by decide,by decide⟩ : ℚ) (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4810_0_0v (by simp) n4810_0_0t3
private theorem n4810_0_0j5 : SpanFeatureComponent (atomOwner ⟨4810,by decide⟩) 127 (⟨56577979,88473600,by decide,by decide⟩ : ℚ) (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4810_0_0v (by simp) n4810_0_0t5
private theorem n4810_0_0j6 : SpanFeatureComponent (atomOwner ⟨4810,by decide⟩) 127 (⟨56577979,88473600,by decide,by decide⟩ : ℚ) (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4810_0_0v (fun _ => activeSpan127) n4810_0_0t6
private theorem n4810_0_0j7 : SpanFeatureComponent (atomOwner ⟨4810,by decide⟩) 127 (⟨56577979,88473600,by decide,by decide⟩ : ℚ) (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4810_0_0v (by simp) n4810_0_0t7
private theorem n4810_0_0j8 : SpanFeatureComponent (atomOwner ⟨4810,by decide⟩) 127 (⟨56577979,88473600,by decide,by decide⟩ : ℚ) (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4810_0_0v (by simp) n4810_0_0t8
private theorem n4810_0_0j9 : SpanFeatureComponent (atomOwner ⟨4810,by decide⟩) 127 (⟨56577979,88473600,by decide,by decide⟩ : ℚ) (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4810_0_0v (by simp) n4810_0_0t9
private theorem n4810_0_0j4 : SpanFeatureComponent (atomOwner ⟨4810,by decide⟩) 127 (⟨56577979,88473600,by decide,by decide⟩ : ℚ) (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4810_valid endpointValue4811_valid endpointPass4810_4
private theorem n4810_0_0j10 : SpanFeatureComponent (atomOwner ⟨4810,by decide⟩) 127 (⟨56577979,88473600,by decide,by decide⟩ : ℚ) (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4810_valid endpointValue4811_valid endpointPass4810_10
theorem atomReplay4810 : Numerics.SpanFeatureBounds (atomOwner ⟨4810,by decide⟩) (atomSpan ⟨4810,by decide⟩) (atomLeft ⟨4810,by decide⟩) (atomRight ⟨4810,by decide⟩) := by
  have hs : atomSpan ⟨4810,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4810,by decide⟩ = (⟨56577979,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4810,by decide⟩ = (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4810_0_0j0
  · exact n4810_0_0j1
  · exact n4810_0_0j2
  · exact n4810_0_0j3
  · exact n4810_0_0j4
  · exact n4810_0_0j5
  · exact n4810_0_0j6
  · exact n4810_0_0j7
  · exact n4810_0_0j8
  · exact n4810_0_0j9
  · exact n4810_0_0j10
private theorem n4811_0_0j0 : SpanFeatureComponent (atomOwner ⟨4811,by decide⟩) 127 (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) (⟨134113353,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4811_0_0v (by simp) n4811_0_0t0
private theorem n4811_0_0j1 : SpanFeatureComponent (atomOwner ⟨4811,by decide⟩) 127 (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) (⟨134113353,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4811_0_0v (by simp) n4811_0_0t1
private theorem n4811_0_0j2 : SpanFeatureComponent (atomOwner ⟨4811,by decide⟩) 127 (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) (⟨134113353,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4811_0_0v (by simp) n4811_0_0t2
private theorem n4811_0_0j3 : SpanFeatureComponent (atomOwner ⟨4811,by decide⟩) 127 (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) (⟨134113353,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4811_0_0v (by simp) n4811_0_0t3
private theorem n4811_0_0j5 : SpanFeatureComponent (atomOwner ⟨4811,by decide⟩) 127 (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) (⟨134113353,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4811_0_0v (by simp) n4811_0_0t5
private theorem n4811_0_0j6 : SpanFeatureComponent (atomOwner ⟨4811,by decide⟩) 127 (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) (⟨134113353,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4811_0_0v (fun _ => activeSpan127) n4811_0_0t6
private theorem n4811_0_0j7 : SpanFeatureComponent (atomOwner ⟨4811,by decide⟩) 127 (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) (⟨134113353,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4811_0_0v (by simp) n4811_0_0t7
private theorem n4811_0_0j8 : SpanFeatureComponent (atomOwner ⟨4811,by decide⟩) 127 (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) (⟨134113353,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4811_0_0v (by simp) n4811_0_0t8
private theorem n4811_0_0j9 : SpanFeatureComponent (atomOwner ⟨4811,by decide⟩) 127 (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) (⟨134113353,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4811_0_0v (by simp) n4811_0_0t9
private theorem n4811_0_0j4 : SpanFeatureComponent (atomOwner ⟨4811,by decide⟩) 127 (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) (⟨134113353,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4811_valid endpointValue4812_valid endpointPass4811_4
private theorem n4811_0_0j10 : SpanFeatureComponent (atomOwner ⟨4811,by decide⟩) 127 (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) (⟨134113353,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4811_valid endpointValue4812_valid endpointPass4811_10
theorem atomReplay4811 : Numerics.SpanFeatureBounds (atomOwner ⟨4811,by decide⟩) (atomSpan ⟨4811,by decide⟩) (atomLeft ⟨4811,by decide⟩) (atomRight ⟨4811,by decide⟩) := by
  have hs : atomSpan ⟨4811,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4811,by decide⟩ = (⟨28968205447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4811,by decide⟩ = (⟨134113353,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4811_0_0j0
  · exact n4811_0_0j1
  · exact n4811_0_0j2
  · exact n4811_0_0j3
  · exact n4811_0_0j4
  · exact n4811_0_0j5
  · exact n4811_0_0j6
  · exact n4811_0_0j7
  · exact n4811_0_0j8
  · exact n4811_0_0j9
  · exact n4811_0_0j10
private theorem n4812_0_0j0 : SpanFeatureComponent (atomOwner ⟨4812,by decide⟩) 127 (⟨134113353,209715200,by decide,by decide⟩ : ℚ) (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4812_0_0v (by simp) n4812_0_0t0
private theorem n4812_0_0j1 : SpanFeatureComponent (atomOwner ⟨4812,by decide⟩) 127 (⟨134113353,209715200,by decide,by decide⟩ : ℚ) (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4812_0_0v (by simp) n4812_0_0t1
private theorem n4812_0_0j2 : SpanFeatureComponent (atomOwner ⟨4812,by decide⟩) 127 (⟨134113353,209715200,by decide,by decide⟩ : ℚ) (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4812_0_0v (by simp) n4812_0_0t2
private theorem n4812_0_0j3 : SpanFeatureComponent (atomOwner ⟨4812,by decide⟩) 127 (⟨134113353,209715200,by decide,by decide⟩ : ℚ) (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4812_0_0v (by simp) n4812_0_0t3
private theorem n4812_0_0j5 : SpanFeatureComponent (atomOwner ⟨4812,by decide⟩) 127 (⟨134113353,209715200,by decide,by decide⟩ : ℚ) (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4812_0_0v (by simp) n4812_0_0t5
private theorem n4812_0_0j6 : SpanFeatureComponent (atomOwner ⟨4812,by decide⟩) 127 (⟨134113353,209715200,by decide,by decide⟩ : ℚ) (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4812_0_0v (fun _ => activeSpan127) n4812_0_0t6
private theorem n4812_0_0j7 : SpanFeatureComponent (atomOwner ⟨4812,by decide⟩) 127 (⟨134113353,209715200,by decide,by decide⟩ : ℚ) (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4812_0_0v (by simp) n4812_0_0t7
private theorem n4812_0_0j8 : SpanFeatureComponent (atomOwner ⟨4812,by decide⟩) 127 (⟨134113353,209715200,by decide,by decide⟩ : ℚ) (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4812_0_0v (by simp) n4812_0_0t8
private theorem n4812_0_0j9 : SpanFeatureComponent (atomOwner ⟨4812,by decide⟩) 127 (⟨134113353,209715200,by decide,by decide⟩ : ℚ) (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4812_0_0v (by simp) n4812_0_0t9
private theorem n4812_0_0j4 : SpanFeatureComponent (atomOwner ⟨4812,by decide⟩) 127 (⟨134113353,209715200,by decide,by decide⟩ : ℚ) (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4812_valid endpointValue4813_valid endpointPass4812_4
private theorem n4812_0_0j10 : SpanFeatureComponent (atomOwner ⟨4812,by decide⟩) 127 (⟨134113353,209715200,by decide,by decide⟩ : ℚ) (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4812_valid endpointValue4813_valid endpointPass4812_10
theorem atomReplay4812 : Numerics.SpanFeatureBounds (atomOwner ⟨4812,by decide⟩) (atomSpan ⟨4812,by decide⟩) (atomLeft ⟨4812,by decide⟩) (atomRight ⟨4812,by decide⟩) := by
  have hs : atomSpan ⟨4812,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4812,by decide⟩ = (⟨134113353,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4812,by decide⟩ = (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4812_0_0j0
  · exact n4812_0_0j1
  · exact n4812_0_0j2
  · exact n4812_0_0j3
  · exact n4812_0_0j4
  · exact n4812_0_0j5
  · exact n4812_0_0j6
  · exact n4812_0_0j7
  · exact n4812_0_0j8
  · exact n4812_0_0j9
  · exact n4812_0_0j10
private theorem n4813_0_0j0 : SpanFeatureComponent (atomOwner ⟨4813,by decide⟩) 127 (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) (⟨452641213,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4813_0_0v (by simp) n4813_0_0t0
private theorem n4813_0_0j1 : SpanFeatureComponent (atomOwner ⟨4813,by decide⟩) 127 (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) (⟨452641213,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4813_0_0v (by simp) n4813_0_0t1
private theorem n4813_0_0j2 : SpanFeatureComponent (atomOwner ⟨4813,by decide⟩) 127 (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) (⟨452641213,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4813_0_0v (by simp) n4813_0_0t2
private theorem n4813_0_0j3 : SpanFeatureComponent (atomOwner ⟨4813,by decide⟩) 127 (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) (⟨452641213,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4813_0_0v (by simp) n4813_0_0t3
private theorem n4813_0_0j5 : SpanFeatureComponent (atomOwner ⟨4813,by decide⟩) 127 (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) (⟨452641213,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4813_0_0v (by simp) n4813_0_0t5
private theorem n4813_0_0j6 : SpanFeatureComponent (atomOwner ⟨4813,by decide⟩) 127 (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) (⟨452641213,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4813_0_0v (fun _ => activeSpan127) n4813_0_0t6
private theorem n4813_0_0j7 : SpanFeatureComponent (atomOwner ⟨4813,by decide⟩) 127 (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) (⟨452641213,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4813_0_0v (by simp) n4813_0_0t7
private theorem n4813_0_0j8 : SpanFeatureComponent (atomOwner ⟨4813,by decide⟩) 127 (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) (⟨452641213,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4813_0_0v (by simp) n4813_0_0t8
private theorem n4813_0_0j9 : SpanFeatureComponent (atomOwner ⟨4813,by decide⟩) 127 (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) (⟨452641213,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4813_0_0v (by simp) n4813_0_0t9
private theorem n4813_0_0j4 : SpanFeatureComponent (atomOwner ⟨4813,by decide⟩) 127 (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) (⟨452641213,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4813_valid endpointValue4814_valid endpointPass4813_4
private theorem n4813_0_0j10 : SpanFeatureComponent (atomOwner ⟨4813,by decide⟩) 127 (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) (⟨452641213,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4813_valid endpointValue4814_valid endpointPass4813_10
theorem atomReplay4813 : Numerics.SpanFeatureBounds (atomOwner ⟨4813,by decide⟩) (atomSpan ⟨4813,by decide⟩) (atomLeft ⟨4813,by decide⟩) (atomRight ⟨4813,by decide⟩) := by
  have hs : atomSpan ⟨4813,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4813,by decide⟩ = (⟨5793752329,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4813,by decide⟩ = (⟨452641213,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4813_0_0j0
  · exact n4813_0_0j1
  · exact n4813_0_0j2
  · exact n4813_0_0j3
  · exact n4813_0_0j4
  · exact n4813_0_0j5
  · exact n4813_0_0j6
  · exact n4813_0_0j7
  · exact n4813_0_0j8
  · exact n4813_0_0j9
  · exact n4813_0_0j10
private theorem n4814_0_0j0 : SpanFeatureComponent (atomOwner ⟨4814,by decide⟩) 127 (⟨452641213,707788800,by decide,by decide⟩ : ℚ) (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4814_0_0v (by simp) n4814_0_0t0
private theorem n4814_0_0j1 : SpanFeatureComponent (atomOwner ⟨4814,by decide⟩) 127 (⟨452641213,707788800,by decide,by decide⟩ : ℚ) (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4814_0_0v (by simp) n4814_0_0t1
private theorem n4814_0_0j2 : SpanFeatureComponent (atomOwner ⟨4814,by decide⟩) 127 (⟨452641213,707788800,by decide,by decide⟩ : ℚ) (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4814_0_0v (by simp) n4814_0_0t2
private theorem n4814_0_0j3 : SpanFeatureComponent (atomOwner ⟨4814,by decide⟩) 127 (⟨452641213,707788800,by decide,by decide⟩ : ℚ) (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4814_0_0v (by simp) n4814_0_0t3
private theorem n4814_0_0j5 : SpanFeatureComponent (atomOwner ⟨4814,by decide⟩) 127 (⟨452641213,707788800,by decide,by decide⟩ : ℚ) (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4814_0_0v (by simp) n4814_0_0t5
private theorem n4814_0_0j6 : SpanFeatureComponent (atomOwner ⟨4814,by decide⟩) 127 (⟨452641213,707788800,by decide,by decide⟩ : ℚ) (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4814_0_0v (fun _ => activeSpan127) n4814_0_0t6
private theorem n4814_0_0j7 : SpanFeatureComponent (atomOwner ⟨4814,by decide⟩) 127 (⟨452641213,707788800,by decide,by decide⟩ : ℚ) (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4814_0_0v (by simp) n4814_0_0t7
private theorem n4814_0_0j8 : SpanFeatureComponent (atomOwner ⟨4814,by decide⟩) 127 (⟨452641213,707788800,by decide,by decide⟩ : ℚ) (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4814_0_0v (by simp) n4814_0_0t8
private theorem n4814_0_0j9 : SpanFeatureComponent (atomOwner ⟨4814,by decide⟩) 127 (⟨452641213,707788800,by decide,by decide⟩ : ℚ) (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4814_0_0v (by simp) n4814_0_0t9
private theorem n4814_0_0j4 : SpanFeatureComponent (atomOwner ⟨4814,by decide⟩) 127 (⟨452641213,707788800,by decide,by decide⟩ : ℚ) (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4814_valid endpointValue4815_valid endpointPass4814_4
private theorem n4814_0_0j10 : SpanFeatureComponent (atomOwner ⟨4814,by decide⟩) 127 (⟨452641213,707788800,by decide,by decide⟩ : ℚ) (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4814_valid endpointValue4815_valid endpointPass4814_10
theorem atomReplay4814 : Numerics.SpanFeatureBounds (atomOwner ⟨4814,by decide⟩) (atomSpan ⟨4814,by decide⟩) (atomLeft ⟨4814,by decide⟩) (atomRight ⟨4814,by decide⟩) := by
  have hs : atomSpan ⟨4814,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4814,by decide⟩ = (⟨452641213,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4814,by decide⟩ = (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4814_0_0j0
  · exact n4814_0_0j1
  · exact n4814_0_0j2
  · exact n4814_0_0j3
  · exact n4814_0_0j4
  · exact n4814_0_0j5
  · exact n4814_0_0j6
  · exact n4814_0_0j7
  · exact n4814_0_0j8
  · exact n4814_0_0j9
  · exact n4814_0_0j10
private theorem n4815_0_0j0 : SpanFeatureComponent (atomOwner ⟨4815,by decide⟩) 127 (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4815_0_0v (by simp) n4815_0_0t0
private theorem n4815_0_0j1 : SpanFeatureComponent (atomOwner ⟨4815,by decide⟩) 127 (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4815_0_0v (by simp) n4815_0_0t1
private theorem n4815_0_0j2 : SpanFeatureComponent (atomOwner ⟨4815,by decide⟩) 127 (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4815_0_0v (by simp) n4815_0_0t2
private theorem n4815_0_0j3 : SpanFeatureComponent (atomOwner ⟨4815,by decide⟩) 127 (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4815_0_0v (by simp) n4815_0_0t3
private theorem n4815_0_0j5 : SpanFeatureComponent (atomOwner ⟨4815,by decide⟩) 127 (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4815_0_0v (by simp) n4815_0_0t5
private theorem n4815_0_0j6 : SpanFeatureComponent (atomOwner ⟨4815,by decide⟩) 127 (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4815_0_0v (fun _ => activeSpan127) n4815_0_0t6
private theorem n4815_0_0j7 : SpanFeatureComponent (atomOwner ⟨4815,by decide⟩) 127 (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4815_0_0v (by simp) n4815_0_0t7
private theorem n4815_0_0j8 : SpanFeatureComponent (atomOwner ⟨4815,by decide⟩) 127 (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4815_0_0v (by simp) n4815_0_0t8
private theorem n4815_0_0j9 : SpanFeatureComponent (atomOwner ⟨4815,by decide⟩) 127 (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4815_0_0v (by simp) n4815_0_0t9
private theorem n4815_0_0j4 : SpanFeatureComponent (atomOwner ⟨4815,by decide⟩) 127 (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4815_valid endpointValue4816_valid endpointPass4815_4
private theorem n4815_0_0j10 : SpanFeatureComponent (atomOwner ⟨4815,by decide⟩) 127 (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4815_valid endpointValue4816_valid endpointPass4815_10
theorem atomReplay4815 : Numerics.SpanFeatureBounds (atomOwner ⟨4815,by decide⟩) (atomSpan ⟨4815,by decide⟩) (atomLeft ⟨4815,by decide⟩) (atomRight ⟨4815,by decide⟩) := by
  have hs : atomSpan ⟨4815,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4815,by decide⟩ = (⟨1072937489,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4815,by decide⟩ = (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4815_0_0j0
  · exact n4815_0_0j1
  · exact n4815_0_0j2
  · exact n4815_0_0j3
  · exact n4815_0_0j4
  · exact n4815_0_0j5
  · exact n4815_0_0j6
  · exact n4815_0_0j7
  · exact n4815_0_0j8
  · exact n4815_0_0j9
  · exact n4815_0_0j10
private theorem n4816_0_0j0 : SpanFeatureComponent (atomOwner ⟨4816,by decide⟩) 127 (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4816_0_0v (by simp) n4816_0_0t0
private theorem n4816_0_0j1 : SpanFeatureComponent (atomOwner ⟨4816,by decide⟩) 127 (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4816_0_0v (by simp) n4816_0_0t1
private theorem n4816_0_0j2 : SpanFeatureComponent (atomOwner ⟨4816,by decide⟩) 127 (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4816_0_0v (by simp) n4816_0_0t2
private theorem n4816_0_0j3 : SpanFeatureComponent (atomOwner ⟨4816,by decide⟩) 127 (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4816_0_0v (by simp) n4816_0_0t3
private theorem n4816_0_0j5 : SpanFeatureComponent (atomOwner ⟨4816,by decide⟩) 127 (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4816_0_0v (by simp) n4816_0_0t5
private theorem n4816_0_0j6 : SpanFeatureComponent (atomOwner ⟨4816,by decide⟩) 127 (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4816_0_0v (fun _ => activeSpan127) n4816_0_0t6
private theorem n4816_0_0j7 : SpanFeatureComponent (atomOwner ⟨4816,by decide⟩) 127 (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4816_0_0v (by simp) n4816_0_0t7
private theorem n4816_0_0j8 : SpanFeatureComponent (atomOwner ⟨4816,by decide⟩) 127 (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4816_0_0v (by simp) n4816_0_0t8
private theorem n4816_0_0j9 : SpanFeatureComponent (atomOwner ⟨4816,by decide⟩) 127 (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4816_0_0v (by simp) n4816_0_0t9
private theorem n4816_0_0j4 : SpanFeatureComponent (atomOwner ⟨4816,by decide⟩) 127 (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4816_valid endpointValue4817_valid endpointPass4816_4
private theorem n4816_0_0j10 : SpanFeatureComponent (atomOwner ⟨4816,by decide⟩) 127 (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4816_valid endpointValue4817_valid endpointPass4816_10
theorem atomReplay4816 : Numerics.SpanFeatureBounds (atomOwner ⟨4816,by decide⟩) (atomSpan ⟨4816,by decide⟩) (atomLeft ⟨4816,by decide⟩) (atomRight ⟨4816,by decide⟩) := by
  have hs : atomSpan ⟨4816,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4816,by decide⟩ = (⟨3621198169,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4816,by decide⟩ = (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4816_0_0j0
  · exact n4816_0_0j1
  · exact n4816_0_0j2
  · exact n4816_0_0j3
  · exact n4816_0_0j4
  · exact n4816_0_0j5
  · exact n4816_0_0j6
  · exact n4816_0_0j7
  · exact n4816_0_0j8
  · exact n4816_0_0j9
  · exact n4816_0_0j10
private theorem n4817_0_0j0 : SpanFeatureComponent (atomOwner ⟨4817,by decide⟩) 127 (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) (⟨52391,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4817_0_0v (by simp) n4817_0_0t0
private theorem n4817_0_0j1 : SpanFeatureComponent (atomOwner ⟨4817,by decide⟩) 127 (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) (⟨52391,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4817_0_0v (by simp) n4817_0_0t1
private theorem n4817_0_0j2 : SpanFeatureComponent (atomOwner ⟨4817,by decide⟩) 127 (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) (⟨52391,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4817_0_0v (by simp) n4817_0_0t2
private theorem n4817_0_0j3 : SpanFeatureComponent (atomOwner ⟨4817,by decide⟩) 127 (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) (⟨52391,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4817_0_0v (by simp) n4817_0_0t3
private theorem n4817_0_0j5 : SpanFeatureComponent (atomOwner ⟨4817,by decide⟩) 127 (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) (⟨52391,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4817_0_0v (by simp) n4817_0_0t5
private theorem n4817_0_0j6 : SpanFeatureComponent (atomOwner ⟨4817,by decide⟩) 127 (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) (⟨52391,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4817_0_0v (fun _ => activeSpan127) n4817_0_0t6
private theorem n4817_0_0j7 : SpanFeatureComponent (atomOwner ⟨4817,by decide⟩) 127 (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) (⟨52391,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4817_0_0v (by simp) n4817_0_0t7
private theorem n4817_0_0j8 : SpanFeatureComponent (atomOwner ⟨4817,by decide⟩) 127 (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) (⟨52391,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4817_0_0v (by simp) n4817_0_0t8
private theorem n4817_0_0j9 : SpanFeatureComponent (atomOwner ⟨4817,by decide⟩) 127 (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) (⟨52391,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4817_0_0v (by simp) n4817_0_0t9
private theorem n4817_0_0j4 : SpanFeatureComponent (atomOwner ⟨4817,by decide⟩) 127 (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) (⟨52391,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4817_valid endpointValue4818_valid endpointPass4817_4
private theorem n4817_0_0j10 : SpanFeatureComponent (atomOwner ⟨4817,by decide⟩) 127 (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) (⟨52391,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4817_valid endpointValue4818_valid endpointPass4817_10
theorem atomReplay4817 : Numerics.SpanFeatureBounds (atomOwner ⟨4817,by decide⟩) (atomSpan ⟨4817,by decide⟩) (atomLeft ⟨4817,by decide⟩) (atomRight ⟨4817,by decide⟩) := by
  have hs : atomSpan ⟨4817,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4817,by decide⟩ = (⟨28969857073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4817,by decide⟩ = (⟨52391,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4817_0_0j0
  · exact n4817_0_0j1
  · exact n4817_0_0j2
  · exact n4817_0_0j3
  · exact n4817_0_0j4
  · exact n4817_0_0j5
  · exact n4817_0_0j6
  · exact n4817_0_0j7
  · exact n4817_0_0j8
  · exact n4817_0_0j9
  · exact n4817_0_0j10
private theorem n4818_0_0j0 : SpanFeatureComponent (atomOwner ⟨4818,by decide⟩) 127 (⟨52391,81920,by decide,by decide⟩ : ℚ) (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4818_0_0v (by simp) n4818_0_0t0
private theorem n4818_0_0j1 : SpanFeatureComponent (atomOwner ⟨4818,by decide⟩) 127 (⟨52391,81920,by decide,by decide⟩ : ℚ) (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4818_0_0v (by simp) n4818_0_0t1
private theorem n4818_0_0j2 : SpanFeatureComponent (atomOwner ⟨4818,by decide⟩) 127 (⟨52391,81920,by decide,by decide⟩ : ℚ) (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4818_0_0v (by simp) n4818_0_0t2
private theorem n4818_0_0j3 : SpanFeatureComponent (atomOwner ⟨4818,by decide⟩) 127 (⟨52391,81920,by decide,by decide⟩ : ℚ) (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4818_0_0v (by simp) n4818_0_0t3
private theorem n4818_0_0j5 : SpanFeatureComponent (atomOwner ⟨4818,by decide⟩) 127 (⟨52391,81920,by decide,by decide⟩ : ℚ) (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4818_0_0v (by simp) n4818_0_0t5
private theorem n4818_0_0j6 : SpanFeatureComponent (atomOwner ⟨4818,by decide⟩) 127 (⟨52391,81920,by decide,by decide⟩ : ℚ) (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4818_0_0v (fun _ => activeSpan127) n4818_0_0t6
private theorem n4818_0_0j7 : SpanFeatureComponent (atomOwner ⟨4818,by decide⟩) 127 (⟨52391,81920,by decide,by decide⟩ : ℚ) (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4818_0_0v (by simp) n4818_0_0t7
private theorem n4818_0_0j8 : SpanFeatureComponent (atomOwner ⟨4818,by decide⟩) 127 (⟨52391,81920,by decide,by decide⟩ : ℚ) (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4818_0_0v (by simp) n4818_0_0t8
private theorem n4818_0_0j9 : SpanFeatureComponent (atomOwner ⟨4818,by decide⟩) 127 (⟨52391,81920,by decide,by decide⟩ : ℚ) (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4818_0_0v (by simp) n4818_0_0t9
private theorem n4818_0_0j4 : SpanFeatureComponent (atomOwner ⟨4818,by decide⟩) 127 (⟨52391,81920,by decide,by decide⟩ : ℚ) (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4818_valid endpointValue4819_valid endpointPass4818_4
private theorem n4818_0_0j10 : SpanFeatureComponent (atomOwner ⟨4818,by decide⟩) 127 (⟨52391,81920,by decide,by decide⟩ : ℚ) (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4818_valid endpointValue4819_valid endpointPass4818_10
theorem atomReplay4818 : Numerics.SpanFeatureBounds (atomOwner ⟨4818,by decide⟩) (atomSpan ⟨4818,by decide⟩) (atomLeft ⟨4818,by decide⟩) (atomRight ⟨4818,by decide⟩) := by
  have hs : atomSpan ⟨4818,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4818,by decide⟩ = (⟨52391,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4818,by decide⟩ = (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4818_0_0j0
  · exact n4818_0_0j1
  · exact n4818_0_0j2
  · exact n4818_0_0j3
  · exact n4818_0_0j4
  · exact n4818_0_0j5
  · exact n4818_0_0j6
  · exact n4818_0_0j7
  · exact n4818_0_0j8
  · exact n4818_0_0j9
  · exact n4818_0_0j10
private theorem n4819_0_0j0 : SpanFeatureComponent (atomOwner ⟨4819,by decide⟩) 127 (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4819_0_0v (by simp) n4819_0_0t0
private theorem n4819_0_0j1 : SpanFeatureComponent (atomOwner ⟨4819,by decide⟩) 127 (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4819_0_0v (by simp) n4819_0_0t1
private theorem n4819_0_0j2 : SpanFeatureComponent (atomOwner ⟨4819,by decide⟩) 127 (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4819_0_0v (by simp) n4819_0_0t2
private theorem n4819_0_0j3 : SpanFeatureComponent (atomOwner ⟨4819,by decide⟩) 127 (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4819_0_0v (by simp) n4819_0_0t3
private theorem n4819_0_0j5 : SpanFeatureComponent (atomOwner ⟨4819,by decide⟩) 127 (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4819_0_0v (by simp) n4819_0_0t5
private theorem n4819_0_0j6 : SpanFeatureComponent (atomOwner ⟨4819,by decide⟩) 127 (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4819_0_0v (fun _ => activeSpan127) n4819_0_0t6
private theorem n4819_0_0j7 : SpanFeatureComponent (atomOwner ⟨4819,by decide⟩) 127 (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4819_0_0v (by simp) n4819_0_0t7
private theorem n4819_0_0j8 : SpanFeatureComponent (atomOwner ⟨4819,by decide⟩) 127 (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4819_0_0v (by simp) n4819_0_0t8
private theorem n4819_0_0j9 : SpanFeatureComponent (atomOwner ⟨4819,by decide⟩) 127 (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4819_0_0v (by simp) n4819_0_0t9
private theorem n4819_0_0j4 : SpanFeatureComponent (atomOwner ⟨4819,by decide⟩) 127 (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4819_valid endpointValue4820_valid endpointPass4819_4
private theorem n4819_0_0j10 : SpanFeatureComponent (atomOwner ⟨4819,by decide⟩) 127 (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4819_valid endpointValue4820_valid endpointPass4819_10
theorem atomReplay4819 : Numerics.SpanFeatureBounds (atomOwner ⟨4819,by decide⟩) (atomSpan ⟨4819,by decide⟩) (atomLeft ⟨4819,by decide⟩) (atomRight ⟨4819,by decide⟩) := by
  have hs : atomSpan ⟨4819,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4819,by decide⟩ = (⟨28970396207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4819,by decide⟩ = (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4819_0_0j0
  · exact n4819_0_0j1
  · exact n4819_0_0j2
  · exact n4819_0_0j3
  · exact n4819_0_0j4
  · exact n4819_0_0j5
  · exact n4819_0_0j6
  · exact n4819_0_0j7
  · exact n4819_0_0j8
  · exact n4819_0_0j9
  · exact n4819_0_0j10
private theorem n4820_0_0j0 : SpanFeatureComponent (atomOwner ⟨4820,by decide⟩) 127 (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4820_0_0v (by simp) n4820_0_0t0
private theorem n4820_0_0j1 : SpanFeatureComponent (atomOwner ⟨4820,by decide⟩) 127 (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4820_0_0v (by simp) n4820_0_0t1
private theorem n4820_0_0j2 : SpanFeatureComponent (atomOwner ⟨4820,by decide⟩) 127 (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4820_0_0v (by simp) n4820_0_0t2
private theorem n4820_0_0j3 : SpanFeatureComponent (atomOwner ⟨4820,by decide⟩) 127 (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4820_0_0v (by simp) n4820_0_0t3
private theorem n4820_0_0j5 : SpanFeatureComponent (atomOwner ⟨4820,by decide⟩) 127 (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4820_0_0v (by simp) n4820_0_0t5
private theorem n4820_0_0j6 : SpanFeatureComponent (atomOwner ⟨4820,by decide⟩) 127 (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4820_0_0v (fun _ => activeSpan127) n4820_0_0t6
private theorem n4820_0_0j7 : SpanFeatureComponent (atomOwner ⟨4820,by decide⟩) 127 (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4820_0_0v (by simp) n4820_0_0t7
private theorem n4820_0_0j8 : SpanFeatureComponent (atomOwner ⟨4820,by decide⟩) 127 (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4820_0_0v (by simp) n4820_0_0t8
private theorem n4820_0_0j9 : SpanFeatureComponent (atomOwner ⟨4820,by decide⟩) 127 (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4820_0_0v (by simp) n4820_0_0t9
private theorem n4820_0_0j4 : SpanFeatureComponent (atomOwner ⟨4820,by decide⟩) 127 (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4820_valid endpointValue4821_valid endpointPass4820_4
private theorem n4820_0_0j10 : SpanFeatureComponent (atomOwner ⟨4820,by decide⟩) 127 (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4820_valid endpointValue4821_valid endpointPass4820_10
theorem atomReplay4820 : Numerics.SpanFeatureBounds (atomOwner ⟨4820,by decide⟩) (atomSpan ⟨4820,by decide⟩) (atomLeft ⟨4820,by decide⟩) (atomRight ⟨4820,by decide⟩) := by
  have hs : atomSpan ⟨4820,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4820,by decide⟩ = (⟨3621332951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4820,by decide⟩ = (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4820_0_0j0
  · exact n4820_0_0j1
  · exact n4820_0_0j2
  · exact n4820_0_0j3
  · exact n4820_0_0j4
  · exact n4820_0_0j5
  · exact n4820_0_0j6
  · exact n4820_0_0j7
  · exact n4820_0_0j8
  · exact n4820_0_0j9
  · exact n4820_0_0j10
private theorem n4821_0_0j0 : SpanFeatureComponent (atomOwner ⟨4821,by decide⟩) 127 (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) (⟨452674907,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4821_0_0v (by simp) n4821_0_0t0
private theorem n4821_0_0j1 : SpanFeatureComponent (atomOwner ⟨4821,by decide⟩) 127 (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) (⟨452674907,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4821_0_0v (by simp) n4821_0_0t1
private theorem n4821_0_0j2 : SpanFeatureComponent (atomOwner ⟨4821,by decide⟩) 127 (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) (⟨452674907,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4821_0_0v (by simp) n4821_0_0t2
private theorem n4821_0_0j3 : SpanFeatureComponent (atomOwner ⟨4821,by decide⟩) 127 (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) (⟨452674907,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4821_0_0v (by simp) n4821_0_0t3
private theorem n4821_0_0j5 : SpanFeatureComponent (atomOwner ⟨4821,by decide⟩) 127 (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) (⟨452674907,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4821_0_0v (by simp) n4821_0_0t5
private theorem n4821_0_0j6 : SpanFeatureComponent (atomOwner ⟨4821,by decide⟩) 127 (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) (⟨452674907,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4821_0_0v (fun _ => activeSpan127) n4821_0_0t6
private theorem n4821_0_0j7 : SpanFeatureComponent (atomOwner ⟨4821,by decide⟩) 127 (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) (⟨452674907,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4821_0_0v (by simp) n4821_0_0t7
private theorem n4821_0_0j8 : SpanFeatureComponent (atomOwner ⟨4821,by decide⟩) 127 (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) (⟨452674907,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4821_0_0v (by simp) n4821_0_0t8
private theorem n4821_0_0j9 : SpanFeatureComponent (atomOwner ⟨4821,by decide⟩) 127 (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) (⟨452674907,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4821_0_0v (by simp) n4821_0_0t9
private theorem n4821_0_0j4 : SpanFeatureComponent (atomOwner ⟨4821,by decide⟩) 127 (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) (⟨452674907,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4821_valid endpointValue4822_valid endpointPass4821_4
private theorem n4821_0_0j10 : SpanFeatureComponent (atomOwner ⟨4821,by decide⟩) 127 (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) (⟨452674907,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4821_valid endpointValue4822_valid endpointPass4821_10
theorem atomReplay4821 : Numerics.SpanFeatureBounds (atomOwner ⟨4821,by decide⟩) (atomSpan ⟨4821,by decide⟩) (atomLeft ⟨4821,by decide⟩) (atomRight ⟨4821,by decide⟩) := by
  have hs : atomSpan ⟨4821,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4821,by decide⟩ = (⟨1072997391,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4821,by decide⟩ = (⟨452674907,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4821_0_0j0
  · exact n4821_0_0j1
  · exact n4821_0_0j2
  · exact n4821_0_0j3
  · exact n4821_0_0j4
  · exact n4821_0_0j5
  · exact n4821_0_0j6
  · exact n4821_0_0j7
  · exact n4821_0_0j8
  · exact n4821_0_0j9
  · exact n4821_0_0j10
private theorem n4822_0_0j0 : SpanFeatureComponent (atomOwner ⟨4822,by decide⟩) 127 (⟨452674907,707788800,by decide,by decide⟩ : ℚ) (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4822_0_0v (by simp) n4822_0_0t0
private theorem n4822_0_0j1 : SpanFeatureComponent (atomOwner ⟨4822,by decide⟩) 127 (⟨452674907,707788800,by decide,by decide⟩ : ℚ) (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4822_0_0v (by simp) n4822_0_0t1
private theorem n4822_0_0j2 : SpanFeatureComponent (atomOwner ⟨4822,by decide⟩) 127 (⟨452674907,707788800,by decide,by decide⟩ : ℚ) (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4822_0_0v (by simp) n4822_0_0t2
private theorem n4822_0_0j3 : SpanFeatureComponent (atomOwner ⟨4822,by decide⟩) 127 (⟨452674907,707788800,by decide,by decide⟩ : ℚ) (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4822_0_0v (by simp) n4822_0_0t3
private theorem n4822_0_0j5 : SpanFeatureComponent (atomOwner ⟨4822,by decide⟩) 127 (⟨452674907,707788800,by decide,by decide⟩ : ℚ) (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4822_0_0v (by simp) n4822_0_0t5
private theorem n4822_0_0j6 : SpanFeatureComponent (atomOwner ⟨4822,by decide⟩) 127 (⟨452674907,707788800,by decide,by decide⟩ : ℚ) (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4822_0_0v (fun _ => activeSpan127) n4822_0_0t6
private theorem n4822_0_0j7 : SpanFeatureComponent (atomOwner ⟨4822,by decide⟩) 127 (⟨452674907,707788800,by decide,by decide⟩ : ℚ) (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4822_0_0v (by simp) n4822_0_0t7
private theorem n4822_0_0j8 : SpanFeatureComponent (atomOwner ⟨4822,by decide⟩) 127 (⟨452674907,707788800,by decide,by decide⟩ : ℚ) (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4822_0_0v (by simp) n4822_0_0t8
private theorem n4822_0_0j9 : SpanFeatureComponent (atomOwner ⟨4822,by decide⟩) 127 (⟨452674907,707788800,by decide,by decide⟩ : ℚ) (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4822_0_0v (by simp) n4822_0_0t9
private theorem n4822_0_0j4 : SpanFeatureComponent (atomOwner ⟨4822,by decide⟩) 127 (⟨452674907,707788800,by decide,by decide⟩ : ℚ) (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4822_valid endpointValue4823_valid endpointPass4822_4
private theorem n4822_0_0j10 : SpanFeatureComponent (atomOwner ⟨4822,by decide⟩) 127 (⟨452674907,707788800,by decide,by decide⟩ : ℚ) (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4822_valid endpointValue4823_valid endpointPass4822_10
theorem atomReplay4822 : Numerics.SpanFeatureBounds (atomOwner ⟨4822,by decide⟩) (atomSpan ⟨4822,by decide⟩) (atomLeft ⟨4822,by decide⟩) (atomRight ⟨4822,by decide⟩) := by
  have hs : atomSpan ⟨4822,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4822,by decide⟩ = (⟨452674907,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4822,by decide⟩ = (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4822_0_0j0
  · exact n4822_0_0j1
  · exact n4822_0_0j2
  · exact n4822_0_0j3
  · exact n4822_0_0j4
  · exact n4822_0_0j5
  · exact n4822_0_0j6
  · exact n4822_0_0j7
  · exact n4822_0_0j8
  · exact n4822_0_0j9
  · exact n4822_0_0j10
private theorem n4823_0_0j0 : SpanFeatureComponent (atomOwner ⟨4823,by decide⟩) 127 (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) (⟨134128327,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4823_0_0v (by simp) n4823_0_0t0
private theorem n4823_0_0j1 : SpanFeatureComponent (atomOwner ⟨4823,by decide⟩) 127 (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) (⟨134128327,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4823_0_0v (by simp) n4823_0_0t1
private theorem n4823_0_0j2 : SpanFeatureComponent (atomOwner ⟨4823,by decide⟩) 127 (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) (⟨134128327,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4823_0_0v (by simp) n4823_0_0t2
private theorem n4823_0_0j3 : SpanFeatureComponent (atomOwner ⟨4823,by decide⟩) 127 (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) (⟨134128327,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4823_0_0v (by simp) n4823_0_0t3
private theorem n4823_0_0j5 : SpanFeatureComponent (atomOwner ⟨4823,by decide⟩) 127 (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) (⟨134128327,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4823_0_0v (by simp) n4823_0_0t5
private theorem n4823_0_0j6 : SpanFeatureComponent (atomOwner ⟨4823,by decide⟩) 127 (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) (⟨134128327,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4823_0_0v (fun _ => activeSpan127) n4823_0_0t6
private theorem n4823_0_0j7 : SpanFeatureComponent (atomOwner ⟨4823,by decide⟩) 127 (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) (⟨134128327,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4823_0_0v (by simp) n4823_0_0t7
private theorem n4823_0_0j8 : SpanFeatureComponent (atomOwner ⟨4823,by decide⟩) 127 (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) (⟨134128327,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4823_0_0v (by simp) n4823_0_0t8
private theorem n4823_0_0j9 : SpanFeatureComponent (atomOwner ⟨4823,by decide⟩) 127 (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) (⟨134128327,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4823_0_0v (by simp) n4823_0_0t9
private theorem n4823_0_0j4 : SpanFeatureComponent (atomOwner ⟨4823,by decide⟩) 127 (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) (⟨134128327,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4823_valid endpointValue4824_valid endpointPass4823_4
private theorem n4823_0_0j10 : SpanFeatureComponent (atomOwner ⟨4823,by decide⟩) 127 (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) (⟨134128327,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4823_valid endpointValue4824_valid endpointPass4823_10
theorem atomReplay4823 : Numerics.SpanFeatureBounds (atomOwner ⟨4823,by decide⟩) (atomSpan ⟨4823,by decide⟩) (atomLeft ⟨4823,by decide⟩) (atomRight ⟨4823,by decide⟩) := by
  have hs : atomSpan ⟨4823,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4823,by decide⟩ = (⟨1158858283,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4823,by decide⟩ = (⟨134128327,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4823_0_0j0
  · exact n4823_0_0j1
  · exact n4823_0_0j2
  · exact n4823_0_0j3
  · exact n4823_0_0j4
  · exact n4823_0_0j5
  · exact n4823_0_0j6
  · exact n4823_0_0j7
  · exact n4823_0_0j8
  · exact n4823_0_0j9
  · exact n4823_0_0j10
private theorem n4824_0_0j0 : SpanFeatureComponent (atomOwner ⟨4824,by decide⟩) 127 (⟨134128327,209715200,by decide,by decide⟩ : ℚ) (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4824_0_0v (by simp) n4824_0_0t0
private theorem n4824_0_0j1 : SpanFeatureComponent (atomOwner ⟨4824,by decide⟩) 127 (⟨134128327,209715200,by decide,by decide⟩ : ℚ) (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4824_0_0v (by simp) n4824_0_0t1
private theorem n4824_0_0j2 : SpanFeatureComponent (atomOwner ⟨4824,by decide⟩) 127 (⟨134128327,209715200,by decide,by decide⟩ : ℚ) (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4824_0_0v (by simp) n4824_0_0t2
private theorem n4824_0_0j3 : SpanFeatureComponent (atomOwner ⟨4824,by decide⟩) 127 (⟨134128327,209715200,by decide,by decide⟩ : ℚ) (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4824_0_0v (by simp) n4824_0_0t3
private theorem n4824_0_0j5 : SpanFeatureComponent (atomOwner ⟨4824,by decide⟩) 127 (⟨134128327,209715200,by decide,by decide⟩ : ℚ) (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4824_0_0v (by simp) n4824_0_0t5
private theorem n4824_0_0j6 : SpanFeatureComponent (atomOwner ⟨4824,by decide⟩) 127 (⟨134128327,209715200,by decide,by decide⟩ : ℚ) (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4824_0_0v (fun _ => activeSpan127) n4824_0_0t6
private theorem n4824_0_0j7 : SpanFeatureComponent (atomOwner ⟨4824,by decide⟩) 127 (⟨134128327,209715200,by decide,by decide⟩ : ℚ) (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4824_0_0v (by simp) n4824_0_0t7
private theorem n4824_0_0j8 : SpanFeatureComponent (atomOwner ⟨4824,by decide⟩) 127 (⟨134128327,209715200,by decide,by decide⟩ : ℚ) (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4824_0_0v (by simp) n4824_0_0t8
private theorem n4824_0_0j9 : SpanFeatureComponent (atomOwner ⟨4824,by decide⟩) 127 (⟨134128327,209715200,by decide,by decide⟩ : ℚ) (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4824_0_0v (by simp) n4824_0_0t9
private theorem n4824_0_0j4 : SpanFeatureComponent (atomOwner ⟨4824,by decide⟩) 127 (⟨134128327,209715200,by decide,by decide⟩ : ℚ) (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4824_valid endpointValue4825_valid endpointPass4824_4
private theorem n4824_0_0j10 : SpanFeatureComponent (atomOwner ⟨4824,by decide⟩) 127 (⟨134128327,209715200,by decide,by decide⟩ : ℚ) (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4824_valid endpointValue4825_valid endpointPass4824_10
theorem atomReplay4824 : Numerics.SpanFeatureBounds (atomOwner ⟨4824,by decide⟩) (atomSpan ⟨4824,by decide⟩) (atomLeft ⟨4824,by decide⟩) (atomRight ⟨4824,by decide⟩) := by
  have hs : atomSpan ⟨4824,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4824,by decide⟩ = (⟨134128327,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4824,by decide⟩ = (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4824_0_0j0
  · exact n4824_0_0j1
  · exact n4824_0_0j2
  · exact n4824_0_0j3
  · exact n4824_0_0j4
  · exact n4824_0_0j5
  · exact n4824_0_0j6
  · exact n4824_0_0j7
  · exact n4824_0_0j8
  · exact n4824_0_0j9
  · exact n4824_0_0j10
private theorem n4825_0_0j0 : SpanFeatureComponent (atomOwner ⟨4825,by decide⟩) 127 (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) (⟨56586401,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4825_0_0v (by simp) n4825_0_0t0
private theorem n4825_0_0j1 : SpanFeatureComponent (atomOwner ⟨4825,by decide⟩) 127 (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) (⟨56586401,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4825_0_0v (by simp) n4825_0_0t1
private theorem n4825_0_0j2 : SpanFeatureComponent (atomOwner ⟨4825,by decide⟩) 127 (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) (⟨56586401,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4825_0_0v (by simp) n4825_0_0t2
private theorem n4825_0_0j3 : SpanFeatureComponent (atomOwner ⟨4825,by decide⟩) 127 (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) (⟨56586401,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4825_0_0v (by simp) n4825_0_0t3
private theorem n4825_0_0j5 : SpanFeatureComponent (atomOwner ⟨4825,by decide⟩) 127 (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) (⟨56586401,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4825_0_0v (by simp) n4825_0_0t5
private theorem n4825_0_0j6 : SpanFeatureComponent (atomOwner ⟨4825,by decide⟩) 127 (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) (⟨56586401,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4825_0_0v (fun _ => activeSpan127) n4825_0_0t6
private theorem n4825_0_0j7 : SpanFeatureComponent (atomOwner ⟨4825,by decide⟩) 127 (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) (⟨56586401,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4825_0_0v (by simp) n4825_0_0t7
private theorem n4825_0_0j8 : SpanFeatureComponent (atomOwner ⟨4825,by decide⟩) 127 (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) (⟨56586401,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4825_0_0v (by simp) n4825_0_0t8
private theorem n4825_0_0j9 : SpanFeatureComponent (atomOwner ⟨4825,by decide⟩) 127 (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) (⟨56586401,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4825_0_0v (by simp) n4825_0_0t9
private theorem n4825_0_0j4 : SpanFeatureComponent (atomOwner ⟨4825,by decide⟩) 127 (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) (⟨56586401,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4825_valid endpointValue4826_valid endpointPass4825_4
private theorem n4825_0_0j10 : SpanFeatureComponent (atomOwner ⟨4825,by decide⟩) 127 (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) (⟨56586401,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4825_valid endpointValue4826_valid endpointPass4825_10
theorem atomReplay4825 : Numerics.SpanFeatureBounds (atomOwner ⟨4825,by decide⟩) (atomSpan ⟨4825,by decide⟩) (atomLeft ⟨4825,by decide⟩) (atomRight ⟨4825,by decide⟩) := by
  have hs : atomSpan ⟨4825,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4825,by decide⟩ = (⟨28971978713,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4825,by decide⟩ = (⟨56586401,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4825_0_0j0
  · exact n4825_0_0j1
  · exact n4825_0_0j2
  · exact n4825_0_0j3
  · exact n4825_0_0j4
  · exact n4825_0_0j5
  · exact n4825_0_0j6
  · exact n4825_0_0j7
  · exact n4825_0_0j8
  · exact n4825_0_0j9
  · exact n4825_0_0j10
private theorem n4826_0_0j0 : SpanFeatureComponent (atomOwner ⟨4826,by decide⟩) 127 (⟨56586401,88473600,by decide,by decide⟩ : ℚ) (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4826_0_0v (by simp) n4826_0_0t0
private theorem n4826_0_0j1 : SpanFeatureComponent (atomOwner ⟨4826,by decide⟩) 127 (⟨56586401,88473600,by decide,by decide⟩ : ℚ) (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4826_0_0v (by simp) n4826_0_0t1
private theorem n4826_0_0j2 : SpanFeatureComponent (atomOwner ⟨4826,by decide⟩) 127 (⟨56586401,88473600,by decide,by decide⟩ : ℚ) (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4826_0_0v (by simp) n4826_0_0t2
private theorem n4826_0_0j3 : SpanFeatureComponent (atomOwner ⟨4826,by decide⟩) 127 (⟨56586401,88473600,by decide,by decide⟩ : ℚ) (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4826_0_0v (by simp) n4826_0_0t3
private theorem n4826_0_0j5 : SpanFeatureComponent (atomOwner ⟨4826,by decide⟩) 127 (⟨56586401,88473600,by decide,by decide⟩ : ℚ) (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4826_0_0v (by simp) n4826_0_0t5
private theorem n4826_0_0j6 : SpanFeatureComponent (atomOwner ⟨4826,by decide⟩) 127 (⟨56586401,88473600,by decide,by decide⟩ : ℚ) (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4826_0_0v (fun _ => activeSpan127) n4826_0_0t6
private theorem n4826_0_0j7 : SpanFeatureComponent (atomOwner ⟨4826,by decide⟩) 127 (⟨56586401,88473600,by decide,by decide⟩ : ℚ) (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4826_0_0v (by simp) n4826_0_0t7
private theorem n4826_0_0j8 : SpanFeatureComponent (atomOwner ⟨4826,by decide⟩) 127 (⟨56586401,88473600,by decide,by decide⟩ : ℚ) (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4826_0_0v (by simp) n4826_0_0t8
private theorem n4826_0_0j9 : SpanFeatureComponent (atomOwner ⟨4826,by decide⟩) 127 (⟨56586401,88473600,by decide,by decide⟩ : ℚ) (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4826_0_0v (by simp) n4826_0_0t9
private theorem n4826_0_0j4 : SpanFeatureComponent (atomOwner ⟨4826,by decide⟩) 127 (⟨56586401,88473600,by decide,by decide⟩ : ℚ) (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4826_valid endpointValue4827_valid endpointPass4826_4
private theorem n4826_0_0j10 : SpanFeatureComponent (atomOwner ⟨4826,by decide⟩) 127 (⟨56586401,88473600,by decide,by decide⟩ : ℚ) (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4826_valid endpointValue4827_valid endpointPass4826_10
theorem atomReplay4826 : Numerics.SpanFeatureBounds (atomOwner ⟨4826,by decide⟩) (atomSpan ⟨4826,by decide⟩) (atomLeft ⟨4826,by decide⟩) (atomRight ⟨4826,by decide⟩) := by
  have hs : atomSpan ⟨4826,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4826,by decide⟩ = (⟨56586401,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4826,by decide⟩ = (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4826_0_0j0
  · exact n4826_0_0j1
  · exact n4826_0_0j2
  · exact n4826_0_0j3
  · exact n4826_0_0j4
  · exact n4826_0_0j5
  · exact n4826_0_0j6
  · exact n4826_0_0j7
  · exact n4826_0_0j8
  · exact n4826_0_0j9
  · exact n4826_0_0j10
private theorem n4827_0_0j0 : SpanFeatureComponent (atomOwner ⟨4827,by decide⟩) 127 (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4827_0_0v (by simp) n4827_0_0t0
private theorem n4827_0_0j1 : SpanFeatureComponent (atomOwner ⟨4827,by decide⟩) 127 (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4827_0_0v (by simp) n4827_0_0t1
private theorem n4827_0_0j2 : SpanFeatureComponent (atomOwner ⟨4827,by decide⟩) 127 (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4827_0_0v (by simp) n4827_0_0t2
private theorem n4827_0_0j3 : SpanFeatureComponent (atomOwner ⟨4827,by decide⟩) 127 (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4827_0_0v (by simp) n4827_0_0t3
private theorem n4827_0_0j5 : SpanFeatureComponent (atomOwner ⟨4827,by decide⟩) 127 (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4827_0_0v (by simp) n4827_0_0t5
private theorem n4827_0_0j6 : SpanFeatureComponent (atomOwner ⟨4827,by decide⟩) 127 (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4827_0_0v (fun _ => activeSpan127) n4827_0_0t6
private theorem n4827_0_0j7 : SpanFeatureComponent (atomOwner ⟨4827,by decide⟩) 127 (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4827_0_0v (by simp) n4827_0_0t7
private theorem n4827_0_0j8 : SpanFeatureComponent (atomOwner ⟨4827,by decide⟩) 127 (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4827_0_0v (by simp) n4827_0_0t8
private theorem n4827_0_0j9 : SpanFeatureComponent (atomOwner ⟨4827,by decide⟩) 127 (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4827_0_0v (by simp) n4827_0_0t9
private theorem n4827_0_0j4 : SpanFeatureComponent (atomOwner ⟨4827,by decide⟩) 127 (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4827_valid endpointValue4828_valid endpointPass4827_4
private theorem n4827_0_0j10 : SpanFeatureComponent (atomOwner ⟨4827,by decide⟩) 127 (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4827_valid endpointValue4828_valid endpointPass4827_10
theorem atomReplay4827 : Numerics.SpanFeatureBounds (atomOwner ⟨4827,by decide⟩) (atomSpan ⟨4827,by decide⟩) (atomLeft ⟨4827,by decide⟩) (atomRight ⟨4827,by decide⟩) := by
  have hs : atomSpan ⟨4827,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4827,by decide⟩ = (⟨1073055349,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4827,by decide⟩ = (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4827_0_0j0
  · exact n4827_0_0j1
  · exact n4827_0_0j2
  · exact n4827_0_0j3
  · exact n4827_0_0j4
  · exact n4827_0_0j5
  · exact n4827_0_0j6
  · exact n4827_0_0j7
  · exact n4827_0_0j8
  · exact n4827_0_0j9
  · exact n4827_0_0j10
private theorem n4828_0_0j0 : SpanFeatureComponent (atomOwner ⟨4828,by decide⟩) 127 (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4828_0_0v (by simp) n4828_0_0t0
private theorem n4828_0_0j1 : SpanFeatureComponent (atomOwner ⟨4828,by decide⟩) 127 (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4828_0_0v (by simp) n4828_0_0t1
private theorem n4828_0_0j2 : SpanFeatureComponent (atomOwner ⟨4828,by decide⟩) 127 (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4828_0_0v (by simp) n4828_0_0t2
private theorem n4828_0_0j3 : SpanFeatureComponent (atomOwner ⟨4828,by decide⟩) 127 (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4828_0_0v (by simp) n4828_0_0t3
private theorem n4828_0_0j5 : SpanFeatureComponent (atomOwner ⟨4828,by decide⟩) 127 (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4828_0_0v (by simp) n4828_0_0t5
private theorem n4828_0_0j6 : SpanFeatureComponent (atomOwner ⟨4828,by decide⟩) 127 (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4828_0_0v (fun _ => activeSpan127) n4828_0_0t6
private theorem n4828_0_0j7 : SpanFeatureComponent (atomOwner ⟨4828,by decide⟩) 127 (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4828_0_0v (by simp) n4828_0_0t7
private theorem n4828_0_0j8 : SpanFeatureComponent (atomOwner ⟨4828,by decide⟩) 127 (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4828_0_0v (by simp) n4828_0_0t8
private theorem n4828_0_0j9 : SpanFeatureComponent (atomOwner ⟨4828,by decide⟩) 127 (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4828_0_0v (by simp) n4828_0_0t9
private theorem n4828_0_0j4 : SpanFeatureComponent (atomOwner ⟨4828,by decide⟩) 127 (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4828_valid endpointValue4829_valid endpointPass4828_4
private theorem n4828_0_0j10 : SpanFeatureComponent (atomOwner ⟨4828,by decide⟩) 127 (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4828_valid endpointValue4829_valid endpointPass4828_10
theorem atomReplay4828 : Numerics.SpanFeatureBounds (atomOwner ⟨4828,by decide⟩) (atomSpan ⟨4828,by decide⟩) (atomLeft ⟨4828,by decide⟩) (atomRight ⟨4828,by decide⟩) := by
  have hs : atomSpan ⟨4828,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4828,by decide⟩ = (⟨724318751,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4828,by decide⟩ = (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4828_0_0j0
  · exact n4828_0_0j1
  · exact n4828_0_0j2
  · exact n4828_0_0j3
  · exact n4828_0_0j4
  · exact n4828_0_0j5
  · exact n4828_0_0j6
  · exact n4828_0_0j7
  · exact n4828_0_0j8
  · exact n4828_0_0j9
  · exact n4828_0_0j10
private theorem n4829_0_0j0 : SpanFeatureComponent (atomOwner ⟨4829,by decide⟩) 127 (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) (⟨16766931,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4829_0_0v (by simp) n4829_0_0t0
private theorem n4829_0_0j1 : SpanFeatureComponent (atomOwner ⟨4829,by decide⟩) 127 (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) (⟨16766931,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4829_0_0v (by simp) n4829_0_0t1
private theorem n4829_0_0j2 : SpanFeatureComponent (atomOwner ⟨4829,by decide⟩) 127 (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) (⟨16766931,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4829_0_0v (by simp) n4829_0_0t2
private theorem n4829_0_0j3 : SpanFeatureComponent (atomOwner ⟨4829,by decide⟩) 127 (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) (⟨16766931,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4829_0_0v (by simp) n4829_0_0t3
private theorem n4829_0_0j5 : SpanFeatureComponent (atomOwner ⟨4829,by decide⟩) 127 (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) (⟨16766931,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4829_0_0v (by simp) n4829_0_0t5
private theorem n4829_0_0j6 : SpanFeatureComponent (atomOwner ⟨4829,by decide⟩) 127 (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) (⟨16766931,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4829_0_0v (fun _ => activeSpan127) n4829_0_0t6
private theorem n4829_0_0j7 : SpanFeatureComponent (atomOwner ⟨4829,by decide⟩) 127 (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) (⟨16766931,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4829_0_0v (by simp) n4829_0_0t7
private theorem n4829_0_0j8 : SpanFeatureComponent (atomOwner ⟨4829,by decide⟩) 127 (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) (⟨16766931,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4829_0_0v (by simp) n4829_0_0t8
private theorem n4829_0_0j9 : SpanFeatureComponent (atomOwner ⟨4829,by decide⟩) 127 (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) (⟨16766931,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4829_0_0v (by simp) n4829_0_0t9
private theorem n4829_0_0j4 : SpanFeatureComponent (atomOwner ⟨4829,by decide⟩) 127 (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) (⟨16766931,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4829_valid endpointValue4830_valid endpointPass4829_4
private theorem n4829_0_0j10 : SpanFeatureComponent (atomOwner ⟨4829,by decide⟩) 127 (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) (⟨16766931,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4829_valid endpointValue4830_valid endpointPass4829_10
theorem atomReplay4829 : Numerics.SpanFeatureBounds (atomOwner ⟨4829,by decide⟩) (atomSpan ⟨4829,by decide⟩) (atomLeft ⟨4829,by decide⟩) (atomRight ⟨4829,by decide⟩) := by
  have hs : atomSpan ⟨4829,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4829,by decide⟩ = (⟨28973004157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4829,by decide⟩ = (⟨16766931,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4829_0_0j0
  · exact n4829_0_0j1
  · exact n4829_0_0j2
  · exact n4829_0_0j3
  · exact n4829_0_0j4
  · exact n4829_0_0j5
  · exact n4829_0_0j6
  · exact n4829_0_0j7
  · exact n4829_0_0j8
  · exact n4829_0_0j9
  · exact n4829_0_0j10
private theorem n4830_0_0j0 : SpanFeatureComponent (atomOwner ⟨4830,by decide⟩) 127 (⟨16766931,26214400,by decide,by decide⟩ : ℚ) (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4830_0_0v (by simp) n4830_0_0t0
private theorem n4830_0_0j1 : SpanFeatureComponent (atomOwner ⟨4830,by decide⟩) 127 (⟨16766931,26214400,by decide,by decide⟩ : ℚ) (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4830_0_0v (by simp) n4830_0_0t1
private theorem n4830_0_0j2 : SpanFeatureComponent (atomOwner ⟨4830,by decide⟩) 127 (⟨16766931,26214400,by decide,by decide⟩ : ℚ) (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4830_0_0v (by simp) n4830_0_0t2
private theorem n4830_0_0j3 : SpanFeatureComponent (atomOwner ⟨4830,by decide⟩) 127 (⟨16766931,26214400,by decide,by decide⟩ : ℚ) (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4830_0_0v (by simp) n4830_0_0t3
private theorem n4830_0_0j5 : SpanFeatureComponent (atomOwner ⟨4830,by decide⟩) 127 (⟨16766931,26214400,by decide,by decide⟩ : ℚ) (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4830_0_0v (by simp) n4830_0_0t5
private theorem n4830_0_0j6 : SpanFeatureComponent (atomOwner ⟨4830,by decide⟩) 127 (⟨16766931,26214400,by decide,by decide⟩ : ℚ) (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4830_0_0v (fun _ => activeSpan127) n4830_0_0t6
private theorem n4830_0_0j7 : SpanFeatureComponent (atomOwner ⟨4830,by decide⟩) 127 (⟨16766931,26214400,by decide,by decide⟩ : ℚ) (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4830_0_0v (by simp) n4830_0_0t7
private theorem n4830_0_0j8 : SpanFeatureComponent (atomOwner ⟨4830,by decide⟩) 127 (⟨16766931,26214400,by decide,by decide⟩ : ℚ) (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4830_0_0v (by simp) n4830_0_0t8
private theorem n4830_0_0j9 : SpanFeatureComponent (atomOwner ⟨4830,by decide⟩) 127 (⟨16766931,26214400,by decide,by decide⟩ : ℚ) (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4830_0_0v (by simp) n4830_0_0t9
private theorem n4830_0_0j4 : SpanFeatureComponent (atomOwner ⟨4830,by decide⟩) 127 (⟨16766931,26214400,by decide,by decide⟩ : ℚ) (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4830_valid endpointValue4831_valid endpointPass4830_4
private theorem n4830_0_0j10 : SpanFeatureComponent (atomOwner ⟨4830,by decide⟩) 127 (⟨16766931,26214400,by decide,by decide⟩ : ℚ) (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4830_valid endpointValue4831_valid endpointPass4830_10
theorem atomReplay4830 : Numerics.SpanFeatureBounds (atomOwner ⟨4830,by decide⟩) (atomSpan ⟨4830,by decide⟩) (atomLeft ⟨4830,by decide⟩) (atomRight ⟨4830,by decide⟩) := by
  have hs : atomSpan ⟨4830,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4830,by decide⟩ = (⟨16766931,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4830,by decide⟩ = (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4830_0_0j0
  · exact n4830_0_0j1
  · exact n4830_0_0j2
  · exact n4830_0_0j3
  · exact n4830_0_0j4
  · exact n4830_0_0j5
  · exact n4830_0_0j6
  · exact n4830_0_0j7
  · exact n4830_0_0j8
  · exact n4830_0_0j9
  · exact n4830_0_0j10
private theorem n4831_0_0j0 : SpanFeatureComponent (atomOwner ⟨4831,by decide⟩) 127 (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4831_0_0v (by simp) n4831_0_0t0
private theorem n4831_0_0j1 : SpanFeatureComponent (atomOwner ⟨4831,by decide⟩) 127 (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4831_0_0v (by simp) n4831_0_0t1
private theorem n4831_0_0j2 : SpanFeatureComponent (atomOwner ⟨4831,by decide⟩) 127 (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4831_0_0v (by simp) n4831_0_0t2
private theorem n4831_0_0j3 : SpanFeatureComponent (atomOwner ⟨4831,by decide⟩) 127 (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4831_0_0v (by simp) n4831_0_0t3
private theorem n4831_0_0j5 : SpanFeatureComponent (atomOwner ⟨4831,by decide⟩) 127 (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4831_0_0v (by simp) n4831_0_0t5
private theorem n4831_0_0j6 : SpanFeatureComponent (atomOwner ⟨4831,by decide⟩) 127 (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4831_0_0v (fun _ => activeSpan127) n4831_0_0t6
private theorem n4831_0_0j7 : SpanFeatureComponent (atomOwner ⟨4831,by decide⟩) 127 (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4831_0_0v (by simp) n4831_0_0t7
private theorem n4831_0_0j8 : SpanFeatureComponent (atomOwner ⟨4831,by decide⟩) 127 (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4831_0_0v (by simp) n4831_0_0t8
private theorem n4831_0_0j9 : SpanFeatureComponent (atomOwner ⟨4831,by decide⟩) 127 (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4831_0_0v (by simp) n4831_0_0t9
private theorem n4831_0_0j4 : SpanFeatureComponent (atomOwner ⟨4831,by decide⟩) 127 (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4831_valid endpointValue4832_valid endpointPass4831_4
private theorem n4831_0_0j10 : SpanFeatureComponent (atomOwner ⟨4831,by decide⟩) 127 (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4831_valid endpointValue4832_valid endpointPass4831_10
theorem atomReplay4831 : Numerics.SpanFeatureBounds (atomOwner ⟨4831,by decide⟩) (atomSpan ⟨4831,by decide⟩) (atomLeft ⟨4831,by decide⟩) (atomRight ⟨4831,by decide⟩) := by
  have hs : atomSpan ⟨4831,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4831,by decide⟩ = (⟨28973507867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4831,by decide⟩ = (⟨3621719681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4831_0_0j0
  · exact n4831_0_0j1
  · exact n4831_0_0j2
  · exact n4831_0_0j3
  · exact n4831_0_0j4
  · exact n4831_0_0j5
  · exact n4831_0_0j6
  · exact n4831_0_0j7
  · exact n4831_0_0j8
  · exact n4831_0_0j9
  · exact n4831_0_0j10

theorem replayPart150 : CoversIndices AtomReplayed 4800 4832 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4800 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4800
  · intro h
    exact atomReplay4801
  · intro h
    exact atomReplay4802
  · intro h
    exact atomReplay4803
  · intro h
    exact atomReplay4804
  · intro h
    exact atomReplay4805
  · intro h
    exact atomReplay4806
  · intro h
    exact atomReplay4807
  · intro h
    exact atomReplay4808
  · intro h
    exact atomReplay4809
  · intro h
    exact atomReplay4810
  · intro h
    exact atomReplay4811
  · intro h
    exact atomReplay4812
  · intro h
    exact atomReplay4813
  · intro h
    exact atomReplay4814
  · intro h
    exact atomReplay4815
  · intro h
    exact atomReplay4816
  · intro h
    exact atomReplay4817
  · intro h
    exact atomReplay4818
  · intro h
    exact atomReplay4819
  · intro h
    exact atomReplay4820
  · intro h
    exact atomReplay4821
  · intro h
    exact atomReplay4822
  · intro h
    exact atomReplay4823
  · intro h
    exact atomReplay4824
  · intro h
    exact atomReplay4825
  · intro h
    exact atomReplay4826
  · intro h
    exact atomReplay4827
  · intro h
    exact atomReplay4828
  · intro h
    exact atomReplay4829
  · intro h
    exact atomReplay4830
  · intro h
    exact atomReplay4831
end Frankl.CertificateFeature
