import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part165
import Frankl.CertificateFeatureReplay.Part163
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5280_0_0j0 : SpanFeatureComponent (atomOwner ⟨5280,by decide⟩) 128 (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) (⟨134922961,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5280_0_0v (by simp) n5280_0_0t0
private theorem n5280_0_0j1 : SpanFeatureComponent (atomOwner ⟨5280,by decide⟩) 128 (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) (⟨134922961,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5280_0_0v (by simp) n5280_0_0t1
private theorem n5280_0_0j2 : SpanFeatureComponent (atomOwner ⟨5280,by decide⟩) 128 (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) (⟨134922961,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5280_0_0v (by simp) n5280_0_0t2
private theorem n5280_0_0j3 : SpanFeatureComponent (atomOwner ⟨5280,by decide⟩) 128 (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) (⟨134922961,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5280_0_0v (by simp) n5280_0_0t3
private theorem n5280_0_0j5 : SpanFeatureComponent (atomOwner ⟨5280,by decide⟩) 128 (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) (⟨134922961,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5280_0_0v (by simp) n5280_0_0t5
private theorem n5280_0_0j6 : SpanFeatureComponent (atomOwner ⟨5280,by decide⟩) 128 (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) (⟨134922961,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5280_0_0v (fun _ => activeSpan128) n5280_0_0t6
private theorem n5280_0_0j7 : SpanFeatureComponent (atomOwner ⟨5280,by decide⟩) 128 (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) (⟨134922961,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5280_0_0v (by simp) n5280_0_0t7
private theorem n5280_0_0j8 : SpanFeatureComponent (atomOwner ⟨5280,by decide⟩) 128 (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) (⟨134922961,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5280_0_0v (by simp) n5280_0_0t8
private theorem n5280_0_0j9 : SpanFeatureComponent (atomOwner ⟨5280,by decide⟩) 128 (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) (⟨134922961,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5280_0_0v (by simp) n5280_0_0t9
private theorem n5280_0_0j4 : SpanFeatureComponent (atomOwner ⟨5280,by decide⟩) 128 (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) (⟨134922961,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5280_valid endpointValue5281_valid endpointPass5280_4
private theorem n5280_0_0j10 : SpanFeatureComponent (atomOwner ⟨5280,by decide⟩) 128 (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) (⟨134922961,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5280_valid endpointValue5281_valid endpointPass5280_10
theorem atomReplay5280 : Numerics.SpanFeatureBounds (atomOwner ⟨5280,by decide⟩) (atomSpan ⟨5280,by decide⟩) (atomLeft ⟨5280,by decide⟩) (atomRight ⟨5280,by decide⟩) := by
  have hs : atomSpan ⟨5280,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5280,by decide⟩ = (⟨29142941239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5280,by decide⟩ = (⟨134922961,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5280_0_0j0
  · exact n5280_0_0j1
  · exact n5280_0_0j2
  · exact n5280_0_0j3
  · exact n5280_0_0j4
  · exact n5280_0_0j5
  · exact n5280_0_0j6
  · exact n5280_0_0j7
  · exact n5280_0_0j8
  · exact n5280_0_0j9
  · exact n5280_0_0j10
private theorem n5281_0_0j0 : SpanFeatureComponent (atomOwner ⟨5281,by decide⟩) 128 (⟨134922961,209715200,by decide,by decide⟩ : ℚ) (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5281_0_0v (by simp) n5281_0_0t0
private theorem n5281_0_0j1 : SpanFeatureComponent (atomOwner ⟨5281,by decide⟩) 128 (⟨134922961,209715200,by decide,by decide⟩ : ℚ) (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5281_0_0v (by simp) n5281_0_0t1
private theorem n5281_0_0j2 : SpanFeatureComponent (atomOwner ⟨5281,by decide⟩) 128 (⟨134922961,209715200,by decide,by decide⟩ : ℚ) (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5281_0_0v (by simp) n5281_0_0t2
private theorem n5281_0_0j3 : SpanFeatureComponent (atomOwner ⟨5281,by decide⟩) 128 (⟨134922961,209715200,by decide,by decide⟩ : ℚ) (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5281_0_0v (by simp) n5281_0_0t3
private theorem n5281_0_0j5 : SpanFeatureComponent (atomOwner ⟨5281,by decide⟩) 128 (⟨134922961,209715200,by decide,by decide⟩ : ℚ) (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5281_0_0v (by simp) n5281_0_0t5
private theorem n5281_0_0j6 : SpanFeatureComponent (atomOwner ⟨5281,by decide⟩) 128 (⟨134922961,209715200,by decide,by decide⟩ : ℚ) (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5281_0_0v (fun _ => activeSpan128) n5281_0_0t6
private theorem n5281_0_0j7 : SpanFeatureComponent (atomOwner ⟨5281,by decide⟩) 128 (⟨134922961,209715200,by decide,by decide⟩ : ℚ) (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5281_0_0v (by simp) n5281_0_0t7
private theorem n5281_0_0j8 : SpanFeatureComponent (atomOwner ⟨5281,by decide⟩) 128 (⟨134922961,209715200,by decide,by decide⟩ : ℚ) (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5281_0_0v (by simp) n5281_0_0t8
private theorem n5281_0_0j9 : SpanFeatureComponent (atomOwner ⟨5281,by decide⟩) 128 (⟨134922961,209715200,by decide,by decide⟩ : ℚ) (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5281_0_0v (by simp) n5281_0_0t9
private theorem n5281_0_0j4 : SpanFeatureComponent (atomOwner ⟨5281,by decide⟩) 128 (⟨134922961,209715200,by decide,by decide⟩ : ℚ) (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5281_valid endpointValue5282_valid endpointPass5281_4
private theorem n5281_0_0j10 : SpanFeatureComponent (atomOwner ⟨5281,by decide⟩) 128 (⟨134922961,209715200,by decide,by decide⟩ : ℚ) (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5281_valid endpointValue5282_valid endpointPass5281_10
theorem atomReplay5281 : Numerics.SpanFeatureBounds (atomOwner ⟨5281,by decide⟩) (atomSpan ⟨5281,by decide⟩) (atomLeft ⟨5281,by decide⟩) (atomRight ⟨5281,by decide⟩) := by
  have hs : atomSpan ⟨5281,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5281,by decide⟩ = (⟨134922961,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5281,by decide⟩ = (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5281_0_0j0
  · exact n5281_0_0j1
  · exact n5281_0_0j2
  · exact n5281_0_0j3
  · exact n5281_0_0j4
  · exact n5281_0_0j5
  · exact n5281_0_0j6
  · exact n5281_0_0j7
  · exact n5281_0_0j8
  · exact n5281_0_0j9
  · exact n5281_0_0j10
private theorem n5282_0_0j0 : SpanFeatureComponent (atomOwner ⟨5282,by decide⟩) 128 (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) (⟨455378041,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5282_0_0v (by simp) n5282_0_0t0
private theorem n5282_0_0j1 : SpanFeatureComponent (atomOwner ⟨5282,by decide⟩) 128 (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) (⟨455378041,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5282_0_0v (by simp) n5282_0_0t1
private theorem n5282_0_0j2 : SpanFeatureComponent (atomOwner ⟨5282,by decide⟩) 128 (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) (⟨455378041,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5282_0_0v (by simp) n5282_0_0t2
private theorem n5282_0_0j3 : SpanFeatureComponent (atomOwner ⟨5282,by decide⟩) 128 (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) (⟨455378041,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5282_0_0v (by simp) n5282_0_0t3
private theorem n5282_0_0j5 : SpanFeatureComponent (atomOwner ⟨5282,by decide⟩) 128 (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) (⟨455378041,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5282_0_0v (by simp) n5282_0_0t5
private theorem n5282_0_0j6 : SpanFeatureComponent (atomOwner ⟨5282,by decide⟩) 128 (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) (⟨455378041,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5282_0_0v (fun _ => activeSpan128) n5282_0_0t6
private theorem n5282_0_0j7 : SpanFeatureComponent (atomOwner ⟨5282,by decide⟩) 128 (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) (⟨455378041,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5282_0_0v (by simp) n5282_0_0t7
private theorem n5282_0_0j8 : SpanFeatureComponent (atomOwner ⟨5282,by decide⟩) 128 (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) (⟨455378041,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5282_0_0v (by simp) n5282_0_0t8
private theorem n5282_0_0j9 : SpanFeatureComponent (atomOwner ⟨5282,by decide⟩) 128 (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) (⟨455378041,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5282_0_0v (by simp) n5282_0_0t9
private theorem n5282_0_0j4 : SpanFeatureComponent (atomOwner ⟨5282,by decide⟩) 128 (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) (⟨455378041,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5282_valid endpointValue5283_valid endpointPass5282_4
private theorem n5282_0_0j10 : SpanFeatureComponent (atomOwner ⟨5282,by decide⟩) 128 (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) (⟨455378041,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5282_valid endpointValue5283_valid endpointPass5282_10
theorem atomReplay5282 : Numerics.SpanFeatureBounds (atomOwner ⟨5282,by decide⟩) (atomSpan ⟨5282,by decide⟩) (atomLeft ⟨5282,by decide⟩) (atomRight ⟨5282,by decide⟩) := by
  have hs : atomSpan ⟨5282,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5282,by decide⟩ = (⟨29143777373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5282,by decide⟩ = (⟨455378041,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5282_0_0j0
  · exact n5282_0_0j1
  · exact n5282_0_0j2
  · exact n5282_0_0j3
  · exact n5282_0_0j4
  · exact n5282_0_0j5
  · exact n5282_0_0j6
  · exact n5282_0_0j7
  · exact n5282_0_0j8
  · exact n5282_0_0j9
  · exact n5282_0_0j10
private theorem n5283_0_0j0 : SpanFeatureComponent (atomOwner ⟨5283,by decide⟩) 128 (⟨455378041,707788800,by decide,by decide⟩ : ℚ) (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5283_0_0v (by simp) n5283_0_0t0
private theorem n5283_0_0j1 : SpanFeatureComponent (atomOwner ⟨5283,by decide⟩) 128 (⟨455378041,707788800,by decide,by decide⟩ : ℚ) (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5283_0_0v (by simp) n5283_0_0t1
private theorem n5283_0_0j2 : SpanFeatureComponent (atomOwner ⟨5283,by decide⟩) 128 (⟨455378041,707788800,by decide,by decide⟩ : ℚ) (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5283_0_0v (by simp) n5283_0_0t2
private theorem n5283_0_0j3 : SpanFeatureComponent (atomOwner ⟨5283,by decide⟩) 128 (⟨455378041,707788800,by decide,by decide⟩ : ℚ) (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5283_0_0v (by simp) n5283_0_0t3
private theorem n5283_0_0j5 : SpanFeatureComponent (atomOwner ⟨5283,by decide⟩) 128 (⟨455378041,707788800,by decide,by decide⟩ : ℚ) (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5283_0_0v (by simp) n5283_0_0t5
private theorem n5283_0_0j6 : SpanFeatureComponent (atomOwner ⟨5283,by decide⟩) 128 (⟨455378041,707788800,by decide,by decide⟩ : ℚ) (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5283_0_0v (fun _ => activeSpan128) n5283_0_0t6
private theorem n5283_0_0j7 : SpanFeatureComponent (atomOwner ⟨5283,by decide⟩) 128 (⟨455378041,707788800,by decide,by decide⟩ : ℚ) (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5283_0_0v (by simp) n5283_0_0t7
private theorem n5283_0_0j8 : SpanFeatureComponent (atomOwner ⟨5283,by decide⟩) 128 (⟨455378041,707788800,by decide,by decide⟩ : ℚ) (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5283_0_0v (by simp) n5283_0_0t8
private theorem n5283_0_0j9 : SpanFeatureComponent (atomOwner ⟨5283,by decide⟩) 128 (⟨455378041,707788800,by decide,by decide⟩ : ℚ) (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5283_0_0v (by simp) n5283_0_0t9
private theorem n5283_0_0j4 : SpanFeatureComponent (atomOwner ⟨5283,by decide⟩) 128 (⟨455378041,707788800,by decide,by decide⟩ : ℚ) (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5283_valid endpointValue5284_valid endpointPass5283_4
private theorem n5283_0_0j10 : SpanFeatureComponent (atomOwner ⟨5283,by decide⟩) 128 (⟨455378041,707788800,by decide,by decide⟩ : ℚ) (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5283_valid endpointValue5284_valid endpointPass5283_10
theorem atomReplay5283 : Numerics.SpanFeatureBounds (atomOwner ⟨5283,by decide⟩) (atomSpan ⟨5283,by decide⟩) (atomLeft ⟨5283,by decide⟩) (atomRight ⟨5283,by decide⟩) := by
  have hs : atomSpan ⟨5283,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5283,by decide⟩ = (⟨455378041,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5283,by decide⟩ = (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5283_0_0j0
  · exact n5283_0_0j1
  · exact n5283_0_0j2
  · exact n5283_0_0j3
  · exact n5283_0_0j4
  · exact n5283_0_0j5
  · exact n5283_0_0j6
  · exact n5283_0_0j7
  · exact n5283_0_0j8
  · exact n5283_0_0j9
  · exact n5283_0_0j10
private theorem n5284_0_0j0 : SpanFeatureComponent (atomOwner ⟨5284,by decide⟩) 128 (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5284_0_0v (by simp) n5284_0_0t0
private theorem n5284_0_0j1 : SpanFeatureComponent (atomOwner ⟨5284,by decide⟩) 128 (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5284_0_0v (by simp) n5284_0_0t1
private theorem n5284_0_0j2 : SpanFeatureComponent (atomOwner ⟨5284,by decide⟩) 128 (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5284_0_0v (by simp) n5284_0_0t2
private theorem n5284_0_0j3 : SpanFeatureComponent (atomOwner ⟨5284,by decide⟩) 128 (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5284_0_0v (by simp) n5284_0_0t3
private theorem n5284_0_0j5 : SpanFeatureComponent (atomOwner ⟨5284,by decide⟩) 128 (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5284_0_0v (by simp) n5284_0_0t5
private theorem n5284_0_0j6 : SpanFeatureComponent (atomOwner ⟨5284,by decide⟩) 128 (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5284_0_0v (fun _ => activeSpan128) n5284_0_0t6
private theorem n5284_0_0j7 : SpanFeatureComponent (atomOwner ⟨5284,by decide⟩) 128 (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5284_0_0v (by simp) n5284_0_0t7
private theorem n5284_0_0j8 : SpanFeatureComponent (atomOwner ⟨5284,by decide⟩) 128 (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5284_0_0v (by simp) n5284_0_0t8
private theorem n5284_0_0j9 : SpanFeatureComponent (atomOwner ⟨5284,by decide⟩) 128 (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5284_0_0v (by simp) n5284_0_0t9
private theorem n5284_0_0j4 : SpanFeatureComponent (atomOwner ⟨5284,by decide⟩) 128 (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5284_valid endpointValue5285_valid endpointPass5284_4
private theorem n5284_0_0j10 : SpanFeatureComponent (atomOwner ⟨5284,by decide⟩) 128 (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5284_valid endpointValue5285_valid endpointPass5284_10
theorem atomReplay5284 : Numerics.SpanFeatureBounds (atomOwner ⟨5284,by decide⟩) (atomSpan ⟨5284,by decide⟩) (atomLeft ⟨5284,by decide⟩) (atomRight ⟨5284,by decide⟩) := by
  have hs : atomSpan ⟨5284,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5284,by decide⟩ = (⟨1079430049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5284,by decide⟩ = (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5284_0_0j0
  · exact n5284_0_0j1
  · exact n5284_0_0j2
  · exact n5284_0_0j3
  · exact n5284_0_0j4
  · exact n5284_0_0j5
  · exact n5284_0_0j6
  · exact n5284_0_0j7
  · exact n5284_0_0j8
  · exact n5284_0_0j9
  · exact n5284_0_0j10
private theorem n5285_0_0j0 : SpanFeatureComponent (atomOwner ⟨5285,by decide⟩) 128 (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5285_0_0v (by simp) n5285_0_0t0
private theorem n5285_0_0j1 : SpanFeatureComponent (atomOwner ⟨5285,by decide⟩) 128 (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5285_0_0v (by simp) n5285_0_0t1
private theorem n5285_0_0j2 : SpanFeatureComponent (atomOwner ⟨5285,by decide⟩) 128 (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5285_0_0v (by simp) n5285_0_0t2
private theorem n5285_0_0j3 : SpanFeatureComponent (atomOwner ⟨5285,by decide⟩) 128 (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5285_0_0v (by simp) n5285_0_0t3
private theorem n5285_0_0j5 : SpanFeatureComponent (atomOwner ⟨5285,by decide⟩) 128 (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5285_0_0v (by simp) n5285_0_0t5
private theorem n5285_0_0j6 : SpanFeatureComponent (atomOwner ⟨5285,by decide⟩) 128 (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5285_0_0v (fun _ => activeSpan128) n5285_0_0t6
private theorem n5285_0_0j7 : SpanFeatureComponent (atomOwner ⟨5285,by decide⟩) 128 (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5285_0_0v (by simp) n5285_0_0t7
private theorem n5285_0_0j8 : SpanFeatureComponent (atomOwner ⟨5285,by decide⟩) 128 (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5285_0_0v (by simp) n5285_0_0t8
private theorem n5285_0_0j9 : SpanFeatureComponent (atomOwner ⟨5285,by decide⟩) 128 (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5285_0_0v (by simp) n5285_0_0t9
private theorem n5285_0_0j4 : SpanFeatureComponent (atomOwner ⟨5285,by decide⟩) 128 (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5285_valid endpointValue5286_valid endpointPass5285_4
private theorem n5285_0_0j10 : SpanFeatureComponent (atomOwner ⟨5285,by decide⟩) 128 (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5285_valid endpointValue5286_valid endpointPass5285_10
theorem atomReplay5285 : Numerics.SpanFeatureBounds (atomOwner ⟨5285,by decide⟩) (atomSpan ⟨5285,by decide⟩) (atomLeft ⟨5285,by decide⟩) (atomRight ⟨5285,by decide⟩) := by
  have hs : atomSpan ⟨5285,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5285,by decide⟩ = (⟨3643128433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5285,by decide⟩ = (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5285_0_0j0
  · exact n5285_0_0j1
  · exact n5285_0_0j2
  · exact n5285_0_0j3
  · exact n5285_0_0j4
  · exact n5285_0_0j5
  · exact n5285_0_0j6
  · exact n5285_0_0j7
  · exact n5285_0_0j8
  · exact n5285_0_0j9
  · exact n5285_0_0j10
private theorem n5286_0_0j0 : SpanFeatureComponent (atomOwner ⟨5286,by decide⟩) 128 (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) (⟨32943,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5286_0_0v (by simp) n5286_0_0t0
private theorem n5286_0_0j1 : SpanFeatureComponent (atomOwner ⟨5286,by decide⟩) 128 (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) (⟨32943,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5286_0_0v (by simp) n5286_0_0t1
private theorem n5286_0_0j2 : SpanFeatureComponent (atomOwner ⟨5286,by decide⟩) 128 (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) (⟨32943,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5286_0_0v (by simp) n5286_0_0t2
private theorem n5286_0_0j3 : SpanFeatureComponent (atomOwner ⟨5286,by decide⟩) 128 (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) (⟨32943,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5286_0_0v (by simp) n5286_0_0t3
private theorem n5286_0_0j5 : SpanFeatureComponent (atomOwner ⟨5286,by decide⟩) 128 (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) (⟨32943,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5286_0_0v (by simp) n5286_0_0t5
private theorem n5286_0_0j6 : SpanFeatureComponent (atomOwner ⟨5286,by decide⟩) 128 (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) (⟨32943,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5286_0_0v (fun _ => activeSpan128) n5286_0_0t6
private theorem n5286_0_0j7 : SpanFeatureComponent (atomOwner ⟨5286,by decide⟩) 128 (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) (⟨32943,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5286_0_0v (by simp) n5286_0_0t7
private theorem n5286_0_0j8 : SpanFeatureComponent (atomOwner ⟨5286,by decide⟩) 128 (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) (⟨32943,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5286_0_0v (by simp) n5286_0_0t8
private theorem n5286_0_0j9 : SpanFeatureComponent (atomOwner ⟨5286,by decide⟩) 128 (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) (⟨32943,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5286_0_0v (by simp) n5286_0_0t9
private theorem n5286_0_0j4 : SpanFeatureComponent (atomOwner ⟨5286,by decide⟩) 128 (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) (⟨32943,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5286_valid endpointValue5287_valid endpointPass5286_4
private theorem n5286_0_0j10 : SpanFeatureComponent (atomOwner ⟨5286,by decide⟩) 128 (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) (⟨32943,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5286_valid endpointValue5287_valid endpointPass5286_10
theorem atomReplay5286 : Numerics.SpanFeatureBounds (atomOwner ⟨5286,by decide⟩) (atomSpan ⟨5286,by decide⟩) (atomLeft ⟨5286,by decide⟩) (atomRight ⟨5286,by decide⟩) := by
  have hs : atomSpan ⟨5286,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5286,by decide⟩ = (⟨29145443041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5286,by decide⟩ = (⟨32943,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5286_0_0j0
  · exact n5286_0_0j1
  · exact n5286_0_0j2
  · exact n5286_0_0j3
  · exact n5286_0_0j4
  · exact n5286_0_0j5
  · exact n5286_0_0j6
  · exact n5286_0_0j7
  · exact n5286_0_0j8
  · exact n5286_0_0j9
  · exact n5286_0_0j10
private theorem n5287_0_0j0 : SpanFeatureComponent (atomOwner ⟨5287,by decide⟩) 128 (⟨32943,51200,by decide,by decide⟩ : ℚ) (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5287_0_0v (by simp) n5287_0_0t0
private theorem n5287_0_0j1 : SpanFeatureComponent (atomOwner ⟨5287,by decide⟩) 128 (⟨32943,51200,by decide,by decide⟩ : ℚ) (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5287_0_0v (by simp) n5287_0_0t1
private theorem n5287_0_0j2 : SpanFeatureComponent (atomOwner ⟨5287,by decide⟩) 128 (⟨32943,51200,by decide,by decide⟩ : ℚ) (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5287_0_0v (by simp) n5287_0_0t2
private theorem n5287_0_0j3 : SpanFeatureComponent (atomOwner ⟨5287,by decide⟩) 128 (⟨32943,51200,by decide,by decide⟩ : ℚ) (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5287_0_0v (by simp) n5287_0_0t3
private theorem n5287_0_0j5 : SpanFeatureComponent (atomOwner ⟨5287,by decide⟩) 128 (⟨32943,51200,by decide,by decide⟩ : ℚ) (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5287_0_0v (by simp) n5287_0_0t5
private theorem n5287_0_0j6 : SpanFeatureComponent (atomOwner ⟨5287,by decide⟩) 128 (⟨32943,51200,by decide,by decide⟩ : ℚ) (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5287_0_0v (fun _ => activeSpan128) n5287_0_0t6
private theorem n5287_0_0j7 : SpanFeatureComponent (atomOwner ⟨5287,by decide⟩) 128 (⟨32943,51200,by decide,by decide⟩ : ℚ) (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5287_0_0v (by simp) n5287_0_0t7
private theorem n5287_0_0j8 : SpanFeatureComponent (atomOwner ⟨5287,by decide⟩) 128 (⟨32943,51200,by decide,by decide⟩ : ℚ) (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5287_0_0v (by simp) n5287_0_0t8
private theorem n5287_0_0j9 : SpanFeatureComponent (atomOwner ⟨5287,by decide⟩) 128 (⟨32943,51200,by decide,by decide⟩ : ℚ) (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5287_0_0v (by simp) n5287_0_0t9
private theorem n5287_0_0j4 : SpanFeatureComponent (atomOwner ⟨5287,by decide⟩) 128 (⟨32943,51200,by decide,by decide⟩ : ℚ) (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5287_valid endpointValue5288_valid endpointPass5287_4
private theorem n5287_0_0j10 : SpanFeatureComponent (atomOwner ⟨5287,by decide⟩) 128 (⟨32943,51200,by decide,by decide⟩ : ℚ) (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5287_valid endpointValue5288_valid endpointPass5287_10
theorem atomReplay5287 : Numerics.SpanFeatureBounds (atomOwner ⟨5287,by decide⟩) (atomSpan ⟨5287,by decide⟩) (atomLeft ⟨5287,by decide⟩) (atomRight ⟨5287,by decide⟩) := by
  have hs : atomSpan ⟨5287,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5287,by decide⟩ = (⟨32943,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5287,by decide⟩ = (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5287_0_0j0
  · exact n5287_0_0j1
  · exact n5287_0_0j2
  · exact n5287_0_0j3
  · exact n5287_0_0j4
  · exact n5287_0_0j5
  · exact n5287_0_0j6
  · exact n5287_0_0j7
  · exact n5287_0_0j8
  · exact n5287_0_0j9
  · exact n5287_0_0j10
private theorem n5288_0_0j0 : SpanFeatureComponent (atomOwner ⟨5288,by decide⟩) 128 (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5288_0_0v (by simp) n5288_0_0t0
private theorem n5288_0_0j1 : SpanFeatureComponent (atomOwner ⟨5288,by decide⟩) 128 (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5288_0_0v (by simp) n5288_0_0t1
private theorem n5288_0_0j2 : SpanFeatureComponent (atomOwner ⟨5288,by decide⟩) 128 (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5288_0_0v (by simp) n5288_0_0t2
private theorem n5288_0_0j3 : SpanFeatureComponent (atomOwner ⟨5288,by decide⟩) 128 (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5288_0_0v (by simp) n5288_0_0t3
private theorem n5288_0_0j5 : SpanFeatureComponent (atomOwner ⟨5288,by decide⟩) 128 (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5288_0_0v (by simp) n5288_0_0t5
private theorem n5288_0_0j6 : SpanFeatureComponent (atomOwner ⟨5288,by decide⟩) 128 (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5288_0_0v (fun _ => activeSpan128) n5288_0_0t6
private theorem n5288_0_0j7 : SpanFeatureComponent (atomOwner ⟨5288,by decide⟩) 128 (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5288_0_0v (by simp) n5288_0_0t7
private theorem n5288_0_0j8 : SpanFeatureComponent (atomOwner ⟨5288,by decide⟩) 128 (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5288_0_0v (by simp) n5288_0_0t8
private theorem n5288_0_0j9 : SpanFeatureComponent (atomOwner ⟨5288,by decide⟩) 128 (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5288_0_0v (by simp) n5288_0_0t9
private theorem n5288_0_0j4 : SpanFeatureComponent (atomOwner ⟨5288,by decide⟩) 128 (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5288_valid endpointValue5289_valid endpointPass5288_4
private theorem n5288_0_0j10 : SpanFeatureComponent (atomOwner ⟨5288,by decide⟩) 128 (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5288_valid endpointValue5289_valid endpointPass5288_10
theorem atomReplay5288 : Numerics.SpanFeatureBounds (atomOwner ⟨5288,by decide⟩) (atomSpan ⟨5288,by decide⟩) (atomLeft ⟨5288,by decide⟩) (atomRight ⟨5288,by decide⟩) := by
  have hs : atomSpan ⟨5288,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5288,by decide⟩ = (⟨29146272479,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5288,by decide⟩ = (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5288_0_0j0
  · exact n5288_0_0j1
  · exact n5288_0_0j2
  · exact n5288_0_0j3
  · exact n5288_0_0j4
  · exact n5288_0_0j5
  · exact n5288_0_0j6
  · exact n5288_0_0j7
  · exact n5288_0_0j8
  · exact n5288_0_0j9
  · exact n5288_0_0j10
private theorem n5289_0_0j0 : SpanFeatureComponent (atomOwner ⟨5289,by decide⟩) 128 (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5289_0_0v (by simp) n5289_0_0t0
private theorem n5289_0_0j1 : SpanFeatureComponent (atomOwner ⟨5289,by decide⟩) 128 (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5289_0_0v (by simp) n5289_0_0t1
private theorem n5289_0_0j2 : SpanFeatureComponent (atomOwner ⟨5289,by decide⟩) 128 (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5289_0_0v (by simp) n5289_0_0t2
private theorem n5289_0_0j3 : SpanFeatureComponent (atomOwner ⟨5289,by decide⟩) 128 (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5289_0_0v (by simp) n5289_0_0t3
private theorem n5289_0_0j5 : SpanFeatureComponent (atomOwner ⟨5289,by decide⟩) 128 (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5289_0_0v (by simp) n5289_0_0t5
private theorem n5289_0_0j6 : SpanFeatureComponent (atomOwner ⟨5289,by decide⟩) 128 (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5289_0_0v (fun _ => activeSpan128) n5289_0_0t6
private theorem n5289_0_0j7 : SpanFeatureComponent (atomOwner ⟨5289,by decide⟩) 128 (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5289_0_0v (by simp) n5289_0_0t7
private theorem n5289_0_0j8 : SpanFeatureComponent (atomOwner ⟨5289,by decide⟩) 128 (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5289_0_0v (by simp) n5289_0_0t8
private theorem n5289_0_0j9 : SpanFeatureComponent (atomOwner ⟨5289,by decide⟩) 128 (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5289_0_0v (by simp) n5289_0_0t9
private theorem n5289_0_0j4 : SpanFeatureComponent (atomOwner ⟨5289,by decide⟩) 128 (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5289_valid endpointValue5290_valid endpointPass5289_4
private theorem n5289_0_0j10 : SpanFeatureComponent (atomOwner ⟨5289,by decide⟩) 128 (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5289_valid endpointValue5290_valid endpointPass5289_10
theorem atomReplay5289 : Numerics.SpanFeatureBounds (atomOwner ⟨5289,by decide⟩) (atomSpan ⟨5289,by decide⟩) (atomLeft ⟨5289,by decide⟩) (atomRight ⟨5289,by decide⟩) := by
  have hs : atomSpan ⟨5289,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5289,by decide⟩ = (⟨3643335791,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5289,by decide⟩ = (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5289_0_0j0
  · exact n5289_0_0j1
  · exact n5289_0_0j2
  · exact n5289_0_0j3
  · exact n5289_0_0j4
  · exact n5289_0_0j5
  · exact n5289_0_0j6
  · exact n5289_0_0j7
  · exact n5289_0_0j8
  · exact n5289_0_0j9
  · exact n5289_0_0j10
private theorem n5290_0_0j0 : SpanFeatureComponent (atomOwner ⟨5290,by decide⟩) 128 (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) (⟨455429879,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5290_0_0v (by simp) n5290_0_0t0
private theorem n5290_0_0j1 : SpanFeatureComponent (atomOwner ⟨5290,by decide⟩) 128 (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) (⟨455429879,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5290_0_0v (by simp) n5290_0_0t1
private theorem n5290_0_0j2 : SpanFeatureComponent (atomOwner ⟨5290,by decide⟩) 128 (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) (⟨455429879,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5290_0_0v (by simp) n5290_0_0t2
private theorem n5290_0_0j3 : SpanFeatureComponent (atomOwner ⟨5290,by decide⟩) 128 (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) (⟨455429879,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5290_0_0v (by simp) n5290_0_0t3
private theorem n5290_0_0j5 : SpanFeatureComponent (atomOwner ⟨5290,by decide⟩) 128 (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) (⟨455429879,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5290_0_0v (by simp) n5290_0_0t5
private theorem n5290_0_0j6 : SpanFeatureComponent (atomOwner ⟨5290,by decide⟩) 128 (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) (⟨455429879,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5290_0_0v (fun _ => activeSpan128) n5290_0_0t6
private theorem n5290_0_0j7 : SpanFeatureComponent (atomOwner ⟨5290,by decide⟩) 128 (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) (⟨455429879,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5290_0_0v (by simp) n5290_0_0t7
private theorem n5290_0_0j8 : SpanFeatureComponent (atomOwner ⟨5290,by decide⟩) 128 (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) (⟨455429879,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5290_0_0v (by simp) n5290_0_0t8
private theorem n5290_0_0j9 : SpanFeatureComponent (atomOwner ⟨5290,by decide⟩) 128 (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) (⟨455429879,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5290_0_0v (by simp) n5290_0_0t9
private theorem n5290_0_0j4 : SpanFeatureComponent (atomOwner ⟨5290,by decide⟩) 128 (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) (⟨455429879,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5290_valid endpointValue5291_valid endpointPass5290_4
private theorem n5290_0_0j10 : SpanFeatureComponent (atomOwner ⟨5290,by decide⟩) 128 (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) (⟨455429879,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5290_valid endpointValue5291_valid endpointPass5290_10
theorem atomReplay5290 : Numerics.SpanFeatureBounds (atomOwner ⟨5290,by decide⟩) (atomSpan ⟨5290,by decide⟩) (atomLeft ⟨5290,by decide⟩) (atomRight ⟨5290,by decide⟩) := by
  have hs : atomSpan ⟨5290,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5290,by decide⟩ = (⟨1079522207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5290,by decide⟩ = (⟨455429879,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5290_0_0j0
  · exact n5290_0_0j1
  · exact n5290_0_0j2
  · exact n5290_0_0j3
  · exact n5290_0_0j4
  · exact n5290_0_0j5
  · exact n5290_0_0j6
  · exact n5290_0_0j7
  · exact n5290_0_0j8
  · exact n5290_0_0j9
  · exact n5290_0_0j10
private theorem n5291_0_0j0 : SpanFeatureComponent (atomOwner ⟨5291,by decide⟩) 128 (⟨455429879,707788800,by decide,by decide⟩ : ℚ) (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5291_0_0v (by simp) n5291_0_0t0
private theorem n5291_0_0j1 : SpanFeatureComponent (atomOwner ⟨5291,by decide⟩) 128 (⟨455429879,707788800,by decide,by decide⟩ : ℚ) (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5291_0_0v (by simp) n5291_0_0t1
private theorem n5291_0_0j2 : SpanFeatureComponent (atomOwner ⟨5291,by decide⟩) 128 (⟨455429879,707788800,by decide,by decide⟩ : ℚ) (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5291_0_0v (by simp) n5291_0_0t2
private theorem n5291_0_0j3 : SpanFeatureComponent (atomOwner ⟨5291,by decide⟩) 128 (⟨455429879,707788800,by decide,by decide⟩ : ℚ) (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5291_0_0v (by simp) n5291_0_0t3
private theorem n5291_0_0j5 : SpanFeatureComponent (atomOwner ⟨5291,by decide⟩) 128 (⟨455429879,707788800,by decide,by decide⟩ : ℚ) (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5291_0_0v (by simp) n5291_0_0t5
private theorem n5291_0_0j6 : SpanFeatureComponent (atomOwner ⟨5291,by decide⟩) 128 (⟨455429879,707788800,by decide,by decide⟩ : ℚ) (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5291_0_0v (fun _ => activeSpan128) n5291_0_0t6
private theorem n5291_0_0j7 : SpanFeatureComponent (atomOwner ⟨5291,by decide⟩) 128 (⟨455429879,707788800,by decide,by decide⟩ : ℚ) (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5291_0_0v (by simp) n5291_0_0t7
private theorem n5291_0_0j8 : SpanFeatureComponent (atomOwner ⟨5291,by decide⟩) 128 (⟨455429879,707788800,by decide,by decide⟩ : ℚ) (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5291_0_0v (by simp) n5291_0_0t8
private theorem n5291_0_0j9 : SpanFeatureComponent (atomOwner ⟨5291,by decide⟩) 128 (⟨455429879,707788800,by decide,by decide⟩ : ℚ) (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5291_0_0v (by simp) n5291_0_0t9
private theorem n5291_0_0j4 : SpanFeatureComponent (atomOwner ⟨5291,by decide⟩) 128 (⟨455429879,707788800,by decide,by decide⟩ : ℚ) (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5291_valid endpointValue5292_valid endpointPass5291_4
private theorem n5291_0_0j10 : SpanFeatureComponent (atomOwner ⟨5291,by decide⟩) 128 (⟨455429879,707788800,by decide,by decide⟩ : ℚ) (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5291_valid endpointValue5292_valid endpointPass5291_10
theorem atomReplay5291 : Numerics.SpanFeatureBounds (atomOwner ⟨5291,by decide⟩) (atomSpan ⟨5291,by decide⟩) (atomLeft ⟨5291,by decide⟩) (atomRight ⟨5291,by decide⟩) := by
  have hs : atomSpan ⟨5291,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5291,by decide⟩ = (⟨455429879,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5291,by decide⟩ = (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5291_0_0j0
  · exact n5291_0_0j1
  · exact n5291_0_0j2
  · exact n5291_0_0j3
  · exact n5291_0_0j4
  · exact n5291_0_0j5
  · exact n5291_0_0j6
  · exact n5291_0_0j7
  · exact n5291_0_0j8
  · exact n5291_0_0j9
  · exact n5291_0_0j10
private theorem n5292_0_0j0 : SpanFeatureComponent (atomOwner ⟨5292,by decide⟩) 128 (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) (⟨134945999,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5292_0_0v (by simp) n5292_0_0t0
private theorem n5292_0_0j1 : SpanFeatureComponent (atomOwner ⟨5292,by decide⟩) 128 (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) (⟨134945999,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5292_0_0v (by simp) n5292_0_0t1
private theorem n5292_0_0j2 : SpanFeatureComponent (atomOwner ⟨5292,by decide⟩) 128 (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) (⟨134945999,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5292_0_0v (by simp) n5292_0_0t2
private theorem n5292_0_0j3 : SpanFeatureComponent (atomOwner ⟨5292,by decide⟩) 128 (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) (⟨134945999,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5292_0_0v (by simp) n5292_0_0t3
private theorem n5292_0_0j5 : SpanFeatureComponent (atomOwner ⟨5292,by decide⟩) 128 (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) (⟨134945999,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5292_0_0v (by simp) n5292_0_0t5
private theorem n5292_0_0j6 : SpanFeatureComponent (atomOwner ⟨5292,by decide⟩) 128 (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) (⟨134945999,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5292_0_0v (fun _ => activeSpan128) n5292_0_0t6
private theorem n5292_0_0j7 : SpanFeatureComponent (atomOwner ⟨5292,by decide⟩) 128 (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) (⟨134945999,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5292_0_0v (by simp) n5292_0_0t7
private theorem n5292_0_0j8 : SpanFeatureComponent (atomOwner ⟨5292,by decide⟩) 128 (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) (⟨134945999,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5292_0_0v (by simp) n5292_0_0t8
private theorem n5292_0_0j9 : SpanFeatureComponent (atomOwner ⟨5292,by decide⟩) 128 (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) (⟨134945999,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5292_0_0v (by simp) n5292_0_0t9
private theorem n5292_0_0j4 : SpanFeatureComponent (atomOwner ⟨5292,by decide⟩) 128 (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) (⟨134945999,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5292_valid endpointValue5293_valid endpointPass5292_4
private theorem n5292_0_0j10 : SpanFeatureComponent (atomOwner ⟨5292,by decide⟩) 128 (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) (⟨134945999,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5292_valid endpointValue5293_valid endpointPass5292_10
theorem atomReplay5292 : Numerics.SpanFeatureBounds (atomOwner ⟨5292,by decide⟩) (atomSpan ⟨5292,by decide⟩) (atomLeft ⟨5292,by decide⟩) (atomRight ⟨5292,by decide⟩) := by
  have hs : atomSpan ⟨5292,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5292,by decide⟩ = (⟨29147924323,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5292,by decide⟩ = (⟨134945999,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5292_0_0j0
  · exact n5292_0_0j1
  · exact n5292_0_0j2
  · exact n5292_0_0j3
  · exact n5292_0_0j4
  · exact n5292_0_0j5
  · exact n5292_0_0j6
  · exact n5292_0_0j7
  · exact n5292_0_0j8
  · exact n5292_0_0j9
  · exact n5292_0_0j10
private theorem n5293_0_0j0 : SpanFeatureComponent (atomOwner ⟨5293,by decide⟩) 128 (⟨134945999,209715200,by decide,by decide⟩ : ℚ) (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5293_0_0v (by simp) n5293_0_0t0
private theorem n5293_0_0j1 : SpanFeatureComponent (atomOwner ⟨5293,by decide⟩) 128 (⟨134945999,209715200,by decide,by decide⟩ : ℚ) (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5293_0_0v (by simp) n5293_0_0t1
private theorem n5293_0_0j2 : SpanFeatureComponent (atomOwner ⟨5293,by decide⟩) 128 (⟨134945999,209715200,by decide,by decide⟩ : ℚ) (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5293_0_0v (by simp) n5293_0_0t2
private theorem n5293_0_0j3 : SpanFeatureComponent (atomOwner ⟨5293,by decide⟩) 128 (⟨134945999,209715200,by decide,by decide⟩ : ℚ) (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5293_0_0v (by simp) n5293_0_0t3
private theorem n5293_0_0j5 : SpanFeatureComponent (atomOwner ⟨5293,by decide⟩) 128 (⟨134945999,209715200,by decide,by decide⟩ : ℚ) (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5293_0_0v (by simp) n5293_0_0t5
private theorem n5293_0_0j6 : SpanFeatureComponent (atomOwner ⟨5293,by decide⟩) 128 (⟨134945999,209715200,by decide,by decide⟩ : ℚ) (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5293_0_0v (fun _ => activeSpan128) n5293_0_0t6
private theorem n5293_0_0j7 : SpanFeatureComponent (atomOwner ⟨5293,by decide⟩) 128 (⟨134945999,209715200,by decide,by decide⟩ : ℚ) (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5293_0_0v (by simp) n5293_0_0t7
private theorem n5293_0_0j8 : SpanFeatureComponent (atomOwner ⟨5293,by decide⟩) 128 (⟨134945999,209715200,by decide,by decide⟩ : ℚ) (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5293_0_0v (by simp) n5293_0_0t8
private theorem n5293_0_0j9 : SpanFeatureComponent (atomOwner ⟨5293,by decide⟩) 128 (⟨134945999,209715200,by decide,by decide⟩ : ℚ) (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5293_0_0v (by simp) n5293_0_0t9
private theorem n5293_0_0j4 : SpanFeatureComponent (atomOwner ⟨5293,by decide⟩) 128 (⟨134945999,209715200,by decide,by decide⟩ : ℚ) (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5293_valid endpointValue5294_valid endpointPass5293_4
private theorem n5293_0_0j10 : SpanFeatureComponent (atomOwner ⟨5293,by decide⟩) 128 (⟨134945999,209715200,by decide,by decide⟩ : ℚ) (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5293_valid endpointValue5294_valid endpointPass5293_10
theorem atomReplay5293 : Numerics.SpanFeatureBounds (atomOwner ⟨5293,by decide⟩) (atomSpan ⟨5293,by decide⟩) (atomLeft ⟨5293,by decide⟩) (atomRight ⟨5293,by decide⟩) := by
  have hs : atomSpan ⟨5293,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5293,by decide⟩ = (⟨134945999,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5293,by decide⟩ = (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5293_0_0j0
  · exact n5293_0_0j1
  · exact n5293_0_0j2
  · exact n5293_0_0j3
  · exact n5293_0_0j4
  · exact n5293_0_0j5
  · exact n5293_0_0j6
  · exact n5293_0_0j7
  · exact n5293_0_0j8
  · exact n5293_0_0j9
  · exact n5293_0_0j10
private theorem n5294_0_0j0 : SpanFeatureComponent (atomOwner ⟨5294,by decide⟩) 128 (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) (⟨56931947,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5294_0_0v (by simp) n5294_0_0t0
private theorem n5294_0_0j1 : SpanFeatureComponent (atomOwner ⟨5294,by decide⟩) 128 (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) (⟨56931947,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5294_0_0v (by simp) n5294_0_0t1
private theorem n5294_0_0j2 : SpanFeatureComponent (atomOwner ⟨5294,by decide⟩) 128 (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) (⟨56931947,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5294_0_0v (by simp) n5294_0_0t2
private theorem n5294_0_0j3 : SpanFeatureComponent (atomOwner ⟨5294,by decide⟩) 128 (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) (⟨56931947,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5294_0_0v (by simp) n5294_0_0t3
private theorem n5294_0_0j5 : SpanFeatureComponent (atomOwner ⟨5294,by decide⟩) 128 (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) (⟨56931947,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5294_0_0v (by simp) n5294_0_0t5
private theorem n5294_0_0j6 : SpanFeatureComponent (atomOwner ⟨5294,by decide⟩) 128 (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) (⟨56931947,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5294_0_0v (fun _ => activeSpan128) n5294_0_0t6
private theorem n5294_0_0j7 : SpanFeatureComponent (atomOwner ⟨5294,by decide⟩) 128 (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) (⟨56931947,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5294_0_0v (by simp) n5294_0_0t7
private theorem n5294_0_0j8 : SpanFeatureComponent (atomOwner ⟨5294,by decide⟩) 128 (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) (⟨56931947,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5294_0_0v (by simp) n5294_0_0t8
private theorem n5294_0_0j9 : SpanFeatureComponent (atomOwner ⟨5294,by decide⟩) 128 (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) (⟨56931947,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5294_0_0v (by simp) n5294_0_0t9
private theorem n5294_0_0j4 : SpanFeatureComponent (atomOwner ⟨5294,by decide⟩) 128 (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) (⟨56931947,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5294_valid endpointValue5295_valid endpointPass5294_4
private theorem n5294_0_0j10 : SpanFeatureComponent (atomOwner ⟨5294,by decide⟩) 128 (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) (⟨56931947,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5294_valid endpointValue5295_valid endpointPass5294_10
theorem atomReplay5294 : Numerics.SpanFeatureBounds (atomOwner ⟨5294,by decide⟩) (atomSpan ⟨5294,by decide⟩) (atomLeft ⟨5294,by decide⟩) (atomRight ⟨5294,by decide⟩) := by
  have hs : atomSpan ⟨5294,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5294,by decide⟩ = (⟨29148746633,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5294,by decide⟩ = (⟨56931947,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5294_0_0j0
  · exact n5294_0_0j1
  · exact n5294_0_0j2
  · exact n5294_0_0j3
  · exact n5294_0_0j4
  · exact n5294_0_0j5
  · exact n5294_0_0j6
  · exact n5294_0_0j7
  · exact n5294_0_0j8
  · exact n5294_0_0j9
  · exact n5294_0_0j10
private theorem n5295_0_0j0 : SpanFeatureComponent (atomOwner ⟨5295,by decide⟩) 128 (⟨56931947,88473600,by decide,by decide⟩ : ℚ) (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5295_0_0v (by simp) n5295_0_0t0
private theorem n5295_0_0j1 : SpanFeatureComponent (atomOwner ⟨5295,by decide⟩) 128 (⟨56931947,88473600,by decide,by decide⟩ : ℚ) (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5295_0_0v (by simp) n5295_0_0t1
private theorem n5295_0_0j2 : SpanFeatureComponent (atomOwner ⟨5295,by decide⟩) 128 (⟨56931947,88473600,by decide,by decide⟩ : ℚ) (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5295_0_0v (by simp) n5295_0_0t2
private theorem n5295_0_0j3 : SpanFeatureComponent (atomOwner ⟨5295,by decide⟩) 128 (⟨56931947,88473600,by decide,by decide⟩ : ℚ) (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5295_0_0v (by simp) n5295_0_0t3
private theorem n5295_0_0j5 : SpanFeatureComponent (atomOwner ⟨5295,by decide⟩) 128 (⟨56931947,88473600,by decide,by decide⟩ : ℚ) (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5295_0_0v (by simp) n5295_0_0t5
private theorem n5295_0_0j6 : SpanFeatureComponent (atomOwner ⟨5295,by decide⟩) 128 (⟨56931947,88473600,by decide,by decide⟩ : ℚ) (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5295_0_0v (fun _ => activeSpan128) n5295_0_0t6
private theorem n5295_0_0j7 : SpanFeatureComponent (atomOwner ⟨5295,by decide⟩) 128 (⟨56931947,88473600,by decide,by decide⟩ : ℚ) (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5295_0_0v (by simp) n5295_0_0t7
private theorem n5295_0_0j8 : SpanFeatureComponent (atomOwner ⟨5295,by decide⟩) 128 (⟨56931947,88473600,by decide,by decide⟩ : ℚ) (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5295_0_0v (by simp) n5295_0_0t8
private theorem n5295_0_0j9 : SpanFeatureComponent (atomOwner ⟨5295,by decide⟩) 128 (⟨56931947,88473600,by decide,by decide⟩ : ℚ) (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5295_0_0v (by simp) n5295_0_0t9
private theorem n5295_0_0j4 : SpanFeatureComponent (atomOwner ⟨5295,by decide⟩) 128 (⟨56931947,88473600,by decide,by decide⟩ : ℚ) (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5295_valid endpointValue5296_valid endpointPass5295_4
private theorem n5295_0_0j10 : SpanFeatureComponent (atomOwner ⟨5295,by decide⟩) 128 (⟨56931947,88473600,by decide,by decide⟩ : ℚ) (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5295_valid endpointValue5296_valid endpointPass5295_10
theorem atomReplay5295 : Numerics.SpanFeatureBounds (atomOwner ⟨5295,by decide⟩) (atomSpan ⟨5295,by decide⟩) (atomLeft ⟨5295,by decide⟩) (atomRight ⟨5295,by decide⟩) := by
  have hs : atomSpan ⟨5295,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5295,by decide⟩ = (⟨56931947,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5295,by decide⟩ = (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5295_0_0j0
  · exact n5295_0_0j1
  · exact n5295_0_0j2
  · exact n5295_0_0j3
  · exact n5295_0_0j4
  · exact n5295_0_0j5
  · exact n5295_0_0j6
  · exact n5295_0_0j7
  · exact n5295_0_0j8
  · exact n5295_0_0j9
  · exact n5295_0_0j10
private theorem n5296_0_0j0 : SpanFeatureComponent (atomOwner ⟨5296,by decide⟩) 128 (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5296_0_0v (by simp) n5296_0_0t0
private theorem n5296_0_0j1 : SpanFeatureComponent (atomOwner ⟨5296,by decide⟩) 128 (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5296_0_0v (by simp) n5296_0_0t1
private theorem n5296_0_0j2 : SpanFeatureComponent (atomOwner ⟨5296,by decide⟩) 128 (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5296_0_0v (by simp) n5296_0_0t2
private theorem n5296_0_0j3 : SpanFeatureComponent (atomOwner ⟨5296,by decide⟩) 128 (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5296_0_0v (by simp) n5296_0_0t3
private theorem n5296_0_0j5 : SpanFeatureComponent (atomOwner ⟨5296,by decide⟩) 128 (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5296_0_0v (by simp) n5296_0_0t5
private theorem n5296_0_0j6 : SpanFeatureComponent (atomOwner ⟨5296,by decide⟩) 128 (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5296_0_0v (fun _ => activeSpan128) n5296_0_0t6
private theorem n5296_0_0j7 : SpanFeatureComponent (atomOwner ⟨5296,by decide⟩) 128 (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5296_0_0v (by simp) n5296_0_0t7
private theorem n5296_0_0j8 : SpanFeatureComponent (atomOwner ⟨5296,by decide⟩) 128 (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5296_0_0v (by simp) n5296_0_0t8
private theorem n5296_0_0j9 : SpanFeatureComponent (atomOwner ⟨5296,by decide⟩) 128 (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5296_0_0v (by simp) n5296_0_0t9
private theorem n5296_0_0j4 : SpanFeatureComponent (atomOwner ⟨5296,by decide⟩) 128 (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5296_valid endpointValue5297_valid endpointPass5296_4
private theorem n5296_0_0j10 : SpanFeatureComponent (atomOwner ⟨5296,by decide⟩) 128 (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5296_valid endpointValue5297_valid endpointPass5296_10
theorem atomReplay5296 : Numerics.SpanFeatureBounds (atomOwner ⟨5296,by decide⟩) (atomSpan ⟨5296,by decide⟩) (atomLeft ⟨5296,by decide⟩) (atomRight ⟨5296,by decide⟩) := by
  have hs : atomSpan ⟨5296,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5296,by decide⟩ = (⟨1079613573,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5296,by decide⟩ = (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5296_0_0j0
  · exact n5296_0_0j1
  · exact n5296_0_0j2
  · exact n5296_0_0j3
  · exact n5296_0_0j4
  · exact n5296_0_0j5
  · exact n5296_0_0j6
  · exact n5296_0_0j7
  · exact n5296_0_0j8
  · exact n5296_0_0j9
  · exact n5296_0_0j10
private theorem n5297_0_0j0 : SpanFeatureComponent (atomOwner ⟨5297,by decide⟩) 128 (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5297_0_0v (by simp) n5297_0_0t0
private theorem n5297_0_0j1 : SpanFeatureComponent (atomOwner ⟨5297,by decide⟩) 128 (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5297_0_0v (by simp) n5297_0_0t1
private theorem n5297_0_0j2 : SpanFeatureComponent (atomOwner ⟨5297,by decide⟩) 128 (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5297_0_0v (by simp) n5297_0_0t2
private theorem n5297_0_0j3 : SpanFeatureComponent (atomOwner ⟨5297,by decide⟩) 128 (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5297_0_0v (by simp) n5297_0_0t3
private theorem n5297_0_0j5 : SpanFeatureComponent (atomOwner ⟨5297,by decide⟩) 128 (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5297_0_0v (by simp) n5297_0_0t5
private theorem n5297_0_0j6 : SpanFeatureComponent (atomOwner ⟨5297,by decide⟩) 128 (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5297_0_0v (fun _ => activeSpan128) n5297_0_0t6
private theorem n5297_0_0j7 : SpanFeatureComponent (atomOwner ⟨5297,by decide⟩) 128 (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5297_0_0v (by simp) n5297_0_0t7
private theorem n5297_0_0j8 : SpanFeatureComponent (atomOwner ⟨5297,by decide⟩) 128 (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5297_0_0v (by simp) n5297_0_0t8
private theorem n5297_0_0j9 : SpanFeatureComponent (atomOwner ⟨5297,by decide⟩) 128 (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5297_0_0v (by simp) n5297_0_0t9
private theorem n5297_0_0j4 : SpanFeatureComponent (atomOwner ⟨5297,by decide⟩) 128 (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5297_valid endpointValue5298_valid endpointPass5297_4
private theorem n5297_0_0j10 : SpanFeatureComponent (atomOwner ⟨5297,by decide⟩) 128 (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5297_valid endpointValue5298_valid endpointPass5297_10
theorem atomReplay5297 : Numerics.SpanFeatureBounds (atomOwner ⟨5297,by decide⟩) (atomSpan ⟨5297,by decide⟩) (atomLeft ⟨5297,by decide⟩) (atomRight ⟨5297,by decide⟩) := by
  have hs : atomSpan ⟨5297,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5297,by decide⟩ = (⟨3643746931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5297,by decide⟩ = (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5297_0_0j0
  · exact n5297_0_0j1
  · exact n5297_0_0j2
  · exact n5297_0_0j3
  · exact n5297_0_0j4
  · exact n5297_0_0j5
  · exact n5297_0_0j6
  · exact n5297_0_0j7
  · exact n5297_0_0j8
  · exact n5297_0_0j9
  · exact n5297_0_0j10
private theorem n5298_0_0j0 : SpanFeatureComponent (atomOwner ⟨5298,by decide⟩) 128 (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) (⟨16869671,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5298_0_0v (by simp) n5298_0_0t0
private theorem n5298_0_0j1 : SpanFeatureComponent (atomOwner ⟨5298,by decide⟩) 128 (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) (⟨16869671,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5298_0_0v (by simp) n5298_0_0t1
private theorem n5298_0_0j2 : SpanFeatureComponent (atomOwner ⟨5298,by decide⟩) 128 (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) (⟨16869671,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5298_0_0v (by simp) n5298_0_0t2
private theorem n5298_0_0j3 : SpanFeatureComponent (atomOwner ⟨5298,by decide⟩) 128 (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) (⟨16869671,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5298_0_0v (by simp) n5298_0_0t3
private theorem n5298_0_0j5 : SpanFeatureComponent (atomOwner ⟨5298,by decide⟩) 128 (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) (⟨16869671,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5298_0_0v (by simp) n5298_0_0t5
private theorem n5298_0_0j6 : SpanFeatureComponent (atomOwner ⟨5298,by decide⟩) 128 (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) (⟨16869671,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5298_0_0v (fun _ => activeSpan128) n5298_0_0t6
private theorem n5298_0_0j7 : SpanFeatureComponent (atomOwner ⟨5298,by decide⟩) 128 (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) (⟨16869671,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5298_0_0v (by simp) n5298_0_0t7
private theorem n5298_0_0j8 : SpanFeatureComponent (atomOwner ⟨5298,by decide⟩) 128 (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) (⟨16869671,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5298_0_0v (by simp) n5298_0_0t8
private theorem n5298_0_0j9 : SpanFeatureComponent (atomOwner ⟨5298,by decide⟩) 128 (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) (⟨16869671,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5298_0_0v (by simp) n5298_0_0t9
private theorem n5298_0_0j4 : SpanFeatureComponent (atomOwner ⟨5298,by decide⟩) 128 (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) (⟨16869671,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5298_valid endpointValue5299_valid endpointPass5298_4
private theorem n5298_0_0j10 : SpanFeatureComponent (atomOwner ⟨5298,by decide⟩) 128 (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) (⟨16869671,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5298_valid endpointValue5299_valid endpointPass5298_10
theorem atomReplay5298 : Numerics.SpanFeatureBounds (atomOwner ⟨5298,by decide⟩) (atomSpan ⟨5298,by decide⟩) (atomLeft ⟨5298,by decide⟩) (atomRight ⟨5298,by decide⟩) := by
  have hs : atomSpan ⟨5298,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5298,by decide⟩ = (⟨29150383789,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5298,by decide⟩ = (⟨16869671,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5298_0_0j0
  · exact n5298_0_0j1
  · exact n5298_0_0j2
  · exact n5298_0_0j3
  · exact n5298_0_0j4
  · exact n5298_0_0j5
  · exact n5298_0_0j6
  · exact n5298_0_0j7
  · exact n5298_0_0j8
  · exact n5298_0_0j9
  · exact n5298_0_0j10
private theorem n5299_0_0j0 : SpanFeatureComponent (atomOwner ⟨5299,by decide⟩) 128 (⟨16869671,26214400,by decide,by decide⟩ : ℚ) (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5299_0_0v (by simp) n5299_0_0t0
private theorem n5299_0_0j1 : SpanFeatureComponent (atomOwner ⟨5299,by decide⟩) 128 (⟨16869671,26214400,by decide,by decide⟩ : ℚ) (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5299_0_0v (by simp) n5299_0_0t1
private theorem n5299_0_0j2 : SpanFeatureComponent (atomOwner ⟨5299,by decide⟩) 128 (⟨16869671,26214400,by decide,by decide⟩ : ℚ) (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5299_0_0v (by simp) n5299_0_0t2
private theorem n5299_0_0j3 : SpanFeatureComponent (atomOwner ⟨5299,by decide⟩) 128 (⟨16869671,26214400,by decide,by decide⟩ : ℚ) (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5299_0_0v (by simp) n5299_0_0t3
private theorem n5299_0_0j5 : SpanFeatureComponent (atomOwner ⟨5299,by decide⟩) 128 (⟨16869671,26214400,by decide,by decide⟩ : ℚ) (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5299_0_0v (by simp) n5299_0_0t5
private theorem n5299_0_0j6 : SpanFeatureComponent (atomOwner ⟨5299,by decide⟩) 128 (⟨16869671,26214400,by decide,by decide⟩ : ℚ) (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5299_0_0v (fun _ => activeSpan128) n5299_0_0t6
private theorem n5299_0_0j7 : SpanFeatureComponent (atomOwner ⟨5299,by decide⟩) 128 (⟨16869671,26214400,by decide,by decide⟩ : ℚ) (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5299_0_0v (by simp) n5299_0_0t7
private theorem n5299_0_0j8 : SpanFeatureComponent (atomOwner ⟨5299,by decide⟩) 128 (⟨16869671,26214400,by decide,by decide⟩ : ℚ) (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5299_0_0v (by simp) n5299_0_0t8
private theorem n5299_0_0j9 : SpanFeatureComponent (atomOwner ⟨5299,by decide⟩) 128 (⟨16869671,26214400,by decide,by decide⟩ : ℚ) (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5299_0_0v (by simp) n5299_0_0t9
private theorem n5299_0_0j4 : SpanFeatureComponent (atomOwner ⟨5299,by decide⟩) 128 (⟨16869671,26214400,by decide,by decide⟩ : ℚ) (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5299_valid endpointValue5300_valid endpointPass5299_4
private theorem n5299_0_0j10 : SpanFeatureComponent (atomOwner ⟨5299,by decide⟩) 128 (⟨16869671,26214400,by decide,by decide⟩ : ℚ) (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5299_valid endpointValue5300_valid endpointPass5299_10
theorem atomReplay5299 : Numerics.SpanFeatureBounds (atomOwner ⟨5299,by decide⟩) (atomSpan ⟨5299,by decide⟩) (atomLeft ⟨5299,by decide⟩) (atomRight ⟨5299,by decide⟩) := by
  have hs : atomSpan ⟨5299,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5299,by decide⟩ = (⟨16869671,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5299,by decide⟩ = (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5299_0_0j0
  · exact n5299_0_0j1
  · exact n5299_0_0j2
  · exact n5299_0_0j3
  · exact n5299_0_0j4
  · exact n5299_0_0j5
  · exact n5299_0_0j6
  · exact n5299_0_0j7
  · exact n5299_0_0j8
  · exact n5299_0_0j9
  · exact n5299_0_0j10
private theorem n5300_0_0j0 : SpanFeatureComponent (atomOwner ⟨5300,by decide⟩) 128 (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5300_0_0v (by simp) n5300_0_0t0
private theorem n5300_0_0j1 : SpanFeatureComponent (atomOwner ⟨5300,by decide⟩) 128 (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5300_0_0v (by simp) n5300_0_0t1
private theorem n5300_0_0j2 : SpanFeatureComponent (atomOwner ⟨5300,by decide⟩) 128 (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5300_0_0v (by simp) n5300_0_0t2
private theorem n5300_0_0j3 : SpanFeatureComponent (atomOwner ⟨5300,by decide⟩) 128 (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5300_0_0v (by simp) n5300_0_0t3
private theorem n5300_0_0j5 : SpanFeatureComponent (atomOwner ⟨5300,by decide⟩) 128 (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5300_0_0v (by simp) n5300_0_0t5
private theorem n5300_0_0j6 : SpanFeatureComponent (atomOwner ⟨5300,by decide⟩) 128 (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5300_0_0v (fun _ => activeSpan128) n5300_0_0t6
private theorem n5300_0_0j7 : SpanFeatureComponent (atomOwner ⟨5300,by decide⟩) 128 (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5300_0_0v (by simp) n5300_0_0t7
private theorem n5300_0_0j8 : SpanFeatureComponent (atomOwner ⟨5300,by decide⟩) 128 (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5300_0_0v (by simp) n5300_0_0t8
private theorem n5300_0_0j9 : SpanFeatureComponent (atomOwner ⟨5300,by decide⟩) 128 (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5300_0_0v (by simp) n5300_0_0t9
private theorem n5300_0_0j4 : SpanFeatureComponent (atomOwner ⟨5300,by decide⟩) 128 (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5300_valid endpointValue5301_valid endpointPass5300_4
private theorem n5300_0_0j10 : SpanFeatureComponent (atomOwner ⟨5300,by decide⟩) 128 (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5300_valid endpointValue5301_valid endpointPass5300_10
theorem atomReplay5300 : Numerics.SpanFeatureBounds (atomOwner ⟨5300,by decide⟩) (atomSpan ⟨5300,by decide⟩) (atomLeft ⟨5300,by decide⟩) (atomRight ⟨5300,by decide⟩) := by
  have hs : atomSpan ⟨5300,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5300,by decide⟩ = (⟨29151198539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5300,by decide⟩ = (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5300_0_0j0
  · exact n5300_0_0j1
  · exact n5300_0_0j2
  · exact n5300_0_0j3
  · exact n5300_0_0j4
  · exact n5300_0_0j5
  · exact n5300_0_0j6
  · exact n5300_0_0j7
  · exact n5300_0_0j8
  · exact n5300_0_0j9
  · exact n5300_0_0j10
private theorem n5301_0_0j0 : SpanFeatureComponent (atomOwner ⟨5301,by decide⟩) 128 (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5301_0_0v (by simp) n5301_0_0t0
private theorem n5301_0_0j1 : SpanFeatureComponent (atomOwner ⟨5301,by decide⟩) 128 (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5301_0_0v (by simp) n5301_0_0t1
private theorem n5301_0_0j2 : SpanFeatureComponent (atomOwner ⟨5301,by decide⟩) 128 (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5301_0_0v (by simp) n5301_0_0t2
private theorem n5301_0_0j3 : SpanFeatureComponent (atomOwner ⟨5301,by decide⟩) 128 (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5301_0_0v (by simp) n5301_0_0t3
private theorem n5301_0_0j5 : SpanFeatureComponent (atomOwner ⟨5301,by decide⟩) 128 (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5301_0_0v (by simp) n5301_0_0t5
private theorem n5301_0_0j6 : SpanFeatureComponent (atomOwner ⟨5301,by decide⟩) 128 (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5301_0_0v (fun _ => activeSpan128) n5301_0_0t6
private theorem n5301_0_0j7 : SpanFeatureComponent (atomOwner ⟨5301,by decide⟩) 128 (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5301_0_0v (by simp) n5301_0_0t7
private theorem n5301_0_0j8 : SpanFeatureComponent (atomOwner ⟨5301,by decide⟩) 128 (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5301_0_0v (by simp) n5301_0_0t8
private theorem n5301_0_0j9 : SpanFeatureComponent (atomOwner ⟨5301,by decide⟩) 128 (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5301_0_0v (by simp) n5301_0_0t9
private theorem n5301_0_0j4 : SpanFeatureComponent (atomOwner ⟨5301,by decide⟩) 128 (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5301_valid endpointValue5302_valid endpointPass5301_4
private theorem n5301_0_0j10 : SpanFeatureComponent (atomOwner ⟨5301,by decide⟩) 128 (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5301_valid endpointValue5302_valid endpointPass5301_10
theorem atomReplay5301 : Numerics.SpanFeatureBounds (atomOwner ⟨5301,by decide⟩) (atomSpan ⟨5301,by decide⟩) (atomLeft ⟨5301,by decide⟩) (atomRight ⟨5301,by decide⟩) := by
  have hs : atomSpan ⟨5301,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5301,by decide⟩ = (⟨3643950617,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5301,by decide⟩ = (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5301_0_0j0
  · exact n5301_0_0j1
  · exact n5301_0_0j2
  · exact n5301_0_0j3
  · exact n5301_0_0j4
  · exact n5301_0_0j5
  · exact n5301_0_0j6
  · exact n5301_0_0j7
  · exact n5301_0_0j8
  · exact n5301_0_0j9
  · exact n5301_0_0j10
private theorem n5302_0_0j0 : SpanFeatureComponent (atomOwner ⟨5302,by decide⟩) 128 (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) (⟨7117289,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5302_0_0v (by simp) n5302_0_0t0
private theorem n5302_0_0j1 : SpanFeatureComponent (atomOwner ⟨5302,by decide⟩) 128 (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) (⟨7117289,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5302_0_0v (by simp) n5302_0_0t1
private theorem n5302_0_0j2 : SpanFeatureComponent (atomOwner ⟨5302,by decide⟩) 128 (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) (⟨7117289,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5302_0_0v (by simp) n5302_0_0t2
private theorem n5302_0_0j3 : SpanFeatureComponent (atomOwner ⟨5302,by decide⟩) 128 (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) (⟨7117289,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5302_0_0v (by simp) n5302_0_0t3
private theorem n5302_0_0j5 : SpanFeatureComponent (atomOwner ⟨5302,by decide⟩) 128 (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) (⟨7117289,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5302_0_0v (by simp) n5302_0_0t5
private theorem n5302_0_0j6 : SpanFeatureComponent (atomOwner ⟨5302,by decide⟩) 128 (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) (⟨7117289,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5302_0_0v (fun _ => activeSpan128) n5302_0_0t6
private theorem n5302_0_0j7 : SpanFeatureComponent (atomOwner ⟨5302,by decide⟩) 128 (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) (⟨7117289,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5302_0_0v (by simp) n5302_0_0t7
private theorem n5302_0_0j8 : SpanFeatureComponent (atomOwner ⟨5302,by decide⟩) 128 (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) (⟨7117289,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5302_0_0v (by simp) n5302_0_0t8
private theorem n5302_0_0j9 : SpanFeatureComponent (atomOwner ⟨5302,by decide⟩) 128 (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) (⟨7117289,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5302_0_0v (by simp) n5302_0_0t9
private theorem n5302_0_0j4 : SpanFeatureComponent (atomOwner ⟨5302,by decide⟩) 128 (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) (⟨7117289,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5302_valid endpointValue5303_valid endpointPass5302_4
private theorem n5302_0_0j10 : SpanFeatureComponent (atomOwner ⟨5302,by decide⟩) 128 (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) (⟨7117289,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5302_valid endpointValue5303_valid endpointPass5302_10
theorem atomReplay5302 : Numerics.SpanFeatureBounds (atomOwner ⟨5302,by decide⟩) (atomSpan ⟨5302,by decide⟩) (atomLeft ⟨5302,by decide⟩) (atomRight ⟨5302,by decide⟩) := by
  have hs : atomSpan ⟨5302,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5302,by decide⟩ = (⟨1079704099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5302,by decide⟩ = (⟨7117289,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5302_0_0j0
  · exact n5302_0_0j1
  · exact n5302_0_0j2
  · exact n5302_0_0j3
  · exact n5302_0_0j4
  · exact n5302_0_0j5
  · exact n5302_0_0j6
  · exact n5302_0_0j7
  · exact n5302_0_0j8
  · exact n5302_0_0j9
  · exact n5302_0_0j10
private theorem n5303_0_0j0 : SpanFeatureComponent (atomOwner ⟨5303,by decide⟩) 128 (⟨7117289,11059200,by decide,by decide⟩ : ℚ) (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5303_0_0v (by simp) n5303_0_0t0
private theorem n5303_0_0j1 : SpanFeatureComponent (atomOwner ⟨5303,by decide⟩) 128 (⟨7117289,11059200,by decide,by decide⟩ : ℚ) (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5303_0_0v (by simp) n5303_0_0t1
private theorem n5303_0_0j2 : SpanFeatureComponent (atomOwner ⟨5303,by decide⟩) 128 (⟨7117289,11059200,by decide,by decide⟩ : ℚ) (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5303_0_0v (by simp) n5303_0_0t2
private theorem n5303_0_0j3 : SpanFeatureComponent (atomOwner ⟨5303,by decide⟩) 128 (⟨7117289,11059200,by decide,by decide⟩ : ℚ) (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5303_0_0v (by simp) n5303_0_0t3
private theorem n5303_0_0j5 : SpanFeatureComponent (atomOwner ⟨5303,by decide⟩) 128 (⟨7117289,11059200,by decide,by decide⟩ : ℚ) (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5303_0_0v (by simp) n5303_0_0t5
private theorem n5303_0_0j6 : SpanFeatureComponent (atomOwner ⟨5303,by decide⟩) 128 (⟨7117289,11059200,by decide,by decide⟩ : ℚ) (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5303_0_0v (fun _ => activeSpan128) n5303_0_0t6
private theorem n5303_0_0j7 : SpanFeatureComponent (atomOwner ⟨5303,by decide⟩) 128 (⟨7117289,11059200,by decide,by decide⟩ : ℚ) (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5303_0_0v (by simp) n5303_0_0t7
private theorem n5303_0_0j8 : SpanFeatureComponent (atomOwner ⟨5303,by decide⟩) 128 (⟨7117289,11059200,by decide,by decide⟩ : ℚ) (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5303_0_0v (by simp) n5303_0_0t8
private theorem n5303_0_0j9 : SpanFeatureComponent (atomOwner ⟨5303,by decide⟩) 128 (⟨7117289,11059200,by decide,by decide⟩ : ℚ) (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5303_0_0v (by simp) n5303_0_0t9
private theorem n5303_0_0j4 : SpanFeatureComponent (atomOwner ⟨5303,by decide⟩) 128 (⟨7117289,11059200,by decide,by decide⟩ : ℚ) (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5303_valid endpointValue5304_valid endpointPass5303_4
private theorem n5303_0_0j10 : SpanFeatureComponent (atomOwner ⟨5303,by decide⟩) 128 (⟨7117289,11059200,by decide,by decide⟩ : ℚ) (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5303_valid endpointValue5304_valid endpointPass5303_10
theorem atomReplay5303 : Numerics.SpanFeatureBounds (atomOwner ⟨5303,by decide⟩) (atomSpan ⟨5303,by decide⟩) (atomLeft ⟨5303,by decide⟩) (atomRight ⟨5303,by decide⟩) := by
  have hs : atomSpan ⟨5303,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5303,by decide⟩ = (⟨7117289,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5303,by decide⟩ = (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5303_0_0j0
  · exact n5303_0_0j1
  · exact n5303_0_0j2
  · exact n5303_0_0j3
  · exact n5303_0_0j4
  · exact n5303_0_0j5
  · exact n5303_0_0j6
  · exact n5303_0_0j7
  · exact n5303_0_0j8
  · exact n5303_0_0j9
  · exact n5303_0_0j10
private theorem n5304_0_0j0 : SpanFeatureComponent (atomOwner ⟨5304,by decide⟩) 128 (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) (⟨134968629,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5304_0_0v (by simp) n5304_0_0t0
private theorem n5304_0_0j1 : SpanFeatureComponent (atomOwner ⟨5304,by decide⟩) 128 (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) (⟨134968629,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5304_0_0v (by simp) n5304_0_0t1
private theorem n5304_0_0j2 : SpanFeatureComponent (atomOwner ⟨5304,by decide⟩) 128 (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) (⟨134968629,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5304_0_0v (by simp) n5304_0_0t2
private theorem n5304_0_0j3 : SpanFeatureComponent (atomOwner ⟨5304,by decide⟩) 128 (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) (⟨134968629,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5304_0_0v (by simp) n5304_0_0t3
private theorem n5304_0_0j5 : SpanFeatureComponent (atomOwner ⟨5304,by decide⟩) 128 (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) (⟨134968629,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5304_0_0v (by simp) n5304_0_0t5
private theorem n5304_0_0j6 : SpanFeatureComponent (atomOwner ⟨5304,by decide⟩) 128 (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) (⟨134968629,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5304_0_0v (fun _ => activeSpan128) n5304_0_0t6
private theorem n5304_0_0j7 : SpanFeatureComponent (atomOwner ⟨5304,by decide⟩) 128 (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) (⟨134968629,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5304_0_0v (by simp) n5304_0_0t7
private theorem n5304_0_0j8 : SpanFeatureComponent (atomOwner ⟨5304,by decide⟩) 128 (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) (⟨134968629,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5304_0_0v (by simp) n5304_0_0t8
private theorem n5304_0_0j9 : SpanFeatureComponent (atomOwner ⟨5304,by decide⟩) 128 (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) (⟨134968629,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5304_0_0v (by simp) n5304_0_0t9
private theorem n5304_0_0j4 : SpanFeatureComponent (atomOwner ⟨5304,by decide⟩) 128 (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) (⟨134968629,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5304_valid endpointValue5305_valid endpointPass5304_4
private theorem n5304_0_0j10 : SpanFeatureComponent (atomOwner ⟨5304,by decide⟩) 128 (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) (⟨134968629,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5304_valid endpointValue5305_valid endpointPass5304_10
theorem atomReplay5304 : Numerics.SpanFeatureBounds (atomOwner ⟨5304,by decide⟩) (atomSpan ⟨5304,by decide⟩) (atomLeft ⟨5304,by decide⟩) (atomRight ⟨5304,by decide⟩) := by
  have hs : atomSpan ⟨5304,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5304,by decide⟩ = (⟨29152820143,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5304,by decide⟩ = (⟨134968629,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5304_0_0j0
  · exact n5304_0_0j1
  · exact n5304_0_0j2
  · exact n5304_0_0j3
  · exact n5304_0_0j4
  · exact n5304_0_0j5
  · exact n5304_0_0j6
  · exact n5304_0_0j7
  · exact n5304_0_0j8
  · exact n5304_0_0j9
  · exact n5304_0_0j10
private theorem n5305_0_0j0 : SpanFeatureComponent (atomOwner ⟨5305,by decide⟩) 128 (⟨134968629,209715200,by decide,by decide⟩ : ℚ) (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5305_0_0v (by simp) n5305_0_0t0
private theorem n5305_0_0j1 : SpanFeatureComponent (atomOwner ⟨5305,by decide⟩) 128 (⟨134968629,209715200,by decide,by decide⟩ : ℚ) (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5305_0_0v (by simp) n5305_0_0t1
private theorem n5305_0_0j2 : SpanFeatureComponent (atomOwner ⟨5305,by decide⟩) 128 (⟨134968629,209715200,by decide,by decide⟩ : ℚ) (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5305_0_0v (by simp) n5305_0_0t2
private theorem n5305_0_0j3 : SpanFeatureComponent (atomOwner ⟨5305,by decide⟩) 128 (⟨134968629,209715200,by decide,by decide⟩ : ℚ) (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5305_0_0v (by simp) n5305_0_0t3
private theorem n5305_0_0j5 : SpanFeatureComponent (atomOwner ⟨5305,by decide⟩) 128 (⟨134968629,209715200,by decide,by decide⟩ : ℚ) (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5305_0_0v (by simp) n5305_0_0t5
private theorem n5305_0_0j6 : SpanFeatureComponent (atomOwner ⟨5305,by decide⟩) 128 (⟨134968629,209715200,by decide,by decide⟩ : ℚ) (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5305_0_0v (fun _ => activeSpan128) n5305_0_0t6
private theorem n5305_0_0j7 : SpanFeatureComponent (atomOwner ⟨5305,by decide⟩) 128 (⟨134968629,209715200,by decide,by decide⟩ : ℚ) (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5305_0_0v (by simp) n5305_0_0t7
private theorem n5305_0_0j8 : SpanFeatureComponent (atomOwner ⟨5305,by decide⟩) 128 (⟨134968629,209715200,by decide,by decide⟩ : ℚ) (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5305_0_0v (by simp) n5305_0_0t8
private theorem n5305_0_0j9 : SpanFeatureComponent (atomOwner ⟨5305,by decide⟩) 128 (⟨134968629,209715200,by decide,by decide⟩ : ℚ) (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5305_0_0v (by simp) n5305_0_0t9
private theorem n5305_0_0j4 : SpanFeatureComponent (atomOwner ⟨5305,by decide⟩) 128 (⟨134968629,209715200,by decide,by decide⟩ : ℚ) (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5305_valid endpointValue5306_valid endpointPass5305_4
private theorem n5305_0_0j10 : SpanFeatureComponent (atomOwner ⟨5305,by decide⟩) 128 (⟨134968629,209715200,by decide,by decide⟩ : ℚ) (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5305_valid endpointValue5306_valid endpointPass5305_10
theorem atomReplay5305 : Numerics.SpanFeatureBounds (atomOwner ⟨5305,by decide⟩) (atomSpan ⟨5305,by decide⟩) (atomLeft ⟨5305,by decide⟩) (atomRight ⟨5305,by decide⟩) := by
  have hs : atomSpan ⟨5305,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5305,by decide⟩ = (⟨134968629,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5305,by decide⟩ = (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5305_0_0j0
  · exact n5305_0_0j1
  · exact n5305_0_0j2
  · exact n5305_0_0j3
  · exact n5305_0_0j4
  · exact n5305_0_0j5
  · exact n5305_0_0j6
  · exact n5305_0_0j7
  · exact n5305_0_0j8
  · exact n5305_0_0j9
  · exact n5305_0_0j10
private theorem n5306_0_0j0 : SpanFeatureComponent (atomOwner ⟨5306,by decide⟩) 128 (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) (⟨455531707,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5306_0_0v (by simp) n5306_0_0t0
private theorem n5306_0_0j1 : SpanFeatureComponent (atomOwner ⟨5306,by decide⟩) 128 (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) (⟨455531707,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5306_0_0v (by simp) n5306_0_0t1
private theorem n5306_0_0j2 : SpanFeatureComponent (atomOwner ⟨5306,by decide⟩) 128 (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) (⟨455531707,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5306_0_0v (by simp) n5306_0_0t2
private theorem n5306_0_0j3 : SpanFeatureComponent (atomOwner ⟨5306,by decide⟩) 128 (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) (⟨455531707,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5306_0_0v (by simp) n5306_0_0t3
private theorem n5306_0_0j5 : SpanFeatureComponent (atomOwner ⟨5306,by decide⟩) 128 (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) (⟨455531707,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5306_0_0v (by simp) n5306_0_0t5
private theorem n5306_0_0j6 : SpanFeatureComponent (atomOwner ⟨5306,by decide⟩) 128 (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) (⟨455531707,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5306_0_0v (fun _ => activeSpan128) n5306_0_0t6
private theorem n5306_0_0j7 : SpanFeatureComponent (atomOwner ⟨5306,by decide⟩) 128 (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) (⟨455531707,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5306_0_0v (by simp) n5306_0_0t7
private theorem n5306_0_0j8 : SpanFeatureComponent (atomOwner ⟨5306,by decide⟩) 128 (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) (⟨455531707,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5306_0_0v (by simp) n5306_0_0t8
private theorem n5306_0_0j9 : SpanFeatureComponent (atomOwner ⟨5306,by decide⟩) 128 (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) (⟨455531707,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5306_0_0v (by simp) n5306_0_0t9
private theorem n5306_0_0j4 : SpanFeatureComponent (atomOwner ⟨5306,by decide⟩) 128 (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) (⟨455531707,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5306_valid endpointValue5307_valid endpointPass5306_4
private theorem n5306_0_0j10 : SpanFeatureComponent (atomOwner ⟨5306,by decide⟩) 128 (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) (⟨455531707,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5306_valid endpointValue5307_valid endpointPass5306_10
theorem atomReplay5306 : Numerics.SpanFeatureBounds (atomOwner ⟨5306,by decide⟩) (atomSpan ⟨5306,by decide⟩) (atomLeft ⟨5306,by decide⟩) (atomRight ⟨5306,by decide⟩) := by
  have hs : atomSpan ⟨5306,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5306,by decide⟩ = (⟨29153626901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5306,by decide⟩ = (⟨455531707,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5306_0_0j0
  · exact n5306_0_0j1
  · exact n5306_0_0j2
  · exact n5306_0_0j3
  · exact n5306_0_0j4
  · exact n5306_0_0j5
  · exact n5306_0_0j6
  · exact n5306_0_0j7
  · exact n5306_0_0j8
  · exact n5306_0_0j9
  · exact n5306_0_0j10
private theorem n5307_0_0j0 : SpanFeatureComponent (atomOwner ⟨5307,by decide⟩) 128 (⟨455531707,707788800,by decide,by decide⟩ : ℚ) (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5307_0_0v (by simp) n5307_0_0t0
private theorem n5307_0_0j1 : SpanFeatureComponent (atomOwner ⟨5307,by decide⟩) 128 (⟨455531707,707788800,by decide,by decide⟩ : ℚ) (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5307_0_0v (by simp) n5307_0_0t1
private theorem n5307_0_0j2 : SpanFeatureComponent (atomOwner ⟨5307,by decide⟩) 128 (⟨455531707,707788800,by decide,by decide⟩ : ℚ) (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5307_0_0v (by simp) n5307_0_0t2
private theorem n5307_0_0j3 : SpanFeatureComponent (atomOwner ⟨5307,by decide⟩) 128 (⟨455531707,707788800,by decide,by decide⟩ : ℚ) (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5307_0_0v (by simp) n5307_0_0t3
private theorem n5307_0_0j5 : SpanFeatureComponent (atomOwner ⟨5307,by decide⟩) 128 (⟨455531707,707788800,by decide,by decide⟩ : ℚ) (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5307_0_0v (by simp) n5307_0_0t5
private theorem n5307_0_0j6 : SpanFeatureComponent (atomOwner ⟨5307,by decide⟩) 128 (⟨455531707,707788800,by decide,by decide⟩ : ℚ) (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5307_0_0v (fun _ => activeSpan128) n5307_0_0t6
private theorem n5307_0_0j7 : SpanFeatureComponent (atomOwner ⟨5307,by decide⟩) 128 (⟨455531707,707788800,by decide,by decide⟩ : ℚ) (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5307_0_0v (by simp) n5307_0_0t7
private theorem n5307_0_0j8 : SpanFeatureComponent (atomOwner ⟨5307,by decide⟩) 128 (⟨455531707,707788800,by decide,by decide⟩ : ℚ) (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5307_0_0v (by simp) n5307_0_0t8
private theorem n5307_0_0j9 : SpanFeatureComponent (atomOwner ⟨5307,by decide⟩) 128 (⟨455531707,707788800,by decide,by decide⟩ : ℚ) (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5307_0_0v (by simp) n5307_0_0t9
private theorem n5307_0_0j4 : SpanFeatureComponent (atomOwner ⟨5307,by decide⟩) 128 (⟨455531707,707788800,by decide,by decide⟩ : ℚ) (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5307_valid endpointValue5308_valid endpointPass5307_4
private theorem n5307_0_0j10 : SpanFeatureComponent (atomOwner ⟨5307,by decide⟩) 128 (⟨455531707,707788800,by decide,by decide⟩ : ℚ) (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5307_valid endpointValue5308_valid endpointPass5307_10
theorem atomReplay5307 : Numerics.SpanFeatureBounds (atomOwner ⟨5307,by decide⟩) (atomSpan ⟨5307,by decide⟩) (atomLeft ⟨5307,by decide⟩) (atomRight ⟨5307,by decide⟩) := by
  have hs : atomSpan ⟨5307,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5307,by decide⟩ = (⟨455531707,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5307,by decide⟩ = (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5307_0_0j0
  · exact n5307_0_0j1
  · exact n5307_0_0j2
  · exact n5307_0_0j3
  · exact n5307_0_0j4
  · exact n5307_0_0j5
  · exact n5307_0_0j6
  · exact n5307_0_0j7
  · exact n5307_0_0j8
  · exact n5307_0_0j9
  · exact n5307_0_0j10
private theorem n5308_0_0j0 : SpanFeatureComponent (atomOwner ⟨5308,by decide⟩) 128 (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5308_0_0v (by simp) n5308_0_0t0
private theorem n5308_0_0j1 : SpanFeatureComponent (atomOwner ⟨5308,by decide⟩) 128 (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5308_0_0v (by simp) n5308_0_0t1
private theorem n5308_0_0j2 : SpanFeatureComponent (atomOwner ⟨5308,by decide⟩) 128 (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5308_0_0v (by simp) n5308_0_0t2
private theorem n5308_0_0j3 : SpanFeatureComponent (atomOwner ⟨5308,by decide⟩) 128 (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5308_0_0v (by simp) n5308_0_0t3
private theorem n5308_0_0j5 : SpanFeatureComponent (atomOwner ⟨5308,by decide⟩) 128 (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5308_0_0v (by simp) n5308_0_0t5
private theorem n5308_0_0j6 : SpanFeatureComponent (atomOwner ⟨5308,by decide⟩) 128 (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5308_0_0v (fun _ => activeSpan128) n5308_0_0t6
private theorem n5308_0_0j7 : SpanFeatureComponent (atomOwner ⟨5308,by decide⟩) 128 (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5308_0_0v (by simp) n5308_0_0t7
private theorem n5308_0_0j8 : SpanFeatureComponent (atomOwner ⟨5308,by decide⟩) 128 (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5308_0_0v (by simp) n5308_0_0t8
private theorem n5308_0_0j9 : SpanFeatureComponent (atomOwner ⟨5308,by decide⟩) 128 (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5308_0_0v (by simp) n5308_0_0t9
private theorem n5308_0_0j4 : SpanFeatureComponent (atomOwner ⟨5308,by decide⟩) 128 (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5308_valid endpointValue5309_valid endpointPass5308_4
private theorem n5308_0_0j10 : SpanFeatureComponent (atomOwner ⟨5308,by decide⟩) 128 (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5308_valid endpointValue5309_valid endpointPass5308_10
theorem atomReplay5308 : Numerics.SpanFeatureBounds (atomOwner ⟨5308,by decide⟩) (atomSpan ⟨5308,by decide⟩) (atomLeft ⟨5308,by decide⟩) (atomRight ⟨5308,by decide⟩) := by
  have hs : atomSpan ⟨5308,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5308,by decide⟩ = (⟨1079793737,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5308,by decide⟩ = (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5308_0_0j0
  · exact n5308_0_0j1
  · exact n5308_0_0j2
  · exact n5308_0_0j3
  · exact n5308_0_0j4
  · exact n5308_0_0j5
  · exact n5308_0_0j6
  · exact n5308_0_0j7
  · exact n5308_0_0j8
  · exact n5308_0_0j9
  · exact n5308_0_0j10
private theorem n5309_0_0j0 : SpanFeatureComponent (atomOwner ⟨5309,by decide⟩) 128 (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5309_0_0v (by simp) n5309_0_0t0
private theorem n5309_0_0j1 : SpanFeatureComponent (atomOwner ⟨5309,by decide⟩) 128 (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5309_0_0v (by simp) n5309_0_0t1
private theorem n5309_0_0j2 : SpanFeatureComponent (atomOwner ⟨5309,by decide⟩) 128 (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5309_0_0v (by simp) n5309_0_0t2
private theorem n5309_0_0j3 : SpanFeatureComponent (atomOwner ⟨5309,by decide⟩) 128 (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5309_0_0v (by simp) n5309_0_0t3
private theorem n5309_0_0j5 : SpanFeatureComponent (atomOwner ⟨5309,by decide⟩) 128 (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5309_0_0v (by simp) n5309_0_0t5
private theorem n5309_0_0j6 : SpanFeatureComponent (atomOwner ⟨5309,by decide⟩) 128 (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5309_0_0v (fun _ => activeSpan128) n5309_0_0t6
private theorem n5309_0_0j7 : SpanFeatureComponent (atomOwner ⟨5309,by decide⟩) 128 (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5309_0_0v (by simp) n5309_0_0t7
private theorem n5309_0_0j8 : SpanFeatureComponent (atomOwner ⟨5309,by decide⟩) 128 (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5309_0_0v (by simp) n5309_0_0t8
private theorem n5309_0_0j9 : SpanFeatureComponent (atomOwner ⟨5309,by decide⟩) 128 (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5309_0_0v (by simp) n5309_0_0t9
private theorem n5309_0_0j4 : SpanFeatureComponent (atomOwner ⟨5309,by decide⟩) 128 (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5309_valid endpointValue5310_valid endpointPass5309_4
private theorem n5309_0_0j10 : SpanFeatureComponent (atomOwner ⟨5309,by decide⟩) 128 (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5309_valid endpointValue5310_valid endpointPass5309_10
theorem atomReplay5309 : Numerics.SpanFeatureBounds (atomOwner ⟨5309,by decide⟩) (atomSpan ⟨5309,by decide⟩) (atomLeft ⟨5309,by decide⟩) (atomRight ⟨5309,by decide⟩) := by
  have hs : atomSpan ⟨5309,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5309,by decide⟩ = (⟨3644353981,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5309,by decide⟩ = (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5309_0_0j0
  · exact n5309_0_0j1
  · exact n5309_0_0j2
  · exact n5309_0_0j3
  · exact n5309_0_0j4
  · exact n5309_0_0j5
  · exact n5309_0_0j6
  · exact n5309_0_0j7
  · exact n5309_0_0j8
  · exact n5309_0_0j9
  · exact n5309_0_0j10
private theorem n5310_0_0j0 : SpanFeatureComponent (atomOwner ⟨5310,by decide⟩) 128 (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) (⟨2109059,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5310_0_0v (by simp) n5310_0_0t0
private theorem n5310_0_0j1 : SpanFeatureComponent (atomOwner ⟨5310,by decide⟩) 128 (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) (⟨2109059,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5310_0_0v (by simp) n5310_0_0t1
private theorem n5310_0_0j2 : SpanFeatureComponent (atomOwner ⟨5310,by decide⟩) 128 (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) (⟨2109059,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5310_0_0v (by simp) n5310_0_0t2
private theorem n5310_0_0j3 : SpanFeatureComponent (atomOwner ⟨5310,by decide⟩) 128 (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) (⟨2109059,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5310_0_0v (by simp) n5310_0_0t3
private theorem n5310_0_0j5 : SpanFeatureComponent (atomOwner ⟨5310,by decide⟩) 128 (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) (⟨2109059,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5310_0_0v (by simp) n5310_0_0t5
private theorem n5310_0_0j6 : SpanFeatureComponent (atomOwner ⟨5310,by decide⟩) 128 (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) (⟨2109059,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5310_0_0v (fun _ => activeSpan128) n5310_0_0t6
private theorem n5310_0_0j7 : SpanFeatureComponent (atomOwner ⟨5310,by decide⟩) 128 (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) (⟨2109059,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5310_0_0v (by simp) n5310_0_0t7
private theorem n5310_0_0j8 : SpanFeatureComponent (atomOwner ⟨5310,by decide⟩) 128 (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) (⟨2109059,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5310_0_0v (by simp) n5310_0_0t8
private theorem n5310_0_0j9 : SpanFeatureComponent (atomOwner ⟨5310,by decide⟩) 128 (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) (⟨2109059,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5310_0_0v (by simp) n5310_0_0t9
private theorem n5310_0_0j4 : SpanFeatureComponent (atomOwner ⟨5310,by decide⟩) 128 (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) (⟨2109059,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5310_valid endpointValue5311_valid endpointPass5310_4
private theorem n5310_0_0j10 : SpanFeatureComponent (atomOwner ⟨5310,by decide⟩) 128 (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) (⟨2109059,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5310_valid endpointValue5311_valid endpointPass5310_10
theorem atomReplay5310 : Numerics.SpanFeatureBounds (atomOwner ⟨5310,by decide⟩) (atomSpan ⟨5310,by decide⟩) (atomLeft ⟨5310,by decide⟩) (atomRight ⟨5310,by decide⟩) := by
  have hs : atomSpan ⟨5310,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5310,by decide⟩ = (⟨29155232089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5310,by decide⟩ = (⟨2109059,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5310_0_0j0
  · exact n5310_0_0j1
  · exact n5310_0_0j2
  · exact n5310_0_0j3
  · exact n5310_0_0j4
  · exact n5310_0_0j5
  · exact n5310_0_0j6
  · exact n5310_0_0j7
  · exact n5310_0_0j8
  · exact n5310_0_0j9
  · exact n5310_0_0j10
private theorem n5311_0_0j0 : SpanFeatureComponent (atomOwner ⟨5311,by decide⟩) 128 (⟨2109059,3276800,by decide,by decide⟩ : ℚ) (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5311_0_0v (by simp) n5311_0_0t0
private theorem n5311_0_0j1 : SpanFeatureComponent (atomOwner ⟨5311,by decide⟩) 128 (⟨2109059,3276800,by decide,by decide⟩ : ℚ) (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5311_0_0v (by simp) n5311_0_0t1
private theorem n5311_0_0j2 : SpanFeatureComponent (atomOwner ⟨5311,by decide⟩) 128 (⟨2109059,3276800,by decide,by decide⟩ : ℚ) (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5311_0_0v (by simp) n5311_0_0t2
private theorem n5311_0_0j3 : SpanFeatureComponent (atomOwner ⟨5311,by decide⟩) 128 (⟨2109059,3276800,by decide,by decide⟩ : ℚ) (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5311_0_0v (by simp) n5311_0_0t3
private theorem n5311_0_0j5 : SpanFeatureComponent (atomOwner ⟨5311,by decide⟩) 128 (⟨2109059,3276800,by decide,by decide⟩ : ℚ) (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5311_0_0v (by simp) n5311_0_0t5
private theorem n5311_0_0j6 : SpanFeatureComponent (atomOwner ⟨5311,by decide⟩) 128 (⟨2109059,3276800,by decide,by decide⟩ : ℚ) (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5311_0_0v (fun _ => activeSpan128) n5311_0_0t6
private theorem n5311_0_0j7 : SpanFeatureComponent (atomOwner ⟨5311,by decide⟩) 128 (⟨2109059,3276800,by decide,by decide⟩ : ℚ) (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5311_0_0v (by simp) n5311_0_0t7
private theorem n5311_0_0j8 : SpanFeatureComponent (atomOwner ⟨5311,by decide⟩) 128 (⟨2109059,3276800,by decide,by decide⟩ : ℚ) (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5311_0_0v (by simp) n5311_0_0t8
private theorem n5311_0_0j9 : SpanFeatureComponent (atomOwner ⟨5311,by decide⟩) 128 (⟨2109059,3276800,by decide,by decide⟩ : ℚ) (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5311_0_0v (by simp) n5311_0_0t9
private theorem n5311_0_0j4 : SpanFeatureComponent (atomOwner ⟨5311,by decide⟩) 128 (⟨2109059,3276800,by decide,by decide⟩ : ℚ) (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5311_valid endpointValue5312_valid endpointPass5311_4
private theorem n5311_0_0j10 : SpanFeatureComponent (atomOwner ⟨5311,by decide⟩) 128 (⟨2109059,3276800,by decide,by decide⟩ : ℚ) (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5311_valid endpointValue5312_valid endpointPass5311_10
theorem atomReplay5311 : Numerics.SpanFeatureBounds (atomOwner ⟨5311,by decide⟩) (atomSpan ⟨5311,by decide⟩) (atomLeft ⟨5311,by decide⟩) (atomRight ⟨5311,by decide⟩) := by
  have hs : atomSpan ⟨5311,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5311,by decide⟩ = (⟨2109059,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5311,by decide⟩ = (⟨29156030423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5311_0_0j0
  · exact n5311_0_0j1
  · exact n5311_0_0j2
  · exact n5311_0_0j3
  · exact n5311_0_0j4
  · exact n5311_0_0j5
  · exact n5311_0_0j6
  · exact n5311_0_0j7
  · exact n5311_0_0j8
  · exact n5311_0_0j9
  · exact n5311_0_0j10

theorem replayPart165 : CoversIndices AtomReplayed 5280 5312 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5280 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5280
  · intro h
    exact atomReplay5281
  · intro h
    exact atomReplay5282
  · intro h
    exact atomReplay5283
  · intro h
    exact atomReplay5284
  · intro h
    exact atomReplay5285
  · intro h
    exact atomReplay5286
  · intro h
    exact atomReplay5287
  · intro h
    exact atomReplay5288
  · intro h
    exact atomReplay5289
  · intro h
    exact atomReplay5290
  · intro h
    exact atomReplay5291
  · intro h
    exact atomReplay5292
  · intro h
    exact atomReplay5293
  · intro h
    exact atomReplay5294
  · intro h
    exact atomReplay5295
  · intro h
    exact atomReplay5296
  · intro h
    exact atomReplay5297
  · intro h
    exact atomReplay5298
  · intro h
    exact atomReplay5299
  · intro h
    exact atomReplay5300
  · intro h
    exact atomReplay5301
  · intro h
    exact atomReplay5302
  · intro h
    exact atomReplay5303
  · intro h
    exact atomReplay5304
  · intro h
    exact atomReplay5305
  · intro h
    exact atomReplay5306
  · intro h
    exact atomReplay5307
  · intro h
    exact atomReplay5308
  · intro h
    exact atomReplay5309
  · intro h
    exact atomReplay5310
  · intro h
    exact atomReplay5311
end Frankl.CertificateFeature
