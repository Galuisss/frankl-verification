import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part345
import Frankl.CertificateFeatureReplay.Part343
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part050
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11040_0_0j0 : SpanFeatureComponent (atomOwner ⟨11040,by decide⟩) 138 (⟨277,400,by decide,by decide⟩ : ℚ) (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11040_0_0v (by simp) n11040_0_0t0
private theorem n11040_0_0j1 : SpanFeatureComponent (atomOwner ⟨11040,by decide⟩) 138 (⟨277,400,by decide,by decide⟩ : ℚ) (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11040_0_0v (by simp) n11040_0_0t1
private theorem n11040_0_0j2 : SpanFeatureComponent (atomOwner ⟨11040,by decide⟩) 138 (⟨277,400,by decide,by decide⟩ : ℚ) (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11040_0_0v (by simp) n11040_0_0t2
private theorem n11040_0_0j3 : SpanFeatureComponent (atomOwner ⟨11040,by decide⟩) 138 (⟨277,400,by decide,by decide⟩ : ℚ) (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11040_0_0v (by simp) n11040_0_0t3
private theorem n11040_0_0j5 : SpanFeatureComponent (atomOwner ⟨11040,by decide⟩) 138 (⟨277,400,by decide,by decide⟩ : ℚ) (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11040_0_0v (by simp) n11040_0_0t5
private theorem n11040_0_0j6 : SpanFeatureComponent (atomOwner ⟨11040,by decide⟩) 138 (⟨277,400,by decide,by decide⟩ : ℚ) (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11040_0_0v (fun _ => activeSpan138) n11040_0_0t6
private theorem n11040_0_0j7 : SpanFeatureComponent (atomOwner ⟨11040,by decide⟩) 138 (⟨277,400,by decide,by decide⟩ : ℚ) (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11040_0_0v (by simp) n11040_0_0t7
private theorem n11040_0_0j8 : SpanFeatureComponent (atomOwner ⟨11040,by decide⟩) 138 (⟨277,400,by decide,by decide⟩ : ℚ) (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11040_0_0v (by simp) n11040_0_0t8
private theorem n11040_0_0j9 : SpanFeatureComponent (atomOwner ⟨11040,by decide⟩) 138 (⟨277,400,by decide,by decide⟩ : ℚ) (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11040_0_0v (by simp) n11040_0_0t9
private theorem n11040_0_0j4 : SpanFeatureComponent (atomOwner ⟨11040,by decide⟩) 138 (⟨277,400,by decide,by decide⟩ : ℚ) (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11040_valid endpointValue11041_valid endpointPass11040_4
private theorem n11040_0_0j10 : SpanFeatureComponent (atomOwner ⟨11040,by decide⟩) 138 (⟨277,400,by decide,by decide⟩ : ℚ) (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11040_valid endpointValue11041_valid endpointPass11040_10
theorem atomReplay11040 : Numerics.SpanFeatureBounds (atomOwner ⟨11040,by decide⟩) (atomSpan ⟨11040,by decide⟩) (atomLeft ⟨11040,by decide⟩) (atomRight ⟨11040,by decide⟩) := by
  have hs : atomSpan ⟨11040,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11040,by decide⟩ = (⟨277,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11040,by decide⟩ = (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11040_0_0j0
  · exact n11040_0_0j1
  · exact n11040_0_0j2
  · exact n11040_0_0j3
  · exact n11040_0_0j4
  · exact n11040_0_0j5
  · exact n11040_0_0j6
  · exact n11040_0_0j7
  · exact n11040_0_0j8
  · exact n11040_0_0j9
  · exact n11040_0_0j10
private theorem n11041_0_0j0 : SpanFeatureComponent (atomOwner ⟨11041,by decide⟩) 138 (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) (⟨490171391,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11041_0_0v (by simp) n11041_0_0t0
private theorem n11041_0_0j1 : SpanFeatureComponent (atomOwner ⟨11041,by decide⟩) 138 (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) (⟨490171391,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11041_0_0v (by simp) n11041_0_0t1
private theorem n11041_0_0j2 : SpanFeatureComponent (atomOwner ⟨11041,by decide⟩) 138 (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) (⟨490171391,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11041_0_0v (by simp) n11041_0_0t2
private theorem n11041_0_0j3 : SpanFeatureComponent (atomOwner ⟨11041,by decide⟩) 138 (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) (⟨490171391,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11041_0_0v (by simp) n11041_0_0t3
private theorem n11041_0_0j5 : SpanFeatureComponent (atomOwner ⟨11041,by decide⟩) 138 (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) (⟨490171391,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11041_0_0v (by simp) n11041_0_0t5
private theorem n11041_0_0j6 : SpanFeatureComponent (atomOwner ⟨11041,by decide⟩) 138 (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) (⟨490171391,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11041_0_0v (fun _ => activeSpan138) n11041_0_0t6
private theorem n11041_0_0j7 : SpanFeatureComponent (atomOwner ⟨11041,by decide⟩) 138 (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) (⟨490171391,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11041_0_0v (by simp) n11041_0_0t7
private theorem n11041_0_0j8 : SpanFeatureComponent (atomOwner ⟨11041,by decide⟩) 138 (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) (⟨490171391,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11041_0_0v (by simp) n11041_0_0t8
private theorem n11041_0_0j9 : SpanFeatureComponent (atomOwner ⟨11041,by decide⟩) 138 (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) (⟨490171391,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11041_0_0v (by simp) n11041_0_0t9
private theorem n11041_0_0j4 : SpanFeatureComponent (atomOwner ⟨11041,by decide⟩) 138 (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) (⟨490171391,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11041_valid endpointValue11042_valid endpointPass11041_4
private theorem n11041_0_0j10 : SpanFeatureComponent (atomOwner ⟨11041,by decide⟩) 138 (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) (⟨490171391,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11041_valid endpointValue11042_valid endpointPass11041_10
theorem atomReplay11041 : Numerics.SpanFeatureBounds (atomOwner ⟨11041,by decide⟩) (atomSpan ⟨11041,by decide⟩) (atomLeft ⟨11041,by decide⟩) (atomRight ⟨11041,by decide⟩) := by
  have hs : atomSpan ⟨11041,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11041,by decide⟩ = (⟨3921260543,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11041,by decide⟩ = (⟨490171391,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11041_0_0j0
  · exact n11041_0_0j1
  · exact n11041_0_0j2
  · exact n11041_0_0j3
  · exact n11041_0_0j4
  · exact n11041_0_0j5
  · exact n11041_0_0j6
  · exact n11041_0_0j7
  · exact n11041_0_0j8
  · exact n11041_0_0j9
  · exact n11041_0_0j10
private theorem n11042_0_0j0 : SpanFeatureComponent (atomOwner ⟨11042,by decide⟩) 138 (⟨490171391,707788800,by decide,by decide⟩ : ℚ) (⟨145240063,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11042_0_0v (by simp) n11042_0_0t0
private theorem n11042_0_0j1 : SpanFeatureComponent (atomOwner ⟨11042,by decide⟩) 138 (⟨490171391,707788800,by decide,by decide⟩ : ℚ) (⟨145240063,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11042_0_0v (by simp) n11042_0_0t1
private theorem n11042_0_0j2 : SpanFeatureComponent (atomOwner ⟨11042,by decide⟩) 138 (⟨490171391,707788800,by decide,by decide⟩ : ℚ) (⟨145240063,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11042_0_0v (by simp) n11042_0_0t2
private theorem n11042_0_0j3 : SpanFeatureComponent (atomOwner ⟨11042,by decide⟩) 138 (⟨490171391,707788800,by decide,by decide⟩ : ℚ) (⟨145240063,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11042_0_0v (by simp) n11042_0_0t3
private theorem n11042_0_0j5 : SpanFeatureComponent (atomOwner ⟨11042,by decide⟩) 138 (⟨490171391,707788800,by decide,by decide⟩ : ℚ) (⟨145240063,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11042_0_0v (by simp) n11042_0_0t5
private theorem n11042_0_0j6 : SpanFeatureComponent (atomOwner ⟨11042,by decide⟩) 138 (⟨490171391,707788800,by decide,by decide⟩ : ℚ) (⟨145240063,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11042_0_0v (fun _ => activeSpan138) n11042_0_0t6
private theorem n11042_0_0j7 : SpanFeatureComponent (atomOwner ⟨11042,by decide⟩) 138 (⟨490171391,707788800,by decide,by decide⟩ : ℚ) (⟨145240063,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11042_0_0v (by simp) n11042_0_0t7
private theorem n11042_0_0j8 : SpanFeatureComponent (atomOwner ⟨11042,by decide⟩) 138 (⟨490171391,707788800,by decide,by decide⟩ : ℚ) (⟨145240063,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11042_0_0v (by simp) n11042_0_0t8
private theorem n11042_0_0j9 : SpanFeatureComponent (atomOwner ⟨11042,by decide⟩) 138 (⟨490171391,707788800,by decide,by decide⟩ : ℚ) (⟨145240063,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11042_0_0v (by simp) n11042_0_0t9
private theorem n11042_0_0j4 : SpanFeatureComponent (atomOwner ⟨11042,by decide⟩) 138 (⟨490171391,707788800,by decide,by decide⟩ : ℚ) (⟨145240063,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11042_valid endpointValue11043_valid endpointPass11042_4
private theorem n11042_0_0j10 : SpanFeatureComponent (atomOwner ⟨11042,by decide⟩) 138 (⟨490171391,707788800,by decide,by decide⟩ : ℚ) (⟨145240063,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11042_valid endpointValue11043_valid endpointPass11042_10
theorem atomReplay11042 : Numerics.SpanFeatureBounds (atomOwner ⟨11042,by decide⟩) (atomSpan ⟨11042,by decide⟩) (atomLeft ⟨11042,by decide⟩) (atomRight ⟨11042,by decide⟩) := by
  have hs : atomSpan ⟨11042,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11042,by decide⟩ = (⟨490171391,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11042,by decide⟩ = (⟨145240063,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11042_0_0j0
  · exact n11042_0_0j1
  · exact n11042_0_0j2
  · exact n11042_0_0j3
  · exact n11042_0_0j4
  · exact n11042_0_0j5
  · exact n11042_0_0j6
  · exact n11042_0_0j7
  · exact n11042_0_0j8
  · exact n11042_0_0j9
  · exact n11042_0_0j10
private theorem n11043_0_0j0 : SpanFeatureComponent (atomOwner ⟨11043,by decide⟩) 138 (⟨145240063,209715200,by decide,by decide⟩ : ℚ) (⟨61274879,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11043_0_0v (by simp) n11043_0_0t0
private theorem n11043_0_0j1 : SpanFeatureComponent (atomOwner ⟨11043,by decide⟩) 138 (⟨145240063,209715200,by decide,by decide⟩ : ℚ) (⟨61274879,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11043_0_0v (by simp) n11043_0_0t1
private theorem n11043_0_0j2 : SpanFeatureComponent (atomOwner ⟨11043,by decide⟩) 138 (⟨145240063,209715200,by decide,by decide⟩ : ℚ) (⟨61274879,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11043_0_0v (by simp) n11043_0_0t2
private theorem n11043_0_0j3 : SpanFeatureComponent (atomOwner ⟨11043,by decide⟩) 138 (⟨145240063,209715200,by decide,by decide⟩ : ℚ) (⟨61274879,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11043_0_0v (by simp) n11043_0_0t3
private theorem n11043_0_0j5 : SpanFeatureComponent (atomOwner ⟨11043,by decide⟩) 138 (⟨145240063,209715200,by decide,by decide⟩ : ℚ) (⟨61274879,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11043_0_0v (by simp) n11043_0_0t5
private theorem n11043_0_0j6 : SpanFeatureComponent (atomOwner ⟨11043,by decide⟩) 138 (⟨145240063,209715200,by decide,by decide⟩ : ℚ) (⟨61274879,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11043_0_0v (fun _ => activeSpan138) n11043_0_0t6
private theorem n11043_0_0j7 : SpanFeatureComponent (atomOwner ⟨11043,by decide⟩) 138 (⟨145240063,209715200,by decide,by decide⟩ : ℚ) (⟨61274879,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11043_0_0v (by simp) n11043_0_0t7
private theorem n11043_0_0j8 : SpanFeatureComponent (atomOwner ⟨11043,by decide⟩) 138 (⟨145240063,209715200,by decide,by decide⟩ : ℚ) (⟨61274879,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11043_0_0v (by simp) n11043_0_0t8
private theorem n11043_0_0j9 : SpanFeatureComponent (atomOwner ⟨11043,by decide⟩) 138 (⟨145240063,209715200,by decide,by decide⟩ : ℚ) (⟨61274879,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11043_0_0v (by simp) n11043_0_0t9
private theorem n11043_0_0j4 : SpanFeatureComponent (atomOwner ⟨11043,by decide⟩) 138 (⟨145240063,209715200,by decide,by decide⟩ : ℚ) (⟨61274879,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11043_valid endpointValue11044_valid endpointPass11043_4
private theorem n11043_0_0j10 : SpanFeatureComponent (atomOwner ⟨11043,by decide⟩) 138 (⟨145240063,209715200,by decide,by decide⟩ : ℚ) (⟨61274879,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11043_valid endpointValue11044_valid endpointPass11043_10
theorem atomReplay11043 : Numerics.SpanFeatureBounds (atomOwner ⟨11043,by decide⟩) (atomSpan ⟨11043,by decide⟩) (atomLeft ⟨11043,by decide⟩) (atomRight ⟨11043,by decide⟩) := by
  have hs : atomSpan ⟨11043,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11043,by decide⟩ = (⟨145240063,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11043,by decide⟩ = (⟨61274879,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11043_0_0j0
  · exact n11043_0_0j1
  · exact n11043_0_0j2
  · exact n11043_0_0j3
  · exact n11043_0_0j4
  · exact n11043_0_0j5
  · exact n11043_0_0j6
  · exact n11043_0_0j7
  · exact n11043_0_0j8
  · exact n11043_0_0j9
  · exact n11043_0_0j10
private theorem n11044_0_0j0 : SpanFeatureComponent (atomOwner ⟨11044,by decide⟩) 138 (⟨61274879,88473600,by decide,by decide⟩ : ℚ) (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11044_0_0v (by simp) n11044_0_0t0
private theorem n11044_0_0j1 : SpanFeatureComponent (atomOwner ⟨11044,by decide⟩) 138 (⟨61274879,88473600,by decide,by decide⟩ : ℚ) (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11044_0_0v (by simp) n11044_0_0t1
private theorem n11044_0_0j2 : SpanFeatureComponent (atomOwner ⟨11044,by decide⟩) 138 (⟨61274879,88473600,by decide,by decide⟩ : ℚ) (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11044_0_0v (by simp) n11044_0_0t2
private theorem n11044_0_0j3 : SpanFeatureComponent (atomOwner ⟨11044,by decide⟩) 138 (⟨61274879,88473600,by decide,by decide⟩ : ℚ) (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11044_0_0v (by simp) n11044_0_0t3
private theorem n11044_0_0j5 : SpanFeatureComponent (atomOwner ⟨11044,by decide⟩) 138 (⟨61274879,88473600,by decide,by decide⟩ : ℚ) (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11044_0_0v (by simp) n11044_0_0t5
private theorem n11044_0_0j6 : SpanFeatureComponent (atomOwner ⟨11044,by decide⟩) 138 (⟨61274879,88473600,by decide,by decide⟩ : ℚ) (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11044_0_0v (fun _ => activeSpan138) n11044_0_0t6
private theorem n11044_0_0j7 : SpanFeatureComponent (atomOwner ⟨11044,by decide⟩) 138 (⟨61274879,88473600,by decide,by decide⟩ : ℚ) (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11044_0_0v (by simp) n11044_0_0t7
private theorem n11044_0_0j8 : SpanFeatureComponent (atomOwner ⟨11044,by decide⟩) 138 (⟨61274879,88473600,by decide,by decide⟩ : ℚ) (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11044_0_0v (by simp) n11044_0_0t8
private theorem n11044_0_0j9 : SpanFeatureComponent (atomOwner ⟨11044,by decide⟩) 138 (⟨61274879,88473600,by decide,by decide⟩ : ℚ) (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11044_0_0v (by simp) n11044_0_0t9
private theorem n11044_0_0j4 : SpanFeatureComponent (atomOwner ⟨11044,by decide⟩) 138 (⟨61274879,88473600,by decide,by decide⟩ : ℚ) (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11044_valid endpointValue11045_valid endpointPass11044_4
private theorem n11044_0_0j10 : SpanFeatureComponent (atomOwner ⟨11044,by decide⟩) 138 (⟨61274879,88473600,by decide,by decide⟩ : ℚ) (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11044_valid endpointValue11045_valid endpointPass11044_10
theorem atomReplay11044 : Numerics.SpanFeatureBounds (atomOwner ⟨11044,by decide⟩) (atomSpan ⟨11044,by decide⟩) (atomLeft ⟨11044,by decide⟩) (atomRight ⟨11044,by decide⟩) := by
  have hs : atomSpan ⟨11044,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11044,by decide⟩ = (⟨61274879,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11044,by decide⟩ = (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11044_0_0j0
  · exact n11044_0_0j1
  · exact n11044_0_0j2
  · exact n11044_0_0j3
  · exact n11044_0_0j4
  · exact n11044_0_0j5
  · exact n11044_0_0j6
  · exact n11044_0_0j7
  · exact n11044_0_0j8
  · exact n11044_0_0j9
  · exact n11044_0_0j10
private theorem n11045_0_0j0 : SpanFeatureComponent (atomOwner ⟨11045,by decide⟩) 138 (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) (⟨18156543,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11045_0_0v (by simp) n11045_0_0t0
private theorem n11045_0_0j1 : SpanFeatureComponent (atomOwner ⟨11045,by decide⟩) 138 (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) (⟨18156543,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11045_0_0v (by simp) n11045_0_0t1
private theorem n11045_0_0j2 : SpanFeatureComponent (atomOwner ⟨11045,by decide⟩) 138 (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) (⟨18156543,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11045_0_0v (by simp) n11045_0_0t2
private theorem n11045_0_0j3 : SpanFeatureComponent (atomOwner ⟨11045,by decide⟩) 138 (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) (⟨18156543,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11045_0_0v (by simp) n11045_0_0t3
private theorem n11045_0_0j5 : SpanFeatureComponent (atomOwner ⟨11045,by decide⟩) 138 (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) (⟨18156543,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11045_0_0v (by simp) n11045_0_0t5
private theorem n11045_0_0j6 : SpanFeatureComponent (atomOwner ⟨11045,by decide⟩) 138 (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) (⟨18156543,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11045_0_0v (fun _ => activeSpan138) n11045_0_0t6
private theorem n11045_0_0j7 : SpanFeatureComponent (atomOwner ⟨11045,by decide⟩) 138 (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) (⟨18156543,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11045_0_0v (by simp) n11045_0_0t7
private theorem n11045_0_0j8 : SpanFeatureComponent (atomOwner ⟨11045,by decide⟩) 138 (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) (⟨18156543,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11045_0_0v (by simp) n11045_0_0t8
private theorem n11045_0_0j9 : SpanFeatureComponent (atomOwner ⟨11045,by decide⟩) 138 (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) (⟨18156543,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11045_0_0v (by simp) n11045_0_0t9
private theorem n11045_0_0j4 : SpanFeatureComponent (atomOwner ⟨11045,by decide⟩) 138 (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) (⟨18156543,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11045_valid endpointValue11046_valid endpointPass11045_4
private theorem n11045_0_0j10 : SpanFeatureComponent (atomOwner ⟨11045,by decide⟩) 138 (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) (⟨18156543,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11045_valid endpointValue11046_valid endpointPass11045_10
theorem atomReplay11045 : Numerics.SpanFeatureBounds (atomOwner ⟨11045,by decide⟩) (atomSpan ⟨11045,by decide⟩) (atomLeft ⟨11045,by decide⟩) (atomRight ⟨11045,by decide⟩) := by
  have hs : atomSpan ⟨11045,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11045,by decide⟩ = (⟨3921702787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11045,by decide⟩ = (⟨18156543,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11045_0_0j0
  · exact n11045_0_0j1
  · exact n11045_0_0j2
  · exact n11045_0_0j3
  · exact n11045_0_0j4
  · exact n11045_0_0j5
  · exact n11045_0_0j6
  · exact n11045_0_0j7
  · exact n11045_0_0j8
  · exact n11045_0_0j9
  · exact n11045_0_0j10
private theorem n11046_0_0j0 : SpanFeatureComponent (atomOwner ⟨11046,by decide⟩) 138 (⟨18156543,26214400,by decide,by decide⟩ : ℚ) (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11046_0_0v (by simp) n11046_0_0t0
private theorem n11046_0_0j1 : SpanFeatureComponent (atomOwner ⟨11046,by decide⟩) 138 (⟨18156543,26214400,by decide,by decide⟩ : ℚ) (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11046_0_0v (by simp) n11046_0_0t1
private theorem n11046_0_0j2 : SpanFeatureComponent (atomOwner ⟨11046,by decide⟩) 138 (⟨18156543,26214400,by decide,by decide⟩ : ℚ) (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11046_0_0v (by simp) n11046_0_0t2
private theorem n11046_0_0j3 : SpanFeatureComponent (atomOwner ⟨11046,by decide⟩) 138 (⟨18156543,26214400,by decide,by decide⟩ : ℚ) (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11046_0_0v (by simp) n11046_0_0t3
private theorem n11046_0_0j5 : SpanFeatureComponent (atomOwner ⟨11046,by decide⟩) 138 (⟨18156543,26214400,by decide,by decide⟩ : ℚ) (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11046_0_0v (by simp) n11046_0_0t5
private theorem n11046_0_0j6 : SpanFeatureComponent (atomOwner ⟨11046,by decide⟩) 138 (⟨18156543,26214400,by decide,by decide⟩ : ℚ) (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11046_0_0v (fun _ => activeSpan138) n11046_0_0t6
private theorem n11046_0_0j7 : SpanFeatureComponent (atomOwner ⟨11046,by decide⟩) 138 (⟨18156543,26214400,by decide,by decide⟩ : ℚ) (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11046_0_0v (by simp) n11046_0_0t7
private theorem n11046_0_0j8 : SpanFeatureComponent (atomOwner ⟨11046,by decide⟩) 138 (⟨18156543,26214400,by decide,by decide⟩ : ℚ) (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11046_0_0v (by simp) n11046_0_0t8
private theorem n11046_0_0j9 : SpanFeatureComponent (atomOwner ⟨11046,by decide⟩) 138 (⟨18156543,26214400,by decide,by decide⟩ : ℚ) (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11046_0_0v (by simp) n11046_0_0t9
private theorem n11046_0_0j4 : SpanFeatureComponent (atomOwner ⟨11046,by decide⟩) 138 (⟨18156543,26214400,by decide,by decide⟩ : ℚ) (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11046_valid endpointValue11047_valid endpointPass11046_4
private theorem n11046_0_0j10 : SpanFeatureComponent (atomOwner ⟨11046,by decide⟩) 138 (⟨18156543,26214400,by decide,by decide⟩ : ℚ) (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11046_valid endpointValue11047_valid endpointPass11046_10
theorem atomReplay11046 : Numerics.SpanFeatureBounds (atomOwner ⟨11046,by decide⟩) (atomSpan ⟨11046,by decide⟩) (atomLeft ⟨11046,by decide⟩) (atomRight ⟨11046,by decide⟩) := by
  have hs : atomSpan ⟨11046,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11046,by decide⟩ = (⟨18156543,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11046,by decide⟩ = (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11046_0_0j0
  · exact n11046_0_0j1
  · exact n11046_0_0j2
  · exact n11046_0_0j3
  · exact n11046_0_0j4
  · exact n11046_0_0j5
  · exact n11046_0_0j6
  · exact n11046_0_0j7
  · exact n11046_0_0j8
  · exact n11046_0_0j9
  · exact n11046_0_0j10
private theorem n11047_0_0j0 : SpanFeatureComponent (atomOwner ⟨11047,by decide⟩) 138 (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) (⟨7660223,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11047_0_0v (by simp) n11047_0_0t0
private theorem n11047_0_0j1 : SpanFeatureComponent (atomOwner ⟨11047,by decide⟩) 138 (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) (⟨7660223,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11047_0_0v (by simp) n11047_0_0t1
private theorem n11047_0_0j2 : SpanFeatureComponent (atomOwner ⟨11047,by decide⟩) 138 (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) (⟨7660223,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11047_0_0v (by simp) n11047_0_0t2
private theorem n11047_0_0j3 : SpanFeatureComponent (atomOwner ⟨11047,by decide⟩) 138 (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) (⟨7660223,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11047_0_0v (by simp) n11047_0_0t3
private theorem n11047_0_0j5 : SpanFeatureComponent (atomOwner ⟨11047,by decide⟩) 138 (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) (⟨7660223,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11047_0_0v (by simp) n11047_0_0t5
private theorem n11047_0_0j6 : SpanFeatureComponent (atomOwner ⟨11047,by decide⟩) 138 (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) (⟨7660223,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11047_0_0v (fun _ => activeSpan138) n11047_0_0t6
private theorem n11047_0_0j7 : SpanFeatureComponent (atomOwner ⟨11047,by decide⟩) 138 (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) (⟨7660223,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11047_0_0v (by simp) n11047_0_0t7
private theorem n11047_0_0j8 : SpanFeatureComponent (atomOwner ⟨11047,by decide⟩) 138 (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) (⟨7660223,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11047_0_0v (by simp) n11047_0_0t8
private theorem n11047_0_0j9 : SpanFeatureComponent (atomOwner ⟨11047,by decide⟩) 138 (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) (⟨7660223,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11047_0_0v (by simp) n11047_0_0t9
private theorem n11047_0_0j4 : SpanFeatureComponent (atomOwner ⟨11047,by decide⟩) 138 (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) (⟨7660223,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11047_valid endpointValue11048_valid endpointPass11047_4
private theorem n11047_0_0j10 : SpanFeatureComponent (atomOwner ⟨11047,by decide⟩) 138 (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) (⟨7660223,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11047_valid endpointValue11048_valid endpointPass11047_10
theorem atomReplay11047 : Numerics.SpanFeatureBounds (atomOwner ⟨11047,by decide⟩) (atomSpan ⟨11047,by decide⟩) (atomLeft ⟨11047,by decide⟩) (atomRight ⟨11047,by decide⟩) := by
  have hs : atomSpan ⟨11047,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11047,by decide⟩ = (⟨3921923753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11047,by decide⟩ = (⟨7660223,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11047_0_0j0
  · exact n11047_0_0j1
  · exact n11047_0_0j2
  · exact n11047_0_0j3
  · exact n11047_0_0j4
  · exact n11047_0_0j5
  · exact n11047_0_0j6
  · exact n11047_0_0j7
  · exact n11047_0_0j8
  · exact n11047_0_0j9
  · exact n11047_0_0j10
private theorem n11048_0_0j0 : SpanFeatureComponent (atomOwner ⟨11048,by decide⟩) 138 (⟨7660223,11059200,by decide,by decide⟩ : ℚ) (⟨145264613,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11048_0_0v (by simp) n11048_0_0t0
private theorem n11048_0_0j1 : SpanFeatureComponent (atomOwner ⟨11048,by decide⟩) 138 (⟨7660223,11059200,by decide,by decide⟩ : ℚ) (⟨145264613,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11048_0_0v (by simp) n11048_0_0t1
private theorem n11048_0_0j2 : SpanFeatureComponent (atomOwner ⟨11048,by decide⟩) 138 (⟨7660223,11059200,by decide,by decide⟩ : ℚ) (⟨145264613,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11048_0_0v (by simp) n11048_0_0t2
private theorem n11048_0_0j3 : SpanFeatureComponent (atomOwner ⟨11048,by decide⟩) 138 (⟨7660223,11059200,by decide,by decide⟩ : ℚ) (⟨145264613,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11048_0_0v (by simp) n11048_0_0t3
private theorem n11048_0_0j5 : SpanFeatureComponent (atomOwner ⟨11048,by decide⟩) 138 (⟨7660223,11059200,by decide,by decide⟩ : ℚ) (⟨145264613,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11048_0_0v (by simp) n11048_0_0t5
private theorem n11048_0_0j6 : SpanFeatureComponent (atomOwner ⟨11048,by decide⟩) 138 (⟨7660223,11059200,by decide,by decide⟩ : ℚ) (⟨145264613,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11048_0_0v (fun _ => activeSpan138) n11048_0_0t6
private theorem n11048_0_0j7 : SpanFeatureComponent (atomOwner ⟨11048,by decide⟩) 138 (⟨7660223,11059200,by decide,by decide⟩ : ℚ) (⟨145264613,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11048_0_0v (by simp) n11048_0_0t7
private theorem n11048_0_0j8 : SpanFeatureComponent (atomOwner ⟨11048,by decide⟩) 138 (⟨7660223,11059200,by decide,by decide⟩ : ℚ) (⟨145264613,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11048_0_0v (by simp) n11048_0_0t8
private theorem n11048_0_0j9 : SpanFeatureComponent (atomOwner ⟨11048,by decide⟩) 138 (⟨7660223,11059200,by decide,by decide⟩ : ℚ) (⟨145264613,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11048_0_0v (by simp) n11048_0_0t9
private theorem n11048_0_0j4 : SpanFeatureComponent (atomOwner ⟨11048,by decide⟩) 138 (⟨7660223,11059200,by decide,by decide⟩ : ℚ) (⟨145264613,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11048_valid endpointValue11049_valid endpointPass11048_4
private theorem n11048_0_0j10 : SpanFeatureComponent (atomOwner ⟨11048,by decide⟩) 138 (⟨7660223,11059200,by decide,by decide⟩ : ℚ) (⟨145264613,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11048_valid endpointValue11049_valid endpointPass11048_10
theorem atomReplay11048 : Numerics.SpanFeatureBounds (atomOwner ⟨11048,by decide⟩) (atomSpan ⟨11048,by decide⟩) (atomLeft ⟨11048,by decide⟩) (atomRight ⟨11048,by decide⟩) := by
  have hs : atomSpan ⟨11048,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11048,by decide⟩ = (⟨7660223,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11048,by decide⟩ = (⟨145264613,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11048_0_0j0
  · exact n11048_0_0j1
  · exact n11048_0_0j2
  · exact n11048_0_0j3
  · exact n11048_0_0j4
  · exact n11048_0_0j5
  · exact n11048_0_0j6
  · exact n11048_0_0j7
  · exact n11048_0_0j8
  · exact n11048_0_0j9
  · exact n11048_0_0j10
private theorem n11049_0_0j0 : SpanFeatureComponent (atomOwner ⟨11049,by decide⟩) 138 (⟨145264613,209715200,by decide,by decide⟩ : ℚ) (⟨490281859,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11049_0_0v (by simp) n11049_0_0t0
private theorem n11049_0_0j1 : SpanFeatureComponent (atomOwner ⟨11049,by decide⟩) 138 (⟨145264613,209715200,by decide,by decide⟩ : ℚ) (⟨490281859,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11049_0_0v (by simp) n11049_0_0t1
private theorem n11049_0_0j2 : SpanFeatureComponent (atomOwner ⟨11049,by decide⟩) 138 (⟨145264613,209715200,by decide,by decide⟩ : ℚ) (⟨490281859,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11049_0_0v (by simp) n11049_0_0t2
private theorem n11049_0_0j3 : SpanFeatureComponent (atomOwner ⟨11049,by decide⟩) 138 (⟨145264613,209715200,by decide,by decide⟩ : ℚ) (⟨490281859,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11049_0_0v (by simp) n11049_0_0t3
private theorem n11049_0_0j5 : SpanFeatureComponent (atomOwner ⟨11049,by decide⟩) 138 (⟨145264613,209715200,by decide,by decide⟩ : ℚ) (⟨490281859,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11049_0_0v (by simp) n11049_0_0t5
private theorem n11049_0_0j6 : SpanFeatureComponent (atomOwner ⟨11049,by decide⟩) 138 (⟨145264613,209715200,by decide,by decide⟩ : ℚ) (⟨490281859,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11049_0_0v (fun _ => activeSpan138) n11049_0_0t6
private theorem n11049_0_0j7 : SpanFeatureComponent (atomOwner ⟨11049,by decide⟩) 138 (⟨145264613,209715200,by decide,by decide⟩ : ℚ) (⟨490281859,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11049_0_0v (by simp) n11049_0_0t7
private theorem n11049_0_0j8 : SpanFeatureComponent (atomOwner ⟨11049,by decide⟩) 138 (⟨145264613,209715200,by decide,by decide⟩ : ℚ) (⟨490281859,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11049_0_0v (by simp) n11049_0_0t8
private theorem n11049_0_0j9 : SpanFeatureComponent (atomOwner ⟨11049,by decide⟩) 138 (⟨145264613,209715200,by decide,by decide⟩ : ℚ) (⟨490281859,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11049_0_0v (by simp) n11049_0_0t9
private theorem n11049_0_0j4 : SpanFeatureComponent (atomOwner ⟨11049,by decide⟩) 138 (⟨145264613,209715200,by decide,by decide⟩ : ℚ) (⟨490281859,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11049_valid endpointValue11050_valid endpointPass11049_4
private theorem n11049_0_0j10 : SpanFeatureComponent (atomOwner ⟨11049,by decide⟩) 138 (⟨145264613,209715200,by decide,by decide⟩ : ℚ) (⟨490281859,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11049_valid endpointValue11050_valid endpointPass11049_10
theorem atomReplay11049 : Numerics.SpanFeatureBounds (atomOwner ⟨11049,by decide⟩) (atomSpan ⟨11049,by decide⟩) (atomLeft ⟨11049,by decide⟩) (atomRight ⟨11049,by decide⟩) := by
  have hs : atomSpan ⟨11049,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11049,by decide⟩ = (⟨145264613,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11049,by decide⟩ = (⟨490281859,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11049_0_0j0
  · exact n11049_0_0j1
  · exact n11049_0_0j2
  · exact n11049_0_0j3
  · exact n11049_0_0j4
  · exact n11049_0_0j5
  · exact n11049_0_0j6
  · exact n11049_0_0j7
  · exact n11049_0_0j8
  · exact n11049_0_0j9
  · exact n11049_0_0j10
private theorem n11050_0_0j0 : SpanFeatureComponent (atomOwner ⟨11050,by decide⟩) 138 (⟨490281859,707788800,by decide,by decide⟩ : ℚ) (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11050_0_0v (by simp) n11050_0_0t0
private theorem n11050_0_0j1 : SpanFeatureComponent (atomOwner ⟨11050,by decide⟩) 138 (⟨490281859,707788800,by decide,by decide⟩ : ℚ) (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11050_0_0v (by simp) n11050_0_0t1
private theorem n11050_0_0j2 : SpanFeatureComponent (atomOwner ⟨11050,by decide⟩) 138 (⟨490281859,707788800,by decide,by decide⟩ : ℚ) (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11050_0_0v (by simp) n11050_0_0t2
private theorem n11050_0_0j3 : SpanFeatureComponent (atomOwner ⟨11050,by decide⟩) 138 (⟨490281859,707788800,by decide,by decide⟩ : ℚ) (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11050_0_0v (by simp) n11050_0_0t3
private theorem n11050_0_0j5 : SpanFeatureComponent (atomOwner ⟨11050,by decide⟩) 138 (⟨490281859,707788800,by decide,by decide⟩ : ℚ) (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11050_0_0v (by simp) n11050_0_0t5
private theorem n11050_0_0j6 : SpanFeatureComponent (atomOwner ⟨11050,by decide⟩) 138 (⟨490281859,707788800,by decide,by decide⟩ : ℚ) (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11050_0_0v (fun _ => activeSpan138) n11050_0_0t6
private theorem n11050_0_0j7 : SpanFeatureComponent (atomOwner ⟨11050,by decide⟩) 138 (⟨490281859,707788800,by decide,by decide⟩ : ℚ) (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11050_0_0v (by simp) n11050_0_0t7
private theorem n11050_0_0j8 : SpanFeatureComponent (atomOwner ⟨11050,by decide⟩) 138 (⟨490281859,707788800,by decide,by decide⟩ : ℚ) (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11050_0_0v (by simp) n11050_0_0t8
private theorem n11050_0_0j9 : SpanFeatureComponent (atomOwner ⟨11050,by decide⟩) 138 (⟨490281859,707788800,by decide,by decide⟩ : ℚ) (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11050_0_0v (by simp) n11050_0_0t9
private theorem n11050_0_0j4 : SpanFeatureComponent (atomOwner ⟨11050,by decide⟩) 138 (⟨490281859,707788800,by decide,by decide⟩ : ℚ) (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11050_valid endpointValue11051_valid endpointPass11050_4
private theorem n11050_0_0j10 : SpanFeatureComponent (atomOwner ⟨11050,by decide⟩) 138 (⟨490281859,707788800,by decide,by decide⟩ : ℚ) (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11050_valid endpointValue11051_valid endpointPass11050_10
theorem atomReplay11050 : Numerics.SpanFeatureBounds (atomOwner ⟨11050,by decide⟩) (atomSpan ⟨11050,by decide⟩) (atomLeft ⟨11050,by decide⟩) (atomRight ⟨11050,by decide⟩) := by
  have hs : atomSpan ⟨11050,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11050,by decide⟩ = (⟨490281859,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11050,by decide⟩ = (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11050_0_0j0
  · exact n11050_0_0j1
  · exact n11050_0_0j2
  · exact n11050_0_0j3
  · exact n11050_0_0j4
  · exact n11050_0_0j5
  · exact n11050_0_0j6
  · exact n11050_0_0j7
  · exact n11050_0_0j8
  · exact n11050_0_0j9
  · exact n11050_0_0j10
private theorem n11051_0_0j0 : SpanFeatureComponent (atomOwner ⟨11051,by decide⟩) 138 (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) (⟨2269951,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11051_0_0v (by simp) n11051_0_0t0
private theorem n11051_0_0j1 : SpanFeatureComponent (atomOwner ⟨11051,by decide⟩) 138 (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) (⟨2269951,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11051_0_0v (by simp) n11051_0_0t1
private theorem n11051_0_0j2 : SpanFeatureComponent (atomOwner ⟨11051,by decide⟩) 138 (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) (⟨2269951,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11051_0_0v (by simp) n11051_0_0t2
private theorem n11051_0_0j3 : SpanFeatureComponent (atomOwner ⟨11051,by decide⟩) 138 (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) (⟨2269951,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11051_0_0v (by simp) n11051_0_0t3
private theorem n11051_0_0j5 : SpanFeatureComponent (atomOwner ⟨11051,by decide⟩) 138 (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) (⟨2269951,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11051_0_0v (by simp) n11051_0_0t5
private theorem n11051_0_0j6 : SpanFeatureComponent (atomOwner ⟨11051,by decide⟩) 138 (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) (⟨2269951,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11051_0_0v (fun _ => activeSpan138) n11051_0_0t6
private theorem n11051_0_0j7 : SpanFeatureComponent (atomOwner ⟨11051,by decide⟩) 138 (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) (⟨2269951,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11051_0_0v (by simp) n11051_0_0t7
private theorem n11051_0_0j8 : SpanFeatureComponent (atomOwner ⟨11051,by decide⟩) 138 (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) (⟨2269951,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11051_0_0v (by simp) n11051_0_0t8
private theorem n11051_0_0j9 : SpanFeatureComponent (atomOwner ⟨11051,by decide⟩) 138 (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) (⟨2269951,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11051_0_0v (by simp) n11051_0_0t9
private theorem n11051_0_0j4 : SpanFeatureComponent (atomOwner ⟨11051,by decide⟩) 138 (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) (⟨2269951,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11051_valid endpointValue11052_valid endpointPass11051_4
private theorem n11051_0_0j10 : SpanFeatureComponent (atomOwner ⟨11051,by decide⟩) 138 (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) (⟨2269951,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11051_valid endpointValue11052_valid endpointPass11051_10
theorem atomReplay11051 : Numerics.SpanFeatureBounds (atomOwner ⟨11051,by decide⟩) (atomSpan ⟨11051,by decide⟩) (atomLeft ⟨11051,by decide⟩) (atomRight ⟨11051,by decide⟩) := by
  have hs : atomSpan ⟨11051,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11051,by decide⟩ = (⟨3922365133,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11051,by decide⟩ = (⟨2269951,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11051_0_0j0
  · exact n11051_0_0j1
  · exact n11051_0_0j2
  · exact n11051_0_0j3
  · exact n11051_0_0j4
  · exact n11051_0_0j5
  · exact n11051_0_0j6
  · exact n11051_0_0j7
  · exact n11051_0_0j8
  · exact n11051_0_0j9
  · exact n11051_0_0j10
private theorem n11052_0_0j0 : SpanFeatureComponent (atomOwner ⟨11052,by decide⟩) 138 (⟨2269951,3276800,by decide,by decide⟩ : ℚ) (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11052_0_0v (by simp) n11052_0_0t0
private theorem n11052_0_0j1 : SpanFeatureComponent (atomOwner ⟨11052,by decide⟩) 138 (⟨2269951,3276800,by decide,by decide⟩ : ℚ) (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11052_0_0v (by simp) n11052_0_0t1
private theorem n11052_0_0j2 : SpanFeatureComponent (atomOwner ⟨11052,by decide⟩) 138 (⟨2269951,3276800,by decide,by decide⟩ : ℚ) (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11052_0_0v (by simp) n11052_0_0t2
private theorem n11052_0_0j3 : SpanFeatureComponent (atomOwner ⟨11052,by decide⟩) 138 (⟨2269951,3276800,by decide,by decide⟩ : ℚ) (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11052_0_0v (by simp) n11052_0_0t3
private theorem n11052_0_0j5 : SpanFeatureComponent (atomOwner ⟨11052,by decide⟩) 138 (⟨2269951,3276800,by decide,by decide⟩ : ℚ) (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11052_0_0v (by simp) n11052_0_0t5
private theorem n11052_0_0j6 : SpanFeatureComponent (atomOwner ⟨11052,by decide⟩) 138 (⟨2269951,3276800,by decide,by decide⟩ : ℚ) (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11052_0_0v (fun _ => activeSpan138) n11052_0_0t6
private theorem n11052_0_0j7 : SpanFeatureComponent (atomOwner ⟨11052,by decide⟩) 138 (⟨2269951,3276800,by decide,by decide⟩ : ℚ) (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11052_0_0v (by simp) n11052_0_0t7
private theorem n11052_0_0j8 : SpanFeatureComponent (atomOwner ⟨11052,by decide⟩) 138 (⟨2269951,3276800,by decide,by decide⟩ : ℚ) (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11052_0_0v (by simp) n11052_0_0t8
private theorem n11052_0_0j9 : SpanFeatureComponent (atomOwner ⟨11052,by decide⟩) 138 (⟨2269951,3276800,by decide,by decide⟩ : ℚ) (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11052_0_0v (by simp) n11052_0_0t9
private theorem n11052_0_0j4 : SpanFeatureComponent (atomOwner ⟨11052,by decide⟩) 138 (⟨2269951,3276800,by decide,by decide⟩ : ℚ) (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11052_valid endpointValue11053_valid endpointPass11052_4
private theorem n11052_0_0j10 : SpanFeatureComponent (atomOwner ⟨11052,by decide⟩) 138 (⟨2269951,3276800,by decide,by decide⟩ : ℚ) (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11052_valid endpointValue11053_valid endpointPass11052_10
theorem atomReplay11052 : Numerics.SpanFeatureBounds (atomOwner ⟨11052,by decide⟩) (atomSpan ⟨11052,by decide⟩) (atomLeft ⟨11052,by decide⟩) (atomRight ⟨11052,by decide⟩) := by
  have hs : atomSpan ⟨11052,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11052,by decide⟩ = (⟨2269951,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11052,by decide⟩ = (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11052_0_0j0
  · exact n11052_0_0j1
  · exact n11052_0_0j2
  · exact n11052_0_0j3
  · exact n11052_0_0j4
  · exact n11052_0_0j5
  · exact n11052_0_0j6
  · exact n11052_0_0j7
  · exact n11052_0_0j8
  · exact n11052_0_0j9
  · exact n11052_0_0j10
private theorem n11053_0_0j0 : SpanFeatureComponent (atomOwner ⟨11053,by decide⟩) 138 (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) (⟨490336937,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11053_0_0v (by simp) n11053_0_0t0
private theorem n11053_0_0j1 : SpanFeatureComponent (atomOwner ⟨11053,by decide⟩) 138 (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) (⟨490336937,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11053_0_0v (by simp) n11053_0_0t1
private theorem n11053_0_0j2 : SpanFeatureComponent (atomOwner ⟨11053,by decide⟩) 138 (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) (⟨490336937,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11053_0_0v (by simp) n11053_0_0t2
private theorem n11053_0_0j3 : SpanFeatureComponent (atomOwner ⟨11053,by decide⟩) 138 (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) (⟨490336937,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11053_0_0v (by simp) n11053_0_0t3
private theorem n11053_0_0j5 : SpanFeatureComponent (atomOwner ⟨11053,by decide⟩) 138 (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) (⟨490336937,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11053_0_0v (by simp) n11053_0_0t5
private theorem n11053_0_0j6 : SpanFeatureComponent (atomOwner ⟨11053,by decide⟩) 138 (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) (⟨490336937,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11053_0_0v (fun _ => activeSpan138) n11053_0_0t6
private theorem n11053_0_0j7 : SpanFeatureComponent (atomOwner ⟨11053,by decide⟩) 138 (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) (⟨490336937,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11053_0_0v (by simp) n11053_0_0t7
private theorem n11053_0_0j8 : SpanFeatureComponent (atomOwner ⟨11053,by decide⟩) 138 (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) (⟨490336937,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11053_0_0v (by simp) n11053_0_0t8
private theorem n11053_0_0j9 : SpanFeatureComponent (atomOwner ⟨11053,by decide⟩) 138 (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) (⟨490336937,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11053_0_0v (by simp) n11053_0_0t9
private theorem n11053_0_0j4 : SpanFeatureComponent (atomOwner ⟨11053,by decide⟩) 138 (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) (⟨490336937,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11053_valid endpointValue11054_valid endpointPass11053_4
private theorem n11053_0_0j10 : SpanFeatureComponent (atomOwner ⟨11053,by decide⟩) 138 (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) (⟨490336937,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11053_valid endpointValue11054_valid endpointPass11053_10
theorem atomReplay11053 : Numerics.SpanFeatureBounds (atomOwner ⟨11053,by decide⟩) (atomSpan ⟨11053,by decide⟩) (atomLeft ⟨11053,by decide⟩) (atomRight ⟨11053,by decide⟩) := by
  have hs : atomSpan ⟨11053,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11053,by decide⟩ = (⟨3922585451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11053,by decide⟩ = (⟨490336937,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11053_0_0j0
  · exact n11053_0_0j1
  · exact n11053_0_0j2
  · exact n11053_0_0j3
  · exact n11053_0_0j4
  · exact n11053_0_0j5
  · exact n11053_0_0j6
  · exact n11053_0_0j7
  · exact n11053_0_0j8
  · exact n11053_0_0j9
  · exact n11053_0_0j10
private theorem n11054_0_0j0 : SpanFeatureComponent (atomOwner ⟨11054,by decide⟩) 138 (⟨490336937,707788800,by decide,by decide⟩ : ℚ) (⟨145289091,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11054_0_0v (by simp) n11054_0_0t0
private theorem n11054_0_0j1 : SpanFeatureComponent (atomOwner ⟨11054,by decide⟩) 138 (⟨490336937,707788800,by decide,by decide⟩ : ℚ) (⟨145289091,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11054_0_0v (by simp) n11054_0_0t1
private theorem n11054_0_0j2 : SpanFeatureComponent (atomOwner ⟨11054,by decide⟩) 138 (⟨490336937,707788800,by decide,by decide⟩ : ℚ) (⟨145289091,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11054_0_0v (by simp) n11054_0_0t2
private theorem n11054_0_0j3 : SpanFeatureComponent (atomOwner ⟨11054,by decide⟩) 138 (⟨490336937,707788800,by decide,by decide⟩ : ℚ) (⟨145289091,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11054_0_0v (by simp) n11054_0_0t3
private theorem n11054_0_0j5 : SpanFeatureComponent (atomOwner ⟨11054,by decide⟩) 138 (⟨490336937,707788800,by decide,by decide⟩ : ℚ) (⟨145289091,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11054_0_0v (by simp) n11054_0_0t5
private theorem n11054_0_0j6 : SpanFeatureComponent (atomOwner ⟨11054,by decide⟩) 138 (⟨490336937,707788800,by decide,by decide⟩ : ℚ) (⟨145289091,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11054_0_0v (fun _ => activeSpan138) n11054_0_0t6
private theorem n11054_0_0j7 : SpanFeatureComponent (atomOwner ⟨11054,by decide⟩) 138 (⟨490336937,707788800,by decide,by decide⟩ : ℚ) (⟨145289091,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11054_0_0v (by simp) n11054_0_0t7
private theorem n11054_0_0j8 : SpanFeatureComponent (atomOwner ⟨11054,by decide⟩) 138 (⟨490336937,707788800,by decide,by decide⟩ : ℚ) (⟨145289091,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11054_0_0v (by simp) n11054_0_0t8
private theorem n11054_0_0j9 : SpanFeatureComponent (atomOwner ⟨11054,by decide⟩) 138 (⟨490336937,707788800,by decide,by decide⟩ : ℚ) (⟨145289091,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11054_0_0v (by simp) n11054_0_0t9
private theorem n11054_0_0j4 : SpanFeatureComponent (atomOwner ⟨11054,by decide⟩) 138 (⟨490336937,707788800,by decide,by decide⟩ : ℚ) (⟨145289091,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11054_valid endpointValue11055_valid endpointPass11054_4
private theorem n11054_0_0j10 : SpanFeatureComponent (atomOwner ⟨11054,by decide⟩) 138 (⟨490336937,707788800,by decide,by decide⟩ : ℚ) (⟨145289091,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11054_valid endpointValue11055_valid endpointPass11054_10
theorem atomReplay11054 : Numerics.SpanFeatureBounds (atomOwner ⟨11054,by decide⟩) (atomSpan ⟨11054,by decide⟩) (atomLeft ⟨11054,by decide⟩) (atomRight ⟨11054,by decide⟩) := by
  have hs : atomSpan ⟨11054,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11054,by decide⟩ = (⟨490336937,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11054,by decide⟩ = (⟨145289091,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11054_0_0j0
  · exact n11054_0_0j1
  · exact n11054_0_0j2
  · exact n11054_0_0j3
  · exact n11054_0_0j4
  · exact n11054_0_0j5
  · exact n11054_0_0j6
  · exact n11054_0_0j7
  · exact n11054_0_0j8
  · exact n11054_0_0j9
  · exact n11054_0_0j10
private theorem n11055_0_0j0 : SpanFeatureComponent (atomOwner ⟨11055,by decide⟩) 138 (⟨145289091,209715200,by decide,by decide⟩ : ℚ) (⟨957743,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11055_0_0v (by simp) n11055_0_0t0
private theorem n11055_0_0j1 : SpanFeatureComponent (atomOwner ⟨11055,by decide⟩) 138 (⟨145289091,209715200,by decide,by decide⟩ : ℚ) (⟨957743,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11055_0_0v (by simp) n11055_0_0t1
private theorem n11055_0_0j2 : SpanFeatureComponent (atomOwner ⟨11055,by decide⟩) 138 (⟨145289091,209715200,by decide,by decide⟩ : ℚ) (⟨957743,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11055_0_0v (by simp) n11055_0_0t2
private theorem n11055_0_0j3 : SpanFeatureComponent (atomOwner ⟨11055,by decide⟩) 138 (⟨145289091,209715200,by decide,by decide⟩ : ℚ) (⟨957743,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11055_0_0v (by simp) n11055_0_0t3
private theorem n11055_0_0j5 : SpanFeatureComponent (atomOwner ⟨11055,by decide⟩) 138 (⟨145289091,209715200,by decide,by decide⟩ : ℚ) (⟨957743,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11055_0_0v (by simp) n11055_0_0t5
private theorem n11055_0_0j6 : SpanFeatureComponent (atomOwner ⟨11055,by decide⟩) 138 (⟨145289091,209715200,by decide,by decide⟩ : ℚ) (⟨957743,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11055_0_0v (fun _ => activeSpan138) n11055_0_0t6
private theorem n11055_0_0j7 : SpanFeatureComponent (atomOwner ⟨11055,by decide⟩) 138 (⟨145289091,209715200,by decide,by decide⟩ : ℚ) (⟨957743,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11055_0_0v (by simp) n11055_0_0t7
private theorem n11055_0_0j8 : SpanFeatureComponent (atomOwner ⟨11055,by decide⟩) 138 (⟨145289091,209715200,by decide,by decide⟩ : ℚ) (⟨957743,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11055_0_0v (by simp) n11055_0_0t8
private theorem n11055_0_0j9 : SpanFeatureComponent (atomOwner ⟨11055,by decide⟩) 138 (⟨145289091,209715200,by decide,by decide⟩ : ℚ) (⟨957743,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11055_0_0v (by simp) n11055_0_0t9
private theorem n11055_0_0j4 : SpanFeatureComponent (atomOwner ⟨11055,by decide⟩) 138 (⟨145289091,209715200,by decide,by decide⟩ : ℚ) (⟨957743,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11055_valid endpointValue11056_valid endpointPass11055_4
private theorem n11055_0_0j10 : SpanFeatureComponent (atomOwner ⟨11055,by decide⟩) 138 (⟨145289091,209715200,by decide,by decide⟩ : ℚ) (⟨957743,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11055_valid endpointValue11056_valid endpointPass11055_10
theorem atomReplay11055 : Numerics.SpanFeatureBounds (atomOwner ⟨11055,by decide⟩) (atomSpan ⟨11055,by decide⟩) (atomLeft ⟨11055,by decide⟩) (atomRight ⟨11055,by decide⟩) := by
  have hs : atomSpan ⟨11055,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11055,by decide⟩ = (⟨145289091,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11055,by decide⟩ = (⟨957743,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11055_0_0j0
  · exact n11055_0_0j1
  · exact n11055_0_0j2
  · exact n11055_0_0j3
  · exact n11055_0_0j4
  · exact n11055_0_0j5
  · exact n11055_0_0j6
  · exact n11055_0_0j7
  · exact n11055_0_0j8
  · exact n11055_0_0j9
  · exact n11055_0_0j10
private theorem n11056_0_0j0 : SpanFeatureComponent (atomOwner ⟨11056,by decide⟩) 138 (⟨957743,1382400,by decide,by decide⟩ : ℚ) (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11056_0_0v (by simp) n11056_0_0t0
private theorem n11056_0_0j1 : SpanFeatureComponent (atomOwner ⟨11056,by decide⟩) 138 (⟨957743,1382400,by decide,by decide⟩ : ℚ) (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11056_0_0v (by simp) n11056_0_0t1
private theorem n11056_0_0j2 : SpanFeatureComponent (atomOwner ⟨11056,by decide⟩) 138 (⟨957743,1382400,by decide,by decide⟩ : ℚ) (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11056_0_0v (by simp) n11056_0_0t2
private theorem n11056_0_0j3 : SpanFeatureComponent (atomOwner ⟨11056,by decide⟩) 138 (⟨957743,1382400,by decide,by decide⟩ : ℚ) (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11056_0_0v (by simp) n11056_0_0t3
private theorem n11056_0_0j5 : SpanFeatureComponent (atomOwner ⟨11056,by decide⟩) 138 (⟨957743,1382400,by decide,by decide⟩ : ℚ) (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11056_0_0v (by simp) n11056_0_0t5
private theorem n11056_0_0j6 : SpanFeatureComponent (atomOwner ⟨11056,by decide⟩) 138 (⟨957743,1382400,by decide,by decide⟩ : ℚ) (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11056_0_0v (fun _ => activeSpan138) n11056_0_0t6
private theorem n11056_0_0j7 : SpanFeatureComponent (atomOwner ⟨11056,by decide⟩) 138 (⟨957743,1382400,by decide,by decide⟩ : ℚ) (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11056_0_0v (by simp) n11056_0_0t7
private theorem n11056_0_0j8 : SpanFeatureComponent (atomOwner ⟨11056,by decide⟩) 138 (⟨957743,1382400,by decide,by decide⟩ : ℚ) (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11056_0_0v (by simp) n11056_0_0t8
private theorem n11056_0_0j9 : SpanFeatureComponent (atomOwner ⟨11056,by decide⟩) 138 (⟨957743,1382400,by decide,by decide⟩ : ℚ) (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11056_0_0v (by simp) n11056_0_0t9
private theorem n11056_0_0j4 : SpanFeatureComponent (atomOwner ⟨11056,by decide⟩) 138 (⟨957743,1382400,by decide,by decide⟩ : ℚ) (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11056_valid endpointValue11057_valid endpointPass11056_4
private theorem n11056_0_0j10 : SpanFeatureComponent (atomOwner ⟨11056,by decide⟩) 138 (⟨957743,1382400,by decide,by decide⟩ : ℚ) (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11056_valid endpointValue11057_valid endpointPass11056_10
theorem atomReplay11056 : Numerics.SpanFeatureBounds (atomOwner ⟨11056,by decide⟩) (atomSpan ⟨11056,by decide⟩) (atomLeft ⟨11056,by decide⟩) (atomRight ⟨11056,by decide⟩) := by
  have hs : atomSpan ⟨11056,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11056,by decide⟩ = (⟨957743,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11056,by decide⟩ = (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11056_0_0j0
  · exact n11056_0_0j1
  · exact n11056_0_0j2
  · exact n11056_0_0j3
  · exact n11056_0_0j4
  · exact n11056_0_0j5
  · exact n11056_0_0j6
  · exact n11056_0_0j7
  · exact n11056_0_0j8
  · exact n11056_0_0j9
  · exact n11056_0_0j10
private theorem n11057_0_0j0 : SpanFeatureComponent (atomOwner ⟨11057,by decide⟩) 138 (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) (⟨18162661,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11057_0_0v (by simp) n11057_0_0t0
private theorem n11057_0_0j1 : SpanFeatureComponent (atomOwner ⟨11057,by decide⟩) 138 (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) (⟨18162661,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11057_0_0v (by simp) n11057_0_0t1
private theorem n11057_0_0j2 : SpanFeatureComponent (atomOwner ⟨11057,by decide⟩) 138 (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) (⟨18162661,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11057_0_0v (by simp) n11057_0_0t2
private theorem n11057_0_0j3 : SpanFeatureComponent (atomOwner ⟨11057,by decide⟩) 138 (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) (⟨18162661,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11057_0_0v (by simp) n11057_0_0t3
private theorem n11057_0_0j5 : SpanFeatureComponent (atomOwner ⟨11057,by decide⟩) 138 (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) (⟨18162661,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11057_0_0v (by simp) n11057_0_0t5
private theorem n11057_0_0j6 : SpanFeatureComponent (atomOwner ⟨11057,by decide⟩) 138 (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) (⟨18162661,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11057_0_0v (fun _ => activeSpan138) n11057_0_0t6
private theorem n11057_0_0j7 : SpanFeatureComponent (atomOwner ⟨11057,by decide⟩) 138 (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) (⟨18162661,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11057_0_0v (by simp) n11057_0_0t7
private theorem n11057_0_0j8 : SpanFeatureComponent (atomOwner ⟨11057,by decide⟩) 138 (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) (⟨18162661,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11057_0_0v (by simp) n11057_0_0t8
private theorem n11057_0_0j9 : SpanFeatureComponent (atomOwner ⟨11057,by decide⟩) 138 (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) (⟨18162661,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11057_0_0v (by simp) n11057_0_0t9
private theorem n11057_0_0j4 : SpanFeatureComponent (atomOwner ⟨11057,by decide⟩) 138 (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) (⟨18162661,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11057_valid endpointValue11058_valid endpointPass11057_4
private theorem n11057_0_0j10 : SpanFeatureComponent (atomOwner ⟨11057,by decide⟩) 138 (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) (⟨18162661,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11057_valid endpointValue11058_valid endpointPass11057_10
theorem atomReplay11057 : Numerics.SpanFeatureBounds (atomOwner ⟨11057,by decide⟩) (atomSpan ⟨11057,by decide⟩) (atomLeft ⟨11057,by decide⟩) (atomRight ⟨11057,by decide⟩) := by
  have hs : atomSpan ⟨11057,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11057,by decide⟩ = (⟨3923025103,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11057,by decide⟩ = (⟨18162661,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11057_0_0j0
  · exact n11057_0_0j1
  · exact n11057_0_0j2
  · exact n11057_0_0j3
  · exact n11057_0_0j4
  · exact n11057_0_0j5
  · exact n11057_0_0j6
  · exact n11057_0_0j7
  · exact n11057_0_0j8
  · exact n11057_0_0j9
  · exact n11057_0_0j10
private theorem n11058_0_0j0 : SpanFeatureComponent (atomOwner ⟨11058,by decide⟩) 138 (⟨18162661,26214400,by decide,by decide⟩ : ℚ) (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11058_0_0v (by simp) n11058_0_0t0
private theorem n11058_0_0j1 : SpanFeatureComponent (atomOwner ⟨11058,by decide⟩) 138 (⟨18162661,26214400,by decide,by decide⟩ : ℚ) (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11058_0_0v (by simp) n11058_0_0t1
private theorem n11058_0_0j2 : SpanFeatureComponent (atomOwner ⟨11058,by decide⟩) 138 (⟨18162661,26214400,by decide,by decide⟩ : ℚ) (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11058_0_0v (by simp) n11058_0_0t2
private theorem n11058_0_0j3 : SpanFeatureComponent (atomOwner ⟨11058,by decide⟩) 138 (⟨18162661,26214400,by decide,by decide⟩ : ℚ) (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11058_0_0v (by simp) n11058_0_0t3
private theorem n11058_0_0j5 : SpanFeatureComponent (atomOwner ⟨11058,by decide⟩) 138 (⟨18162661,26214400,by decide,by decide⟩ : ℚ) (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11058_0_0v (by simp) n11058_0_0t5
private theorem n11058_0_0j6 : SpanFeatureComponent (atomOwner ⟨11058,by decide⟩) 138 (⟨18162661,26214400,by decide,by decide⟩ : ℚ) (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11058_0_0v (fun _ => activeSpan138) n11058_0_0t6
private theorem n11058_0_0j7 : SpanFeatureComponent (atomOwner ⟨11058,by decide⟩) 138 (⟨18162661,26214400,by decide,by decide⟩ : ℚ) (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11058_0_0v (by simp) n11058_0_0t7
private theorem n11058_0_0j8 : SpanFeatureComponent (atomOwner ⟨11058,by decide⟩) 138 (⟨18162661,26214400,by decide,by decide⟩ : ℚ) (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11058_0_0v (by simp) n11058_0_0t8
private theorem n11058_0_0j9 : SpanFeatureComponent (atomOwner ⟨11058,by decide⟩) 138 (⟨18162661,26214400,by decide,by decide⟩ : ℚ) (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11058_0_0v (by simp) n11058_0_0t9
private theorem n11058_0_0j4 : SpanFeatureComponent (atomOwner ⟨11058,by decide⟩) 138 (⟨18162661,26214400,by decide,by decide⟩ : ℚ) (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11058_valid endpointValue11059_valid endpointPass11058_4
private theorem n11058_0_0j10 : SpanFeatureComponent (atomOwner ⟨11058,by decide⟩) 138 (⟨18162661,26214400,by decide,by decide⟩ : ℚ) (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11058_valid endpointValue11059_valid endpointPass11058_10
theorem atomReplay11058 : Numerics.SpanFeatureBounds (atomOwner ⟨11058,by decide⟩) (atomSpan ⟨11058,by decide⟩) (atomLeft ⟨11058,by decide⟩) (atomRight ⟨11058,by decide⟩) := by
  have hs : atomSpan ⟨11058,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11058,by decide⟩ = (⟨18162661,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11058,by decide⟩ = (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11058_0_0j0
  · exact n11058_0_0j1
  · exact n11058_0_0j2
  · exact n11058_0_0j3
  · exact n11058_0_0j4
  · exact n11058_0_0j5
  · exact n11058_0_0j6
  · exact n11058_0_0j7
  · exact n11058_0_0j8
  · exact n11058_0_0j9
  · exact n11058_0_0j10
private theorem n11059_0_0j0 : SpanFeatureComponent (atomOwner ⟨11059,by decide⟩) 138 (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) (⟨61302403,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11059_0_0v (by simp) n11059_0_0t0
private theorem n11059_0_0j1 : SpanFeatureComponent (atomOwner ⟨11059,by decide⟩) 138 (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) (⟨61302403,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11059_0_0v (by simp) n11059_0_0t1
private theorem n11059_0_0j2 : SpanFeatureComponent (atomOwner ⟨11059,by decide⟩) 138 (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) (⟨61302403,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11059_0_0v (by simp) n11059_0_0t2
private theorem n11059_0_0j3 : SpanFeatureComponent (atomOwner ⟨11059,by decide⟩) 138 (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) (⟨61302403,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11059_0_0v (by simp) n11059_0_0t3
private theorem n11059_0_0j5 : SpanFeatureComponent (atomOwner ⟨11059,by decide⟩) 138 (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) (⟨61302403,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11059_0_0v (by simp) n11059_0_0t5
private theorem n11059_0_0j6 : SpanFeatureComponent (atomOwner ⟨11059,by decide⟩) 138 (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) (⟨61302403,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11059_0_0v (fun _ => activeSpan138) n11059_0_0t6
private theorem n11059_0_0j7 : SpanFeatureComponent (atomOwner ⟨11059,by decide⟩) 138 (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) (⟨61302403,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11059_0_0v (by simp) n11059_0_0t7
private theorem n11059_0_0j8 : SpanFeatureComponent (atomOwner ⟨11059,by decide⟩) 138 (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) (⟨61302403,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11059_0_0v (by simp) n11059_0_0t8
private theorem n11059_0_0j9 : SpanFeatureComponent (atomOwner ⟨11059,by decide⟩) 138 (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) (⟨61302403,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11059_0_0v (by simp) n11059_0_0t9
private theorem n11059_0_0j4 : SpanFeatureComponent (atomOwner ⟨11059,by decide⟩) 138 (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) (⟨61302403,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11059_valid endpointValue11060_valid endpointPass11059_4
private theorem n11059_0_0j10 : SpanFeatureComponent (atomOwner ⟨11059,by decide⟩) 138 (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) (⟨61302403,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11059_valid endpointValue11060_valid endpointPass11059_10
theorem atomReplay11059 : Numerics.SpanFeatureBounds (atomOwner ⟨11059,by decide⟩) (atomSpan ⟨11059,by decide⟩) (atomLeft ⟨11059,by decide⟩) (atomRight ⟨11059,by decide⟩) := by
  have hs : atomSpan ⟨11059,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11059,by decide⟩ = (⟨3923244341,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11059,by decide⟩ = (⟨61302403,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11059_0_0j0
  · exact n11059_0_0j1
  · exact n11059_0_0j2
  · exact n11059_0_0j3
  · exact n11059_0_0j4
  · exact n11059_0_0j5
  · exact n11059_0_0j6
  · exact n11059_0_0j7
  · exact n11059_0_0j8
  · exact n11059_0_0j9
  · exact n11059_0_0j10
private theorem n11060_0_0j0 : SpanFeatureComponent (atomOwner ⟨11060,by decide⟩) 138 (⟨61302403,88473600,by decide,by decide⟩ : ℚ) (⟨145313449,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11060_0_0v (by simp) n11060_0_0t0
private theorem n11060_0_0j1 : SpanFeatureComponent (atomOwner ⟨11060,by decide⟩) 138 (⟨61302403,88473600,by decide,by decide⟩ : ℚ) (⟨145313449,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11060_0_0v (by simp) n11060_0_0t1
private theorem n11060_0_0j2 : SpanFeatureComponent (atomOwner ⟨11060,by decide⟩) 138 (⟨61302403,88473600,by decide,by decide⟩ : ℚ) (⟨145313449,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11060_0_0v (by simp) n11060_0_0t2
private theorem n11060_0_0j3 : SpanFeatureComponent (atomOwner ⟨11060,by decide⟩) 138 (⟨61302403,88473600,by decide,by decide⟩ : ℚ) (⟨145313449,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11060_0_0v (by simp) n11060_0_0t3
private theorem n11060_0_0j5 : SpanFeatureComponent (atomOwner ⟨11060,by decide⟩) 138 (⟨61302403,88473600,by decide,by decide⟩ : ℚ) (⟨145313449,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11060_0_0v (by simp) n11060_0_0t5
private theorem n11060_0_0j6 : SpanFeatureComponent (atomOwner ⟨11060,by decide⟩) 138 (⟨61302403,88473600,by decide,by decide⟩ : ℚ) (⟨145313449,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11060_0_0v (fun _ => activeSpan138) n11060_0_0t6
private theorem n11060_0_0j7 : SpanFeatureComponent (atomOwner ⟨11060,by decide⟩) 138 (⟨61302403,88473600,by decide,by decide⟩ : ℚ) (⟨145313449,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11060_0_0v (by simp) n11060_0_0t7
private theorem n11060_0_0j8 : SpanFeatureComponent (atomOwner ⟨11060,by decide⟩) 138 (⟨61302403,88473600,by decide,by decide⟩ : ℚ) (⟨145313449,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11060_0_0v (by simp) n11060_0_0t8
private theorem n11060_0_0j9 : SpanFeatureComponent (atomOwner ⟨11060,by decide⟩) 138 (⟨61302403,88473600,by decide,by decide⟩ : ℚ) (⟨145313449,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11060_0_0v (by simp) n11060_0_0t9
private theorem n11060_0_0j4 : SpanFeatureComponent (atomOwner ⟨11060,by decide⟩) 138 (⟨61302403,88473600,by decide,by decide⟩ : ℚ) (⟨145313449,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11060_valid endpointValue11061_valid endpointPass11060_4
private theorem n11060_0_0j10 : SpanFeatureComponent (atomOwner ⟨11060,by decide⟩) 138 (⟨61302403,88473600,by decide,by decide⟩ : ℚ) (⟨145313449,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11060_valid endpointValue11061_valid endpointPass11060_10
theorem atomReplay11060 : Numerics.SpanFeatureBounds (atomOwner ⟨11060,by decide⟩) (atomSpan ⟨11060,by decide⟩) (atomLeft ⟨11060,by decide⟩) (atomRight ⟨11060,by decide⟩) := by
  have hs : atomSpan ⟨11060,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11060,by decide⟩ = (⟨61302403,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11060,by decide⟩ = (⟨145313449,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11060_0_0j0
  · exact n11060_0_0j1
  · exact n11060_0_0j2
  · exact n11060_0_0j3
  · exact n11060_0_0j4
  · exact n11060_0_0j5
  · exact n11060_0_0j6
  · exact n11060_0_0j7
  · exact n11060_0_0j8
  · exact n11060_0_0j9
  · exact n11060_0_0j10
private theorem n11061_0_0j0 : SpanFeatureComponent (atomOwner ⟨11061,by decide⟩) 138 (⟨145313449,209715200,by decide,by decide⟩ : ℚ) (⟨490446541,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11061_0_0v (by simp) n11061_0_0t0
private theorem n11061_0_0j1 : SpanFeatureComponent (atomOwner ⟨11061,by decide⟩) 138 (⟨145313449,209715200,by decide,by decide⟩ : ℚ) (⟨490446541,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11061_0_0v (by simp) n11061_0_0t1
private theorem n11061_0_0j2 : SpanFeatureComponent (atomOwner ⟨11061,by decide⟩) 138 (⟨145313449,209715200,by decide,by decide⟩ : ℚ) (⟨490446541,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11061_0_0v (by simp) n11061_0_0t2
private theorem n11061_0_0j3 : SpanFeatureComponent (atomOwner ⟨11061,by decide⟩) 138 (⟨145313449,209715200,by decide,by decide⟩ : ℚ) (⟨490446541,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11061_0_0v (by simp) n11061_0_0t3
private theorem n11061_0_0j5 : SpanFeatureComponent (atomOwner ⟨11061,by decide⟩) 138 (⟨145313449,209715200,by decide,by decide⟩ : ℚ) (⟨490446541,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11061_0_0v (by simp) n11061_0_0t5
private theorem n11061_0_0j6 : SpanFeatureComponent (atomOwner ⟨11061,by decide⟩) 138 (⟨145313449,209715200,by decide,by decide⟩ : ℚ) (⟨490446541,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11061_0_0v (fun _ => activeSpan138) n11061_0_0t6
private theorem n11061_0_0j7 : SpanFeatureComponent (atomOwner ⟨11061,by decide⟩) 138 (⟨145313449,209715200,by decide,by decide⟩ : ℚ) (⟨490446541,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11061_0_0v (by simp) n11061_0_0t7
private theorem n11061_0_0j8 : SpanFeatureComponent (atomOwner ⟨11061,by decide⟩) 138 (⟨145313449,209715200,by decide,by decide⟩ : ℚ) (⟨490446541,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11061_0_0v (by simp) n11061_0_0t8
private theorem n11061_0_0j9 : SpanFeatureComponent (atomOwner ⟨11061,by decide⟩) 138 (⟨145313449,209715200,by decide,by decide⟩ : ℚ) (⟨490446541,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11061_0_0v (by simp) n11061_0_0t9
private theorem n11061_0_0j4 : SpanFeatureComponent (atomOwner ⟨11061,by decide⟩) 138 (⟨145313449,209715200,by decide,by decide⟩ : ℚ) (⟨490446541,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11061_valid endpointValue11062_valid endpointPass11061_4
private theorem n11061_0_0j10 : SpanFeatureComponent (atomOwner ⟨11061,by decide⟩) 138 (⟨145313449,209715200,by decide,by decide⟩ : ℚ) (⟨490446541,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11061_valid endpointValue11062_valid endpointPass11061_10
theorem atomReplay11061 : Numerics.SpanFeatureBounds (atomOwner ⟨11061,by decide⟩) (atomSpan ⟨11061,by decide⟩) (atomLeft ⟨11061,by decide⟩) (atomRight ⟨11061,by decide⟩) := by
  have hs : atomSpan ⟨11061,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11061,by decide⟩ = (⟨145313449,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11061,by decide⟩ = (⟨490446541,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11061_0_0j0
  · exact n11061_0_0j1
  · exact n11061_0_0j2
  · exact n11061_0_0j3
  · exact n11061_0_0j4
  · exact n11061_0_0j5
  · exact n11061_0_0j6
  · exact n11061_0_0j7
  · exact n11061_0_0j8
  · exact n11061_0_0j9
  · exact n11061_0_0j10
private theorem n11062_0_0j0 : SpanFeatureComponent (atomOwner ⟨11062,by decide⟩) 138 (⟨490446541,707788800,by decide,by decide⟩ : ℚ) (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11062_0_0v (by simp) n11062_0_0t0
private theorem n11062_0_0j1 : SpanFeatureComponent (atomOwner ⟨11062,by decide⟩) 138 (⟨490446541,707788800,by decide,by decide⟩ : ℚ) (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11062_0_0v (by simp) n11062_0_0t1
private theorem n11062_0_0j2 : SpanFeatureComponent (atomOwner ⟨11062,by decide⟩) 138 (⟨490446541,707788800,by decide,by decide⟩ : ℚ) (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11062_0_0v (by simp) n11062_0_0t2
private theorem n11062_0_0j3 : SpanFeatureComponent (atomOwner ⟨11062,by decide⟩) 138 (⟨490446541,707788800,by decide,by decide⟩ : ℚ) (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11062_0_0v (by simp) n11062_0_0t3
private theorem n11062_0_0j5 : SpanFeatureComponent (atomOwner ⟨11062,by decide⟩) 138 (⟨490446541,707788800,by decide,by decide⟩ : ℚ) (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11062_0_0v (by simp) n11062_0_0t5
private theorem n11062_0_0j6 : SpanFeatureComponent (atomOwner ⟨11062,by decide⟩) 138 (⟨490446541,707788800,by decide,by decide⟩ : ℚ) (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11062_0_0v (fun _ => activeSpan138) n11062_0_0t6
private theorem n11062_0_0j7 : SpanFeatureComponent (atomOwner ⟨11062,by decide⟩) 138 (⟨490446541,707788800,by decide,by decide⟩ : ℚ) (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11062_0_0v (by simp) n11062_0_0t7
private theorem n11062_0_0j8 : SpanFeatureComponent (atomOwner ⟨11062,by decide⟩) 138 (⟨490446541,707788800,by decide,by decide⟩ : ℚ) (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11062_0_0v (by simp) n11062_0_0t8
private theorem n11062_0_0j9 : SpanFeatureComponent (atomOwner ⟨11062,by decide⟩) 138 (⟨490446541,707788800,by decide,by decide⟩ : ℚ) (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11062_0_0v (by simp) n11062_0_0t9
private theorem n11062_0_0j4 : SpanFeatureComponent (atomOwner ⟨11062,by decide⟩) 138 (⟨490446541,707788800,by decide,by decide⟩ : ℚ) (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11062_valid endpointValue11063_valid endpointPass11062_4
private theorem n11062_0_0j10 : SpanFeatureComponent (atomOwner ⟨11062,by decide⟩) 138 (⟨490446541,707788800,by decide,by decide⟩ : ℚ) (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11062_valid endpointValue11063_valid endpointPass11062_10
theorem atomReplay11062 : Numerics.SpanFeatureBounds (atomOwner ⟨11062,by decide⟩) (atomSpan ⟨11062,by decide⟩) (atomLeft ⟨11062,by decide⟩) (atomRight ⟨11062,by decide⟩) := by
  have hs : atomSpan ⟨11062,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11062,by decide⟩ = (⟨490446541,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11062,by decide⟩ = (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11062_0_0j0
  · exact n11062_0_0j1
  · exact n11062_0_0j2
  · exact n11062_0_0j3
  · exact n11062_0_0j4
  · exact n11062_0_0j5
  · exact n11062_0_0j6
  · exact n11062_0_0j7
  · exact n11062_0_0j8
  · exact n11062_0_0j9
  · exact n11062_0_0j10
private theorem n11063_0_0j0 : SpanFeatureComponent (atomOwner ⟨11063,by decide⟩) 138 (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) (⟨283839,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11063_0_0v (by simp) n11063_0_0t0
private theorem n11063_0_0j1 : SpanFeatureComponent (atomOwner ⟨11063,by decide⟩) 138 (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) (⟨283839,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11063_0_0v (by simp) n11063_0_0t1
private theorem n11063_0_0j2 : SpanFeatureComponent (atomOwner ⟨11063,by decide⟩) 138 (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) (⟨283839,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11063_0_0v (by simp) n11063_0_0t2
private theorem n11063_0_0j3 : SpanFeatureComponent (atomOwner ⟨11063,by decide⟩) 138 (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) (⟨283839,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11063_0_0v (by simp) n11063_0_0t3
private theorem n11063_0_0j5 : SpanFeatureComponent (atomOwner ⟨11063,by decide⟩) 138 (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) (⟨283839,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11063_0_0v (by simp) n11063_0_0t5
private theorem n11063_0_0j6 : SpanFeatureComponent (atomOwner ⟨11063,by decide⟩) 138 (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) (⟨283839,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11063_0_0v (fun _ => activeSpan138) n11063_0_0t6
private theorem n11063_0_0j7 : SpanFeatureComponent (atomOwner ⟨11063,by decide⟩) 138 (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) (⟨283839,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11063_0_0v (by simp) n11063_0_0t7
private theorem n11063_0_0j8 : SpanFeatureComponent (atomOwner ⟨11063,by decide⟩) 138 (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) (⟨283839,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11063_0_0v (by simp) n11063_0_0t8
private theorem n11063_0_0j9 : SpanFeatureComponent (atomOwner ⟨11063,by decide⟩) 138 (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) (⟨283839,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11063_0_0v (by simp) n11063_0_0t9
private theorem n11063_0_0j4 : SpanFeatureComponent (atomOwner ⟨11063,by decide⟩) 138 (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) (⟨283839,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11063_valid endpointValue11064_valid endpointPass11063_4
private theorem n11063_0_0j10 : SpanFeatureComponent (atomOwner ⟨11063,by decide⟩) 138 (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) (⟨283839,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11063_valid endpointValue11064_valid endpointPass11063_10
theorem atomReplay11063 : Numerics.SpanFeatureBounds (atomOwner ⟨11063,by decide⟩) (atomSpan ⟨11063,by decide⟩) (atomLeft ⟨11063,by decide⟩) (atomRight ⟨11063,by decide⟩) := by
  have hs : atomSpan ⟨11063,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11063,by decide⟩ = (⟨3923681401,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11063,by decide⟩ = (⟨283839,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11063_0_0j0
  · exact n11063_0_0j1
  · exact n11063_0_0j2
  · exact n11063_0_0j3
  · exact n11063_0_0j4
  · exact n11063_0_0j5
  · exact n11063_0_0j6
  · exact n11063_0_0j7
  · exact n11063_0_0j8
  · exact n11063_0_0j9
  · exact n11063_0_0j10
private theorem n11064_0_0j0 : SpanFeatureComponent (atomOwner ⟨11064,by decide⟩) 138 (⟨283839,409600,by decide,by decide⟩ : ℚ) (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11064_0_0v (by simp) n11064_0_0t0
private theorem n11064_0_0j1 : SpanFeatureComponent (atomOwner ⟨11064,by decide⟩) 138 (⟨283839,409600,by decide,by decide⟩ : ℚ) (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11064_0_0v (by simp) n11064_0_0t1
private theorem n11064_0_0j2 : SpanFeatureComponent (atomOwner ⟨11064,by decide⟩) 138 (⟨283839,409600,by decide,by decide⟩ : ℚ) (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11064_0_0v (by simp) n11064_0_0t2
private theorem n11064_0_0j3 : SpanFeatureComponent (atomOwner ⟨11064,by decide⟩) 138 (⟨283839,409600,by decide,by decide⟩ : ℚ) (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11064_0_0v (by simp) n11064_0_0t3
private theorem n11064_0_0j5 : SpanFeatureComponent (atomOwner ⟨11064,by decide⟩) 138 (⟨283839,409600,by decide,by decide⟩ : ℚ) (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11064_0_0v (by simp) n11064_0_0t5
private theorem n11064_0_0j6 : SpanFeatureComponent (atomOwner ⟨11064,by decide⟩) 138 (⟨283839,409600,by decide,by decide⟩ : ℚ) (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11064_0_0v (fun _ => activeSpan138) n11064_0_0t6
private theorem n11064_0_0j7 : SpanFeatureComponent (atomOwner ⟨11064,by decide⟩) 138 (⟨283839,409600,by decide,by decide⟩ : ℚ) (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11064_0_0v (by simp) n11064_0_0t7
private theorem n11064_0_0j8 : SpanFeatureComponent (atomOwner ⟨11064,by decide⟩) 138 (⟨283839,409600,by decide,by decide⟩ : ℚ) (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11064_0_0v (by simp) n11064_0_0t8
private theorem n11064_0_0j9 : SpanFeatureComponent (atomOwner ⟨11064,by decide⟩) 138 (⟨283839,409600,by decide,by decide⟩ : ℚ) (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11064_0_0v (by simp) n11064_0_0t9
private theorem n11064_0_0j4 : SpanFeatureComponent (atomOwner ⟨11064,by decide⟩) 138 (⟨283839,409600,by decide,by decide⟩ : ℚ) (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11064_valid endpointValue11065_valid endpointPass11064_4
private theorem n11064_0_0j10 : SpanFeatureComponent (atomOwner ⟨11064,by decide⟩) 138 (⟨283839,409600,by decide,by decide⟩ : ℚ) (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11064_valid endpointValue11065_valid endpointPass11064_10
theorem atomReplay11064 : Numerics.SpanFeatureBounds (atomOwner ⟨11064,by decide⟩) (atomSpan ⟨11064,by decide⟩) (atomLeft ⟨11064,by decide⟩) (atomRight ⟨11064,by decide⟩) := by
  have hs : atomSpan ⟨11064,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11064,by decide⟩ = (⟨283839,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11064,by decide⟩ = (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11064_0_0j0
  · exact n11064_0_0j1
  · exact n11064_0_0j2
  · exact n11064_0_0j3
  · exact n11064_0_0j4
  · exact n11064_0_0j5
  · exact n11064_0_0j6
  · exact n11064_0_0j7
  · exact n11064_0_0j8
  · exact n11064_0_0j9
  · exact n11064_0_0j10
private theorem n11065_0_0j0 : SpanFeatureComponent (atomOwner ⟨11065,by decide⟩) 138 (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) (⟨490500971,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11065_0_0v (by simp) n11065_0_0t0
private theorem n11065_0_0j1 : SpanFeatureComponent (atomOwner ⟨11065,by decide⟩) 138 (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) (⟨490500971,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11065_0_0v (by simp) n11065_0_0t1
private theorem n11065_0_0j2 : SpanFeatureComponent (atomOwner ⟨11065,by decide⟩) 138 (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) (⟨490500971,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11065_0_0v (by simp) n11065_0_0t2
private theorem n11065_0_0j3 : SpanFeatureComponent (atomOwner ⟨11065,by decide⟩) 138 (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) (⟨490500971,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11065_0_0v (by simp) n11065_0_0t3
private theorem n11065_0_0j5 : SpanFeatureComponent (atomOwner ⟨11065,by decide⟩) 138 (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) (⟨490500971,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11065_0_0v (by simp) n11065_0_0t5
private theorem n11065_0_0j6 : SpanFeatureComponent (atomOwner ⟨11065,by decide⟩) 138 (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) (⟨490500971,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11065_0_0v (fun _ => activeSpan138) n11065_0_0t6
private theorem n11065_0_0j7 : SpanFeatureComponent (atomOwner ⟨11065,by decide⟩) 138 (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) (⟨490500971,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11065_0_0v (by simp) n11065_0_0t7
private theorem n11065_0_0j8 : SpanFeatureComponent (atomOwner ⟨11065,by decide⟩) 138 (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) (⟨490500971,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11065_0_0v (by simp) n11065_0_0t8
private theorem n11065_0_0j9 : SpanFeatureComponent (atomOwner ⟨11065,by decide⟩) 138 (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) (⟨490500971,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11065_0_0v (by simp) n11065_0_0t9
private theorem n11065_0_0j4 : SpanFeatureComponent (atomOwner ⟨11065,by decide⟩) 138 (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) (⟨490500971,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11065_valid endpointValue11066_valid endpointPass11065_4
private theorem n11065_0_0j10 : SpanFeatureComponent (atomOwner ⟨11065,by decide⟩) 138 (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) (⟨490500971,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11065_valid endpointValue11066_valid endpointPass11065_10
theorem atomReplay11065 : Numerics.SpanFeatureBounds (atomOwner ⟨11065,by decide⟩) (atomSpan ⟨11065,by decide⟩) (atomLeft ⟨11065,by decide⟩) (atomRight ⟨11065,by decide⟩) := by
  have hs : atomSpan ⟨11065,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11065,by decide⟩ = (⟨3923899127,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11065,by decide⟩ = (⟨490500971,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11065_0_0j0
  · exact n11065_0_0j1
  · exact n11065_0_0j2
  · exact n11065_0_0j3
  · exact n11065_0_0j4
  · exact n11065_0_0j5
  · exact n11065_0_0j6
  · exact n11065_0_0j7
  · exact n11065_0_0j8
  · exact n11065_0_0j9
  · exact n11065_0_0j10
private theorem n11066_0_0j0 : SpanFeatureComponent (atomOwner ⟨11066,by decide⟩) 138 (⟨490500971,707788800,by decide,by decide⟩ : ℚ) (⟨145337639,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11066_0_0v (by simp) n11066_0_0t0
private theorem n11066_0_0j1 : SpanFeatureComponent (atomOwner ⟨11066,by decide⟩) 138 (⟨490500971,707788800,by decide,by decide⟩ : ℚ) (⟨145337639,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11066_0_0v (by simp) n11066_0_0t1
private theorem n11066_0_0j2 : SpanFeatureComponent (atomOwner ⟨11066,by decide⟩) 138 (⟨490500971,707788800,by decide,by decide⟩ : ℚ) (⟨145337639,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11066_0_0v (by simp) n11066_0_0t2
private theorem n11066_0_0j3 : SpanFeatureComponent (atomOwner ⟨11066,by decide⟩) 138 (⟨490500971,707788800,by decide,by decide⟩ : ℚ) (⟨145337639,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11066_0_0v (by simp) n11066_0_0t3
private theorem n11066_0_0j5 : SpanFeatureComponent (atomOwner ⟨11066,by decide⟩) 138 (⟨490500971,707788800,by decide,by decide⟩ : ℚ) (⟨145337639,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11066_0_0v (by simp) n11066_0_0t5
private theorem n11066_0_0j6 : SpanFeatureComponent (atomOwner ⟨11066,by decide⟩) 138 (⟨490500971,707788800,by decide,by decide⟩ : ℚ) (⟨145337639,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11066_0_0v (fun _ => activeSpan138) n11066_0_0t6
private theorem n11066_0_0j7 : SpanFeatureComponent (atomOwner ⟨11066,by decide⟩) 138 (⟨490500971,707788800,by decide,by decide⟩ : ℚ) (⟨145337639,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11066_0_0v (by simp) n11066_0_0t7
private theorem n11066_0_0j8 : SpanFeatureComponent (atomOwner ⟨11066,by decide⟩) 138 (⟨490500971,707788800,by decide,by decide⟩ : ℚ) (⟨145337639,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11066_0_0v (by simp) n11066_0_0t8
private theorem n11066_0_0j9 : SpanFeatureComponent (atomOwner ⟨11066,by decide⟩) 138 (⟨490500971,707788800,by decide,by decide⟩ : ℚ) (⟨145337639,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11066_0_0v (by simp) n11066_0_0t9
private theorem n11066_0_0j4 : SpanFeatureComponent (atomOwner ⟨11066,by decide⟩) 138 (⟨490500971,707788800,by decide,by decide⟩ : ℚ) (⟨145337639,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11066_valid endpointValue11067_valid endpointPass11066_4
private theorem n11066_0_0j10 : SpanFeatureComponent (atomOwner ⟨11066,by decide⟩) 138 (⟨490500971,707788800,by decide,by decide⟩ : ℚ) (⟨145337639,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11066_valid endpointValue11067_valid endpointPass11066_10
theorem atomReplay11066 : Numerics.SpanFeatureBounds (atomOwner ⟨11066,by decide⟩) (atomSpan ⟨11066,by decide⟩) (atomLeft ⟨11066,by decide⟩) (atomRight ⟨11066,by decide⟩) := by
  have hs : atomSpan ⟨11066,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11066,by decide⟩ = (⟨490500971,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11066,by decide⟩ = (⟨145337639,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11066_0_0j0
  · exact n11066_0_0j1
  · exact n11066_0_0j2
  · exact n11066_0_0j3
  · exact n11066_0_0j4
  · exact n11066_0_0j5
  · exact n11066_0_0j6
  · exact n11066_0_0j7
  · exact n11066_0_0j8
  · exact n11066_0_0j9
  · exact n11066_0_0j10
private theorem n11067_0_0j0 : SpanFeatureComponent (atomOwner ⟨11067,by decide⟩) 138 (⟨145337639,209715200,by decide,by decide⟩ : ℚ) (⟨61316009,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11067_0_0v (by simp) n11067_0_0t0
private theorem n11067_0_0j1 : SpanFeatureComponent (atomOwner ⟨11067,by decide⟩) 138 (⟨145337639,209715200,by decide,by decide⟩ : ℚ) (⟨61316009,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11067_0_0v (by simp) n11067_0_0t1
private theorem n11067_0_0j2 : SpanFeatureComponent (atomOwner ⟨11067,by decide⟩) 138 (⟨145337639,209715200,by decide,by decide⟩ : ℚ) (⟨61316009,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11067_0_0v (by simp) n11067_0_0t2
private theorem n11067_0_0j3 : SpanFeatureComponent (atomOwner ⟨11067,by decide⟩) 138 (⟨145337639,209715200,by decide,by decide⟩ : ℚ) (⟨61316009,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11067_0_0v (by simp) n11067_0_0t3
private theorem n11067_0_0j5 : SpanFeatureComponent (atomOwner ⟨11067,by decide⟩) 138 (⟨145337639,209715200,by decide,by decide⟩ : ℚ) (⟨61316009,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11067_0_0v (by simp) n11067_0_0t5
private theorem n11067_0_0j6 : SpanFeatureComponent (atomOwner ⟨11067,by decide⟩) 138 (⟨145337639,209715200,by decide,by decide⟩ : ℚ) (⟨61316009,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11067_0_0v (fun _ => activeSpan138) n11067_0_0t6
private theorem n11067_0_0j7 : SpanFeatureComponent (atomOwner ⟨11067,by decide⟩) 138 (⟨145337639,209715200,by decide,by decide⟩ : ℚ) (⟨61316009,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11067_0_0v (by simp) n11067_0_0t7
private theorem n11067_0_0j8 : SpanFeatureComponent (atomOwner ⟨11067,by decide⟩) 138 (⟨145337639,209715200,by decide,by decide⟩ : ℚ) (⟨61316009,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11067_0_0v (by simp) n11067_0_0t8
private theorem n11067_0_0j9 : SpanFeatureComponent (atomOwner ⟨11067,by decide⟩) 138 (⟨145337639,209715200,by decide,by decide⟩ : ℚ) (⟨61316009,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11067_0_0v (by simp) n11067_0_0t9
private theorem n11067_0_0j4 : SpanFeatureComponent (atomOwner ⟨11067,by decide⟩) 138 (⟨145337639,209715200,by decide,by decide⟩ : ℚ) (⟨61316009,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11067_valid endpointValue11068_valid endpointPass11067_4
private theorem n11067_0_0j10 : SpanFeatureComponent (atomOwner ⟨11067,by decide⟩) 138 (⟨145337639,209715200,by decide,by decide⟩ : ℚ) (⟨61316009,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11067_valid endpointValue11068_valid endpointPass11067_10
theorem atomReplay11067 : Numerics.SpanFeatureBounds (atomOwner ⟨11067,by decide⟩) (atomSpan ⟨11067,by decide⟩) (atomLeft ⟨11067,by decide⟩) (atomRight ⟨11067,by decide⟩) := by
  have hs : atomSpan ⟨11067,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11067,by decide⟩ = (⟨145337639,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11067,by decide⟩ = (⟨61316009,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11067_0_0j0
  · exact n11067_0_0j1
  · exact n11067_0_0j2
  · exact n11067_0_0j3
  · exact n11067_0_0j4
  · exact n11067_0_0j5
  · exact n11067_0_0j6
  · exact n11067_0_0j7
  · exact n11067_0_0j8
  · exact n11067_0_0j9
  · exact n11067_0_0j10
private theorem n11068_0_0j0 : SpanFeatureComponent (atomOwner ⟨11068,by decide⟩) 138 (⟨61316009,88473600,by decide,by decide⟩ : ℚ) (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11068_0_0v (by simp) n11068_0_0t0
private theorem n11068_0_0j1 : SpanFeatureComponent (atomOwner ⟨11068,by decide⟩) 138 (⟨61316009,88473600,by decide,by decide⟩ : ℚ) (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11068_0_0v (by simp) n11068_0_0t1
private theorem n11068_0_0j2 : SpanFeatureComponent (atomOwner ⟨11068,by decide⟩) 138 (⟨61316009,88473600,by decide,by decide⟩ : ℚ) (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11068_0_0v (by simp) n11068_0_0t2
private theorem n11068_0_0j3 : SpanFeatureComponent (atomOwner ⟨11068,by decide⟩) 138 (⟨61316009,88473600,by decide,by decide⟩ : ℚ) (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11068_0_0v (by simp) n11068_0_0t3
private theorem n11068_0_0j5 : SpanFeatureComponent (atomOwner ⟨11068,by decide⟩) 138 (⟨61316009,88473600,by decide,by decide⟩ : ℚ) (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11068_0_0v (by simp) n11068_0_0t5
private theorem n11068_0_0j6 : SpanFeatureComponent (atomOwner ⟨11068,by decide⟩) 138 (⟨61316009,88473600,by decide,by decide⟩ : ℚ) (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11068_0_0v (fun _ => activeSpan138) n11068_0_0t6
private theorem n11068_0_0j7 : SpanFeatureComponent (atomOwner ⟨11068,by decide⟩) 138 (⟨61316009,88473600,by decide,by decide⟩ : ℚ) (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11068_0_0v (by simp) n11068_0_0t7
private theorem n11068_0_0j8 : SpanFeatureComponent (atomOwner ⟨11068,by decide⟩) 138 (⟨61316009,88473600,by decide,by decide⟩ : ℚ) (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11068_0_0v (by simp) n11068_0_0t8
private theorem n11068_0_0j9 : SpanFeatureComponent (atomOwner ⟨11068,by decide⟩) 138 (⟨61316009,88473600,by decide,by decide⟩ : ℚ) (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11068_0_0v (by simp) n11068_0_0t9
private theorem n11068_0_0j4 : SpanFeatureComponent (atomOwner ⟨11068,by decide⟩) 138 (⟨61316009,88473600,by decide,by decide⟩ : ℚ) (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11068_valid endpointValue11069_valid endpointPass11068_4
private theorem n11068_0_0j10 : SpanFeatureComponent (atomOwner ⟨11068,by decide⟩) 138 (⟨61316009,88473600,by decide,by decide⟩ : ℚ) (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11068_valid endpointValue11069_valid endpointPass11068_10
theorem atomReplay11068 : Numerics.SpanFeatureBounds (atomOwner ⟨11068,by decide⟩) (atomSpan ⟨11068,by decide⟩) (atomLeft ⟨11068,by decide⟩) (atomRight ⟨11068,by decide⟩) := by
  have hs : atomSpan ⟨11068,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11068,by decide⟩ = (⟨61316009,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11068,by decide⟩ = (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11068_0_0j0
  · exact n11068_0_0j1
  · exact n11068_0_0j2
  · exact n11068_0_0j3
  · exact n11068_0_0j4
  · exact n11068_0_0j5
  · exact n11068_0_0j6
  · exact n11068_0_0j7
  · exact n11068_0_0j8
  · exact n11068_0_0j9
  · exact n11068_0_0j10
private theorem n11069_0_0j0 : SpanFeatureComponent (atomOwner ⟨11069,by decide⟩) 138 (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) (⟨18168707,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11069_0_0v (by simp) n11069_0_0t0
private theorem n11069_0_0j1 : SpanFeatureComponent (atomOwner ⟨11069,by decide⟩) 138 (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) (⟨18168707,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11069_0_0v (by simp) n11069_0_0t1
private theorem n11069_0_0j2 : SpanFeatureComponent (atomOwner ⟨11069,by decide⟩) 138 (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) (⟨18168707,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11069_0_0v (by simp) n11069_0_0t2
private theorem n11069_0_0j3 : SpanFeatureComponent (atomOwner ⟨11069,by decide⟩) 138 (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) (⟨18168707,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11069_0_0v (by simp) n11069_0_0t3
private theorem n11069_0_0j5 : SpanFeatureComponent (atomOwner ⟨11069,by decide⟩) 138 (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) (⟨18168707,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11069_0_0v (by simp) n11069_0_0t5
private theorem n11069_0_0j6 : SpanFeatureComponent (atomOwner ⟨11069,by decide⟩) 138 (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) (⟨18168707,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11069_0_0v (fun _ => activeSpan138) n11069_0_0t6
private theorem n11069_0_0j7 : SpanFeatureComponent (atomOwner ⟨11069,by decide⟩) 138 (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) (⟨18168707,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11069_0_0v (by simp) n11069_0_0t7
private theorem n11069_0_0j8 : SpanFeatureComponent (atomOwner ⟨11069,by decide⟩) 138 (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) (⟨18168707,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11069_0_0v (by simp) n11069_0_0t8
private theorem n11069_0_0j9 : SpanFeatureComponent (atomOwner ⟨11069,by decide⟩) 138 (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) (⟨18168707,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11069_0_0v (by simp) n11069_0_0t9
private theorem n11069_0_0j4 : SpanFeatureComponent (atomOwner ⟨11069,by decide⟩) 138 (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) (⟨18168707,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11069_valid endpointValue11070_valid endpointPass11069_4
private theorem n11069_0_0j10 : SpanFeatureComponent (atomOwner ⟨11069,by decide⟩) 138 (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) (⟨18168707,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11069_valid endpointValue11070_valid endpointPass11069_10
theorem atomReplay11069 : Numerics.SpanFeatureBounds (atomOwner ⟨11069,by decide⟩) (atomSpan ⟨11069,by decide⟩) (atomLeft ⟨11069,by decide⟩) (atomRight ⟨11069,by decide⟩) := by
  have hs : atomSpan ⟨11069,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11069,by decide⟩ = (⟨3924332731,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11069,by decide⟩ = (⟨18168707,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11069_0_0j0
  · exact n11069_0_0j1
  · exact n11069_0_0j2
  · exact n11069_0_0j3
  · exact n11069_0_0j4
  · exact n11069_0_0j5
  · exact n11069_0_0j6
  · exact n11069_0_0j7
  · exact n11069_0_0j8
  · exact n11069_0_0j9
  · exact n11069_0_0j10
private theorem n11070_0_0j0 : SpanFeatureComponent (atomOwner ⟨11070,by decide⟩) 138 (⟨18168707,26214400,by decide,by decide⟩ : ℚ) (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11070_0_0v (by simp) n11070_0_0t0
private theorem n11070_0_0j1 : SpanFeatureComponent (atomOwner ⟨11070,by decide⟩) 138 (⟨18168707,26214400,by decide,by decide⟩ : ℚ) (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11070_0_0v (by simp) n11070_0_0t1
private theorem n11070_0_0j2 : SpanFeatureComponent (atomOwner ⟨11070,by decide⟩) 138 (⟨18168707,26214400,by decide,by decide⟩ : ℚ) (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11070_0_0v (by simp) n11070_0_0t2
private theorem n11070_0_0j3 : SpanFeatureComponent (atomOwner ⟨11070,by decide⟩) 138 (⟨18168707,26214400,by decide,by decide⟩ : ℚ) (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11070_0_0v (by simp) n11070_0_0t3
private theorem n11070_0_0j5 : SpanFeatureComponent (atomOwner ⟨11070,by decide⟩) 138 (⟨18168707,26214400,by decide,by decide⟩ : ℚ) (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11070_0_0v (by simp) n11070_0_0t5
private theorem n11070_0_0j6 : SpanFeatureComponent (atomOwner ⟨11070,by decide⟩) 138 (⟨18168707,26214400,by decide,by decide⟩ : ℚ) (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11070_0_0v (fun _ => activeSpan138) n11070_0_0t6
private theorem n11070_0_0j7 : SpanFeatureComponent (atomOwner ⟨11070,by decide⟩) 138 (⟨18168707,26214400,by decide,by decide⟩ : ℚ) (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11070_0_0v (by simp) n11070_0_0t7
private theorem n11070_0_0j8 : SpanFeatureComponent (atomOwner ⟨11070,by decide⟩) 138 (⟨18168707,26214400,by decide,by decide⟩ : ℚ) (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11070_0_0v (by simp) n11070_0_0t8
private theorem n11070_0_0j9 : SpanFeatureComponent (atomOwner ⟨11070,by decide⟩) 138 (⟨18168707,26214400,by decide,by decide⟩ : ℚ) (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11070_0_0v (by simp) n11070_0_0t9
private theorem n11070_0_0j4 : SpanFeatureComponent (atomOwner ⟨11070,by decide⟩) 138 (⟨18168707,26214400,by decide,by decide⟩ : ℚ) (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11070_valid endpointValue11071_valid endpointPass11070_4
private theorem n11070_0_0j10 : SpanFeatureComponent (atomOwner ⟨11070,by decide⟩) 138 (⟨18168707,26214400,by decide,by decide⟩ : ℚ) (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11070_valid endpointValue11071_valid endpointPass11070_10
theorem atomReplay11070 : Numerics.SpanFeatureBounds (atomOwner ⟨11070,by decide⟩) (atomSpan ⟨11070,by decide⟩) (atomLeft ⟨11070,by decide⟩) (atomRight ⟨11070,by decide⟩) := by
  have hs : atomSpan ⟨11070,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11070,by decide⟩ = (⟨18168707,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11070,by decide⟩ = (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11070_0_0j0
  · exact n11070_0_0j1
  · exact n11070_0_0j2
  · exact n11070_0_0j3
  · exact n11070_0_0j4
  · exact n11070_0_0j5
  · exact n11070_0_0j6
  · exact n11070_0_0j7
  · exact n11070_0_0j8
  · exact n11070_0_0j9
  · exact n11070_0_0j10
private theorem n11071_0_0j0 : SpanFeatureComponent (atomOwner ⟨11071,by decide⟩) 138 (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) (⟨119771,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11071_0_0v (by simp) n11071_0_0t0
private theorem n11071_0_0j1 : SpanFeatureComponent (atomOwner ⟨11071,by decide⟩) 138 (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) (⟨119771,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11071_0_0v (by simp) n11071_0_0t1
private theorem n11071_0_0j2 : SpanFeatureComponent (atomOwner ⟨11071,by decide⟩) 138 (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) (⟨119771,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11071_0_0v (by simp) n11071_0_0t2
private theorem n11071_0_0j3 : SpanFeatureComponent (atomOwner ⟨11071,by decide⟩) 138 (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) (⟨119771,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11071_0_0v (by simp) n11071_0_0t3
private theorem n11071_0_0j5 : SpanFeatureComponent (atomOwner ⟨11071,by decide⟩) 138 (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) (⟨119771,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11071_0_0v (by simp) n11071_0_0t5
private theorem n11071_0_0j6 : SpanFeatureComponent (atomOwner ⟨11071,by decide⟩) 138 (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) (⟨119771,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11071_0_0v (fun _ => activeSpan138) n11071_0_0t6
private theorem n11071_0_0j7 : SpanFeatureComponent (atomOwner ⟨11071,by decide⟩) 138 (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) (⟨119771,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11071_0_0v (by simp) n11071_0_0t7
private theorem n11071_0_0j8 : SpanFeatureComponent (atomOwner ⟨11071,by decide⟩) 138 (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) (⟨119771,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11071_0_0v (by simp) n11071_0_0t8
private theorem n11071_0_0j9 : SpanFeatureComponent (atomOwner ⟨11071,by decide⟩) 138 (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) (⟨119771,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11071_0_0v (by simp) n11071_0_0t9
private theorem n11071_0_0j4 : SpanFeatureComponent (atomOwner ⟨11071,by decide⟩) 138 (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) (⟨119771,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11071_valid endpointValue11072_valid endpointPass11071_4
private theorem n11071_0_0j10 : SpanFeatureComponent (atomOwner ⟨11071,by decide⟩) 138 (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) (⟨119771,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11071_valid endpointValue11072_valid endpointPass11071_10
theorem atomReplay11071 : Numerics.SpanFeatureBounds (atomOwner ⟨11071,by decide⟩) (atomSpan ⟨11071,by decide⟩) (atomLeft ⟨11071,by decide⟩) (atomRight ⟨11071,by decide⟩) := by
  have hs : atomSpan ⟨11071,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11071,by decide⟩ = (⟨3924548513,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11071,by decide⟩ = (⟨119771,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11071_0_0j0
  · exact n11071_0_0j1
  · exact n11071_0_0j2
  · exact n11071_0_0j3
  · exact n11071_0_0j4
  · exact n11071_0_0j5
  · exact n11071_0_0j6
  · exact n11071_0_0j7
  · exact n11071_0_0j8
  · exact n11071_0_0j9
  · exact n11071_0_0j10

theorem replayPart345 : CoversIndices AtomReplayed 11040 11072 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11040 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11040
  · intro h
    exact atomReplay11041
  · intro h
    exact atomReplay11042
  · intro h
    exact atomReplay11043
  · intro h
    exact atomReplay11044
  · intro h
    exact atomReplay11045
  · intro h
    exact atomReplay11046
  · intro h
    exact atomReplay11047
  · intro h
    exact atomReplay11048
  · intro h
    exact atomReplay11049
  · intro h
    exact atomReplay11050
  · intro h
    exact atomReplay11051
  · intro h
    exact atomReplay11052
  · intro h
    exact atomReplay11053
  · intro h
    exact atomReplay11054
  · intro h
    exact atomReplay11055
  · intro h
    exact atomReplay11056
  · intro h
    exact atomReplay11057
  · intro h
    exact atomReplay11058
  · intro h
    exact atomReplay11059
  · intro h
    exact atomReplay11060
  · intro h
    exact atomReplay11061
  · intro h
    exact atomReplay11062
  · intro h
    exact atomReplay11063
  · intro h
    exact atomReplay11064
  · intro h
    exact atomReplay11065
  · intro h
    exact atomReplay11066
  · intro h
    exact atomReplay11067
  · intro h
    exact atomReplay11068
  · intro h
    exact atomReplay11069
  · intro h
    exact atomReplay11070
  · intro h
    exact atomReplay11071
end Frankl.CertificateFeature
