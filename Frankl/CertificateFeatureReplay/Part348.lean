import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part348
import Frankl.CertificateFeatureReplay.Part346
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part050
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11136_0_0j0 : SpanFeatureComponent (atomOwner ⟨11136,by decide⟩) 138 (⟨4443,6400,by decide,by decide⟩ : ℚ) (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11136_0_0v (by simp) n11136_0_0t0
private theorem n11136_0_0j1 : SpanFeatureComponent (atomOwner ⟨11136,by decide⟩) 138 (⟨4443,6400,by decide,by decide⟩ : ℚ) (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11136_0_0v (by simp) n11136_0_0t1
private theorem n11136_0_0j2 : SpanFeatureComponent (atomOwner ⟨11136,by decide⟩) 138 (⟨4443,6400,by decide,by decide⟩ : ℚ) (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11136_0_0v (by simp) n11136_0_0t2
private theorem n11136_0_0j3 : SpanFeatureComponent (atomOwner ⟨11136,by decide⟩) 138 (⟨4443,6400,by decide,by decide⟩ : ℚ) (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11136_0_0v (by simp) n11136_0_0t3
private theorem n11136_0_0j5 : SpanFeatureComponent (atomOwner ⟨11136,by decide⟩) 138 (⟨4443,6400,by decide,by decide⟩ : ℚ) (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11136_0_0v (by simp) n11136_0_0t5
private theorem n11136_0_0j6 : SpanFeatureComponent (atomOwner ⟨11136,by decide⟩) 138 (⟨4443,6400,by decide,by decide⟩ : ℚ) (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11136_0_0v (fun _ => activeSpan138) n11136_0_0t6
private theorem n11136_0_0j7 : SpanFeatureComponent (atomOwner ⟨11136,by decide⟩) 138 (⟨4443,6400,by decide,by decide⟩ : ℚ) (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11136_0_0v (by simp) n11136_0_0t7
private theorem n11136_0_0j8 : SpanFeatureComponent (atomOwner ⟨11136,by decide⟩) 138 (⟨4443,6400,by decide,by decide⟩ : ℚ) (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11136_0_0v (by simp) n11136_0_0t8
private theorem n11136_0_0j9 : SpanFeatureComponent (atomOwner ⟨11136,by decide⟩) 138 (⟨4443,6400,by decide,by decide⟩ : ℚ) (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11136_0_0v (by simp) n11136_0_0t9
private theorem n11136_0_0j4 : SpanFeatureComponent (atomOwner ⟨11136,by decide⟩) 138 (⟨4443,6400,by decide,by decide⟩ : ℚ) (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11136_valid endpointValue11137_valid endpointPass11136_4
private theorem n11136_0_0j10 : SpanFeatureComponent (atomOwner ⟨11136,by decide⟩) 138 (⟨4443,6400,by decide,by decide⟩ : ℚ) (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11136_valid endpointValue11137_valid endpointPass11136_10
theorem atomReplay11136 : Numerics.SpanFeatureBounds (atomOwner ⟨11136,by decide⟩) (atomSpan ⟨11136,by decide⟩) (atomLeft ⟨11136,by decide⟩) (atomRight ⟨11136,by decide⟩) := by
  have hs : atomSpan ⟨11136,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11136,by decide⟩ = (⟨4443,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11136,by decide⟩ = (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11136_0_0j0
  · exact n11136_0_0j1
  · exact n11136_0_0j2
  · exact n11136_0_0j3
  · exact n11136_0_0j4
  · exact n11136_0_0j5
  · exact n11136_0_0j6
  · exact n11136_0_0j7
  · exact n11136_0_0j8
  · exact n11136_0_0j9
  · exact n11136_0_0j10
private theorem n11137_0_0j0 : SpanFeatureComponent (atomOwner ⟨11137,by decide⟩) 138 (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) (⟨491380847,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11137_0_0v (by simp) n11137_0_0t0
private theorem n11137_0_0j1 : SpanFeatureComponent (atomOwner ⟨11137,by decide⟩) 138 (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) (⟨491380847,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11137_0_0v (by simp) n11137_0_0t1
private theorem n11137_0_0j2 : SpanFeatureComponent (atomOwner ⟨11137,by decide⟩) 138 (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) (⟨491380847,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11137_0_0v (by simp) n11137_0_0t2
private theorem n11137_0_0j3 : SpanFeatureComponent (atomOwner ⟨11137,by decide⟩) 138 (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) (⟨491380847,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11137_0_0v (by simp) n11137_0_0t3
private theorem n11137_0_0j5 : SpanFeatureComponent (atomOwner ⟨11137,by decide⟩) 138 (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) (⟨491380847,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11137_0_0v (by simp) n11137_0_0t5
private theorem n11137_0_0j6 : SpanFeatureComponent (atomOwner ⟨11137,by decide⟩) 138 (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) (⟨491380847,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11137_0_0v (fun _ => activeSpan138) n11137_0_0t6
private theorem n11137_0_0j7 : SpanFeatureComponent (atomOwner ⟨11137,by decide⟩) 138 (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) (⟨491380847,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11137_0_0v (by simp) n11137_0_0t7
private theorem n11137_0_0j8 : SpanFeatureComponent (atomOwner ⟨11137,by decide⟩) 138 (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) (⟨491380847,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11137_0_0v (by simp) n11137_0_0t8
private theorem n11137_0_0j9 : SpanFeatureComponent (atomOwner ⟨11137,by decide⟩) 138 (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) (⟨491380847,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11137_0_0v (by simp) n11137_0_0t9
private theorem n11137_0_0j4 : SpanFeatureComponent (atomOwner ⟨11137,by decide⟩) 138 (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) (⟨491380847,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11137_valid endpointValue11138_valid endpointPass11137_4
private theorem n11137_0_0j10 : SpanFeatureComponent (atomOwner ⟨11137,by decide⟩) 138 (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) (⟨491380847,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11137_valid endpointValue11138_valid endpointPass11137_10
theorem atomReplay11137 : Numerics.SpanFeatureBounds (atomOwner ⟨11137,by decide⟩) (atomSpan ⟨11137,by decide⟩) (atomLeft ⟨11137,by decide⟩) (atomRight ⟨11137,by decide⟩) := by
  have hs : atomSpan ⟨11137,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11137,by decide⟩ = (⟨3930964703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11137,by decide⟩ = (⟨491380847,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11137_0_0j0
  · exact n11137_0_0j1
  · exact n11137_0_0j2
  · exact n11137_0_0j3
  · exact n11137_0_0j4
  · exact n11137_0_0j5
  · exact n11137_0_0j6
  · exact n11137_0_0j7
  · exact n11137_0_0j8
  · exact n11137_0_0j9
  · exact n11137_0_0j10
private theorem n11138_0_0j0 : SpanFeatureComponent (atomOwner ⟨11138,by decide⟩) 138 (⟨491380847,707788800,by decide,by decide⟩ : ℚ) (⟨145597343,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11138_0_0v (by simp) n11138_0_0t0
private theorem n11138_0_0j1 : SpanFeatureComponent (atomOwner ⟨11138,by decide⟩) 138 (⟨491380847,707788800,by decide,by decide⟩ : ℚ) (⟨145597343,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11138_0_0v (by simp) n11138_0_0t1
private theorem n11138_0_0j2 : SpanFeatureComponent (atomOwner ⟨11138,by decide⟩) 138 (⟨491380847,707788800,by decide,by decide⟩ : ℚ) (⟨145597343,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11138_0_0v (by simp) n11138_0_0t2
private theorem n11138_0_0j3 : SpanFeatureComponent (atomOwner ⟨11138,by decide⟩) 138 (⟨491380847,707788800,by decide,by decide⟩ : ℚ) (⟨145597343,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11138_0_0v (by simp) n11138_0_0t3
private theorem n11138_0_0j5 : SpanFeatureComponent (atomOwner ⟨11138,by decide⟩) 138 (⟨491380847,707788800,by decide,by decide⟩ : ℚ) (⟨145597343,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11138_0_0v (by simp) n11138_0_0t5
private theorem n11138_0_0j6 : SpanFeatureComponent (atomOwner ⟨11138,by decide⟩) 138 (⟨491380847,707788800,by decide,by decide⟩ : ℚ) (⟨145597343,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11138_0_0v (fun _ => activeSpan138) n11138_0_0t6
private theorem n11138_0_0j7 : SpanFeatureComponent (atomOwner ⟨11138,by decide⟩) 138 (⟨491380847,707788800,by decide,by decide⟩ : ℚ) (⟨145597343,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11138_0_0v (by simp) n11138_0_0t7
private theorem n11138_0_0j8 : SpanFeatureComponent (atomOwner ⟨11138,by decide⟩) 138 (⟨491380847,707788800,by decide,by decide⟩ : ℚ) (⟨145597343,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11138_0_0v (by simp) n11138_0_0t8
private theorem n11138_0_0j9 : SpanFeatureComponent (atomOwner ⟨11138,by decide⟩) 138 (⟨491380847,707788800,by decide,by decide⟩ : ℚ) (⟨145597343,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11138_0_0v (by simp) n11138_0_0t9
private theorem n11138_0_0j4 : SpanFeatureComponent (atomOwner ⟨11138,by decide⟩) 138 (⟨491380847,707788800,by decide,by decide⟩ : ℚ) (⟨145597343,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11138_valid endpointValue11139_valid endpointPass11138_4
private theorem n11138_0_0j10 : SpanFeatureComponent (atomOwner ⟨11138,by decide⟩) 138 (⟨491380847,707788800,by decide,by decide⟩ : ℚ) (⟨145597343,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11138_valid endpointValue11139_valid endpointPass11138_10
theorem atomReplay11138 : Numerics.SpanFeatureBounds (atomOwner ⟨11138,by decide⟩) (atomSpan ⟨11138,by decide⟩) (atomLeft ⟨11138,by decide⟩) (atomRight ⟨11138,by decide⟩) := by
  have hs : atomSpan ⟨11138,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11138,by decide⟩ = (⟨491380847,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11138,by decide⟩ = (⟨145597343,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11138_0_0j0
  · exact n11138_0_0j1
  · exact n11138_0_0j2
  · exact n11138_0_0j3
  · exact n11138_0_0j4
  · exact n11138_0_0j5
  · exact n11138_0_0j6
  · exact n11138_0_0j7
  · exact n11138_0_0j8
  · exact n11138_0_0j9
  · exact n11138_0_0j10
private theorem n11139_0_0j0 : SpanFeatureComponent (atomOwner ⟨11139,by decide⟩) 138 (⟨145597343,209715200,by decide,by decide⟩ : ℚ) (⟨61425143,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11139_0_0v (by simp) n11139_0_0t0
private theorem n11139_0_0j1 : SpanFeatureComponent (atomOwner ⟨11139,by decide⟩) 138 (⟨145597343,209715200,by decide,by decide⟩ : ℚ) (⟨61425143,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11139_0_0v (by simp) n11139_0_0t1
private theorem n11139_0_0j2 : SpanFeatureComponent (atomOwner ⟨11139,by decide⟩) 138 (⟨145597343,209715200,by decide,by decide⟩ : ℚ) (⟨61425143,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11139_0_0v (by simp) n11139_0_0t2
private theorem n11139_0_0j3 : SpanFeatureComponent (atomOwner ⟨11139,by decide⟩) 138 (⟨145597343,209715200,by decide,by decide⟩ : ℚ) (⟨61425143,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11139_0_0v (by simp) n11139_0_0t3
private theorem n11139_0_0j5 : SpanFeatureComponent (atomOwner ⟨11139,by decide⟩) 138 (⟨145597343,209715200,by decide,by decide⟩ : ℚ) (⟨61425143,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11139_0_0v (by simp) n11139_0_0t5
private theorem n11139_0_0j6 : SpanFeatureComponent (atomOwner ⟨11139,by decide⟩) 138 (⟨145597343,209715200,by decide,by decide⟩ : ℚ) (⟨61425143,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11139_0_0v (fun _ => activeSpan138) n11139_0_0t6
private theorem n11139_0_0j7 : SpanFeatureComponent (atomOwner ⟨11139,by decide⟩) 138 (⟨145597343,209715200,by decide,by decide⟩ : ℚ) (⟨61425143,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11139_0_0v (by simp) n11139_0_0t7
private theorem n11139_0_0j8 : SpanFeatureComponent (atomOwner ⟨11139,by decide⟩) 138 (⟨145597343,209715200,by decide,by decide⟩ : ℚ) (⟨61425143,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11139_0_0v (by simp) n11139_0_0t8
private theorem n11139_0_0j9 : SpanFeatureComponent (atomOwner ⟨11139,by decide⟩) 138 (⟨145597343,209715200,by decide,by decide⟩ : ℚ) (⟨61425143,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11139_0_0v (by simp) n11139_0_0t9
private theorem n11139_0_0j4 : SpanFeatureComponent (atomOwner ⟨11139,by decide⟩) 138 (⟨145597343,209715200,by decide,by decide⟩ : ℚ) (⟨61425143,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11139_valid endpointValue11140_valid endpointPass11139_4
private theorem n11139_0_0j10 : SpanFeatureComponent (atomOwner ⟨11139,by decide⟩) 138 (⟨145597343,209715200,by decide,by decide⟩ : ℚ) (⟨61425143,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11139_valid endpointValue11140_valid endpointPass11139_10
theorem atomReplay11139 : Numerics.SpanFeatureBounds (atomOwner ⟨11139,by decide⟩) (atomSpan ⟨11139,by decide⟩) (atomLeft ⟨11139,by decide⟩) (atomRight ⟨11139,by decide⟩) := by
  have hs : atomSpan ⟨11139,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11139,by decide⟩ = (⟨145597343,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11139,by decide⟩ = (⟨61425143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11139_0_0j0
  · exact n11139_0_0j1
  · exact n11139_0_0j2
  · exact n11139_0_0j3
  · exact n11139_0_0j4
  · exact n11139_0_0j5
  · exact n11139_0_0j6
  · exact n11139_0_0j7
  · exact n11139_0_0j8
  · exact n11139_0_0j9
  · exact n11139_0_0j10
private theorem n11140_0_0j0 : SpanFeatureComponent (atomOwner ⟨11140,by decide⟩) 138 (⟨61425143,88473600,by decide,by decide⟩ : ℚ) (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11140_0_0v (by simp) n11140_0_0t0
private theorem n11140_0_0j1 : SpanFeatureComponent (atomOwner ⟨11140,by decide⟩) 138 (⟨61425143,88473600,by decide,by decide⟩ : ℚ) (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11140_0_0v (by simp) n11140_0_0t1
private theorem n11140_0_0j2 : SpanFeatureComponent (atomOwner ⟨11140,by decide⟩) 138 (⟨61425143,88473600,by decide,by decide⟩ : ℚ) (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11140_0_0v (by simp) n11140_0_0t2
private theorem n11140_0_0j3 : SpanFeatureComponent (atomOwner ⟨11140,by decide⟩) 138 (⟨61425143,88473600,by decide,by decide⟩ : ℚ) (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11140_0_0v (by simp) n11140_0_0t3
private theorem n11140_0_0j5 : SpanFeatureComponent (atomOwner ⟨11140,by decide⟩) 138 (⟨61425143,88473600,by decide,by decide⟩ : ℚ) (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11140_0_0v (by simp) n11140_0_0t5
private theorem n11140_0_0j6 : SpanFeatureComponent (atomOwner ⟨11140,by decide⟩) 138 (⟨61425143,88473600,by decide,by decide⟩ : ℚ) (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11140_0_0v (fun _ => activeSpan138) n11140_0_0t6
private theorem n11140_0_0j7 : SpanFeatureComponent (atomOwner ⟨11140,by decide⟩) 138 (⟨61425143,88473600,by decide,by decide⟩ : ℚ) (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11140_0_0v (by simp) n11140_0_0t7
private theorem n11140_0_0j8 : SpanFeatureComponent (atomOwner ⟨11140,by decide⟩) 138 (⟨61425143,88473600,by decide,by decide⟩ : ℚ) (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11140_0_0v (by simp) n11140_0_0t8
private theorem n11140_0_0j9 : SpanFeatureComponent (atomOwner ⟨11140,by decide⟩) 138 (⟨61425143,88473600,by decide,by decide⟩ : ℚ) (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11140_0_0v (by simp) n11140_0_0t9
private theorem n11140_0_0j4 : SpanFeatureComponent (atomOwner ⟨11140,by decide⟩) 138 (⟨61425143,88473600,by decide,by decide⟩ : ℚ) (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11140_valid endpointValue11141_valid endpointPass11140_4
private theorem n11140_0_0j10 : SpanFeatureComponent (atomOwner ⟨11140,by decide⟩) 138 (⟨61425143,88473600,by decide,by decide⟩ : ℚ) (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11140_valid endpointValue11141_valid endpointPass11140_10
theorem atomReplay11140 : Numerics.SpanFeatureBounds (atomOwner ⟨11140,by decide⟩) (atomSpan ⟨11140,by decide⟩) (atomLeft ⟨11140,by decide⟩) (atomRight ⟨11140,by decide⟩) := by
  have hs : atomSpan ⟨11140,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11140,by decide⟩ = (⟨61425143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11140,by decide⟩ = (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11140_0_0j0
  · exact n11140_0_0j1
  · exact n11140_0_0j2
  · exact n11140_0_0j3
  · exact n11140_0_0j4
  · exact n11140_0_0j5
  · exact n11140_0_0j6
  · exact n11140_0_0j7
  · exact n11140_0_0j8
  · exact n11140_0_0j9
  · exact n11140_0_0j10
private theorem n11141_0_0j0 : SpanFeatureComponent (atomOwner ⟨11141,by decide⟩) 138 (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) (⟨18200783,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11141_0_0v (by simp) n11141_0_0t0
private theorem n11141_0_0j1 : SpanFeatureComponent (atomOwner ⟨11141,by decide⟩) 138 (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) (⟨18200783,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11141_0_0v (by simp) n11141_0_0t1
private theorem n11141_0_0j2 : SpanFeatureComponent (atomOwner ⟨11141,by decide⟩) 138 (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) (⟨18200783,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11141_0_0v (by simp) n11141_0_0t2
private theorem n11141_0_0j3 : SpanFeatureComponent (atomOwner ⟨11141,by decide⟩) 138 (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) (⟨18200783,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11141_0_0v (by simp) n11141_0_0t3
private theorem n11141_0_0j5 : SpanFeatureComponent (atomOwner ⟨11141,by decide⟩) 138 (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) (⟨18200783,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11141_0_0v (by simp) n11141_0_0t5
private theorem n11141_0_0j6 : SpanFeatureComponent (atomOwner ⟨11141,by decide⟩) 138 (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) (⟨18200783,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11141_0_0v (fun _ => activeSpan138) n11141_0_0t6
private theorem n11141_0_0j7 : SpanFeatureComponent (atomOwner ⟨11141,by decide⟩) 138 (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) (⟨18200783,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11141_0_0v (by simp) n11141_0_0t7
private theorem n11141_0_0j8 : SpanFeatureComponent (atomOwner ⟨11141,by decide⟩) 138 (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) (⟨18200783,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11141_0_0v (by simp) n11141_0_0t8
private theorem n11141_0_0j9 : SpanFeatureComponent (atomOwner ⟨11141,by decide⟩) 138 (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) (⟨18200783,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11141_0_0v (by simp) n11141_0_0t9
private theorem n11141_0_0j4 : SpanFeatureComponent (atomOwner ⟨11141,by decide⟩) 138 (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) (⟨18200783,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11141_valid endpointValue11142_valid endpointPass11141_4
private theorem n11141_0_0j10 : SpanFeatureComponent (atomOwner ⟨11141,by decide⟩) 138 (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) (⟨18200783,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11141_valid endpointValue11142_valid endpointPass11141_10
theorem atomReplay11141 : Numerics.SpanFeatureBounds (atomOwner ⟨11141,by decide⟩) (atomSpan ⟨11141,by decide⟩) (atomLeft ⟨11141,by decide⟩) (atomRight ⟨11141,by decide⟩) := by
  have hs : atomSpan ⟨11141,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11141,by decide⟩ = (⟨3931289443,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11141,by decide⟩ = (⟨18200783,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11141_0_0j0
  · exact n11141_0_0j1
  · exact n11141_0_0j2
  · exact n11141_0_0j3
  · exact n11141_0_0j4
  · exact n11141_0_0j5
  · exact n11141_0_0j6
  · exact n11141_0_0j7
  · exact n11141_0_0j8
  · exact n11141_0_0j9
  · exact n11141_0_0j10
private theorem n11142_0_0j0 : SpanFeatureComponent (atomOwner ⟨11142,by decide⟩) 138 (⟨18200783,26214400,by decide,by decide⟩ : ℚ) (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11142_0_0v (by simp) n11142_0_0t0
private theorem n11142_0_0j1 : SpanFeatureComponent (atomOwner ⟨11142,by decide⟩) 138 (⟨18200783,26214400,by decide,by decide⟩ : ℚ) (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11142_0_0v (by simp) n11142_0_0t1
private theorem n11142_0_0j2 : SpanFeatureComponent (atomOwner ⟨11142,by decide⟩) 138 (⟨18200783,26214400,by decide,by decide⟩ : ℚ) (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11142_0_0v (by simp) n11142_0_0t2
private theorem n11142_0_0j3 : SpanFeatureComponent (atomOwner ⟨11142,by decide⟩) 138 (⟨18200783,26214400,by decide,by decide⟩ : ℚ) (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11142_0_0v (by simp) n11142_0_0t3
private theorem n11142_0_0j5 : SpanFeatureComponent (atomOwner ⟨11142,by decide⟩) 138 (⟨18200783,26214400,by decide,by decide⟩ : ℚ) (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11142_0_0v (by simp) n11142_0_0t5
private theorem n11142_0_0j6 : SpanFeatureComponent (atomOwner ⟨11142,by decide⟩) 138 (⟨18200783,26214400,by decide,by decide⟩ : ℚ) (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11142_0_0v (fun _ => activeSpan138) n11142_0_0t6
private theorem n11142_0_0j7 : SpanFeatureComponent (atomOwner ⟨11142,by decide⟩) 138 (⟨18200783,26214400,by decide,by decide⟩ : ℚ) (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11142_0_0v (by simp) n11142_0_0t7
private theorem n11142_0_0j8 : SpanFeatureComponent (atomOwner ⟨11142,by decide⟩) 138 (⟨18200783,26214400,by decide,by decide⟩ : ℚ) (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11142_0_0v (by simp) n11142_0_0t8
private theorem n11142_0_0j9 : SpanFeatureComponent (atomOwner ⟨11142,by decide⟩) 138 (⟨18200783,26214400,by decide,by decide⟩ : ℚ) (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11142_0_0v (by simp) n11142_0_0t9
private theorem n11142_0_0j4 : SpanFeatureComponent (atomOwner ⟨11142,by decide⟩) 138 (⟨18200783,26214400,by decide,by decide⟩ : ℚ) (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11142_valid endpointValue11143_valid endpointPass11142_4
private theorem n11142_0_0j10 : SpanFeatureComponent (atomOwner ⟨11142,by decide⟩) 138 (⟨18200783,26214400,by decide,by decide⟩ : ℚ) (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11142_valid endpointValue11143_valid endpointPass11142_10
theorem atomReplay11142 : Numerics.SpanFeatureBounds (atomOwner ⟨11142,by decide⟩) (atomSpan ⟨11142,by decide⟩) (atomLeft ⟨11142,by decide⟩) (atomRight ⟨11142,by decide⟩) := by
  have hs : atomSpan ⟨11142,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11142,by decide⟩ = (⟨18200783,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11142,by decide⟩ = (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11142_0_0j0
  · exact n11142_0_0j1
  · exact n11142_0_0j2
  · exact n11142_0_0j3
  · exact n11142_0_0j4
  · exact n11142_0_0j5
  · exact n11142_0_0j6
  · exact n11142_0_0j7
  · exact n11142_0_0j8
  · exact n11142_0_0j9
  · exact n11142_0_0j10
private theorem n11143_0_0j0 : SpanFeatureComponent (atomOwner ⟨11143,by decide⟩) 138 (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) (⟨7678763,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11143_0_0v (by simp) n11143_0_0t0
private theorem n11143_0_0j1 : SpanFeatureComponent (atomOwner ⟨11143,by decide⟩) 138 (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) (⟨7678763,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11143_0_0v (by simp) n11143_0_0t1
private theorem n11143_0_0j2 : SpanFeatureComponent (atomOwner ⟨11143,by decide⟩) 138 (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) (⟨7678763,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11143_0_0v (by simp) n11143_0_0t2
private theorem n11143_0_0j3 : SpanFeatureComponent (atomOwner ⟨11143,by decide⟩) 138 (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) (⟨7678763,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11143_0_0v (by simp) n11143_0_0t3
private theorem n11143_0_0j5 : SpanFeatureComponent (atomOwner ⟨11143,by decide⟩) 138 (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) (⟨7678763,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11143_0_0v (by simp) n11143_0_0t5
private theorem n11143_0_0j6 : SpanFeatureComponent (atomOwner ⟨11143,by decide⟩) 138 (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) (⟨7678763,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11143_0_0v (fun _ => activeSpan138) n11143_0_0t6
private theorem n11143_0_0j7 : SpanFeatureComponent (atomOwner ⟨11143,by decide⟩) 138 (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) (⟨7678763,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11143_0_0v (by simp) n11143_0_0t7
private theorem n11143_0_0j8 : SpanFeatureComponent (atomOwner ⟨11143,by decide⟩) 138 (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) (⟨7678763,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11143_0_0v (by simp) n11143_0_0t8
private theorem n11143_0_0j9 : SpanFeatureComponent (atomOwner ⟨11143,by decide⟩) 138 (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) (⟨7678763,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11143_0_0v (by simp) n11143_0_0t9
private theorem n11143_0_0j4 : SpanFeatureComponent (atomOwner ⟨11143,by decide⟩) 138 (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) (⟨7678763,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11143_valid endpointValue11144_valid endpointPass11143_4
private theorem n11143_0_0j10 : SpanFeatureComponent (atomOwner ⟨11143,by decide⟩) 138 (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) (⟨7678763,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11143_valid endpointValue11144_valid endpointPass11143_10
theorem atomReplay11143 : Numerics.SpanFeatureBounds (atomOwner ⟨11143,by decide⟩) (atomSpan ⟨11143,by decide⟩) (atomLeft ⟨11143,by decide⟩) (atomRight ⟨11143,by decide⟩) := by
  have hs : atomSpan ⟨11143,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11143,by decide⟩ = (⟨3931448201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11143,by decide⟩ = (⟨7678763,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11143_0_0j0
  · exact n11143_0_0j1
  · exact n11143_0_0j2
  · exact n11143_0_0j3
  · exact n11143_0_0j4
  · exact n11143_0_0j5
  · exact n11143_0_0j6
  · exact n11143_0_0j7
  · exact n11143_0_0j8
  · exact n11143_0_0j9
  · exact n11143_0_0j10
private theorem n11144_0_0j0 : SpanFeatureComponent (atomOwner ⟨11144,by decide⟩) 138 (⟨7678763,11059200,by decide,by decide⟩ : ℚ) (⟨145614981,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11144_0_0v (by simp) n11144_0_0t0
private theorem n11144_0_0j1 : SpanFeatureComponent (atomOwner ⟨11144,by decide⟩) 138 (⟨7678763,11059200,by decide,by decide⟩ : ℚ) (⟨145614981,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11144_0_0v (by simp) n11144_0_0t1
private theorem n11144_0_0j2 : SpanFeatureComponent (atomOwner ⟨11144,by decide⟩) 138 (⟨7678763,11059200,by decide,by decide⟩ : ℚ) (⟨145614981,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11144_0_0v (by simp) n11144_0_0t2
private theorem n11144_0_0j3 : SpanFeatureComponent (atomOwner ⟨11144,by decide⟩) 138 (⟨7678763,11059200,by decide,by decide⟩ : ℚ) (⟨145614981,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11144_0_0v (by simp) n11144_0_0t3
private theorem n11144_0_0j5 : SpanFeatureComponent (atomOwner ⟨11144,by decide⟩) 138 (⟨7678763,11059200,by decide,by decide⟩ : ℚ) (⟨145614981,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11144_0_0v (by simp) n11144_0_0t5
private theorem n11144_0_0j6 : SpanFeatureComponent (atomOwner ⟨11144,by decide⟩) 138 (⟨7678763,11059200,by decide,by decide⟩ : ℚ) (⟨145614981,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11144_0_0v (fun _ => activeSpan138) n11144_0_0t6
private theorem n11144_0_0j7 : SpanFeatureComponent (atomOwner ⟨11144,by decide⟩) 138 (⟨7678763,11059200,by decide,by decide⟩ : ℚ) (⟨145614981,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11144_0_0v (by simp) n11144_0_0t7
private theorem n11144_0_0j8 : SpanFeatureComponent (atomOwner ⟨11144,by decide⟩) 138 (⟨7678763,11059200,by decide,by decide⟩ : ℚ) (⟨145614981,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11144_0_0v (by simp) n11144_0_0t8
private theorem n11144_0_0j9 : SpanFeatureComponent (atomOwner ⟨11144,by decide⟩) 138 (⟨7678763,11059200,by decide,by decide⟩ : ℚ) (⟨145614981,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11144_0_0v (by simp) n11144_0_0t9
private theorem n11144_0_0j4 : SpanFeatureComponent (atomOwner ⟨11144,by decide⟩) 138 (⟨7678763,11059200,by decide,by decide⟩ : ℚ) (⟨145614981,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11144_valid endpointValue11145_valid endpointPass11144_4
private theorem n11144_0_0j10 : SpanFeatureComponent (atomOwner ⟨11144,by decide⟩) 138 (⟨7678763,11059200,by decide,by decide⟩ : ℚ) (⟨145614981,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11144_valid endpointValue11145_valid endpointPass11144_10
theorem atomReplay11144 : Numerics.SpanFeatureBounds (atomOwner ⟨11144,by decide⟩) (atomSpan ⟨11144,by decide⟩) (atomLeft ⟨11144,by decide⟩) (atomRight ⟨11144,by decide⟩) := by
  have hs : atomSpan ⟨11144,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11144,by decide⟩ = (⟨7678763,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11144,by decide⟩ = (⟨145614981,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11144_0_0j0
  · exact n11144_0_0j1
  · exact n11144_0_0j2
  · exact n11144_0_0j3
  · exact n11144_0_0j4
  · exact n11144_0_0j5
  · exact n11144_0_0j6
  · exact n11144_0_0j7
  · exact n11144_0_0j8
  · exact n11144_0_0j9
  · exact n11144_0_0j10
private theorem n11145_0_0j0 : SpanFeatureComponent (atomOwner ⟨11145,by decide⟩) 138 (⟨145614981,209715200,by decide,by decide⟩ : ℚ) (⟨491460211,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11145_0_0v (by simp) n11145_0_0t0
private theorem n11145_0_0j1 : SpanFeatureComponent (atomOwner ⟨11145,by decide⟩) 138 (⟨145614981,209715200,by decide,by decide⟩ : ℚ) (⟨491460211,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11145_0_0v (by simp) n11145_0_0t1
private theorem n11145_0_0j2 : SpanFeatureComponent (atomOwner ⟨11145,by decide⟩) 138 (⟨145614981,209715200,by decide,by decide⟩ : ℚ) (⟨491460211,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11145_0_0v (by simp) n11145_0_0t2
private theorem n11145_0_0j3 : SpanFeatureComponent (atomOwner ⟨11145,by decide⟩) 138 (⟨145614981,209715200,by decide,by decide⟩ : ℚ) (⟨491460211,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11145_0_0v (by simp) n11145_0_0t3
private theorem n11145_0_0j5 : SpanFeatureComponent (atomOwner ⟨11145,by decide⟩) 138 (⟨145614981,209715200,by decide,by decide⟩ : ℚ) (⟨491460211,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11145_0_0v (by simp) n11145_0_0t5
private theorem n11145_0_0j6 : SpanFeatureComponent (atomOwner ⟨11145,by decide⟩) 138 (⟨145614981,209715200,by decide,by decide⟩ : ℚ) (⟨491460211,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11145_0_0v (fun _ => activeSpan138) n11145_0_0t6
private theorem n11145_0_0j7 : SpanFeatureComponent (atomOwner ⟨11145,by decide⟩) 138 (⟨145614981,209715200,by decide,by decide⟩ : ℚ) (⟨491460211,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11145_0_0v (by simp) n11145_0_0t7
private theorem n11145_0_0j8 : SpanFeatureComponent (atomOwner ⟨11145,by decide⟩) 138 (⟨145614981,209715200,by decide,by decide⟩ : ℚ) (⟨491460211,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11145_0_0v (by simp) n11145_0_0t8
private theorem n11145_0_0j9 : SpanFeatureComponent (atomOwner ⟨11145,by decide⟩) 138 (⟨145614981,209715200,by decide,by decide⟩ : ℚ) (⟨491460211,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11145_0_0v (by simp) n11145_0_0t9
private theorem n11145_0_0j4 : SpanFeatureComponent (atomOwner ⟨11145,by decide⟩) 138 (⟨145614981,209715200,by decide,by decide⟩ : ℚ) (⟨491460211,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11145_valid endpointValue11146_valid endpointPass11145_4
private theorem n11145_0_0j10 : SpanFeatureComponent (atomOwner ⟨11145,by decide⟩) 138 (⟨145614981,209715200,by decide,by decide⟩ : ℚ) (⟨491460211,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11145_valid endpointValue11146_valid endpointPass11145_10
theorem atomReplay11145 : Numerics.SpanFeatureBounds (atomOwner ⟨11145,by decide⟩) (atomSpan ⟨11145,by decide⟩) (atomLeft ⟨11145,by decide⟩) (atomRight ⟨11145,by decide⟩) := by
  have hs : atomSpan ⟨11145,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11145,by decide⟩ = (⟨145614981,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11145,by decide⟩ = (⟨491460211,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11145_0_0j0
  · exact n11145_0_0j1
  · exact n11145_0_0j2
  · exact n11145_0_0j3
  · exact n11145_0_0j4
  · exact n11145_0_0j5
  · exact n11145_0_0j6
  · exact n11145_0_0j7
  · exact n11145_0_0j8
  · exact n11145_0_0j9
  · exact n11145_0_0j10
private theorem n11146_0_0j0 : SpanFeatureComponent (atomOwner ⟨11146,by decide⟩) 138 (⟨491460211,707788800,by decide,by decide⟩ : ℚ) (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11146_0_0v (by simp) n11146_0_0t0
private theorem n11146_0_0j1 : SpanFeatureComponent (atomOwner ⟨11146,by decide⟩) 138 (⟨491460211,707788800,by decide,by decide⟩ : ℚ) (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11146_0_0v (by simp) n11146_0_0t1
private theorem n11146_0_0j2 : SpanFeatureComponent (atomOwner ⟨11146,by decide⟩) 138 (⟨491460211,707788800,by decide,by decide⟩ : ℚ) (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11146_0_0v (by simp) n11146_0_0t2
private theorem n11146_0_0j3 : SpanFeatureComponent (atomOwner ⟨11146,by decide⟩) 138 (⟨491460211,707788800,by decide,by decide⟩ : ℚ) (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11146_0_0v (by simp) n11146_0_0t3
private theorem n11146_0_0j5 : SpanFeatureComponent (atomOwner ⟨11146,by decide⟩) 138 (⟨491460211,707788800,by decide,by decide⟩ : ℚ) (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11146_0_0v (by simp) n11146_0_0t5
private theorem n11146_0_0j6 : SpanFeatureComponent (atomOwner ⟨11146,by decide⟩) 138 (⟨491460211,707788800,by decide,by decide⟩ : ℚ) (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11146_0_0v (fun _ => activeSpan138) n11146_0_0t6
private theorem n11146_0_0j7 : SpanFeatureComponent (atomOwner ⟨11146,by decide⟩) 138 (⟨491460211,707788800,by decide,by decide⟩ : ℚ) (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11146_0_0v (by simp) n11146_0_0t7
private theorem n11146_0_0j8 : SpanFeatureComponent (atomOwner ⟨11146,by decide⟩) 138 (⟨491460211,707788800,by decide,by decide⟩ : ℚ) (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11146_0_0v (by simp) n11146_0_0t8
private theorem n11146_0_0j9 : SpanFeatureComponent (atomOwner ⟨11146,by decide⟩) 138 (⟨491460211,707788800,by decide,by decide⟩ : ℚ) (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11146_0_0v (by simp) n11146_0_0t9
private theorem n11146_0_0j4 : SpanFeatureComponent (atomOwner ⟨11146,by decide⟩) 138 (⟨491460211,707788800,by decide,by decide⟩ : ℚ) (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11146_valid endpointValue11147_valid endpointPass11146_4
private theorem n11146_0_0j10 : SpanFeatureComponent (atomOwner ⟨11146,by decide⟩) 138 (⟨491460211,707788800,by decide,by decide⟩ : ℚ) (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11146_valid endpointValue11147_valid endpointPass11146_10
theorem atomReplay11146 : Numerics.SpanFeatureBounds (atomOwner ⟨11146,by decide⟩) (atomSpan ⟨11146,by decide⟩) (atomLeft ⟨11146,by decide⟩) (atomRight ⟨11146,by decide⟩) := by
  have hs : atomSpan ⟨11146,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11146,by decide⟩ = (⟨491460211,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11146,by decide⟩ = (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11146_0_0j0
  · exact n11146_0_0j1
  · exact n11146_0_0j2
  · exact n11146_0_0j3
  · exact n11146_0_0j4
  · exact n11146_0_0j5
  · exact n11146_0_0j6
  · exact n11146_0_0j7
  · exact n11146_0_0j8
  · exact n11146_0_0j9
  · exact n11146_0_0j10
private theorem n11147_0_0j0 : SpanFeatureComponent (atomOwner ⟨11147,by decide⟩) 138 (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) (⟨2275367,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11147_0_0v (by simp) n11147_0_0t0
private theorem n11147_0_0j1 : SpanFeatureComponent (atomOwner ⟨11147,by decide⟩) 138 (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) (⟨2275367,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11147_0_0v (by simp) n11147_0_0t1
private theorem n11147_0_0j2 : SpanFeatureComponent (atomOwner ⟨11147,by decide⟩) 138 (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) (⟨2275367,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11147_0_0v (by simp) n11147_0_0t2
private theorem n11147_0_0j3 : SpanFeatureComponent (atomOwner ⟨11147,by decide⟩) 138 (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) (⟨2275367,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11147_0_0v (by simp) n11147_0_0t3
private theorem n11147_0_0j5 : SpanFeatureComponent (atomOwner ⟨11147,by decide⟩) 138 (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) (⟨2275367,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11147_0_0v (by simp) n11147_0_0t5
private theorem n11147_0_0j6 : SpanFeatureComponent (atomOwner ⟨11147,by decide⟩) 138 (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) (⟨2275367,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11147_0_0v (fun _ => activeSpan138) n11147_0_0t6
private theorem n11147_0_0j7 : SpanFeatureComponent (atomOwner ⟨11147,by decide⟩) 138 (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) (⟨2275367,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11147_0_0v (by simp) n11147_0_0t7
private theorem n11147_0_0j8 : SpanFeatureComponent (atomOwner ⟨11147,by decide⟩) 138 (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) (⟨2275367,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11147_0_0v (by simp) n11147_0_0t8
private theorem n11147_0_0j9 : SpanFeatureComponent (atomOwner ⟨11147,by decide⟩) 138 (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) (⟨2275367,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11147_0_0v (by simp) n11147_0_0t9
private theorem n11147_0_0j4 : SpanFeatureComponent (atomOwner ⟨11147,by decide⟩) 138 (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) (⟨2275367,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11147_valid endpointValue11148_valid endpointPass11147_4
private theorem n11147_0_0j10 : SpanFeatureComponent (atomOwner ⟨11147,by decide⟩) 138 (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) (⟨2275367,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11147_valid endpointValue11148_valid endpointPass11147_10
theorem atomReplay11147 : Numerics.SpanFeatureBounds (atomOwner ⟨11147,by decide⟩) (atomSpan ⟨11147,by decide⟩) (atomLeft ⟨11147,by decide⟩) (atomRight ⟨11147,by decide⟩) := by
  have hs : atomSpan ⟨11147,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11147,by decide⟩ = (⟨3931758253,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11147,by decide⟩ = (⟨2275367,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11147_0_0j0
  · exact n11147_0_0j1
  · exact n11147_0_0j2
  · exact n11147_0_0j3
  · exact n11147_0_0j4
  · exact n11147_0_0j5
  · exact n11147_0_0j6
  · exact n11147_0_0j7
  · exact n11147_0_0j8
  · exact n11147_0_0j9
  · exact n11147_0_0j10
private theorem n11148_0_0j0 : SpanFeatureComponent (atomOwner ⟨11148,by decide⟩) 138 (⟨2275367,3276800,by decide,by decide⟩ : ℚ) (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11148_0_0v (by simp) n11148_0_0t0
private theorem n11148_0_0j1 : SpanFeatureComponent (atomOwner ⟨11148,by decide⟩) 138 (⟨2275367,3276800,by decide,by decide⟩ : ℚ) (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11148_0_0v (by simp) n11148_0_0t1
private theorem n11148_0_0j2 : SpanFeatureComponent (atomOwner ⟨11148,by decide⟩) 138 (⟨2275367,3276800,by decide,by decide⟩ : ℚ) (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11148_0_0v (by simp) n11148_0_0t2
private theorem n11148_0_0j3 : SpanFeatureComponent (atomOwner ⟨11148,by decide⟩) 138 (⟨2275367,3276800,by decide,by decide⟩ : ℚ) (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11148_0_0v (by simp) n11148_0_0t3
private theorem n11148_0_0j5 : SpanFeatureComponent (atomOwner ⟨11148,by decide⟩) 138 (⟨2275367,3276800,by decide,by decide⟩ : ℚ) (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11148_0_0v (by simp) n11148_0_0t5
private theorem n11148_0_0j6 : SpanFeatureComponent (atomOwner ⟨11148,by decide⟩) 138 (⟨2275367,3276800,by decide,by decide⟩ : ℚ) (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11148_0_0v (fun _ => activeSpan138) n11148_0_0t6
private theorem n11148_0_0j7 : SpanFeatureComponent (atomOwner ⟨11148,by decide⟩) 138 (⟨2275367,3276800,by decide,by decide⟩ : ℚ) (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11148_0_0v (by simp) n11148_0_0t7
private theorem n11148_0_0j8 : SpanFeatureComponent (atomOwner ⟨11148,by decide⟩) 138 (⟨2275367,3276800,by decide,by decide⟩ : ℚ) (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11148_0_0v (by simp) n11148_0_0t8
private theorem n11148_0_0j9 : SpanFeatureComponent (atomOwner ⟨11148,by decide⟩) 138 (⟨2275367,3276800,by decide,by decide⟩ : ℚ) (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11148_0_0v (by simp) n11148_0_0t9
private theorem n11148_0_0j4 : SpanFeatureComponent (atomOwner ⟨11148,by decide⟩) 138 (⟨2275367,3276800,by decide,by decide⟩ : ℚ) (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11148_valid endpointValue11149_valid endpointPass11148_4
private theorem n11148_0_0j10 : SpanFeatureComponent (atomOwner ⟨11148,by decide⟩) 138 (⟨2275367,3276800,by decide,by decide⟩ : ℚ) (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11148_valid endpointValue11149_valid endpointPass11148_10
theorem atomReplay11148 : Numerics.SpanFeatureBounds (atomOwner ⟨11148,by decide⟩) (atomSpan ⟨11148,by decide⟩) (atomLeft ⟨11148,by decide⟩) (atomRight ⟨11148,by decide⟩) := by
  have hs : atomSpan ⟨11148,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11148,by decide⟩ = (⟨2275367,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11148,by decide⟩ = (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11148_0_0j0
  · exact n11148_0_0j1
  · exact n11148_0_0j2
  · exact n11148_0_0j3
  · exact n11148_0_0j4
  · exact n11148_0_0j5
  · exact n11148_0_0j6
  · exact n11148_0_0j7
  · exact n11148_0_0j8
  · exact n11148_0_0j9
  · exact n11148_0_0j10
private theorem n11149_0_0j0 : SpanFeatureComponent (atomOwner ⟨11149,by decide⟩) 138 (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) (⟨491498009,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11149_0_0v (by simp) n11149_0_0t0
private theorem n11149_0_0j1 : SpanFeatureComponent (atomOwner ⟨11149,by decide⟩) 138 (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) (⟨491498009,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11149_0_0v (by simp) n11149_0_0t1
private theorem n11149_0_0j2 : SpanFeatureComponent (atomOwner ⟨11149,by decide⟩) 138 (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) (⟨491498009,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11149_0_0v (by simp) n11149_0_0t2
private theorem n11149_0_0j3 : SpanFeatureComponent (atomOwner ⟨11149,by decide⟩) 138 (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) (⟨491498009,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11149_0_0v (by simp) n11149_0_0t3
private theorem n11149_0_0j5 : SpanFeatureComponent (atomOwner ⟨11149,by decide⟩) 138 (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) (⟨491498009,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11149_0_0v (by simp) n11149_0_0t5
private theorem n11149_0_0j6 : SpanFeatureComponent (atomOwner ⟨11149,by decide⟩) 138 (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) (⟨491498009,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11149_0_0v (fun _ => activeSpan138) n11149_0_0t6
private theorem n11149_0_0j7 : SpanFeatureComponent (atomOwner ⟨11149,by decide⟩) 138 (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) (⟨491498009,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11149_0_0v (by simp) n11149_0_0t7
private theorem n11149_0_0j8 : SpanFeatureComponent (atomOwner ⟨11149,by decide⟩) 138 (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) (⟨491498009,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11149_0_0v (by simp) n11149_0_0t8
private theorem n11149_0_0j9 : SpanFeatureComponent (atomOwner ⟨11149,by decide⟩) 138 (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) (⟨491498009,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11149_0_0v (by simp) n11149_0_0t9
private theorem n11149_0_0j4 : SpanFeatureComponent (atomOwner ⟨11149,by decide⟩) 138 (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) (⟨491498009,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11149_valid endpointValue11150_valid endpointPass11149_4
private theorem n11149_0_0j10 : SpanFeatureComponent (atomOwner ⟨11149,by decide⟩) 138 (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) (⟨491498009,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11149_valid endpointValue11150_valid endpointPass11149_10
theorem atomReplay11149 : Numerics.SpanFeatureBounds (atomOwner ⟨11149,by decide⟩) (atomSpan ⟨11149,by decide⟩) (atomLeft ⟨11149,by decide⟩) (atomRight ⟨11149,by decide⟩) := by
  have hs : atomSpan ⟨11149,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11149,by decide⟩ = (⟨3931909451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11149,by decide⟩ = (⟨491498009,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11149_0_0j0
  · exact n11149_0_0j1
  · exact n11149_0_0j2
  · exact n11149_0_0j3
  · exact n11149_0_0j4
  · exact n11149_0_0j5
  · exact n11149_0_0j6
  · exact n11149_0_0j7
  · exact n11149_0_0j8
  · exact n11149_0_0j9
  · exact n11149_0_0j10
private theorem n11150_0_0j0 : SpanFeatureComponent (atomOwner ⟨11150,by decide⟩) 138 (⟨491498009,707788800,by decide,by decide⟩ : ℚ) (⟨145631779,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11150_0_0v (by simp) n11150_0_0t0
private theorem n11150_0_0j1 : SpanFeatureComponent (atomOwner ⟨11150,by decide⟩) 138 (⟨491498009,707788800,by decide,by decide⟩ : ℚ) (⟨145631779,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11150_0_0v (by simp) n11150_0_0t1
private theorem n11150_0_0j2 : SpanFeatureComponent (atomOwner ⟨11150,by decide⟩) 138 (⟨491498009,707788800,by decide,by decide⟩ : ℚ) (⟨145631779,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11150_0_0v (by simp) n11150_0_0t2
private theorem n11150_0_0j3 : SpanFeatureComponent (atomOwner ⟨11150,by decide⟩) 138 (⟨491498009,707788800,by decide,by decide⟩ : ℚ) (⟨145631779,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11150_0_0v (by simp) n11150_0_0t3
private theorem n11150_0_0j5 : SpanFeatureComponent (atomOwner ⟨11150,by decide⟩) 138 (⟨491498009,707788800,by decide,by decide⟩ : ℚ) (⟨145631779,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11150_0_0v (by simp) n11150_0_0t5
private theorem n11150_0_0j6 : SpanFeatureComponent (atomOwner ⟨11150,by decide⟩) 138 (⟨491498009,707788800,by decide,by decide⟩ : ℚ) (⟨145631779,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11150_0_0v (fun _ => activeSpan138) n11150_0_0t6
private theorem n11150_0_0j7 : SpanFeatureComponent (atomOwner ⟨11150,by decide⟩) 138 (⟨491498009,707788800,by decide,by decide⟩ : ℚ) (⟨145631779,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11150_0_0v (by simp) n11150_0_0t7
private theorem n11150_0_0j8 : SpanFeatureComponent (atomOwner ⟨11150,by decide⟩) 138 (⟨491498009,707788800,by decide,by decide⟩ : ℚ) (⟨145631779,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11150_0_0v (by simp) n11150_0_0t8
private theorem n11150_0_0j9 : SpanFeatureComponent (atomOwner ⟨11150,by decide⟩) 138 (⟨491498009,707788800,by decide,by decide⟩ : ℚ) (⟨145631779,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11150_0_0v (by simp) n11150_0_0t9
private theorem n11150_0_0j4 : SpanFeatureComponent (atomOwner ⟨11150,by decide⟩) 138 (⟨491498009,707788800,by decide,by decide⟩ : ℚ) (⟨145631779,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11150_valid endpointValue11151_valid endpointPass11150_4
private theorem n11150_0_0j10 : SpanFeatureComponent (atomOwner ⟨11150,by decide⟩) 138 (⟨491498009,707788800,by decide,by decide⟩ : ℚ) (⟨145631779,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11150_valid endpointValue11151_valid endpointPass11150_10
theorem atomReplay11150 : Numerics.SpanFeatureBounds (atomOwner ⟨11150,by decide⟩) (atomSpan ⟨11150,by decide⟩) (atomLeft ⟨11150,by decide⟩) (atomRight ⟨11150,by decide⟩) := by
  have hs : atomSpan ⟨11150,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11150,by decide⟩ = (⟨491498009,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11150,by decide⟩ = (⟨145631779,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11150_0_0j0
  · exact n11150_0_0j1
  · exact n11150_0_0j2
  · exact n11150_0_0j3
  · exact n11150_0_0j4
  · exact n11150_0_0j5
  · exact n11150_0_0j6
  · exact n11150_0_0j7
  · exact n11150_0_0j8
  · exact n11150_0_0j9
  · exact n11150_0_0j10
private theorem n11151_0_0j0 : SpanFeatureComponent (atomOwner ⟨11151,by decide⟩) 138 (⟨145631779,209715200,by decide,by decide⟩ : ℚ) (⟨959993,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11151_0_0v (by simp) n11151_0_0t0
private theorem n11151_0_0j1 : SpanFeatureComponent (atomOwner ⟨11151,by decide⟩) 138 (⟨145631779,209715200,by decide,by decide⟩ : ℚ) (⟨959993,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11151_0_0v (by simp) n11151_0_0t1
private theorem n11151_0_0j2 : SpanFeatureComponent (atomOwner ⟨11151,by decide⟩) 138 (⟨145631779,209715200,by decide,by decide⟩ : ℚ) (⟨959993,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11151_0_0v (by simp) n11151_0_0t2
private theorem n11151_0_0j3 : SpanFeatureComponent (atomOwner ⟨11151,by decide⟩) 138 (⟨145631779,209715200,by decide,by decide⟩ : ℚ) (⟨959993,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11151_0_0v (by simp) n11151_0_0t3
private theorem n11151_0_0j5 : SpanFeatureComponent (atomOwner ⟨11151,by decide⟩) 138 (⟨145631779,209715200,by decide,by decide⟩ : ℚ) (⟨959993,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11151_0_0v (by simp) n11151_0_0t5
private theorem n11151_0_0j6 : SpanFeatureComponent (atomOwner ⟨11151,by decide⟩) 138 (⟨145631779,209715200,by decide,by decide⟩ : ℚ) (⟨959993,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11151_0_0v (fun _ => activeSpan138) n11151_0_0t6
private theorem n11151_0_0j7 : SpanFeatureComponent (atomOwner ⟨11151,by decide⟩) 138 (⟨145631779,209715200,by decide,by decide⟩ : ℚ) (⟨959993,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11151_0_0v (by simp) n11151_0_0t7
private theorem n11151_0_0j8 : SpanFeatureComponent (atomOwner ⟨11151,by decide⟩) 138 (⟨145631779,209715200,by decide,by decide⟩ : ℚ) (⟨959993,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11151_0_0v (by simp) n11151_0_0t8
private theorem n11151_0_0j9 : SpanFeatureComponent (atomOwner ⟨11151,by decide⟩) 138 (⟨145631779,209715200,by decide,by decide⟩ : ℚ) (⟨959993,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11151_0_0v (by simp) n11151_0_0t9
private theorem n11151_0_0j4 : SpanFeatureComponent (atomOwner ⟨11151,by decide⟩) 138 (⟨145631779,209715200,by decide,by decide⟩ : ℚ) (⟨959993,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11151_valid endpointValue11152_valid endpointPass11151_4
private theorem n11151_0_0j10 : SpanFeatureComponent (atomOwner ⟨11151,by decide⟩) 138 (⟨145631779,209715200,by decide,by decide⟩ : ℚ) (⟨959993,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11151_valid endpointValue11152_valid endpointPass11151_10
theorem atomReplay11151 : Numerics.SpanFeatureBounds (atomOwner ⟨11151,by decide⟩) (atomSpan ⟨11151,by decide⟩) (atomLeft ⟨11151,by decide⟩) (atomRight ⟨11151,by decide⟩) := by
  have hs : atomSpan ⟨11151,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11151,by decide⟩ = (⟨145631779,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11151,by decide⟩ = (⟨959993,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11151_0_0j0
  · exact n11151_0_0j1
  · exact n11151_0_0j2
  · exact n11151_0_0j3
  · exact n11151_0_0j4
  · exact n11151_0_0j5
  · exact n11151_0_0j6
  · exact n11151_0_0j7
  · exact n11151_0_0j8
  · exact n11151_0_0j9
  · exact n11151_0_0j10
private theorem n11152_0_0j0 : SpanFeatureComponent (atomOwner ⟨11152,by decide⟩) 138 (⟨959993,1382400,by decide,by decide⟩ : ℚ) (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11152_0_0v (by simp) n11152_0_0t0
private theorem n11152_0_0j1 : SpanFeatureComponent (atomOwner ⟨11152,by decide⟩) 138 (⟨959993,1382400,by decide,by decide⟩ : ℚ) (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11152_0_0v (by simp) n11152_0_0t1
private theorem n11152_0_0j2 : SpanFeatureComponent (atomOwner ⟨11152,by decide⟩) 138 (⟨959993,1382400,by decide,by decide⟩ : ℚ) (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11152_0_0v (by simp) n11152_0_0t2
private theorem n11152_0_0j3 : SpanFeatureComponent (atomOwner ⟨11152,by decide⟩) 138 (⟨959993,1382400,by decide,by decide⟩ : ℚ) (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11152_0_0v (by simp) n11152_0_0t3
private theorem n11152_0_0j5 : SpanFeatureComponent (atomOwner ⟨11152,by decide⟩) 138 (⟨959993,1382400,by decide,by decide⟩ : ℚ) (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11152_0_0v (by simp) n11152_0_0t5
private theorem n11152_0_0j6 : SpanFeatureComponent (atomOwner ⟨11152,by decide⟩) 138 (⟨959993,1382400,by decide,by decide⟩ : ℚ) (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11152_0_0v (fun _ => activeSpan138) n11152_0_0t6
private theorem n11152_0_0j7 : SpanFeatureComponent (atomOwner ⟨11152,by decide⟩) 138 (⟨959993,1382400,by decide,by decide⟩ : ℚ) (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11152_0_0v (by simp) n11152_0_0t7
private theorem n11152_0_0j8 : SpanFeatureComponent (atomOwner ⟨11152,by decide⟩) 138 (⟨959993,1382400,by decide,by decide⟩ : ℚ) (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11152_0_0v (by simp) n11152_0_0t8
private theorem n11152_0_0j9 : SpanFeatureComponent (atomOwner ⟨11152,by decide⟩) 138 (⟨959993,1382400,by decide,by decide⟩ : ℚ) (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11152_0_0v (by simp) n11152_0_0t9
private theorem n11152_0_0j4 : SpanFeatureComponent (atomOwner ⟨11152,by decide⟩) 138 (⟨959993,1382400,by decide,by decide⟩ : ℚ) (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11152_valid endpointValue11153_valid endpointPass11152_4
private theorem n11152_0_0j10 : SpanFeatureComponent (atomOwner ⟨11152,by decide⟩) 138 (⟨959993,1382400,by decide,by decide⟩ : ℚ) (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11152_valid endpointValue11153_valid endpointPass11152_10
theorem atomReplay11152 : Numerics.SpanFeatureBounds (atomOwner ⟨11152,by decide⟩) (atomSpan ⟨11152,by decide⟩) (atomLeft ⟨11152,by decide⟩) (atomRight ⟨11152,by decide⟩) := by
  have hs : atomSpan ⟨11152,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11152,by decide⟩ = (⟨959993,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11152,by decide⟩ = (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11152_0_0j0
  · exact n11152_0_0j1
  · exact n11152_0_0j2
  · exact n11152_0_0j3
  · exact n11152_0_0j4
  · exact n11152_0_0j5
  · exact n11152_0_0j6
  · exact n11152_0_0j7
  · exact n11152_0_0j8
  · exact n11152_0_0j9
  · exact n11152_0_0j10
private theorem n11153_0_0j0 : SpanFeatureComponent (atomOwner ⟨11153,by decide⟩) 138 (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) (⟨18204981,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11153_0_0v (by simp) n11153_0_0t0
private theorem n11153_0_0j1 : SpanFeatureComponent (atomOwner ⟨11153,by decide⟩) 138 (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) (⟨18204981,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11153_0_0v (by simp) n11153_0_0t1
private theorem n11153_0_0j2 : SpanFeatureComponent (atomOwner ⟨11153,by decide⟩) 138 (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) (⟨18204981,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11153_0_0v (by simp) n11153_0_0t2
private theorem n11153_0_0j3 : SpanFeatureComponent (atomOwner ⟨11153,by decide⟩) 138 (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) (⟨18204981,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11153_0_0v (by simp) n11153_0_0t3
private theorem n11153_0_0j5 : SpanFeatureComponent (atomOwner ⟨11153,by decide⟩) 138 (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) (⟨18204981,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11153_0_0v (by simp) n11153_0_0t5
private theorem n11153_0_0j6 : SpanFeatureComponent (atomOwner ⟨11153,by decide⟩) 138 (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) (⟨18204981,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11153_0_0v (fun _ => activeSpan138) n11153_0_0t6
private theorem n11153_0_0j7 : SpanFeatureComponent (atomOwner ⟨11153,by decide⟩) 138 (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) (⟨18204981,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11153_0_0v (by simp) n11153_0_0t7
private theorem n11153_0_0j8 : SpanFeatureComponent (atomOwner ⟨11153,by decide⟩) 138 (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) (⟨18204981,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11153_0_0v (by simp) n11153_0_0t8
private theorem n11153_0_0j9 : SpanFeatureComponent (atomOwner ⟨11153,by decide⟩) 138 (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) (⟨18204981,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11153_0_0v (by simp) n11153_0_0t9
private theorem n11153_0_0j4 : SpanFeatureComponent (atomOwner ⟨11153,by decide⟩) 138 (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) (⟨18204981,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11153_valid endpointValue11154_valid endpointPass11153_4
private theorem n11153_0_0j10 : SpanFeatureComponent (atomOwner ⟨11153,by decide⟩) 138 (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) (⟨18204981,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11153_valid endpointValue11154_valid endpointPass11153_10
theorem atomReplay11153 : Numerics.SpanFeatureBounds (atomOwner ⟨11153,by decide⟩) (atomSpan ⟨11153,by decide⟩) (atomLeft ⟨11153,by decide⟩) (atomRight ⟨11153,by decide⟩) := by
  have hs : atomSpan ⟨11153,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11153,by decide⟩ = (⟨3932203951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11153,by decide⟩ = (⟨18204981,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11153_0_0j0
  · exact n11153_0_0j1
  · exact n11153_0_0j2
  · exact n11153_0_0j3
  · exact n11153_0_0j4
  · exact n11153_0_0j5
  · exact n11153_0_0j6
  · exact n11153_0_0j7
  · exact n11153_0_0j8
  · exact n11153_0_0j9
  · exact n11153_0_0j10
private theorem n11154_0_0j0 : SpanFeatureComponent (atomOwner ⟨11154,by decide⟩) 138 (⟨18204981,26214400,by decide,by decide⟩ : ℚ) (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11154_0_0v (by simp) n11154_0_0t0
private theorem n11154_0_0j1 : SpanFeatureComponent (atomOwner ⟨11154,by decide⟩) 138 (⟨18204981,26214400,by decide,by decide⟩ : ℚ) (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11154_0_0v (by simp) n11154_0_0t1
private theorem n11154_0_0j2 : SpanFeatureComponent (atomOwner ⟨11154,by decide⟩) 138 (⟨18204981,26214400,by decide,by decide⟩ : ℚ) (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11154_0_0v (by simp) n11154_0_0t2
private theorem n11154_0_0j3 : SpanFeatureComponent (atomOwner ⟨11154,by decide⟩) 138 (⟨18204981,26214400,by decide,by decide⟩ : ℚ) (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11154_0_0v (by simp) n11154_0_0t3
private theorem n11154_0_0j5 : SpanFeatureComponent (atomOwner ⟨11154,by decide⟩) 138 (⟨18204981,26214400,by decide,by decide⟩ : ℚ) (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11154_0_0v (by simp) n11154_0_0t5
private theorem n11154_0_0j6 : SpanFeatureComponent (atomOwner ⟨11154,by decide⟩) 138 (⟨18204981,26214400,by decide,by decide⟩ : ℚ) (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11154_0_0v (fun _ => activeSpan138) n11154_0_0t6
private theorem n11154_0_0j7 : SpanFeatureComponent (atomOwner ⟨11154,by decide⟩) 138 (⟨18204981,26214400,by decide,by decide⟩ : ℚ) (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11154_0_0v (by simp) n11154_0_0t7
private theorem n11154_0_0j8 : SpanFeatureComponent (atomOwner ⟨11154,by decide⟩) 138 (⟨18204981,26214400,by decide,by decide⟩ : ℚ) (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11154_0_0v (by simp) n11154_0_0t8
private theorem n11154_0_0j9 : SpanFeatureComponent (atomOwner ⟨11154,by decide⟩) 138 (⟨18204981,26214400,by decide,by decide⟩ : ℚ) (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11154_0_0v (by simp) n11154_0_0t9
private theorem n11154_0_0j4 : SpanFeatureComponent (atomOwner ⟨11154,by decide⟩) 138 (⟨18204981,26214400,by decide,by decide⟩ : ℚ) (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11154_valid endpointValue11155_valid endpointPass11154_4
private theorem n11154_0_0j10 : SpanFeatureComponent (atomOwner ⟨11154,by decide⟩) 138 (⟨18204981,26214400,by decide,by decide⟩ : ℚ) (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11154_valid endpointValue11155_valid endpointPass11154_10
theorem atomReplay11154 : Numerics.SpanFeatureBounds (atomOwner ⟨11154,by decide⟩) (atomSpan ⟨11154,by decide⟩) (atomLeft ⟨11154,by decide⟩) (atomRight ⟨11154,by decide⟩) := by
  have hs : atomSpan ⟨11154,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11154,by decide⟩ = (⟨18204981,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11154,by decide⟩ = (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11154_0_0j0
  · exact n11154_0_0j1
  · exact n11154_0_0j2
  · exact n11154_0_0j3
  · exact n11154_0_0j4
  · exact n11154_0_0j5
  · exact n11154_0_0j6
  · exact n11154_0_0j7
  · exact n11154_0_0j8
  · exact n11154_0_0j9
  · exact n11154_0_0j10
private theorem n11155_0_0j0 : SpanFeatureComponent (atomOwner ⟨11155,by decide⟩) 138 (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) (⟨61444027,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11155_0_0v (by simp) n11155_0_0t0
private theorem n11155_0_0j1 : SpanFeatureComponent (atomOwner ⟨11155,by decide⟩) 138 (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) (⟨61444027,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11155_0_0v (by simp) n11155_0_0t1
private theorem n11155_0_0j2 : SpanFeatureComponent (atomOwner ⟨11155,by decide⟩) 138 (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) (⟨61444027,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11155_0_0v (by simp) n11155_0_0t2
private theorem n11155_0_0j3 : SpanFeatureComponent (atomOwner ⟨11155,by decide⟩) 138 (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) (⟨61444027,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11155_0_0v (by simp) n11155_0_0t3
private theorem n11155_0_0j5 : SpanFeatureComponent (atomOwner ⟨11155,by decide⟩) 138 (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) (⟨61444027,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11155_0_0v (by simp) n11155_0_0t5
private theorem n11155_0_0j6 : SpanFeatureComponent (atomOwner ⟨11155,by decide⟩) 138 (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) (⟨61444027,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11155_0_0v (fun _ => activeSpan138) n11155_0_0t6
private theorem n11155_0_0j7 : SpanFeatureComponent (atomOwner ⟨11155,by decide⟩) 138 (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) (⟨61444027,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11155_0_0v (by simp) n11155_0_0t7
private theorem n11155_0_0j8 : SpanFeatureComponent (atomOwner ⟨11155,by decide⟩) 138 (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) (⟨61444027,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11155_0_0v (by simp) n11155_0_0t8
private theorem n11155_0_0j9 : SpanFeatureComponent (atomOwner ⟨11155,by decide⟩) 138 (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) (⟨61444027,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11155_0_0v (by simp) n11155_0_0t9
private theorem n11155_0_0j4 : SpanFeatureComponent (atomOwner ⟨11155,by decide⟩) 138 (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) (⟨61444027,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11155_valid endpointValue11156_valid endpointPass11155_4
private theorem n11155_0_0j10 : SpanFeatureComponent (atomOwner ⟨11155,by decide⟩) 138 (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) (⟨61444027,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11155_valid endpointValue11156_valid endpointPass11155_10
theorem atomReplay11155 : Numerics.SpanFeatureBounds (atomOwner ⟨11155,by decide⟩) (atomSpan ⟨11155,by decide⟩) (atomLeft ⟨11155,by decide⟩) (atomRight ⟨11155,by decide⟩) := by
  have hs : atomSpan ⟨11155,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11155,by decide⟩ = (⟨3932347157,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11155,by decide⟩ = (⟨61444027,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11155_0_0j0
  · exact n11155_0_0j1
  · exact n11155_0_0j2
  · exact n11155_0_0j3
  · exact n11155_0_0j4
  · exact n11155_0_0j5
  · exact n11155_0_0j6
  · exact n11155_0_0j7
  · exact n11155_0_0j8
  · exact n11155_0_0j9
  · exact n11155_0_0j10
private theorem n11156_0_0j0 : SpanFeatureComponent (atomOwner ⟨11156,by decide⟩) 138 (⟨61444027,88473600,by decide,by decide⟩ : ℚ) (⟨145647689,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11156_0_0v (by simp) n11156_0_0t0
private theorem n11156_0_0j1 : SpanFeatureComponent (atomOwner ⟨11156,by decide⟩) 138 (⟨61444027,88473600,by decide,by decide⟩ : ℚ) (⟨145647689,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11156_0_0v (by simp) n11156_0_0t1
private theorem n11156_0_0j2 : SpanFeatureComponent (atomOwner ⟨11156,by decide⟩) 138 (⟨61444027,88473600,by decide,by decide⟩ : ℚ) (⟨145647689,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11156_0_0v (by simp) n11156_0_0t2
private theorem n11156_0_0j3 : SpanFeatureComponent (atomOwner ⟨11156,by decide⟩) 138 (⟨61444027,88473600,by decide,by decide⟩ : ℚ) (⟨145647689,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11156_0_0v (by simp) n11156_0_0t3
private theorem n11156_0_0j5 : SpanFeatureComponent (atomOwner ⟨11156,by decide⟩) 138 (⟨61444027,88473600,by decide,by decide⟩ : ℚ) (⟨145647689,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11156_0_0v (by simp) n11156_0_0t5
private theorem n11156_0_0j6 : SpanFeatureComponent (atomOwner ⟨11156,by decide⟩) 138 (⟨61444027,88473600,by decide,by decide⟩ : ℚ) (⟨145647689,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11156_0_0v (fun _ => activeSpan138) n11156_0_0t6
private theorem n11156_0_0j7 : SpanFeatureComponent (atomOwner ⟨11156,by decide⟩) 138 (⟨61444027,88473600,by decide,by decide⟩ : ℚ) (⟨145647689,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11156_0_0v (by simp) n11156_0_0t7
private theorem n11156_0_0j8 : SpanFeatureComponent (atomOwner ⟨11156,by decide⟩) 138 (⟨61444027,88473600,by decide,by decide⟩ : ℚ) (⟨145647689,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11156_0_0v (by simp) n11156_0_0t8
private theorem n11156_0_0j9 : SpanFeatureComponent (atomOwner ⟨11156,by decide⟩) 138 (⟨61444027,88473600,by decide,by decide⟩ : ℚ) (⟨145647689,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11156_0_0v (by simp) n11156_0_0t9
private theorem n11156_0_0j4 : SpanFeatureComponent (atomOwner ⟨11156,by decide⟩) 138 (⟨61444027,88473600,by decide,by decide⟩ : ℚ) (⟨145647689,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11156_valid endpointValue11157_valid endpointPass11156_4
private theorem n11156_0_0j10 : SpanFeatureComponent (atomOwner ⟨11156,by decide⟩) 138 (⟨61444027,88473600,by decide,by decide⟩ : ℚ) (⟨145647689,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11156_valid endpointValue11157_valid endpointPass11156_10
theorem atomReplay11156 : Numerics.SpanFeatureBounds (atomOwner ⟨11156,by decide⟩) (atomSpan ⟨11156,by decide⟩) (atomLeft ⟨11156,by decide⟩) (atomRight ⟨11156,by decide⟩) := by
  have hs : atomSpan ⟨11156,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11156,by decide⟩ = (⟨61444027,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11156,by decide⟩ = (⟨145647689,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11156_0_0j0
  · exact n11156_0_0j1
  · exact n11156_0_0j2
  · exact n11156_0_0j3
  · exact n11156_0_0j4
  · exact n11156_0_0j5
  · exact n11156_0_0j6
  · exact n11156_0_0j7
  · exact n11156_0_0j8
  · exact n11156_0_0j9
  · exact n11156_0_0j10
private theorem n11157_0_0j0 : SpanFeatureComponent (atomOwner ⟨11157,by decide⟩) 138 (⟨145647689,209715200,by decide,by decide⟩ : ℚ) (⟨491569597,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11157_0_0v (by simp) n11157_0_0t0
private theorem n11157_0_0j1 : SpanFeatureComponent (atomOwner ⟨11157,by decide⟩) 138 (⟨145647689,209715200,by decide,by decide⟩ : ℚ) (⟨491569597,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11157_0_0v (by simp) n11157_0_0t1
private theorem n11157_0_0j2 : SpanFeatureComponent (atomOwner ⟨11157,by decide⟩) 138 (⟨145647689,209715200,by decide,by decide⟩ : ℚ) (⟨491569597,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11157_0_0v (by simp) n11157_0_0t2
private theorem n11157_0_0j3 : SpanFeatureComponent (atomOwner ⟨11157,by decide⟩) 138 (⟨145647689,209715200,by decide,by decide⟩ : ℚ) (⟨491569597,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11157_0_0v (by simp) n11157_0_0t3
private theorem n11157_0_0j5 : SpanFeatureComponent (atomOwner ⟨11157,by decide⟩) 138 (⟨145647689,209715200,by decide,by decide⟩ : ℚ) (⟨491569597,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11157_0_0v (by simp) n11157_0_0t5
private theorem n11157_0_0j6 : SpanFeatureComponent (atomOwner ⟨11157,by decide⟩) 138 (⟨145647689,209715200,by decide,by decide⟩ : ℚ) (⟨491569597,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11157_0_0v (fun _ => activeSpan138) n11157_0_0t6
private theorem n11157_0_0j7 : SpanFeatureComponent (atomOwner ⟨11157,by decide⟩) 138 (⟨145647689,209715200,by decide,by decide⟩ : ℚ) (⟨491569597,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11157_0_0v (by simp) n11157_0_0t7
private theorem n11157_0_0j8 : SpanFeatureComponent (atomOwner ⟨11157,by decide⟩) 138 (⟨145647689,209715200,by decide,by decide⟩ : ℚ) (⟨491569597,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11157_0_0v (by simp) n11157_0_0t8
private theorem n11157_0_0j9 : SpanFeatureComponent (atomOwner ⟨11157,by decide⟩) 138 (⟨145647689,209715200,by decide,by decide⟩ : ℚ) (⟨491569597,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11157_0_0v (by simp) n11157_0_0t9
private theorem n11157_0_0j4 : SpanFeatureComponent (atomOwner ⟨11157,by decide⟩) 138 (⟨145647689,209715200,by decide,by decide⟩ : ℚ) (⟨491569597,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11157_valid endpointValue11158_valid endpointPass11157_4
private theorem n11157_0_0j10 : SpanFeatureComponent (atomOwner ⟨11157,by decide⟩) 138 (⟨145647689,209715200,by decide,by decide⟩ : ℚ) (⟨491569597,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11157_valid endpointValue11158_valid endpointPass11157_10
theorem atomReplay11157 : Numerics.SpanFeatureBounds (atomOwner ⟨11157,by decide⟩) (atomSpan ⟨11157,by decide⟩) (atomLeft ⟨11157,by decide⟩) (atomRight ⟨11157,by decide⟩) := by
  have hs : atomSpan ⟨11157,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11157,by decide⟩ = (⟨145647689,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11157,by decide⟩ = (⟨491569597,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11157_0_0j0
  · exact n11157_0_0j1
  · exact n11157_0_0j2
  · exact n11157_0_0j3
  · exact n11157_0_0j4
  · exact n11157_0_0j5
  · exact n11157_0_0j6
  · exact n11157_0_0j7
  · exact n11157_0_0j8
  · exact n11157_0_0j9
  · exact n11157_0_0j10
private theorem n11158_0_0j0 : SpanFeatureComponent (atomOwner ⟨11158,by decide⟩) 138 (⟨491569597,707788800,by decide,by decide⟩ : ℚ) (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11158_0_0v (by simp) n11158_0_0t0
private theorem n11158_0_0j1 : SpanFeatureComponent (atomOwner ⟨11158,by decide⟩) 138 (⟨491569597,707788800,by decide,by decide⟩ : ℚ) (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11158_0_0v (by simp) n11158_0_0t1
private theorem n11158_0_0j2 : SpanFeatureComponent (atomOwner ⟨11158,by decide⟩) 138 (⟨491569597,707788800,by decide,by decide⟩ : ℚ) (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11158_0_0v (by simp) n11158_0_0t2
private theorem n11158_0_0j3 : SpanFeatureComponent (atomOwner ⟨11158,by decide⟩) 138 (⟨491569597,707788800,by decide,by decide⟩ : ℚ) (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11158_0_0v (by simp) n11158_0_0t3
private theorem n11158_0_0j5 : SpanFeatureComponent (atomOwner ⟨11158,by decide⟩) 138 (⟨491569597,707788800,by decide,by decide⟩ : ℚ) (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11158_0_0v (by simp) n11158_0_0t5
private theorem n11158_0_0j6 : SpanFeatureComponent (atomOwner ⟨11158,by decide⟩) 138 (⟨491569597,707788800,by decide,by decide⟩ : ℚ) (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11158_0_0v (fun _ => activeSpan138) n11158_0_0t6
private theorem n11158_0_0j7 : SpanFeatureComponent (atomOwner ⟨11158,by decide⟩) 138 (⟨491569597,707788800,by decide,by decide⟩ : ℚ) (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11158_0_0v (by simp) n11158_0_0t7
private theorem n11158_0_0j8 : SpanFeatureComponent (atomOwner ⟨11158,by decide⟩) 138 (⟨491569597,707788800,by decide,by decide⟩ : ℚ) (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11158_0_0v (by simp) n11158_0_0t8
private theorem n11158_0_0j9 : SpanFeatureComponent (atomOwner ⟨11158,by decide⟩) 138 (⟨491569597,707788800,by decide,by decide⟩ : ℚ) (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11158_0_0v (by simp) n11158_0_0t9
private theorem n11158_0_0j4 : SpanFeatureComponent (atomOwner ⟨11158,by decide⟩) 138 (⟨491569597,707788800,by decide,by decide⟩ : ℚ) (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11158_valid endpointValue11159_valid endpointPass11158_4
private theorem n11158_0_0j10 : SpanFeatureComponent (atomOwner ⟨11158,by decide⟩) 138 (⟨491569597,707788800,by decide,by decide⟩ : ℚ) (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11158_valid endpointValue11159_valid endpointPass11158_10
theorem atomReplay11158 : Numerics.SpanFeatureBounds (atomOwner ⟨11158,by decide⟩) (atomSpan ⟨11158,by decide⟩) (atomLeft ⟨11158,by decide⟩) (atomRight ⟨11158,by decide⟩) := by
  have hs : atomSpan ⟨11158,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11158,by decide⟩ = (⟨491569597,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11158,by decide⟩ = (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11158_0_0j0
  · exact n11158_0_0j1
  · exact n11158_0_0j2
  · exact n11158_0_0j3
  · exact n11158_0_0j4
  · exact n11158_0_0j5
  · exact n11158_0_0j6
  · exact n11158_0_0j7
  · exact n11158_0_0j8
  · exact n11158_0_0j9
  · exact n11158_0_0j10
private theorem n11159_0_0j0 : SpanFeatureComponent (atomOwner ⟨11159,by decide⟩) 138 (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) (⟨284483,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11159_0_0v (by simp) n11159_0_0t0
private theorem n11159_0_0j1 : SpanFeatureComponent (atomOwner ⟨11159,by decide⟩) 138 (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) (⟨284483,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11159_0_0v (by simp) n11159_0_0t1
private theorem n11159_0_0j2 : SpanFeatureComponent (atomOwner ⟨11159,by decide⟩) 138 (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) (⟨284483,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11159_0_0v (by simp) n11159_0_0t2
private theorem n11159_0_0j3 : SpanFeatureComponent (atomOwner ⟨11159,by decide⟩) 138 (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) (⟨284483,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11159_0_0v (by simp) n11159_0_0t3
private theorem n11159_0_0j5 : SpanFeatureComponent (atomOwner ⟨11159,by decide⟩) 138 (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) (⟨284483,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11159_0_0v (by simp) n11159_0_0t5
private theorem n11159_0_0j6 : SpanFeatureComponent (atomOwner ⟨11159,by decide⟩) 138 (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) (⟨284483,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11159_0_0v (fun _ => activeSpan138) n11159_0_0t6
private theorem n11159_0_0j7 : SpanFeatureComponent (atomOwner ⟨11159,by decide⟩) 138 (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) (⟨284483,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11159_0_0v (by simp) n11159_0_0t7
private theorem n11159_0_0j8 : SpanFeatureComponent (atomOwner ⟨11159,by decide⟩) 138 (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) (⟨284483,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11159_0_0v (by simp) n11159_0_0t8
private theorem n11159_0_0j9 : SpanFeatureComponent (atomOwner ⟨11159,by decide⟩) 138 (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) (⟨284483,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11159_0_0v (by simp) n11159_0_0t9
private theorem n11159_0_0j4 : SpanFeatureComponent (atomOwner ⟨11159,by decide⟩) 138 (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) (⟨284483,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11159_valid endpointValue11160_valid endpointPass11159_4
private theorem n11159_0_0j10 : SpanFeatureComponent (atomOwner ⟨11159,by decide⟩) 138 (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) (⟨284483,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11159_valid endpointValue11160_valid endpointPass11159_10
theorem atomReplay11159 : Numerics.SpanFeatureBounds (atomOwner ⟨11159,by decide⟩) (atomSpan ⟨11159,by decide⟩) (atomLeft ⟨11159,by decide⟩) (atomRight ⟨11159,by decide⟩) := by
  have hs : atomSpan ⟨11159,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11159,by decide⟩ = (⟨3932625241,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11159,by decide⟩ = (⟨284483,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11159_0_0j0
  · exact n11159_0_0j1
  · exact n11159_0_0j2
  · exact n11159_0_0j3
  · exact n11159_0_0j4
  · exact n11159_0_0j5
  · exact n11159_0_0j6
  · exact n11159_0_0j7
  · exact n11159_0_0j8
  · exact n11159_0_0j9
  · exact n11159_0_0j10
private theorem n11160_0_0j0 : SpanFeatureComponent (atomOwner ⟨11160,by decide⟩) 138 (⟨284483,409600,by decide,by decide⟩ : ℚ) (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11160_0_0v (by simp) n11160_0_0t0
private theorem n11160_0_0j1 : SpanFeatureComponent (atomOwner ⟨11160,by decide⟩) 138 (⟨284483,409600,by decide,by decide⟩ : ℚ) (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11160_0_0v (by simp) n11160_0_0t1
private theorem n11160_0_0j2 : SpanFeatureComponent (atomOwner ⟨11160,by decide⟩) 138 (⟨284483,409600,by decide,by decide⟩ : ℚ) (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11160_0_0v (by simp) n11160_0_0t2
private theorem n11160_0_0j3 : SpanFeatureComponent (atomOwner ⟨11160,by decide⟩) 138 (⟨284483,409600,by decide,by decide⟩ : ℚ) (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11160_0_0v (by simp) n11160_0_0t3
private theorem n11160_0_0j5 : SpanFeatureComponent (atomOwner ⟨11160,by decide⟩) 138 (⟨284483,409600,by decide,by decide⟩ : ℚ) (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11160_0_0v (by simp) n11160_0_0t5
private theorem n11160_0_0j6 : SpanFeatureComponent (atomOwner ⟨11160,by decide⟩) 138 (⟨284483,409600,by decide,by decide⟩ : ℚ) (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11160_0_0v (fun _ => activeSpan138) n11160_0_0t6
private theorem n11160_0_0j7 : SpanFeatureComponent (atomOwner ⟨11160,by decide⟩) 138 (⟨284483,409600,by decide,by decide⟩ : ℚ) (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11160_0_0v (by simp) n11160_0_0t7
private theorem n11160_0_0j8 : SpanFeatureComponent (atomOwner ⟨11160,by decide⟩) 138 (⟨284483,409600,by decide,by decide⟩ : ℚ) (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11160_0_0v (by simp) n11160_0_0t8
private theorem n11160_0_0j9 : SpanFeatureComponent (atomOwner ⟨11160,by decide⟩) 138 (⟨284483,409600,by decide,by decide⟩ : ℚ) (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11160_0_0v (by simp) n11160_0_0t9
private theorem n11160_0_0j4 : SpanFeatureComponent (atomOwner ⟨11160,by decide⟩) 138 (⟨284483,409600,by decide,by decide⟩ : ℚ) (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11160_valid endpointValue11161_valid endpointPass11160_4
private theorem n11160_0_0j10 : SpanFeatureComponent (atomOwner ⟨11160,by decide⟩) 138 (⟨284483,409600,by decide,by decide⟩ : ℚ) (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11160_valid endpointValue11161_valid endpointPass11160_10
theorem atomReplay11160 : Numerics.SpanFeatureBounds (atomOwner ⟨11160,by decide⟩) (atomSpan ⟨11160,by decide⟩) (atomLeft ⟨11160,by decide⟩) (atomRight ⟨11160,by decide⟩) := by
  have hs : atomSpan ⟨11160,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11160,by decide⟩ = (⟨284483,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11160,by decide⟩ = (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11160_0_0j0
  · exact n11160_0_0j1
  · exact n11160_0_0j2
  · exact n11160_0_0j3
  · exact n11160_0_0j4
  · exact n11160_0_0j5
  · exact n11160_0_0j6
  · exact n11160_0_0j7
  · exact n11160_0_0j8
  · exact n11160_0_0j9
  · exact n11160_0_0j10
private theorem n11161_0_0j0 : SpanFeatureComponent (atomOwner ⟨11161,by decide⟩) 138 (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) (⟨491603291,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11161_0_0v (by simp) n11161_0_0t0
private theorem n11161_0_0j1 : SpanFeatureComponent (atomOwner ⟨11161,by decide⟩) 138 (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) (⟨491603291,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11161_0_0v (by simp) n11161_0_0t1
private theorem n11161_0_0j2 : SpanFeatureComponent (atomOwner ⟨11161,by decide⟩) 138 (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) (⟨491603291,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11161_0_0v (by simp) n11161_0_0t2
private theorem n11161_0_0j3 : SpanFeatureComponent (atomOwner ⟨11161,by decide⟩) 138 (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) (⟨491603291,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11161_0_0v (by simp) n11161_0_0t3
private theorem n11161_0_0j5 : SpanFeatureComponent (atomOwner ⟨11161,by decide⟩) 138 (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) (⟨491603291,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11161_0_0v (by simp) n11161_0_0t5
private theorem n11161_0_0j6 : SpanFeatureComponent (atomOwner ⟨11161,by decide⟩) 138 (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) (⟨491603291,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11161_0_0v (fun _ => activeSpan138) n11161_0_0t6
private theorem n11161_0_0j7 : SpanFeatureComponent (atomOwner ⟨11161,by decide⟩) 138 (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) (⟨491603291,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11161_0_0v (by simp) n11161_0_0t7
private theorem n11161_0_0j8 : SpanFeatureComponent (atomOwner ⟨11161,by decide⟩) 138 (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) (⟨491603291,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11161_0_0v (by simp) n11161_0_0t8
private theorem n11161_0_0j9 : SpanFeatureComponent (atomOwner ⟨11161,by decide⟩) 138 (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) (⟨491603291,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11161_0_0v (by simp) n11161_0_0t9
private theorem n11161_0_0j4 : SpanFeatureComponent (atomOwner ⟨11161,by decide⟩) 138 (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) (⟨491603291,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11161_valid endpointValue11162_valid endpointPass11161_4
private theorem n11161_0_0j10 : SpanFeatureComponent (atomOwner ⟨11161,by decide⟩) 138 (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) (⟨491603291,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11161_valid endpointValue11162_valid endpointPass11161_10
theorem atomReplay11161 : Numerics.SpanFeatureBounds (atomOwner ⟨11161,by decide⟩) (atomSpan ⟨11161,by decide⟩) (atomLeft ⟨11161,by decide⟩) (atomRight ⟨11161,by decide⟩) := by
  have hs : atomSpan ⟨11161,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11161,by decide⟩ = (⟨3932760023,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11161,by decide⟩ = (⟨491603291,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11161_0_0j0
  · exact n11161_0_0j1
  · exact n11161_0_0j2
  · exact n11161_0_0j3
  · exact n11161_0_0j4
  · exact n11161_0_0j5
  · exact n11161_0_0j6
  · exact n11161_0_0j7
  · exact n11161_0_0j8
  · exact n11161_0_0j9
  · exact n11161_0_0j10
private theorem n11162_0_0j0 : SpanFeatureComponent (atomOwner ⟨11162,by decide⟩) 138 (⟨491603291,707788800,by decide,by decide⟩ : ℚ) (⟨145662663,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11162_0_0v (by simp) n11162_0_0t0
private theorem n11162_0_0j1 : SpanFeatureComponent (atomOwner ⟨11162,by decide⟩) 138 (⟨491603291,707788800,by decide,by decide⟩ : ℚ) (⟨145662663,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11162_0_0v (by simp) n11162_0_0t1
private theorem n11162_0_0j2 : SpanFeatureComponent (atomOwner ⟨11162,by decide⟩) 138 (⟨491603291,707788800,by decide,by decide⟩ : ℚ) (⟨145662663,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11162_0_0v (by simp) n11162_0_0t2
private theorem n11162_0_0j3 : SpanFeatureComponent (atomOwner ⟨11162,by decide⟩) 138 (⟨491603291,707788800,by decide,by decide⟩ : ℚ) (⟨145662663,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11162_0_0v (by simp) n11162_0_0t3
private theorem n11162_0_0j5 : SpanFeatureComponent (atomOwner ⟨11162,by decide⟩) 138 (⟨491603291,707788800,by decide,by decide⟩ : ℚ) (⟨145662663,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11162_0_0v (by simp) n11162_0_0t5
private theorem n11162_0_0j6 : SpanFeatureComponent (atomOwner ⟨11162,by decide⟩) 138 (⟨491603291,707788800,by decide,by decide⟩ : ℚ) (⟨145662663,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11162_0_0v (fun _ => activeSpan138) n11162_0_0t6
private theorem n11162_0_0j7 : SpanFeatureComponent (atomOwner ⟨11162,by decide⟩) 138 (⟨491603291,707788800,by decide,by decide⟩ : ℚ) (⟨145662663,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11162_0_0v (by simp) n11162_0_0t7
private theorem n11162_0_0j8 : SpanFeatureComponent (atomOwner ⟨11162,by decide⟩) 138 (⟨491603291,707788800,by decide,by decide⟩ : ℚ) (⟨145662663,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11162_0_0v (by simp) n11162_0_0t8
private theorem n11162_0_0j9 : SpanFeatureComponent (atomOwner ⟨11162,by decide⟩) 138 (⟨491603291,707788800,by decide,by decide⟩ : ℚ) (⟨145662663,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11162_0_0v (by simp) n11162_0_0t9
private theorem n11162_0_0j4 : SpanFeatureComponent (atomOwner ⟨11162,by decide⟩) 138 (⟨491603291,707788800,by decide,by decide⟩ : ℚ) (⟨145662663,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11162_valid endpointValue11163_valid endpointPass11162_4
private theorem n11162_0_0j10 : SpanFeatureComponent (atomOwner ⟨11162,by decide⟩) 138 (⟨491603291,707788800,by decide,by decide⟩ : ℚ) (⟨145662663,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11162_valid endpointValue11163_valid endpointPass11162_10
theorem atomReplay11162 : Numerics.SpanFeatureBounds (atomOwner ⟨11162,by decide⟩) (atomSpan ⟨11162,by decide⟩) (atomLeft ⟨11162,by decide⟩) (atomRight ⟨11162,by decide⟩) := by
  have hs : atomSpan ⟨11162,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11162,by decide⟩ = (⟨491603291,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11162,by decide⟩ = (⟨145662663,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11162_0_0j0
  · exact n11162_0_0j1
  · exact n11162_0_0j2
  · exact n11162_0_0j3
  · exact n11162_0_0j4
  · exact n11162_0_0j5
  · exact n11162_0_0j6
  · exact n11162_0_0j7
  · exact n11162_0_0j8
  · exact n11162_0_0j9
  · exact n11162_0_0j10
private theorem n11163_0_0j0 : SpanFeatureComponent (atomOwner ⟨11163,by decide⟩) 138 (⟨145662663,209715200,by decide,by decide⟩ : ℚ) (⟨61452449,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11163_0_0v (by simp) n11163_0_0t0
private theorem n11163_0_0j1 : SpanFeatureComponent (atomOwner ⟨11163,by decide⟩) 138 (⟨145662663,209715200,by decide,by decide⟩ : ℚ) (⟨61452449,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11163_0_0v (by simp) n11163_0_0t1
private theorem n11163_0_0j2 : SpanFeatureComponent (atomOwner ⟨11163,by decide⟩) 138 (⟨145662663,209715200,by decide,by decide⟩ : ℚ) (⟨61452449,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11163_0_0v (by simp) n11163_0_0t2
private theorem n11163_0_0j3 : SpanFeatureComponent (atomOwner ⟨11163,by decide⟩) 138 (⟨145662663,209715200,by decide,by decide⟩ : ℚ) (⟨61452449,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11163_0_0v (by simp) n11163_0_0t3
private theorem n11163_0_0j5 : SpanFeatureComponent (atomOwner ⟨11163,by decide⟩) 138 (⟨145662663,209715200,by decide,by decide⟩ : ℚ) (⟨61452449,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11163_0_0v (by simp) n11163_0_0t5
private theorem n11163_0_0j6 : SpanFeatureComponent (atomOwner ⟨11163,by decide⟩) 138 (⟨145662663,209715200,by decide,by decide⟩ : ℚ) (⟨61452449,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11163_0_0v (fun _ => activeSpan138) n11163_0_0t6
private theorem n11163_0_0j7 : SpanFeatureComponent (atomOwner ⟨11163,by decide⟩) 138 (⟨145662663,209715200,by decide,by decide⟩ : ℚ) (⟨61452449,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11163_0_0v (by simp) n11163_0_0t7
private theorem n11163_0_0j8 : SpanFeatureComponent (atomOwner ⟨11163,by decide⟩) 138 (⟨145662663,209715200,by decide,by decide⟩ : ℚ) (⟨61452449,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11163_0_0v (by simp) n11163_0_0t8
private theorem n11163_0_0j9 : SpanFeatureComponent (atomOwner ⟨11163,by decide⟩) 138 (⟨145662663,209715200,by decide,by decide⟩ : ℚ) (⟨61452449,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11163_0_0v (by simp) n11163_0_0t9
private theorem n11163_0_0j4 : SpanFeatureComponent (atomOwner ⟨11163,by decide⟩) 138 (⟨145662663,209715200,by decide,by decide⟩ : ℚ) (⟨61452449,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11163_valid endpointValue11164_valid endpointPass11163_4
private theorem n11163_0_0j10 : SpanFeatureComponent (atomOwner ⟨11163,by decide⟩) 138 (⟨145662663,209715200,by decide,by decide⟩ : ℚ) (⟨61452449,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11163_valid endpointValue11164_valid endpointPass11163_10
theorem atomReplay11163 : Numerics.SpanFeatureBounds (atomOwner ⟨11163,by decide⟩) (atomSpan ⟨11163,by decide⟩) (atomLeft ⟨11163,by decide⟩) (atomRight ⟨11163,by decide⟩) := by
  have hs : atomSpan ⟨11163,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11163,by decide⟩ = (⟨145662663,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11163,by decide⟩ = (⟨61452449,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11163_0_0j0
  · exact n11163_0_0j1
  · exact n11163_0_0j2
  · exact n11163_0_0j3
  · exact n11163_0_0j4
  · exact n11163_0_0j5
  · exact n11163_0_0j6
  · exact n11163_0_0j7
  · exact n11163_0_0j8
  · exact n11163_0_0j9
  · exact n11163_0_0j10
private theorem n11164_0_0j0 : SpanFeatureComponent (atomOwner ⟨11164,by decide⟩) 138 (⟨61452449,88473600,by decide,by decide⟩ : ℚ) (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11164_0_0v (by simp) n11164_0_0t0
private theorem n11164_0_0j1 : SpanFeatureComponent (atomOwner ⟨11164,by decide⟩) 138 (⟨61452449,88473600,by decide,by decide⟩ : ℚ) (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11164_0_0v (by simp) n11164_0_0t1
private theorem n11164_0_0j2 : SpanFeatureComponent (atomOwner ⟨11164,by decide⟩) 138 (⟨61452449,88473600,by decide,by decide⟩ : ℚ) (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11164_0_0v (by simp) n11164_0_0t2
private theorem n11164_0_0j3 : SpanFeatureComponent (atomOwner ⟨11164,by decide⟩) 138 (⟨61452449,88473600,by decide,by decide⟩ : ℚ) (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11164_0_0v (by simp) n11164_0_0t3
private theorem n11164_0_0j5 : SpanFeatureComponent (atomOwner ⟨11164,by decide⟩) 138 (⟨61452449,88473600,by decide,by decide⟩ : ℚ) (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11164_0_0v (by simp) n11164_0_0t5
private theorem n11164_0_0j6 : SpanFeatureComponent (atomOwner ⟨11164,by decide⟩) 138 (⟨61452449,88473600,by decide,by decide⟩ : ℚ) (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11164_0_0v (fun _ => activeSpan138) n11164_0_0t6
private theorem n11164_0_0j7 : SpanFeatureComponent (atomOwner ⟨11164,by decide⟩) 138 (⟨61452449,88473600,by decide,by decide⟩ : ℚ) (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11164_0_0v (by simp) n11164_0_0t7
private theorem n11164_0_0j8 : SpanFeatureComponent (atomOwner ⟨11164,by decide⟩) 138 (⟨61452449,88473600,by decide,by decide⟩ : ℚ) (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11164_0_0v (by simp) n11164_0_0t8
private theorem n11164_0_0j9 : SpanFeatureComponent (atomOwner ⟨11164,by decide⟩) 138 (⟨61452449,88473600,by decide,by decide⟩ : ℚ) (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11164_0_0v (by simp) n11164_0_0t9
private theorem n11164_0_0j4 : SpanFeatureComponent (atomOwner ⟨11164,by decide⟩) 138 (⟨61452449,88473600,by decide,by decide⟩ : ℚ) (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11164_valid endpointValue11165_valid endpointPass11164_4
private theorem n11164_0_0j10 : SpanFeatureComponent (atomOwner ⟨11164,by decide⟩) 138 (⟨61452449,88473600,by decide,by decide⟩ : ℚ) (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11164_valid endpointValue11165_valid endpointPass11164_10
theorem atomReplay11164 : Numerics.SpanFeatureBounds (atomOwner ⟨11164,by decide⟩) (atomSpan ⟨11164,by decide⟩) (atomLeft ⟨11164,by decide⟩) (atomRight ⟨11164,by decide⟩) := by
  have hs : atomSpan ⟨11164,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11164,by decide⟩ = (⟨61452449,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11164,by decide⟩ = (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11164_0_0j0
  · exact n11164_0_0j1
  · exact n11164_0_0j2
  · exact n11164_0_0j3
  · exact n11164_0_0j4
  · exact n11164_0_0j5
  · exact n11164_0_0j6
  · exact n11164_0_0j7
  · exact n11164_0_0j8
  · exact n11164_0_0j9
  · exact n11164_0_0j10
private theorem n11165_0_0j0 : SpanFeatureComponent (atomOwner ⟨11165,by decide⟩) 138 (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) (⟨18208723,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11165_0_0v (by simp) n11165_0_0t0
private theorem n11165_0_0j1 : SpanFeatureComponent (atomOwner ⟨11165,by decide⟩) 138 (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) (⟨18208723,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11165_0_0v (by simp) n11165_0_0t1
private theorem n11165_0_0j2 : SpanFeatureComponent (atomOwner ⟨11165,by decide⟩) 138 (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) (⟨18208723,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11165_0_0v (by simp) n11165_0_0t2
private theorem n11165_0_0j3 : SpanFeatureComponent (atomOwner ⟨11165,by decide⟩) 138 (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) (⟨18208723,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11165_0_0v (by simp) n11165_0_0t3
private theorem n11165_0_0j5 : SpanFeatureComponent (atomOwner ⟨11165,by decide⟩) 138 (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) (⟨18208723,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11165_0_0v (by simp) n11165_0_0t5
private theorem n11165_0_0j6 : SpanFeatureComponent (atomOwner ⟨11165,by decide⟩) 138 (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) (⟨18208723,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11165_0_0v (fun _ => activeSpan138) n11165_0_0t6
private theorem n11165_0_0j7 : SpanFeatureComponent (atomOwner ⟨11165,by decide⟩) 138 (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) (⟨18208723,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11165_0_0v (by simp) n11165_0_0t7
private theorem n11165_0_0j8 : SpanFeatureComponent (atomOwner ⟨11165,by decide⟩) 138 (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) (⟨18208723,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11165_0_0v (by simp) n11165_0_0t8
private theorem n11165_0_0j9 : SpanFeatureComponent (atomOwner ⟨11165,by decide⟩) 138 (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) (⟨18208723,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11165_0_0v (by simp) n11165_0_0t9
private theorem n11165_0_0j4 : SpanFeatureComponent (atomOwner ⟨11165,by decide⟩) 138 (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) (⟨18208723,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11165_valid endpointValue11166_valid endpointPass11165_4
private theorem n11165_0_0j10 : SpanFeatureComponent (atomOwner ⟨11165,by decide⟩) 138 (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) (⟨18208723,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11165_valid endpointValue11166_valid endpointPass11165_10
theorem atomReplay11165 : Numerics.SpanFeatureBounds (atomOwner ⟨11165,by decide⟩) (atomSpan ⟨11165,by decide⟩) (atomLeft ⟨11165,by decide⟩) (atomRight ⟨11165,by decide⟩) := by
  have hs : atomSpan ⟨11165,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11165,by decide⟩ = (⟨3933020827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11165,by decide⟩ = (⟨18208723,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11165_0_0j0
  · exact n11165_0_0j1
  · exact n11165_0_0j2
  · exact n11165_0_0j3
  · exact n11165_0_0j4
  · exact n11165_0_0j5
  · exact n11165_0_0j6
  · exact n11165_0_0j7
  · exact n11165_0_0j8
  · exact n11165_0_0j9
  · exact n11165_0_0j10
private theorem n11166_0_0j0 : SpanFeatureComponent (atomOwner ⟨11166,by decide⟩) 138 (⟨18208723,26214400,by decide,by decide⟩ : ℚ) (⟨3751,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11166_0_0v (by simp) n11166_0_0t0
private theorem n11166_0_0j1 : SpanFeatureComponent (atomOwner ⟨11166,by decide⟩) 138 (⟨18208723,26214400,by decide,by decide⟩ : ℚ) (⟨3751,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11166_0_0v (by simp) n11166_0_0t1
private theorem n11166_0_0j2 : SpanFeatureComponent (atomOwner ⟨11166,by decide⟩) 138 (⟨18208723,26214400,by decide,by decide⟩ : ℚ) (⟨3751,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11166_0_0v (by simp) n11166_0_0t2
private theorem n11166_0_0j3 : SpanFeatureComponent (atomOwner ⟨11166,by decide⟩) 138 (⟨18208723,26214400,by decide,by decide⟩ : ℚ) (⟨3751,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11166_0_0v (by simp) n11166_0_0t3
private theorem n11166_0_0j5 : SpanFeatureComponent (atomOwner ⟨11166,by decide⟩) 138 (⟨18208723,26214400,by decide,by decide⟩ : ℚ) (⟨3751,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11166_0_0v (by simp) n11166_0_0t5
private theorem n11166_0_0j6 : SpanFeatureComponent (atomOwner ⟨11166,by decide⟩) 138 (⟨18208723,26214400,by decide,by decide⟩ : ℚ) (⟨3751,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11166_0_0v (fun _ => activeSpan138) n11166_0_0t6
private theorem n11166_0_0j7 : SpanFeatureComponent (atomOwner ⟨11166,by decide⟩) 138 (⟨18208723,26214400,by decide,by decide⟩ : ℚ) (⟨3751,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11166_0_0v (by simp) n11166_0_0t7
private theorem n11166_0_0j8 : SpanFeatureComponent (atomOwner ⟨11166,by decide⟩) 138 (⟨18208723,26214400,by decide,by decide⟩ : ℚ) (⟨3751,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11166_0_0v (by simp) n11166_0_0t8
private theorem n11166_0_0j9 : SpanFeatureComponent (atomOwner ⟨11166,by decide⟩) 138 (⟨18208723,26214400,by decide,by decide⟩ : ℚ) (⟨3751,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11166_0_0v (by simp) n11166_0_0t9
private theorem n11166_0_0j4 : SpanFeatureComponent (atomOwner ⟨11166,by decide⟩) 138 (⟨18208723,26214400,by decide,by decide⟩ : ℚ) (⟨3751,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11166_valid endpointValue11167_valid endpointPass11166_4
private theorem n11166_0_0j10 : SpanFeatureComponent (atomOwner ⟨11166,by decide⟩) 138 (⟨18208723,26214400,by decide,by decide⟩ : ℚ) (⟨3751,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11166_valid endpointValue11167_valid endpointPass11166_10
theorem atomReplay11166 : Numerics.SpanFeatureBounds (atomOwner ⟨11166,by decide⟩) (atomSpan ⟨11166,by decide⟩) (atomLeft ⟨11166,by decide⟩) (atomRight ⟨11166,by decide⟩) := by
  have hs : atomSpan ⟨11166,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11166,by decide⟩ = (⟨18208723,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11166,by decide⟩ = (⟨3751,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11166_0_0j0
  · exact n11166_0_0j1
  · exact n11166_0_0j2
  · exact n11166_0_0j3
  · exact n11166_0_0j4
  · exact n11166_0_0j5
  · exact n11166_0_0j6
  · exact n11166_0_0j7
  · exact n11166_0_0j8
  · exact n11166_0_0j9
  · exact n11166_0_0j10
private theorem n11167_0_0j0 : SpanFeatureComponent (atomOwner ⟨11167,by decide⟩) 138 (⟨3751,5400,by decide,by decide⟩ : ℚ) (⟨491666239,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11167_0_0v (by simp) n11167_0_0t0
private theorem n11167_0_0j1 : SpanFeatureComponent (atomOwner ⟨11167,by decide⟩) 138 (⟨3751,5400,by decide,by decide⟩ : ℚ) (⟨491666239,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11167_0_0v (by simp) n11167_0_0t1
private theorem n11167_0_0j2 : SpanFeatureComponent (atomOwner ⟨11167,by decide⟩) 138 (⟨3751,5400,by decide,by decide⟩ : ℚ) (⟨491666239,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11167_0_0v (by simp) n11167_0_0t2
private theorem n11167_0_0j3 : SpanFeatureComponent (atomOwner ⟨11167,by decide⟩) 138 (⟨3751,5400,by decide,by decide⟩ : ℚ) (⟨491666239,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11167_0_0v (by simp) n11167_0_0t3
private theorem n11167_0_0j5 : SpanFeatureComponent (atomOwner ⟨11167,by decide⟩) 138 (⟨3751,5400,by decide,by decide⟩ : ℚ) (⟨491666239,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11167_0_0v (by simp) n11167_0_0t5
private theorem n11167_0_0j6 : SpanFeatureComponent (atomOwner ⟨11167,by decide⟩) 138 (⟨3751,5400,by decide,by decide⟩ : ℚ) (⟨491666239,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11167_0_0v (fun _ => activeSpan138) n11167_0_0t6
private theorem n11167_0_0j7 : SpanFeatureComponent (atomOwner ⟨11167,by decide⟩) 138 (⟨3751,5400,by decide,by decide⟩ : ℚ) (⟨491666239,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11167_0_0v (by simp) n11167_0_0t7
private theorem n11167_0_0j8 : SpanFeatureComponent (atomOwner ⟨11167,by decide⟩) 138 (⟨3751,5400,by decide,by decide⟩ : ℚ) (⟨491666239,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11167_0_0v (by simp) n11167_0_0t8
private theorem n11167_0_0j9 : SpanFeatureComponent (atomOwner ⟨11167,by decide⟩) 138 (⟨3751,5400,by decide,by decide⟩ : ℚ) (⟨491666239,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11167_0_0v (by simp) n11167_0_0t9
private theorem n11167_0_0j4 : SpanFeatureComponent (atomOwner ⟨11167,by decide⟩) 138 (⟨3751,5400,by decide,by decide⟩ : ℚ) (⟨491666239,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11167_valid endpointValue11168_valid endpointPass11167_4
private theorem n11167_0_0j10 : SpanFeatureComponent (atomOwner ⟨11167,by decide⟩) 138 (⟨3751,5400,by decide,by decide⟩ : ℚ) (⟨491666239,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11167_valid endpointValue11168_valid endpointPass11167_10
theorem atomReplay11167 : Numerics.SpanFeatureBounds (atomOwner ⟨11167,by decide⟩) (atomSpan ⟨11167,by decide⟩) (atomLeft ⟨11167,by decide⟩) (atomRight ⟨11167,by decide⟩) := by
  have hs : atomSpan ⟨11167,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11167,by decide⟩ = (⟨3751,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11167,by decide⟩ = (⟨491666239,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11167_0_0j0
  · exact n11167_0_0j1
  · exact n11167_0_0j2
  · exact n11167_0_0j3
  · exact n11167_0_0j4
  · exact n11167_0_0j5
  · exact n11167_0_0j6
  · exact n11167_0_0j7
  · exact n11167_0_0j8
  · exact n11167_0_0j9
  · exact n11167_0_0j10

theorem replayPart348 : CoversIndices AtomReplayed 11136 11168 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11136 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11136
  · intro h
    exact atomReplay11137
  · intro h
    exact atomReplay11138
  · intro h
    exact atomReplay11139
  · intro h
    exact atomReplay11140
  · intro h
    exact atomReplay11141
  · intro h
    exact atomReplay11142
  · intro h
    exact atomReplay11143
  · intro h
    exact atomReplay11144
  · intro h
    exact atomReplay11145
  · intro h
    exact atomReplay11146
  · intro h
    exact atomReplay11147
  · intro h
    exact atomReplay11148
  · intro h
    exact atomReplay11149
  · intro h
    exact atomReplay11150
  · intro h
    exact atomReplay11151
  · intro h
    exact atomReplay11152
  · intro h
    exact atomReplay11153
  · intro h
    exact atomReplay11154
  · intro h
    exact atomReplay11155
  · intro h
    exact atomReplay11156
  · intro h
    exact atomReplay11157
  · intro h
    exact atomReplay11158
  · intro h
    exact atomReplay11159
  · intro h
    exact atomReplay11160
  · intro h
    exact atomReplay11161
  · intro h
    exact atomReplay11162
  · intro h
    exact atomReplay11163
  · intro h
    exact atomReplay11164
  · intro h
    exact atomReplay11165
  · intro h
    exact atomReplay11166
  · intro h
    exact atomReplay11167
end Frankl.CertificateFeature
