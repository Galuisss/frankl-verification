import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part347
import Frankl.CertificateFeatureReplay.Part345
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part050
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11104_0_0j0 : SpanFeatureComponent (atomOwner ⟨11104,by decide⟩) 138 (⟨1873,2700,by decide,by decide⟩ : ℚ) (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11104_0_0v (by simp) n11104_0_0t0
private theorem n11104_0_0j1 : SpanFeatureComponent (atomOwner ⟨11104,by decide⟩) 138 (⟨1873,2700,by decide,by decide⟩ : ℚ) (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11104_0_0v (by simp) n11104_0_0t1
private theorem n11104_0_0j2 : SpanFeatureComponent (atomOwner ⟨11104,by decide⟩) 138 (⟨1873,2700,by decide,by decide⟩ : ℚ) (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11104_0_0v (by simp) n11104_0_0t2
private theorem n11104_0_0j3 : SpanFeatureComponent (atomOwner ⟨11104,by decide⟩) 138 (⟨1873,2700,by decide,by decide⟩ : ℚ) (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11104_0_0v (by simp) n11104_0_0t3
private theorem n11104_0_0j5 : SpanFeatureComponent (atomOwner ⟨11104,by decide⟩) 138 (⟨1873,2700,by decide,by decide⟩ : ℚ) (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11104_0_0v (by simp) n11104_0_0t5
private theorem n11104_0_0j6 : SpanFeatureComponent (atomOwner ⟨11104,by decide⟩) 138 (⟨1873,2700,by decide,by decide⟩ : ℚ) (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11104_0_0v (fun _ => activeSpan138) n11104_0_0t6
private theorem n11104_0_0j7 : SpanFeatureComponent (atomOwner ⟨11104,by decide⟩) 138 (⟨1873,2700,by decide,by decide⟩ : ℚ) (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11104_0_0v (by simp) n11104_0_0t7
private theorem n11104_0_0j8 : SpanFeatureComponent (atomOwner ⟨11104,by decide⟩) 138 (⟨1873,2700,by decide,by decide⟩ : ℚ) (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11104_0_0v (by simp) n11104_0_0t8
private theorem n11104_0_0j9 : SpanFeatureComponent (atomOwner ⟨11104,by decide⟩) 138 (⟨1873,2700,by decide,by decide⟩ : ℚ) (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11104_0_0v (by simp) n11104_0_0t9
private theorem n11104_0_0j4 : SpanFeatureComponent (atomOwner ⟨11104,by decide⟩) 138 (⟨1873,2700,by decide,by decide⟩ : ℚ) (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11104_valid endpointValue11105_valid endpointPass11104_4
private theorem n11104_0_0j10 : SpanFeatureComponent (atomOwner ⟨11104,by decide⟩) 138 (⟨1873,2700,by decide,by decide⟩ : ℚ) (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11104_valid endpointValue11105_valid endpointPass11104_10
theorem atomReplay11104 : Numerics.SpanFeatureBounds (atomOwner ⟨11104,by decide⟩) (atomSpan ⟨11104,by decide⟩) (atomLeft ⟨11104,by decide⟩) (atomRight ⟨11104,by decide⟩) := by
  have hs : atomSpan ⟨11104,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11104,by decide⟩ = (⟨1873,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11104,by decide⟩ = (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11104_0_0j0
  · exact n11104_0_0j1
  · exact n11104_0_0j2
  · exact n11104_0_0j3
  · exact n11104_0_0j4
  · exact n11104_0_0j5
  · exact n11104_0_0j6
  · exact n11104_0_0j7
  · exact n11104_0_0j8
  · exact n11104_0_0j9
  · exact n11104_0_0j10
private theorem n11105_0_0j0 : SpanFeatureComponent (atomOwner ⟨11105,by decide⟩) 138 (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) (⟨18185933,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11105_0_0v (by simp) n11105_0_0t0
private theorem n11105_0_0j1 : SpanFeatureComponent (atomOwner ⟨11105,by decide⟩) 138 (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) (⟨18185933,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11105_0_0v (by simp) n11105_0_0t1
private theorem n11105_0_0j2 : SpanFeatureComponent (atomOwner ⟨11105,by decide⟩) 138 (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) (⟨18185933,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11105_0_0v (by simp) n11105_0_0t2
private theorem n11105_0_0j3 : SpanFeatureComponent (atomOwner ⟨11105,by decide⟩) 138 (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) (⟨18185933,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11105_0_0v (by simp) n11105_0_0t3
private theorem n11105_0_0j5 : SpanFeatureComponent (atomOwner ⟨11105,by decide⟩) 138 (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) (⟨18185933,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11105_0_0v (by simp) n11105_0_0t5
private theorem n11105_0_0j6 : SpanFeatureComponent (atomOwner ⟨11105,by decide⟩) 138 (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) (⟨18185933,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11105_0_0v (fun _ => activeSpan138) n11105_0_0t6
private theorem n11105_0_0j7 : SpanFeatureComponent (atomOwner ⟨11105,by decide⟩) 138 (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) (⟨18185933,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11105_0_0v (by simp) n11105_0_0t7
private theorem n11105_0_0j8 : SpanFeatureComponent (atomOwner ⟨11105,by decide⟩) 138 (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) (⟨18185933,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11105_0_0v (by simp) n11105_0_0t8
private theorem n11105_0_0j9 : SpanFeatureComponent (atomOwner ⟨11105,by decide⟩) 138 (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) (⟨18185933,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11105_0_0v (by simp) n11105_0_0t9
private theorem n11105_0_0j4 : SpanFeatureComponent (atomOwner ⟨11105,by decide⟩) 138 (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) (⟨18185933,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11105_valid endpointValue11106_valid endpointPass11105_4
private theorem n11105_0_0j10 : SpanFeatureComponent (atomOwner ⟨11105,by decide⟩) 138 (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) (⟨18185933,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11105_valid endpointValue11106_valid endpointPass11105_10
theorem atomReplay11105 : Numerics.SpanFeatureBounds (atomOwner ⟨11105,by decide⟩) (atomSpan ⟨11105,by decide⟩) (atomLeft ⟨11105,by decide⟩) (atomRight ⟨11105,by decide⟩) := by
  have hs : atomSpan ⟨11105,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11105,by decide⟩ = (⟨3928063807,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11105,by decide⟩ = (⟨18185933,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11105_0_0j0
  · exact n11105_0_0j1
  · exact n11105_0_0j2
  · exact n11105_0_0j3
  · exact n11105_0_0j4
  · exact n11105_0_0j5
  · exact n11105_0_0j6
  · exact n11105_0_0j7
  · exact n11105_0_0j8
  · exact n11105_0_0j9
  · exact n11105_0_0j10
private theorem n11106_0_0j0 : SpanFeatureComponent (atomOwner ⟨11106,by decide⟩) 138 (⟨18185933,26214400,by decide,by decide⟩ : ℚ) (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11106_0_0v (by simp) n11106_0_0t0
private theorem n11106_0_0j1 : SpanFeatureComponent (atomOwner ⟨11106,by decide⟩) 138 (⟨18185933,26214400,by decide,by decide⟩ : ℚ) (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11106_0_0v (by simp) n11106_0_0t1
private theorem n11106_0_0j2 : SpanFeatureComponent (atomOwner ⟨11106,by decide⟩) 138 (⟨18185933,26214400,by decide,by decide⟩ : ℚ) (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11106_0_0v (by simp) n11106_0_0t2
private theorem n11106_0_0j3 : SpanFeatureComponent (atomOwner ⟨11106,by decide⟩) 138 (⟨18185933,26214400,by decide,by decide⟩ : ℚ) (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11106_0_0v (by simp) n11106_0_0t3
private theorem n11106_0_0j5 : SpanFeatureComponent (atomOwner ⟨11106,by decide⟩) 138 (⟨18185933,26214400,by decide,by decide⟩ : ℚ) (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11106_0_0v (by simp) n11106_0_0t5
private theorem n11106_0_0j6 : SpanFeatureComponent (atomOwner ⟨11106,by decide⟩) 138 (⟨18185933,26214400,by decide,by decide⟩ : ℚ) (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11106_0_0v (fun _ => activeSpan138) n11106_0_0t6
private theorem n11106_0_0j7 : SpanFeatureComponent (atomOwner ⟨11106,by decide⟩) 138 (⟨18185933,26214400,by decide,by decide⟩ : ℚ) (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11106_0_0v (by simp) n11106_0_0t7
private theorem n11106_0_0j8 : SpanFeatureComponent (atomOwner ⟨11106,by decide⟩) 138 (⟨18185933,26214400,by decide,by decide⟩ : ℚ) (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11106_0_0v (by simp) n11106_0_0t8
private theorem n11106_0_0j9 : SpanFeatureComponent (atomOwner ⟨11106,by decide⟩) 138 (⟨18185933,26214400,by decide,by decide⟩ : ℚ) (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11106_0_0v (by simp) n11106_0_0t9
private theorem n11106_0_0j4 : SpanFeatureComponent (atomOwner ⟨11106,by decide⟩) 138 (⟨18185933,26214400,by decide,by decide⟩ : ℚ) (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11106_valid endpointValue11107_valid endpointPass11106_4
private theorem n11106_0_0j10 : SpanFeatureComponent (atomOwner ⟨11106,by decide⟩) 138 (⟨18185933,26214400,by decide,by decide⟩ : ℚ) (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11106_valid endpointValue11107_valid endpointPass11106_10
theorem atomReplay11106 : Numerics.SpanFeatureBounds (atomOwner ⟨11106,by decide⟩) (atomSpan ⟨11106,by decide⟩) (atomLeft ⟨11106,by decide⟩) (atomRight ⟨11106,by decide⟩) := by
  have hs : atomSpan ⟨11106,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11106,by decide⟩ = (⟨18185933,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11106,by decide⟩ = (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11106_0_0j0
  · exact n11106_0_0j1
  · exact n11106_0_0j2
  · exact n11106_0_0j3
  · exact n11106_0_0j4
  · exact n11106_0_0j5
  · exact n11106_0_0j6
  · exact n11106_0_0j7
  · exact n11106_0_0j8
  · exact n11106_0_0j9
  · exact n11106_0_0j10
private theorem n11107_0_0j0 : SpanFeatureComponent (atomOwner ⟨11107,by decide⟩) 138 (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) (⟨61380559,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11107_0_0v (by simp) n11107_0_0t0
private theorem n11107_0_0j1 : SpanFeatureComponent (atomOwner ⟨11107,by decide⟩) 138 (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) (⟨61380559,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11107_0_0v (by simp) n11107_0_0t1
private theorem n11107_0_0j2 : SpanFeatureComponent (atomOwner ⟨11107,by decide⟩) 138 (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) (⟨61380559,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11107_0_0v (by simp) n11107_0_0t2
private theorem n11107_0_0j3 : SpanFeatureComponent (atomOwner ⟨11107,by decide⟩) 138 (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) (⟨61380559,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11107_0_0v (by simp) n11107_0_0t3
private theorem n11107_0_0j5 : SpanFeatureComponent (atomOwner ⟨11107,by decide⟩) 138 (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) (⟨61380559,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11107_0_0v (by simp) n11107_0_0t5
private theorem n11107_0_0j6 : SpanFeatureComponent (atomOwner ⟨11107,by decide⟩) 138 (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) (⟨61380559,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11107_0_0v (fun _ => activeSpan138) n11107_0_0t6
private theorem n11107_0_0j7 : SpanFeatureComponent (atomOwner ⟨11107,by decide⟩) 138 (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) (⟨61380559,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11107_0_0v (by simp) n11107_0_0t7
private theorem n11107_0_0j8 : SpanFeatureComponent (atomOwner ⟨11107,by decide⟩) 138 (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) (⟨61380559,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11107_0_0v (by simp) n11107_0_0t8
private theorem n11107_0_0j9 : SpanFeatureComponent (atomOwner ⟨11107,by decide⟩) 138 (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) (⟨61380559,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11107_0_0v (by simp) n11107_0_0t9
private theorem n11107_0_0j4 : SpanFeatureComponent (atomOwner ⟨11107,by decide⟩) 138 (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) (⟨61380559,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11107_valid endpointValue11108_valid endpointPass11107_4
private theorem n11107_0_0j10 : SpanFeatureComponent (atomOwner ⟨11107,by decide⟩) 138 (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) (⟨61380559,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11107_valid endpointValue11108_valid endpointPass11107_10
theorem atomReplay11107 : Numerics.SpanFeatureBounds (atomOwner ⟨11107,by decide⟩) (atomSpan ⟨11107,by decide⟩) (atomLeft ⟨11107,by decide⟩) (atomRight ⟨11107,by decide⟩) := by
  have hs : atomSpan ⟨11107,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11107,by decide⟩ = (⟨3928258853,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11107,by decide⟩ = (⟨61380559,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11107_0_0j0
  · exact n11107_0_0j1
  · exact n11107_0_0j2
  · exact n11107_0_0j3
  · exact n11107_0_0j4
  · exact n11107_0_0j5
  · exact n11107_0_0j6
  · exact n11107_0_0j7
  · exact n11107_0_0j8
  · exact n11107_0_0j9
  · exact n11107_0_0j10
private theorem n11108_0_0j0 : SpanFeatureComponent (atomOwner ⟨11108,by decide⟩) 138 (⟨61380559,88473600,by decide,by decide⟩ : ℚ) (⟨145498233,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11108_0_0v (by simp) n11108_0_0t0
private theorem n11108_0_0j1 : SpanFeatureComponent (atomOwner ⟨11108,by decide⟩) 138 (⟨61380559,88473600,by decide,by decide⟩ : ℚ) (⟨145498233,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11108_0_0v (by simp) n11108_0_0t1
private theorem n11108_0_0j2 : SpanFeatureComponent (atomOwner ⟨11108,by decide⟩) 138 (⟨61380559,88473600,by decide,by decide⟩ : ℚ) (⟨145498233,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11108_0_0v (by simp) n11108_0_0t2
private theorem n11108_0_0j3 : SpanFeatureComponent (atomOwner ⟨11108,by decide⟩) 138 (⟨61380559,88473600,by decide,by decide⟩ : ℚ) (⟨145498233,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11108_0_0v (by simp) n11108_0_0t3
private theorem n11108_0_0j5 : SpanFeatureComponent (atomOwner ⟨11108,by decide⟩) 138 (⟨61380559,88473600,by decide,by decide⟩ : ℚ) (⟨145498233,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11108_0_0v (by simp) n11108_0_0t5
private theorem n11108_0_0j6 : SpanFeatureComponent (atomOwner ⟨11108,by decide⟩) 138 (⟨61380559,88473600,by decide,by decide⟩ : ℚ) (⟨145498233,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11108_0_0v (fun _ => activeSpan138) n11108_0_0t6
private theorem n11108_0_0j7 : SpanFeatureComponent (atomOwner ⟨11108,by decide⟩) 138 (⟨61380559,88473600,by decide,by decide⟩ : ℚ) (⟨145498233,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11108_0_0v (by simp) n11108_0_0t7
private theorem n11108_0_0j8 : SpanFeatureComponent (atomOwner ⟨11108,by decide⟩) 138 (⟨61380559,88473600,by decide,by decide⟩ : ℚ) (⟨145498233,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11108_0_0v (by simp) n11108_0_0t8
private theorem n11108_0_0j9 : SpanFeatureComponent (atomOwner ⟨11108,by decide⟩) 138 (⟨61380559,88473600,by decide,by decide⟩ : ℚ) (⟨145498233,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11108_0_0v (by simp) n11108_0_0t9
private theorem n11108_0_0j4 : SpanFeatureComponent (atomOwner ⟨11108,by decide⟩) 138 (⟨61380559,88473600,by decide,by decide⟩ : ℚ) (⟨145498233,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11108_valid endpointValue11109_valid endpointPass11108_4
private theorem n11108_0_0j10 : SpanFeatureComponent (atomOwner ⟨11108,by decide⟩) 138 (⟨61380559,88473600,by decide,by decide⟩ : ℚ) (⟨145498233,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11108_valid endpointValue11109_valid endpointPass11108_10
theorem atomReplay11108 : Numerics.SpanFeatureBounds (atomOwner ⟨11108,by decide⟩) (atomSpan ⟨11108,by decide⟩) (atomLeft ⟨11108,by decide⟩) (atomRight ⟨11108,by decide⟩) := by
  have hs : atomSpan ⟨11108,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11108,by decide⟩ = (⟨61380559,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11108,by decide⟩ = (⟨145498233,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11108_0_0j0
  · exact n11108_0_0j1
  · exact n11108_0_0j2
  · exact n11108_0_0j3
  · exact n11108_0_0j4
  · exact n11108_0_0j5
  · exact n11108_0_0j6
  · exact n11108_0_0j7
  · exact n11108_0_0j8
  · exact n11108_0_0j9
  · exact n11108_0_0j10
private theorem n11109_0_0j0 : SpanFeatureComponent (atomOwner ⟨11109,by decide⟩) 138 (⟨145498233,209715200,by decide,by decide⟩ : ℚ) (⟨491068549,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11109_0_0v (by simp) n11109_0_0t0
private theorem n11109_0_0j1 : SpanFeatureComponent (atomOwner ⟨11109,by decide⟩) 138 (⟨145498233,209715200,by decide,by decide⟩ : ℚ) (⟨491068549,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11109_0_0v (by simp) n11109_0_0t1
private theorem n11109_0_0j2 : SpanFeatureComponent (atomOwner ⟨11109,by decide⟩) 138 (⟨145498233,209715200,by decide,by decide⟩ : ℚ) (⟨491068549,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11109_0_0v (by simp) n11109_0_0t2
private theorem n11109_0_0j3 : SpanFeatureComponent (atomOwner ⟨11109,by decide⟩) 138 (⟨145498233,209715200,by decide,by decide⟩ : ℚ) (⟨491068549,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11109_0_0v (by simp) n11109_0_0t3
private theorem n11109_0_0j5 : SpanFeatureComponent (atomOwner ⟨11109,by decide⟩) 138 (⟨145498233,209715200,by decide,by decide⟩ : ℚ) (⟨491068549,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11109_0_0v (by simp) n11109_0_0t5
private theorem n11109_0_0j6 : SpanFeatureComponent (atomOwner ⟨11109,by decide⟩) 138 (⟨145498233,209715200,by decide,by decide⟩ : ℚ) (⟨491068549,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11109_0_0v (fun _ => activeSpan138) n11109_0_0t6
private theorem n11109_0_0j7 : SpanFeatureComponent (atomOwner ⟨11109,by decide⟩) 138 (⟨145498233,209715200,by decide,by decide⟩ : ℚ) (⟨491068549,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11109_0_0v (by simp) n11109_0_0t7
private theorem n11109_0_0j8 : SpanFeatureComponent (atomOwner ⟨11109,by decide⟩) 138 (⟨145498233,209715200,by decide,by decide⟩ : ℚ) (⟨491068549,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11109_0_0v (by simp) n11109_0_0t8
private theorem n11109_0_0j9 : SpanFeatureComponent (atomOwner ⟨11109,by decide⟩) 138 (⟨145498233,209715200,by decide,by decide⟩ : ℚ) (⟨491068549,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11109_0_0v (by simp) n11109_0_0t9
private theorem n11109_0_0j4 : SpanFeatureComponent (atomOwner ⟨11109,by decide⟩) 138 (⟨145498233,209715200,by decide,by decide⟩ : ℚ) (⟨491068549,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11109_valid endpointValue11110_valid endpointPass11109_4
private theorem n11109_0_0j10 : SpanFeatureComponent (atomOwner ⟨11109,by decide⟩) 138 (⟨145498233,209715200,by decide,by decide⟩ : ℚ) (⟨491068549,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11109_valid endpointValue11110_valid endpointPass11109_10
theorem atomReplay11109 : Numerics.SpanFeatureBounds (atomOwner ⟨11109,by decide⟩) (atomSpan ⟨11109,by decide⟩) (atomLeft ⟨11109,by decide⟩) (atomRight ⟨11109,by decide⟩) := by
  have hs : atomSpan ⟨11109,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11109,by decide⟩ = (⟨145498233,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11109,by decide⟩ = (⟨491068549,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11109_0_0j0
  · exact n11109_0_0j1
  · exact n11109_0_0j2
  · exact n11109_0_0j3
  · exact n11109_0_0j4
  · exact n11109_0_0j5
  · exact n11109_0_0j6
  · exact n11109_0_0j7
  · exact n11109_0_0j8
  · exact n11109_0_0j9
  · exact n11109_0_0j10
private theorem n11110_0_0j0 : SpanFeatureComponent (atomOwner ⟨11110,by decide⟩) 138 (⟨491068549,707788800,by decide,by decide⟩ : ℚ) (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11110_0_0v (by simp) n11110_0_0t0
private theorem n11110_0_0j1 : SpanFeatureComponent (atomOwner ⟨11110,by decide⟩) 138 (⟨491068549,707788800,by decide,by decide⟩ : ℚ) (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11110_0_0v (by simp) n11110_0_0t1
private theorem n11110_0_0j2 : SpanFeatureComponent (atomOwner ⟨11110,by decide⟩) 138 (⟨491068549,707788800,by decide,by decide⟩ : ℚ) (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11110_0_0v (by simp) n11110_0_0t2
private theorem n11110_0_0j3 : SpanFeatureComponent (atomOwner ⟨11110,by decide⟩) 138 (⟨491068549,707788800,by decide,by decide⟩ : ℚ) (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11110_0_0v (by simp) n11110_0_0t3
private theorem n11110_0_0j5 : SpanFeatureComponent (atomOwner ⟨11110,by decide⟩) 138 (⟨491068549,707788800,by decide,by decide⟩ : ℚ) (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11110_0_0v (by simp) n11110_0_0t5
private theorem n11110_0_0j6 : SpanFeatureComponent (atomOwner ⟨11110,by decide⟩) 138 (⟨491068549,707788800,by decide,by decide⟩ : ℚ) (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11110_0_0v (fun _ => activeSpan138) n11110_0_0t6
private theorem n11110_0_0j7 : SpanFeatureComponent (atomOwner ⟨11110,by decide⟩) 138 (⟨491068549,707788800,by decide,by decide⟩ : ℚ) (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11110_0_0v (by simp) n11110_0_0t7
private theorem n11110_0_0j8 : SpanFeatureComponent (atomOwner ⟨11110,by decide⟩) 138 (⟨491068549,707788800,by decide,by decide⟩ : ℚ) (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11110_0_0v (by simp) n11110_0_0t8
private theorem n11110_0_0j9 : SpanFeatureComponent (atomOwner ⟨11110,by decide⟩) 138 (⟨491068549,707788800,by decide,by decide⟩ : ℚ) (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11110_0_0v (by simp) n11110_0_0t9
private theorem n11110_0_0j4 : SpanFeatureComponent (atomOwner ⟨11110,by decide⟩) 138 (⟨491068549,707788800,by decide,by decide⟩ : ℚ) (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11110_valid endpointValue11111_valid endpointPass11110_4
private theorem n11110_0_0j10 : SpanFeatureComponent (atomOwner ⟨11110,by decide⟩) 138 (⟨491068549,707788800,by decide,by decide⟩ : ℚ) (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11110_valid endpointValue11111_valid endpointPass11110_10
theorem atomReplay11110 : Numerics.SpanFeatureBounds (atomOwner ⟨11110,by decide⟩) (atomSpan ⟨11110,by decide⟩) (atomLeft ⟨11110,by decide⟩) (atomRight ⟨11110,by decide⟩) := by
  have hs : atomSpan ⟨11110,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11110,by decide⟩ = (⟨491068549,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11110,by decide⟩ = (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11110_0_0j0
  · exact n11110_0_0j1
  · exact n11110_0_0j2
  · exact n11110_0_0j3
  · exact n11110_0_0j4
  · exact n11110_0_0j5
  · exact n11110_0_0j6
  · exact n11110_0_0j7
  · exact n11110_0_0j8
  · exact n11110_0_0j9
  · exact n11110_0_0j10
private theorem n11111_0_0j0 : SpanFeatureComponent (atomOwner ⟨11111,by decide⟩) 138 (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) (⟨284197,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11111_0_0v (by simp) n11111_0_0t0
private theorem n11111_0_0j1 : SpanFeatureComponent (atomOwner ⟨11111,by decide⟩) 138 (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) (⟨284197,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11111_0_0v (by simp) n11111_0_0t1
private theorem n11111_0_0j2 : SpanFeatureComponent (atomOwner ⟨11111,by decide⟩) 138 (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) (⟨284197,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11111_0_0v (by simp) n11111_0_0t2
private theorem n11111_0_0j3 : SpanFeatureComponent (atomOwner ⟨11111,by decide⟩) 138 (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) (⟨284197,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11111_0_0v (by simp) n11111_0_0t3
private theorem n11111_0_0j5 : SpanFeatureComponent (atomOwner ⟨11111,by decide⟩) 138 (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) (⟨284197,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11111_0_0v (by simp) n11111_0_0t5
private theorem n11111_0_0j6 : SpanFeatureComponent (atomOwner ⟨11111,by decide⟩) 138 (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) (⟨284197,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11111_0_0v (fun _ => activeSpan138) n11111_0_0t6
private theorem n11111_0_0j7 : SpanFeatureComponent (atomOwner ⟨11111,by decide⟩) 138 (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) (⟨284197,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11111_0_0v (by simp) n11111_0_0t7
private theorem n11111_0_0j8 : SpanFeatureComponent (atomOwner ⟨11111,by decide⟩) 138 (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) (⟨284197,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11111_0_0v (by simp) n11111_0_0t8
private theorem n11111_0_0j9 : SpanFeatureComponent (atomOwner ⟨11111,by decide⟩) 138 (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) (⟨284197,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11111_0_0v (by simp) n11111_0_0t9
private theorem n11111_0_0j4 : SpanFeatureComponent (atomOwner ⟨11111,by decide⟩) 138 (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) (⟨284197,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11111_valid endpointValue11112_valid endpointPass11111_4
private theorem n11111_0_0j10 : SpanFeatureComponent (atomOwner ⟨11111,by decide⟩) 138 (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) (⟨284197,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11111_valid endpointValue11112_valid endpointPass11111_10
theorem atomReplay11111 : Numerics.SpanFeatureBounds (atomOwner ⟨11111,by decide⟩) (atomSpan ⟨11111,by decide⟩) (atomLeft ⟨11111,by decide⟩) (atomRight ⟨11111,by decide⟩) := by
  have hs : atomSpan ⟨11111,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11111,by decide⟩ = (⟨3928644073,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11111,by decide⟩ = (⟨284197,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11111_0_0j0
  · exact n11111_0_0j1
  · exact n11111_0_0j2
  · exact n11111_0_0j3
  · exact n11111_0_0j4
  · exact n11111_0_0j5
  · exact n11111_0_0j6
  · exact n11111_0_0j7
  · exact n11111_0_0j8
  · exact n11111_0_0j9
  · exact n11111_0_0j10
private theorem n11112_0_0j0 : SpanFeatureComponent (atomOwner ⟨11112,by decide⟩) 138 (⟨284197,409600,by decide,by decide⟩ : ℚ) (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11112_0_0v (by simp) n11112_0_0t0
private theorem n11112_0_0j1 : SpanFeatureComponent (atomOwner ⟨11112,by decide⟩) 138 (⟨284197,409600,by decide,by decide⟩ : ℚ) (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11112_0_0v (by simp) n11112_0_0t1
private theorem n11112_0_0j2 : SpanFeatureComponent (atomOwner ⟨11112,by decide⟩) 138 (⟨284197,409600,by decide,by decide⟩ : ℚ) (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11112_0_0v (by simp) n11112_0_0t2
private theorem n11112_0_0j3 : SpanFeatureComponent (atomOwner ⟨11112,by decide⟩) 138 (⟨284197,409600,by decide,by decide⟩ : ℚ) (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11112_0_0v (by simp) n11112_0_0t3
private theorem n11112_0_0j5 : SpanFeatureComponent (atomOwner ⟨11112,by decide⟩) 138 (⟨284197,409600,by decide,by decide⟩ : ℚ) (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11112_0_0v (by simp) n11112_0_0t5
private theorem n11112_0_0j6 : SpanFeatureComponent (atomOwner ⟨11112,by decide⟩) 138 (⟨284197,409600,by decide,by decide⟩ : ℚ) (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11112_0_0v (fun _ => activeSpan138) n11112_0_0t6
private theorem n11112_0_0j7 : SpanFeatureComponent (atomOwner ⟨11112,by decide⟩) 138 (⟨284197,409600,by decide,by decide⟩ : ℚ) (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11112_0_0v (by simp) n11112_0_0t7
private theorem n11112_0_0j8 : SpanFeatureComponent (atomOwner ⟨11112,by decide⟩) 138 (⟨284197,409600,by decide,by decide⟩ : ℚ) (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11112_0_0v (by simp) n11112_0_0t8
private theorem n11112_0_0j9 : SpanFeatureComponent (atomOwner ⟨11112,by decide⟩) 138 (⟨284197,409600,by decide,by decide⟩ : ℚ) (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11112_0_0v (by simp) n11112_0_0t9
private theorem n11112_0_0j4 : SpanFeatureComponent (atomOwner ⟨11112,by decide⟩) 138 (⟨284197,409600,by decide,by decide⟩ : ℚ) (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11112_valid endpointValue11113_valid endpointPass11112_4
private theorem n11112_0_0j10 : SpanFeatureComponent (atomOwner ⟨11112,by decide⟩) 138 (⟨284197,409600,by decide,by decide⟩ : ℚ) (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11112_valid endpointValue11113_valid endpointPass11112_10
theorem atomReplay11112 : Numerics.SpanFeatureBounds (atomOwner ⟨11112,by decide⟩) (atomSpan ⟨11112,by decide⟩) (atomLeft ⟨11112,by decide⟩) (atomRight ⟨11112,by decide⟩) := by
  have hs : atomSpan ⟨11112,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11112,by decide⟩ = (⟨284197,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11112,by decide⟩ = (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11112_0_0j0
  · exact n11112_0_0j1
  · exact n11112_0_0j2
  · exact n11112_0_0j3
  · exact n11112_0_0j4
  · exact n11112_0_0j5
  · exact n11112_0_0j6
  · exact n11112_0_0j7
  · exact n11112_0_0j8
  · exact n11112_0_0j9
  · exact n11112_0_0j10
private theorem n11113_0_0j0 : SpanFeatureComponent (atomOwner ⟨11113,by decide⟩) 138 (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) (⟨491116067,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11113_0_0v (by simp) n11113_0_0t0
private theorem n11113_0_0j1 : SpanFeatureComponent (atomOwner ⟨11113,by decide⟩) 138 (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) (⟨491116067,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11113_0_0v (by simp) n11113_0_0t1
private theorem n11113_0_0j2 : SpanFeatureComponent (atomOwner ⟨11113,by decide⟩) 138 (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) (⟨491116067,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11113_0_0v (by simp) n11113_0_0t2
private theorem n11113_0_0j3 : SpanFeatureComponent (atomOwner ⟨11113,by decide⟩) 138 (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) (⟨491116067,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11113_0_0v (by simp) n11113_0_0t3
private theorem n11113_0_0j5 : SpanFeatureComponent (atomOwner ⟨11113,by decide⟩) 138 (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) (⟨491116067,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11113_0_0v (by simp) n11113_0_0t5
private theorem n11113_0_0j6 : SpanFeatureComponent (atomOwner ⟨11113,by decide⟩) 138 (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) (⟨491116067,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11113_0_0v (fun _ => activeSpan138) n11113_0_0t6
private theorem n11113_0_0j7 : SpanFeatureComponent (atomOwner ⟨11113,by decide⟩) 138 (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) (⟨491116067,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11113_0_0v (by simp) n11113_0_0t7
private theorem n11113_0_0j8 : SpanFeatureComponent (atomOwner ⟨11113,by decide⟩) 138 (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) (⟨491116067,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11113_0_0v (by simp) n11113_0_0t8
private theorem n11113_0_0j9 : SpanFeatureComponent (atomOwner ⟨11113,by decide⟩) 138 (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) (⟨491116067,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11113_0_0v (by simp) n11113_0_0t9
private theorem n11113_0_0j4 : SpanFeatureComponent (atomOwner ⟨11113,by decide⟩) 138 (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) (⟨491116067,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11113_valid endpointValue11114_valid endpointPass11113_4
private theorem n11113_0_0j10 : SpanFeatureComponent (atomOwner ⟨11113,by decide⟩) 138 (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) (⟨491116067,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11113_valid endpointValue11114_valid endpointPass11113_10
theorem atomReplay11113 : Numerics.SpanFeatureBounds (atomOwner ⟨11113,by decide⟩) (atomSpan ⟨11113,by decide⟩) (atomLeft ⟨11113,by decide⟩) (atomRight ⟨11113,by decide⟩) := by
  have hs : atomSpan ⟨11113,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11113,by decide⟩ = (⟨3928834151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11113,by decide⟩ = (⟨491116067,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11113_0_0j0
  · exact n11113_0_0j1
  · exact n11113_0_0j2
  · exact n11113_0_0j3
  · exact n11113_0_0j4
  · exact n11113_0_0j5
  · exact n11113_0_0j6
  · exact n11113_0_0j7
  · exact n11113_0_0j8
  · exact n11113_0_0j9
  · exact n11113_0_0j10
private theorem n11114_0_0j0 : SpanFeatureComponent (atomOwner ⟨11114,by decide⟩) 138 (⟨491116067,707788800,by decide,by decide⟩ : ℚ) (⟨145519351,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11114_0_0v (by simp) n11114_0_0t0
private theorem n11114_0_0j1 : SpanFeatureComponent (atomOwner ⟨11114,by decide⟩) 138 (⟨491116067,707788800,by decide,by decide⟩ : ℚ) (⟨145519351,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11114_0_0v (by simp) n11114_0_0t1
private theorem n11114_0_0j2 : SpanFeatureComponent (atomOwner ⟨11114,by decide⟩) 138 (⟨491116067,707788800,by decide,by decide⟩ : ℚ) (⟨145519351,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11114_0_0v (by simp) n11114_0_0t2
private theorem n11114_0_0j3 : SpanFeatureComponent (atomOwner ⟨11114,by decide⟩) 138 (⟨491116067,707788800,by decide,by decide⟩ : ℚ) (⟨145519351,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11114_0_0v (by simp) n11114_0_0t3
private theorem n11114_0_0j5 : SpanFeatureComponent (atomOwner ⟨11114,by decide⟩) 138 (⟨491116067,707788800,by decide,by decide⟩ : ℚ) (⟨145519351,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11114_0_0v (by simp) n11114_0_0t5
private theorem n11114_0_0j6 : SpanFeatureComponent (atomOwner ⟨11114,by decide⟩) 138 (⟨491116067,707788800,by decide,by decide⟩ : ℚ) (⟨145519351,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11114_0_0v (fun _ => activeSpan138) n11114_0_0t6
private theorem n11114_0_0j7 : SpanFeatureComponent (atomOwner ⟨11114,by decide⟩) 138 (⟨491116067,707788800,by decide,by decide⟩ : ℚ) (⟨145519351,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11114_0_0v (by simp) n11114_0_0t7
private theorem n11114_0_0j8 : SpanFeatureComponent (atomOwner ⟨11114,by decide⟩) 138 (⟨491116067,707788800,by decide,by decide⟩ : ℚ) (⟨145519351,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11114_0_0v (by simp) n11114_0_0t8
private theorem n11114_0_0j9 : SpanFeatureComponent (atomOwner ⟨11114,by decide⟩) 138 (⟨491116067,707788800,by decide,by decide⟩ : ℚ) (⟨145519351,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11114_0_0v (by simp) n11114_0_0t9
private theorem n11114_0_0j4 : SpanFeatureComponent (atomOwner ⟨11114,by decide⟩) 138 (⟨491116067,707788800,by decide,by decide⟩ : ℚ) (⟨145519351,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11114_valid endpointValue11115_valid endpointPass11114_4
private theorem n11114_0_0j10 : SpanFeatureComponent (atomOwner ⟨11114,by decide⟩) 138 (⟨491116067,707788800,by decide,by decide⟩ : ℚ) (⟨145519351,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11114_valid endpointValue11115_valid endpointPass11114_10
theorem atomReplay11114 : Numerics.SpanFeatureBounds (atomOwner ⟨11114,by decide⟩) (atomSpan ⟨11114,by decide⟩) (atomLeft ⟨11114,by decide⟩) (atomRight ⟨11114,by decide⟩) := by
  have hs : atomSpan ⟨11114,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11114,by decide⟩ = (⟨491116067,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11114,by decide⟩ = (⟨145519351,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11114_0_0j0
  · exact n11114_0_0j1
  · exact n11114_0_0j2
  · exact n11114_0_0j3
  · exact n11114_0_0j4
  · exact n11114_0_0j5
  · exact n11114_0_0j6
  · exact n11114_0_0j7
  · exact n11114_0_0j8
  · exact n11114_0_0j9
  · exact n11114_0_0j10
private theorem n11115_0_0j0 : SpanFeatureComponent (atomOwner ⟨11115,by decide⟩) 138 (⟨145519351,209715200,by decide,by decide⟩ : ℚ) (⟨61392437,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11115_0_0v (by simp) n11115_0_0t0
private theorem n11115_0_0j1 : SpanFeatureComponent (atomOwner ⟨11115,by decide⟩) 138 (⟨145519351,209715200,by decide,by decide⟩ : ℚ) (⟨61392437,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11115_0_0v (by simp) n11115_0_0t1
private theorem n11115_0_0j2 : SpanFeatureComponent (atomOwner ⟨11115,by decide⟩) 138 (⟨145519351,209715200,by decide,by decide⟩ : ℚ) (⟨61392437,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11115_0_0v (by simp) n11115_0_0t2
private theorem n11115_0_0j3 : SpanFeatureComponent (atomOwner ⟨11115,by decide⟩) 138 (⟨145519351,209715200,by decide,by decide⟩ : ℚ) (⟨61392437,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11115_0_0v (by simp) n11115_0_0t3
private theorem n11115_0_0j5 : SpanFeatureComponent (atomOwner ⟨11115,by decide⟩) 138 (⟨145519351,209715200,by decide,by decide⟩ : ℚ) (⟨61392437,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11115_0_0v (by simp) n11115_0_0t5
private theorem n11115_0_0j6 : SpanFeatureComponent (atomOwner ⟨11115,by decide⟩) 138 (⟨145519351,209715200,by decide,by decide⟩ : ℚ) (⟨61392437,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11115_0_0v (fun _ => activeSpan138) n11115_0_0t6
private theorem n11115_0_0j7 : SpanFeatureComponent (atomOwner ⟨11115,by decide⟩) 138 (⟨145519351,209715200,by decide,by decide⟩ : ℚ) (⟨61392437,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11115_0_0v (by simp) n11115_0_0t7
private theorem n11115_0_0j8 : SpanFeatureComponent (atomOwner ⟨11115,by decide⟩) 138 (⟨145519351,209715200,by decide,by decide⟩ : ℚ) (⟨61392437,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11115_0_0v (by simp) n11115_0_0t8
private theorem n11115_0_0j9 : SpanFeatureComponent (atomOwner ⟨11115,by decide⟩) 138 (⟨145519351,209715200,by decide,by decide⟩ : ℚ) (⟨61392437,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11115_0_0v (by simp) n11115_0_0t9
private theorem n11115_0_0j4 : SpanFeatureComponent (atomOwner ⟨11115,by decide⟩) 138 (⟨145519351,209715200,by decide,by decide⟩ : ℚ) (⟨61392437,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11115_valid endpointValue11116_valid endpointPass11115_4
private theorem n11115_0_0j10 : SpanFeatureComponent (atomOwner ⟨11115,by decide⟩) 138 (⟨145519351,209715200,by decide,by decide⟩ : ℚ) (⟨61392437,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11115_valid endpointValue11116_valid endpointPass11115_10
theorem atomReplay11115 : Numerics.SpanFeatureBounds (atomOwner ⟨11115,by decide⟩) (atomSpan ⟨11115,by decide⟩) (atomLeft ⟨11115,by decide⟩) (atomRight ⟨11115,by decide⟩) := by
  have hs : atomSpan ⟨11115,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11115,by decide⟩ = (⟨145519351,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11115,by decide⟩ = (⟨61392437,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11115_0_0j0
  · exact n11115_0_0j1
  · exact n11115_0_0j2
  · exact n11115_0_0j3
  · exact n11115_0_0j4
  · exact n11115_0_0j5
  · exact n11115_0_0j6
  · exact n11115_0_0j7
  · exact n11115_0_0j8
  · exact n11115_0_0j9
  · exact n11115_0_0j10
private theorem n11116_0_0j0 : SpanFeatureComponent (atomOwner ⟨11116,by decide⟩) 138 (⟨61392437,88473600,by decide,by decide⟩ : ℚ) (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11116_0_0v (by simp) n11116_0_0t0
private theorem n11116_0_0j1 : SpanFeatureComponent (atomOwner ⟨11116,by decide⟩) 138 (⟨61392437,88473600,by decide,by decide⟩ : ℚ) (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11116_0_0v (by simp) n11116_0_0t1
private theorem n11116_0_0j2 : SpanFeatureComponent (atomOwner ⟨11116,by decide⟩) 138 (⟨61392437,88473600,by decide,by decide⟩ : ℚ) (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11116_0_0v (by simp) n11116_0_0t2
private theorem n11116_0_0j3 : SpanFeatureComponent (atomOwner ⟨11116,by decide⟩) 138 (⟨61392437,88473600,by decide,by decide⟩ : ℚ) (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11116_0_0v (by simp) n11116_0_0t3
private theorem n11116_0_0j5 : SpanFeatureComponent (atomOwner ⟨11116,by decide⟩) 138 (⟨61392437,88473600,by decide,by decide⟩ : ℚ) (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11116_0_0v (by simp) n11116_0_0t5
private theorem n11116_0_0j6 : SpanFeatureComponent (atomOwner ⟨11116,by decide⟩) 138 (⟨61392437,88473600,by decide,by decide⟩ : ℚ) (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11116_0_0v (fun _ => activeSpan138) n11116_0_0t6
private theorem n11116_0_0j7 : SpanFeatureComponent (atomOwner ⟨11116,by decide⟩) 138 (⟨61392437,88473600,by decide,by decide⟩ : ℚ) (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11116_0_0v (by simp) n11116_0_0t7
private theorem n11116_0_0j8 : SpanFeatureComponent (atomOwner ⟨11116,by decide⟩) 138 (⟨61392437,88473600,by decide,by decide⟩ : ℚ) (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11116_0_0v (by simp) n11116_0_0t8
private theorem n11116_0_0j9 : SpanFeatureComponent (atomOwner ⟨11116,by decide⟩) 138 (⟨61392437,88473600,by decide,by decide⟩ : ℚ) (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11116_0_0v (by simp) n11116_0_0t9
private theorem n11116_0_0j4 : SpanFeatureComponent (atomOwner ⟨11116,by decide⟩) 138 (⟨61392437,88473600,by decide,by decide⟩ : ℚ) (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11116_valid endpointValue11117_valid endpointPass11116_4
private theorem n11116_0_0j10 : SpanFeatureComponent (atomOwner ⟨11116,by decide⟩) 138 (⟨61392437,88473600,by decide,by decide⟩ : ℚ) (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11116_valid endpointValue11117_valid endpointPass11116_10
theorem atomReplay11116 : Numerics.SpanFeatureBounds (atomOwner ⟨11116,by decide⟩) (atomSpan ⟨11116,by decide⟩) (atomLeft ⟨11116,by decide⟩) (atomRight ⟨11116,by decide⟩) := by
  have hs : atomSpan ⟨11116,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11116,by decide⟩ = (⟨61392437,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11116,by decide⟩ = (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11116_0_0j0
  · exact n11116_0_0j1
  · exact n11116_0_0j2
  · exact n11116_0_0j3
  · exact n11116_0_0j4
  · exact n11116_0_0j5
  · exact n11116_0_0j6
  · exact n11116_0_0j7
  · exact n11116_0_0j8
  · exact n11116_0_0j9
  · exact n11116_0_0j10
private theorem n11117_0_0j0 : SpanFeatureComponent (atomOwner ⟨11117,by decide⟩) 138 (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) (⟨18191211,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11117_0_0v (by simp) n11117_0_0t0
private theorem n11117_0_0j1 : SpanFeatureComponent (atomOwner ⟨11117,by decide⟩) 138 (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) (⟨18191211,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11117_0_0v (by simp) n11117_0_0t1
private theorem n11117_0_0j2 : SpanFeatureComponent (atomOwner ⟨11117,by decide⟩) 138 (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) (⟨18191211,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11117_0_0v (by simp) n11117_0_0t2
private theorem n11117_0_0j3 : SpanFeatureComponent (atomOwner ⟨11117,by decide⟩) 138 (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) (⟨18191211,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11117_0_0v (by simp) n11117_0_0t3
private theorem n11117_0_0j5 : SpanFeatureComponent (atomOwner ⟨11117,by decide⟩) 138 (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) (⟨18191211,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11117_0_0v (by simp) n11117_0_0t5
private theorem n11117_0_0j6 : SpanFeatureComponent (atomOwner ⟨11117,by decide⟩) 138 (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) (⟨18191211,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11117_0_0v (fun _ => activeSpan138) n11117_0_0t6
private theorem n11117_0_0j7 : SpanFeatureComponent (atomOwner ⟨11117,by decide⟩) 138 (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) (⟨18191211,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11117_0_0v (by simp) n11117_0_0t7
private theorem n11117_0_0j8 : SpanFeatureComponent (atomOwner ⟨11117,by decide⟩) 138 (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) (⟨18191211,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11117_0_0v (by simp) n11117_0_0t8
private theorem n11117_0_0j9 : SpanFeatureComponent (atomOwner ⟨11117,by decide⟩) 138 (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) (⟨18191211,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11117_0_0v (by simp) n11117_0_0t9
private theorem n11117_0_0j4 : SpanFeatureComponent (atomOwner ⟨11117,by decide⟩) 138 (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) (⟨18191211,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11117_valid endpointValue11118_valid endpointPass11117_4
private theorem n11117_0_0j10 : SpanFeatureComponent (atomOwner ⟨11117,by decide⟩) 138 (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) (⟨18191211,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11117_valid endpointValue11118_valid endpointPass11117_10
theorem atomReplay11117 : Numerics.SpanFeatureBounds (atomOwner ⟨11117,by decide⟩) (atomSpan ⟨11117,by decide⟩) (atomLeft ⟨11117,by decide⟩) (atomRight ⟨11117,by decide⟩) := by
  have hs : atomSpan ⟨11117,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11117,by decide⟩ = (⟨3929209003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11117,by decide⟩ = (⟨18191211,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11117_0_0j0
  · exact n11117_0_0j1
  · exact n11117_0_0j2
  · exact n11117_0_0j3
  · exact n11117_0_0j4
  · exact n11117_0_0j5
  · exact n11117_0_0j6
  · exact n11117_0_0j7
  · exact n11117_0_0j8
  · exact n11117_0_0j9
  · exact n11117_0_0j10
private theorem n11118_0_0j0 : SpanFeatureComponent (atomOwner ⟨11118,by decide⟩) 138 (⟨18191211,26214400,by decide,by decide⟩ : ℚ) (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11118_0_0v (by simp) n11118_0_0t0
private theorem n11118_0_0j1 : SpanFeatureComponent (atomOwner ⟨11118,by decide⟩) 138 (⟨18191211,26214400,by decide,by decide⟩ : ℚ) (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11118_0_0v (by simp) n11118_0_0t1
private theorem n11118_0_0j2 : SpanFeatureComponent (atomOwner ⟨11118,by decide⟩) 138 (⟨18191211,26214400,by decide,by decide⟩ : ℚ) (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11118_0_0v (by simp) n11118_0_0t2
private theorem n11118_0_0j3 : SpanFeatureComponent (atomOwner ⟨11118,by decide⟩) 138 (⟨18191211,26214400,by decide,by decide⟩ : ℚ) (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11118_0_0v (by simp) n11118_0_0t3
private theorem n11118_0_0j5 : SpanFeatureComponent (atomOwner ⟨11118,by decide⟩) 138 (⟨18191211,26214400,by decide,by decide⟩ : ℚ) (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11118_0_0v (by simp) n11118_0_0t5
private theorem n11118_0_0j6 : SpanFeatureComponent (atomOwner ⟨11118,by decide⟩) 138 (⟨18191211,26214400,by decide,by decide⟩ : ℚ) (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11118_0_0v (fun _ => activeSpan138) n11118_0_0t6
private theorem n11118_0_0j7 : SpanFeatureComponent (atomOwner ⟨11118,by decide⟩) 138 (⟨18191211,26214400,by decide,by decide⟩ : ℚ) (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11118_0_0v (by simp) n11118_0_0t7
private theorem n11118_0_0j8 : SpanFeatureComponent (atomOwner ⟨11118,by decide⟩) 138 (⟨18191211,26214400,by decide,by decide⟩ : ℚ) (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11118_0_0v (by simp) n11118_0_0t8
private theorem n11118_0_0j9 : SpanFeatureComponent (atomOwner ⟨11118,by decide⟩) 138 (⟨18191211,26214400,by decide,by decide⟩ : ℚ) (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11118_0_0v (by simp) n11118_0_0t9
private theorem n11118_0_0j4 : SpanFeatureComponent (atomOwner ⟨11118,by decide⟩) 138 (⟨18191211,26214400,by decide,by decide⟩ : ℚ) (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11118_valid endpointValue11119_valid endpointPass11118_4
private theorem n11118_0_0j10 : SpanFeatureComponent (atomOwner ⟨11118,by decide⟩) 138 (⟨18191211,26214400,by decide,by decide⟩ : ℚ) (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11118_valid endpointValue11119_valid endpointPass11118_10
theorem atomReplay11118 : Numerics.SpanFeatureBounds (atomOwner ⟨11118,by decide⟩) (atomSpan ⟨11118,by decide⟩) (atomLeft ⟨11118,by decide⟩) (atomRight ⟨11118,by decide⟩) := by
  have hs : atomSpan ⟨11118,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11118,by decide⟩ = (⟨18191211,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11118,by decide⟩ = (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11118_0_0j0
  · exact n11118_0_0j1
  · exact n11118_0_0j2
  · exact n11118_0_0j3
  · exact n11118_0_0j4
  · exact n11118_0_0j5
  · exact n11118_0_0j6
  · exact n11118_0_0j7
  · exact n11118_0_0j8
  · exact n11118_0_0j9
  · exact n11118_0_0j10
private theorem n11119_0_0j0 : SpanFeatureComponent (atomOwner ⟨11119,by decide⟩) 138 (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) (⟨959347,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11119_0_0v (by simp) n11119_0_0t0
private theorem n11119_0_0j1 : SpanFeatureComponent (atomOwner ⟨11119,by decide⟩) 138 (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) (⟨959347,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11119_0_0v (by simp) n11119_0_0t1
private theorem n11119_0_0j2 : SpanFeatureComponent (atomOwner ⟨11119,by decide⟩) 138 (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) (⟨959347,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11119_0_0v (by simp) n11119_0_0t2
private theorem n11119_0_0j3 : SpanFeatureComponent (atomOwner ⟨11119,by decide⟩) 138 (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) (⟨959347,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11119_0_0v (by simp) n11119_0_0t3
private theorem n11119_0_0j5 : SpanFeatureComponent (atomOwner ⟨11119,by decide⟩) 138 (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) (⟨959347,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11119_0_0v (by simp) n11119_0_0t5
private theorem n11119_0_0j6 : SpanFeatureComponent (atomOwner ⟨11119,by decide⟩) 138 (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) (⟨959347,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11119_0_0v (fun _ => activeSpan138) n11119_0_0t6
private theorem n11119_0_0j7 : SpanFeatureComponent (atomOwner ⟨11119,by decide⟩) 138 (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) (⟨959347,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11119_0_0v (by simp) n11119_0_0t7
private theorem n11119_0_0j8 : SpanFeatureComponent (atomOwner ⟨11119,by decide⟩) 138 (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) (⟨959347,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11119_0_0v (by simp) n11119_0_0t8
private theorem n11119_0_0j9 : SpanFeatureComponent (atomOwner ⟨11119,by decide⟩) 138 (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) (⟨959347,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11119_0_0v (by simp) n11119_0_0t9
private theorem n11119_0_0j4 : SpanFeatureComponent (atomOwner ⟨11119,by decide⟩) 138 (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) (⟨959347,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11119_valid endpointValue11120_valid endpointPass11119_4
private theorem n11119_0_0j10 : SpanFeatureComponent (atomOwner ⟨11119,by decide⟩) 138 (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) (⟨959347,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11119_valid endpointValue11120_valid endpointPass11119_10
theorem atomReplay11119 : Numerics.SpanFeatureBounds (atomOwner ⟨11119,by decide⟩) (atomSpan ⟨11119,by decide⟩) (atomLeft ⟨11119,by decide⟩) (atomRight ⟨11119,by decide⟩) := by
  have hs : atomSpan ⟨11119,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11119,by decide⟩ = (⟨3929393681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11119,by decide⟩ = (⟨959347,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11119_0_0j0
  · exact n11119_0_0j1
  · exact n11119_0_0j2
  · exact n11119_0_0j3
  · exact n11119_0_0j4
  · exact n11119_0_0j5
  · exact n11119_0_0j6
  · exact n11119_0_0j7
  · exact n11119_0_0j8
  · exact n11119_0_0j9
  · exact n11119_0_0j10
private theorem n11120_0_0j0 : SpanFeatureComponent (atomOwner ⟨11120,by decide⟩) 138 (⟨959347,1382400,by decide,by decide⟩ : ℚ) (⟨145539869,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11120_0_0v (by simp) n11120_0_0t0
private theorem n11120_0_0j1 : SpanFeatureComponent (atomOwner ⟨11120,by decide⟩) 138 (⟨959347,1382400,by decide,by decide⟩ : ℚ) (⟨145539869,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11120_0_0v (by simp) n11120_0_0t1
private theorem n11120_0_0j2 : SpanFeatureComponent (atomOwner ⟨11120,by decide⟩) 138 (⟨959347,1382400,by decide,by decide⟩ : ℚ) (⟨145539869,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11120_0_0v (by simp) n11120_0_0t2
private theorem n11120_0_0j3 : SpanFeatureComponent (atomOwner ⟨11120,by decide⟩) 138 (⟨959347,1382400,by decide,by decide⟩ : ℚ) (⟨145539869,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11120_0_0v (by simp) n11120_0_0t3
private theorem n11120_0_0j5 : SpanFeatureComponent (atomOwner ⟨11120,by decide⟩) 138 (⟨959347,1382400,by decide,by decide⟩ : ℚ) (⟨145539869,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11120_0_0v (by simp) n11120_0_0t5
private theorem n11120_0_0j6 : SpanFeatureComponent (atomOwner ⟨11120,by decide⟩) 138 (⟨959347,1382400,by decide,by decide⟩ : ℚ) (⟨145539869,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11120_0_0v (fun _ => activeSpan138) n11120_0_0t6
private theorem n11120_0_0j7 : SpanFeatureComponent (atomOwner ⟨11120,by decide⟩) 138 (⟨959347,1382400,by decide,by decide⟩ : ℚ) (⟨145539869,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11120_0_0v (by simp) n11120_0_0t7
private theorem n11120_0_0j8 : SpanFeatureComponent (atomOwner ⟨11120,by decide⟩) 138 (⟨959347,1382400,by decide,by decide⟩ : ℚ) (⟨145539869,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11120_0_0v (by simp) n11120_0_0t8
private theorem n11120_0_0j9 : SpanFeatureComponent (atomOwner ⟨11120,by decide⟩) 138 (⟨959347,1382400,by decide,by decide⟩ : ℚ) (⟨145539869,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11120_0_0v (by simp) n11120_0_0t9
private theorem n11120_0_0j4 : SpanFeatureComponent (atomOwner ⟨11120,by decide⟩) 138 (⟨959347,1382400,by decide,by decide⟩ : ℚ) (⟨145539869,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11120_valid endpointValue11121_valid endpointPass11120_4
private theorem n11120_0_0j10 : SpanFeatureComponent (atomOwner ⟨11120,by decide⟩) 138 (⟨959347,1382400,by decide,by decide⟩ : ℚ) (⟨145539869,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11120_valid endpointValue11121_valid endpointPass11120_10
theorem atomReplay11120 : Numerics.SpanFeatureBounds (atomOwner ⟨11120,by decide⟩) (atomSpan ⟨11120,by decide⟩) (atomLeft ⟨11120,by decide⟩) (atomRight ⟨11120,by decide⟩) := by
  have hs : atomSpan ⟨11120,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11120,by decide⟩ = (⟨959347,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11120,by decide⟩ = (⟨145539869,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11120_0_0j0
  · exact n11120_0_0j1
  · exact n11120_0_0j2
  · exact n11120_0_0j3
  · exact n11120_0_0j4
  · exact n11120_0_0j5
  · exact n11120_0_0j6
  · exact n11120_0_0j7
  · exact n11120_0_0j8
  · exact n11120_0_0j9
  · exact n11120_0_0j10
private theorem n11121_0_0j0 : SpanFeatureComponent (atomOwner ⟨11121,by decide⟩) 138 (⟨145539869,209715200,by decide,by decide⟩ : ℚ) (⟨491208391,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11121_0_0v (by simp) n11121_0_0t0
private theorem n11121_0_0j1 : SpanFeatureComponent (atomOwner ⟨11121,by decide⟩) 138 (⟨145539869,209715200,by decide,by decide⟩ : ℚ) (⟨491208391,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11121_0_0v (by simp) n11121_0_0t1
private theorem n11121_0_0j2 : SpanFeatureComponent (atomOwner ⟨11121,by decide⟩) 138 (⟨145539869,209715200,by decide,by decide⟩ : ℚ) (⟨491208391,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11121_0_0v (by simp) n11121_0_0t2
private theorem n11121_0_0j3 : SpanFeatureComponent (atomOwner ⟨11121,by decide⟩) 138 (⟨145539869,209715200,by decide,by decide⟩ : ℚ) (⟨491208391,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11121_0_0v (by simp) n11121_0_0t3
private theorem n11121_0_0j5 : SpanFeatureComponent (atomOwner ⟨11121,by decide⟩) 138 (⟨145539869,209715200,by decide,by decide⟩ : ℚ) (⟨491208391,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11121_0_0v (by simp) n11121_0_0t5
private theorem n11121_0_0j6 : SpanFeatureComponent (atomOwner ⟨11121,by decide⟩) 138 (⟨145539869,209715200,by decide,by decide⟩ : ℚ) (⟨491208391,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11121_0_0v (fun _ => activeSpan138) n11121_0_0t6
private theorem n11121_0_0j7 : SpanFeatureComponent (atomOwner ⟨11121,by decide⟩) 138 (⟨145539869,209715200,by decide,by decide⟩ : ℚ) (⟨491208391,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11121_0_0v (by simp) n11121_0_0t7
private theorem n11121_0_0j8 : SpanFeatureComponent (atomOwner ⟨11121,by decide⟩) 138 (⟨145539869,209715200,by decide,by decide⟩ : ℚ) (⟨491208391,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11121_0_0v (by simp) n11121_0_0t8
private theorem n11121_0_0j9 : SpanFeatureComponent (atomOwner ⟨11121,by decide⟩) 138 (⟨145539869,209715200,by decide,by decide⟩ : ℚ) (⟨491208391,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11121_0_0v (by simp) n11121_0_0t9
private theorem n11121_0_0j4 : SpanFeatureComponent (atomOwner ⟨11121,by decide⟩) 138 (⟨145539869,209715200,by decide,by decide⟩ : ℚ) (⟨491208391,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11121_valid endpointValue11122_valid endpointPass11121_4
private theorem n11121_0_0j10 : SpanFeatureComponent (atomOwner ⟨11121,by decide⟩) 138 (⟨145539869,209715200,by decide,by decide⟩ : ℚ) (⟨491208391,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11121_valid endpointValue11122_valid endpointPass11121_10
theorem atomReplay11121 : Numerics.SpanFeatureBounds (atomOwner ⟨11121,by decide⟩) (atomSpan ⟨11121,by decide⟩) (atomLeft ⟨11121,by decide⟩) (atomRight ⟨11121,by decide⟩) := by
  have hs : atomSpan ⟨11121,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11121,by decide⟩ = (⟨145539869,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11121,by decide⟩ = (⟨491208391,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11121_0_0j0
  · exact n11121_0_0j1
  · exact n11121_0_0j2
  · exact n11121_0_0j3
  · exact n11121_0_0j4
  · exact n11121_0_0j5
  · exact n11121_0_0j6
  · exact n11121_0_0j7
  · exact n11121_0_0j8
  · exact n11121_0_0j9
  · exact n11121_0_0j10
private theorem n11122_0_0j0 : SpanFeatureComponent (atomOwner ⟨11122,by decide⟩) 138 (⟨491208391,707788800,by decide,by decide⟩ : ℚ) (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11122_0_0v (by simp) n11122_0_0t0
private theorem n11122_0_0j1 : SpanFeatureComponent (atomOwner ⟨11122,by decide⟩) 138 (⟨491208391,707788800,by decide,by decide⟩ : ℚ) (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11122_0_0v (by simp) n11122_0_0t1
private theorem n11122_0_0j2 : SpanFeatureComponent (atomOwner ⟨11122,by decide⟩) 138 (⟨491208391,707788800,by decide,by decide⟩ : ℚ) (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11122_0_0v (by simp) n11122_0_0t2
private theorem n11122_0_0j3 : SpanFeatureComponent (atomOwner ⟨11122,by decide⟩) 138 (⟨491208391,707788800,by decide,by decide⟩ : ℚ) (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11122_0_0v (by simp) n11122_0_0t3
private theorem n11122_0_0j5 : SpanFeatureComponent (atomOwner ⟨11122,by decide⟩) 138 (⟨491208391,707788800,by decide,by decide⟩ : ℚ) (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11122_0_0v (by simp) n11122_0_0t5
private theorem n11122_0_0j6 : SpanFeatureComponent (atomOwner ⟨11122,by decide⟩) 138 (⟨491208391,707788800,by decide,by decide⟩ : ℚ) (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11122_0_0v (fun _ => activeSpan138) n11122_0_0t6
private theorem n11122_0_0j7 : SpanFeatureComponent (atomOwner ⟨11122,by decide⟩) 138 (⟨491208391,707788800,by decide,by decide⟩ : ℚ) (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11122_0_0v (by simp) n11122_0_0t7
private theorem n11122_0_0j8 : SpanFeatureComponent (atomOwner ⟨11122,by decide⟩) 138 (⟨491208391,707788800,by decide,by decide⟩ : ℚ) (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11122_0_0v (by simp) n11122_0_0t8
private theorem n11122_0_0j9 : SpanFeatureComponent (atomOwner ⟨11122,by decide⟩) 138 (⟨491208391,707788800,by decide,by decide⟩ : ℚ) (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11122_0_0v (by simp) n11122_0_0t9
private theorem n11122_0_0j4 : SpanFeatureComponent (atomOwner ⟨11122,by decide⟩) 138 (⟨491208391,707788800,by decide,by decide⟩ : ℚ) (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11122_valid endpointValue11123_valid endpointPass11122_4
private theorem n11122_0_0j10 : SpanFeatureComponent (atomOwner ⟨11122,by decide⟩) 138 (⟨491208391,707788800,by decide,by decide⟩ : ℚ) (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11122_valid endpointValue11123_valid endpointPass11122_10
theorem atomReplay11122 : Numerics.SpanFeatureBounds (atomOwner ⟨11122,by decide⟩) (atomSpan ⟨11122,by decide⟩) (atomLeft ⟨11122,by decide⟩) (atomRight ⟨11122,by decide⟩) := by
  have hs : atomSpan ⟨11122,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11122,by decide⟩ = (⟨491208391,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11122,by decide⟩ = (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11122_0_0j0
  · exact n11122_0_0j1
  · exact n11122_0_0j2
  · exact n11122_0_0j3
  · exact n11122_0_0j4
  · exact n11122_0_0j5
  · exact n11122_0_0j6
  · exact n11122_0_0j7
  · exact n11122_0_0j8
  · exact n11122_0_0j9
  · exact n11122_0_0j10
private theorem n11123_0_0j0 : SpanFeatureComponent (atomOwner ⟨11123,by decide⟩) 138 (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) (⟨2274217,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11123_0_0v (by simp) n11123_0_0t0
private theorem n11123_0_0j1 : SpanFeatureComponent (atomOwner ⟨11123,by decide⟩) 138 (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) (⟨2274217,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11123_0_0v (by simp) n11123_0_0t1
private theorem n11123_0_0j2 : SpanFeatureComponent (atomOwner ⟨11123,by decide⟩) 138 (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) (⟨2274217,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11123_0_0v (by simp) n11123_0_0t2
private theorem n11123_0_0j3 : SpanFeatureComponent (atomOwner ⟨11123,by decide⟩) 138 (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) (⟨2274217,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11123_0_0v (by simp) n11123_0_0t3
private theorem n11123_0_0j5 : SpanFeatureComponent (atomOwner ⟨11123,by decide⟩) 138 (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) (⟨2274217,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11123_0_0v (by simp) n11123_0_0t5
private theorem n11123_0_0j6 : SpanFeatureComponent (atomOwner ⟨11123,by decide⟩) 138 (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) (⟨2274217,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11123_0_0v (fun _ => activeSpan138) n11123_0_0t6
private theorem n11123_0_0j7 : SpanFeatureComponent (atomOwner ⟨11123,by decide⟩) 138 (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) (⟨2274217,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11123_0_0v (by simp) n11123_0_0t7
private theorem n11123_0_0j8 : SpanFeatureComponent (atomOwner ⟨11123,by decide⟩) 138 (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) (⟨2274217,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11123_0_0v (by simp) n11123_0_0t8
private theorem n11123_0_0j9 : SpanFeatureComponent (atomOwner ⟨11123,by decide⟩) 138 (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) (⟨2274217,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11123_0_0v (by simp) n11123_0_0t9
private theorem n11123_0_0j4 : SpanFeatureComponent (atomOwner ⟨11123,by decide⟩) 138 (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) (⟨2274217,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11123_valid endpointValue11124_valid endpointPass11123_4
private theorem n11123_0_0j10 : SpanFeatureComponent (atomOwner ⟨11123,by decide⟩) 138 (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) (⟨2274217,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11123_valid endpointValue11124_valid endpointPass11123_10
theorem atomReplay11123 : Numerics.SpanFeatureBounds (atomOwner ⟨11123,by decide⟩) (atomSpan ⟨11123,by decide⟩) (atomLeft ⟨11123,by decide⟩) (atomRight ⟨11123,by decide⟩) := by
  have hs : atomSpan ⟨11123,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11123,by decide⟩ = (⟨3929757301,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11123,by decide⟩ = (⟨2274217,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11123_0_0j0
  · exact n11123_0_0j1
  · exact n11123_0_0j2
  · exact n11123_0_0j3
  · exact n11123_0_0j4
  · exact n11123_0_0j5
  · exact n11123_0_0j6
  · exact n11123_0_0j7
  · exact n11123_0_0j8
  · exact n11123_0_0j9
  · exact n11123_0_0j10
private theorem n11124_0_0j0 : SpanFeatureComponent (atomOwner ⟨11124,by decide⟩) 138 (⟨2274217,3276800,by decide,by decide⟩ : ℚ) (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11124_0_0v (by simp) n11124_0_0t0
private theorem n11124_0_0j1 : SpanFeatureComponent (atomOwner ⟨11124,by decide⟩) 138 (⟨2274217,3276800,by decide,by decide⟩ : ℚ) (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11124_0_0v (by simp) n11124_0_0t1
private theorem n11124_0_0j2 : SpanFeatureComponent (atomOwner ⟨11124,by decide⟩) 138 (⟨2274217,3276800,by decide,by decide⟩ : ℚ) (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11124_0_0v (by simp) n11124_0_0t2
private theorem n11124_0_0j3 : SpanFeatureComponent (atomOwner ⟨11124,by decide⟩) 138 (⟨2274217,3276800,by decide,by decide⟩ : ℚ) (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11124_0_0v (by simp) n11124_0_0t3
private theorem n11124_0_0j5 : SpanFeatureComponent (atomOwner ⟨11124,by decide⟩) 138 (⟨2274217,3276800,by decide,by decide⟩ : ℚ) (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11124_0_0v (by simp) n11124_0_0t5
private theorem n11124_0_0j6 : SpanFeatureComponent (atomOwner ⟨11124,by decide⟩) 138 (⟨2274217,3276800,by decide,by decide⟩ : ℚ) (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11124_0_0v (fun _ => activeSpan138) n11124_0_0t6
private theorem n11124_0_0j7 : SpanFeatureComponent (atomOwner ⟨11124,by decide⟩) 138 (⟨2274217,3276800,by decide,by decide⟩ : ℚ) (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11124_0_0v (by simp) n11124_0_0t7
private theorem n11124_0_0j8 : SpanFeatureComponent (atomOwner ⟨11124,by decide⟩) 138 (⟨2274217,3276800,by decide,by decide⟩ : ℚ) (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11124_0_0v (by simp) n11124_0_0t8
private theorem n11124_0_0j9 : SpanFeatureComponent (atomOwner ⟨11124,by decide⟩) 138 (⟨2274217,3276800,by decide,by decide⟩ : ℚ) (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11124_0_0v (by simp) n11124_0_0t9
private theorem n11124_0_0j4 : SpanFeatureComponent (atomOwner ⟨11124,by decide⟩) 138 (⟨2274217,3276800,by decide,by decide⟩ : ℚ) (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11124_valid endpointValue11125_valid endpointPass11124_4
private theorem n11124_0_0j10 : SpanFeatureComponent (atomOwner ⟨11124,by decide⟩) 138 (⟨2274217,3276800,by decide,by decide⟩ : ℚ) (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11124_valid endpointValue11125_valid endpointPass11124_10
theorem atomReplay11124 : Numerics.SpanFeatureBounds (atomOwner ⟨11124,by decide⟩) (atomSpan ⟨11124,by decide⟩) (atomLeft ⟨11124,by decide⟩) (atomRight ⟨11124,by decide⟩) := by
  have hs : atomSpan ⟨11124,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11124,by decide⟩ = (⟨2274217,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11124,by decide⟩ = (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11124_0_0j0
  · exact n11124_0_0j1
  · exact n11124_0_0j2
  · exact n11124_0_0j3
  · exact n11124_0_0j4
  · exact n11124_0_0j5
  · exact n11124_0_0j6
  · exact n11124_0_0j7
  · exact n11124_0_0j8
  · exact n11124_0_0j9
  · exact n11124_0_0j10
private theorem n11125_0_0j0 : SpanFeatureComponent (atomOwner ⟨11125,by decide⟩) 138 (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) (⟨491253101,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11125_0_0v (by simp) n11125_0_0t0
private theorem n11125_0_0j1 : SpanFeatureComponent (atomOwner ⟨11125,by decide⟩) 138 (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) (⟨491253101,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11125_0_0v (by simp) n11125_0_0t1
private theorem n11125_0_0j2 : SpanFeatureComponent (atomOwner ⟨11125,by decide⟩) 138 (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) (⟨491253101,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11125_0_0v (by simp) n11125_0_0t2
private theorem n11125_0_0j3 : SpanFeatureComponent (atomOwner ⟨11125,by decide⟩) 138 (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) (⟨491253101,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11125_0_0v (by simp) n11125_0_0t3
private theorem n11125_0_0j5 : SpanFeatureComponent (atomOwner ⟨11125,by decide⟩) 138 (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) (⟨491253101,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11125_0_0v (by simp) n11125_0_0t5
private theorem n11125_0_0j6 : SpanFeatureComponent (atomOwner ⟨11125,by decide⟩) 138 (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) (⟨491253101,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11125_0_0v (fun _ => activeSpan138) n11125_0_0t6
private theorem n11125_0_0j7 : SpanFeatureComponent (atomOwner ⟨11125,by decide⟩) 138 (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) (⟨491253101,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11125_0_0v (by simp) n11125_0_0t7
private theorem n11125_0_0j8 : SpanFeatureComponent (atomOwner ⟨11125,by decide⟩) 138 (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) (⟨491253101,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11125_0_0v (by simp) n11125_0_0t8
private theorem n11125_0_0j9 : SpanFeatureComponent (atomOwner ⟨11125,by decide⟩) 138 (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) (⟨491253101,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11125_0_0v (by simp) n11125_0_0t9
private theorem n11125_0_0j4 : SpanFeatureComponent (atomOwner ⟨11125,by decide⟩) 138 (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) (⟨491253101,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11125_valid endpointValue11126_valid endpointPass11125_4
private theorem n11125_0_0j10 : SpanFeatureComponent (atomOwner ⟨11125,by decide⟩) 138 (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) (⟨491253101,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11125_valid endpointValue11126_valid endpointPass11125_10
theorem atomReplay11125 : Numerics.SpanFeatureBounds (atomOwner ⟨11125,by decide⟩) (atomSpan ⟨11125,by decide⟩) (atomLeft ⟨11125,by decide⟩) (atomRight ⟨11125,by decide⟩) := by
  have hs : atomSpan ⟨11125,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11125,by decide⟩ = (⟨3929936147,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11125,by decide⟩ = (⟨491253101,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11125_0_0j0
  · exact n11125_0_0j1
  · exact n11125_0_0j2
  · exact n11125_0_0j3
  · exact n11125_0_0j4
  · exact n11125_0_0j5
  · exact n11125_0_0j6
  · exact n11125_0_0j7
  · exact n11125_0_0j8
  · exact n11125_0_0j9
  · exact n11125_0_0j10
private theorem n11126_0_0j0 : SpanFeatureComponent (atomOwner ⟨11126,by decide⟩) 138 (⟨491253101,707788800,by decide,by decide⟩ : ℚ) (⟨145559739,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11126_0_0v (by simp) n11126_0_0t0
private theorem n11126_0_0j1 : SpanFeatureComponent (atomOwner ⟨11126,by decide⟩) 138 (⟨491253101,707788800,by decide,by decide⟩ : ℚ) (⟨145559739,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11126_0_0v (by simp) n11126_0_0t1
private theorem n11126_0_0j2 : SpanFeatureComponent (atomOwner ⟨11126,by decide⟩) 138 (⟨491253101,707788800,by decide,by decide⟩ : ℚ) (⟨145559739,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11126_0_0v (by simp) n11126_0_0t2
private theorem n11126_0_0j3 : SpanFeatureComponent (atomOwner ⟨11126,by decide⟩) 138 (⟨491253101,707788800,by decide,by decide⟩ : ℚ) (⟨145559739,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11126_0_0v (by simp) n11126_0_0t3
private theorem n11126_0_0j5 : SpanFeatureComponent (atomOwner ⟨11126,by decide⟩) 138 (⟨491253101,707788800,by decide,by decide⟩ : ℚ) (⟨145559739,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11126_0_0v (by simp) n11126_0_0t5
private theorem n11126_0_0j6 : SpanFeatureComponent (atomOwner ⟨11126,by decide⟩) 138 (⟨491253101,707788800,by decide,by decide⟩ : ℚ) (⟨145559739,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11126_0_0v (fun _ => activeSpan138) n11126_0_0t6
private theorem n11126_0_0j7 : SpanFeatureComponent (atomOwner ⟨11126,by decide⟩) 138 (⟨491253101,707788800,by decide,by decide⟩ : ℚ) (⟨145559739,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11126_0_0v (by simp) n11126_0_0t7
private theorem n11126_0_0j8 : SpanFeatureComponent (atomOwner ⟨11126,by decide⟩) 138 (⟨491253101,707788800,by decide,by decide⟩ : ℚ) (⟨145559739,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11126_0_0v (by simp) n11126_0_0t8
private theorem n11126_0_0j9 : SpanFeatureComponent (atomOwner ⟨11126,by decide⟩) 138 (⟨491253101,707788800,by decide,by decide⟩ : ℚ) (⟨145559739,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11126_0_0v (by simp) n11126_0_0t9
private theorem n11126_0_0j4 : SpanFeatureComponent (atomOwner ⟨11126,by decide⟩) 138 (⟨491253101,707788800,by decide,by decide⟩ : ℚ) (⟨145559739,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11126_valid endpointValue11127_valid endpointPass11126_4
private theorem n11126_0_0j10 : SpanFeatureComponent (atomOwner ⟨11126,by decide⟩) 138 (⟨491253101,707788800,by decide,by decide⟩ : ℚ) (⟨145559739,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11126_valid endpointValue11127_valid endpointPass11126_10
theorem atomReplay11126 : Numerics.SpanFeatureBounds (atomOwner ⟨11126,by decide⟩) (atomSpan ⟨11126,by decide⟩) (atomLeft ⟨11126,by decide⟩) (atomRight ⟨11126,by decide⟩) := by
  have hs : atomSpan ⟨11126,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11126,by decide⟩ = (⟨491253101,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11126,by decide⟩ = (⟨145559739,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11126_0_0j0
  · exact n11126_0_0j1
  · exact n11126_0_0j2
  · exact n11126_0_0j3
  · exact n11126_0_0j4
  · exact n11126_0_0j5
  · exact n11126_0_0j6
  · exact n11126_0_0j7
  · exact n11126_0_0j8
  · exact n11126_0_0j9
  · exact n11126_0_0j10
private theorem n11127_0_0j0 : SpanFeatureComponent (atomOwner ⟨11127,by decide⟩) 138 (⟨145559739,209715200,by decide,by decide⟩ : ℚ) (⟨7676173,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11127_0_0v (by simp) n11127_0_0t0
private theorem n11127_0_0j1 : SpanFeatureComponent (atomOwner ⟨11127,by decide⟩) 138 (⟨145559739,209715200,by decide,by decide⟩ : ℚ) (⟨7676173,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11127_0_0v (by simp) n11127_0_0t1
private theorem n11127_0_0j2 : SpanFeatureComponent (atomOwner ⟨11127,by decide⟩) 138 (⟨145559739,209715200,by decide,by decide⟩ : ℚ) (⟨7676173,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11127_0_0v (by simp) n11127_0_0t2
private theorem n11127_0_0j3 : SpanFeatureComponent (atomOwner ⟨11127,by decide⟩) 138 (⟨145559739,209715200,by decide,by decide⟩ : ℚ) (⟨7676173,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11127_0_0v (by simp) n11127_0_0t3
private theorem n11127_0_0j5 : SpanFeatureComponent (atomOwner ⟨11127,by decide⟩) 138 (⟨145559739,209715200,by decide,by decide⟩ : ℚ) (⟨7676173,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11127_0_0v (by simp) n11127_0_0t5
private theorem n11127_0_0j6 : SpanFeatureComponent (atomOwner ⟨11127,by decide⟩) 138 (⟨145559739,209715200,by decide,by decide⟩ : ℚ) (⟨7676173,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11127_0_0v (fun _ => activeSpan138) n11127_0_0t6
private theorem n11127_0_0j7 : SpanFeatureComponent (atomOwner ⟨11127,by decide⟩) 138 (⟨145559739,209715200,by decide,by decide⟩ : ℚ) (⟨7676173,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11127_0_0v (by simp) n11127_0_0t7
private theorem n11127_0_0j8 : SpanFeatureComponent (atomOwner ⟨11127,by decide⟩) 138 (⟨145559739,209715200,by decide,by decide⟩ : ℚ) (⟨7676173,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11127_0_0v (by simp) n11127_0_0t8
private theorem n11127_0_0j9 : SpanFeatureComponent (atomOwner ⟨11127,by decide⟩) 138 (⟨145559739,209715200,by decide,by decide⟩ : ℚ) (⟨7676173,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11127_0_0v (by simp) n11127_0_0t9
private theorem n11127_0_0j4 : SpanFeatureComponent (atomOwner ⟨11127,by decide⟩) 138 (⟨145559739,209715200,by decide,by decide⟩ : ℚ) (⟨7676173,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11127_valid endpointValue11128_valid endpointPass11127_4
private theorem n11127_0_0j10 : SpanFeatureComponent (atomOwner ⟨11127,by decide⟩) 138 (⟨145559739,209715200,by decide,by decide⟩ : ℚ) (⟨7676173,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11127_valid endpointValue11128_valid endpointPass11127_10
theorem atomReplay11127 : Numerics.SpanFeatureBounds (atomOwner ⟨11127,by decide⟩) (atomSpan ⟨11127,by decide⟩) (atomLeft ⟨11127,by decide⟩) (atomRight ⟨11127,by decide⟩) := by
  have hs : atomSpan ⟨11127,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11127,by decide⟩ = (⟨145559739,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11127,by decide⟩ = (⟨7676173,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11127_0_0j0
  · exact n11127_0_0j1
  · exact n11127_0_0j2
  · exact n11127_0_0j3
  · exact n11127_0_0j4
  · exact n11127_0_0j5
  · exact n11127_0_0j6
  · exact n11127_0_0j7
  · exact n11127_0_0j8
  · exact n11127_0_0j9
  · exact n11127_0_0j10
private theorem n11128_0_0j0 : SpanFeatureComponent (atomOwner ⟨11128,by decide⟩) 138 (⟨7676173,11059200,by decide,by decide⟩ : ℚ) (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11128_0_0v (by simp) n11128_0_0t0
private theorem n11128_0_0j1 : SpanFeatureComponent (atomOwner ⟨11128,by decide⟩) 138 (⟨7676173,11059200,by decide,by decide⟩ : ℚ) (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11128_0_0v (by simp) n11128_0_0t1
private theorem n11128_0_0j2 : SpanFeatureComponent (atomOwner ⟨11128,by decide⟩) 138 (⟨7676173,11059200,by decide,by decide⟩ : ℚ) (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11128_0_0v (by simp) n11128_0_0t2
private theorem n11128_0_0j3 : SpanFeatureComponent (atomOwner ⟨11128,by decide⟩) 138 (⟨7676173,11059200,by decide,by decide⟩ : ℚ) (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11128_0_0v (by simp) n11128_0_0t3
private theorem n11128_0_0j5 : SpanFeatureComponent (atomOwner ⟨11128,by decide⟩) 138 (⟨7676173,11059200,by decide,by decide⟩ : ℚ) (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11128_0_0v (by simp) n11128_0_0t5
private theorem n11128_0_0j6 : SpanFeatureComponent (atomOwner ⟨11128,by decide⟩) 138 (⟨7676173,11059200,by decide,by decide⟩ : ℚ) (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11128_0_0v (fun _ => activeSpan138) n11128_0_0t6
private theorem n11128_0_0j7 : SpanFeatureComponent (atomOwner ⟨11128,by decide⟩) 138 (⟨7676173,11059200,by decide,by decide⟩ : ℚ) (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11128_0_0v (by simp) n11128_0_0t7
private theorem n11128_0_0j8 : SpanFeatureComponent (atomOwner ⟨11128,by decide⟩) 138 (⟨7676173,11059200,by decide,by decide⟩ : ℚ) (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11128_0_0v (by simp) n11128_0_0t8
private theorem n11128_0_0j9 : SpanFeatureComponent (atomOwner ⟨11128,by decide⟩) 138 (⟨7676173,11059200,by decide,by decide⟩ : ℚ) (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11128_0_0v (by simp) n11128_0_0t9
private theorem n11128_0_0j4 : SpanFeatureComponent (atomOwner ⟨11128,by decide⟩) 138 (⟨7676173,11059200,by decide,by decide⟩ : ℚ) (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11128_valid endpointValue11129_valid endpointPass11128_4
private theorem n11128_0_0j10 : SpanFeatureComponent (atomOwner ⟨11128,by decide⟩) 138 (⟨7676173,11059200,by decide,by decide⟩ : ℚ) (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11128_valid endpointValue11129_valid endpointPass11128_10
theorem atomReplay11128 : Numerics.SpanFeatureBounds (atomOwner ⟨11128,by decide⟩) (atomSpan ⟨11128,by decide⟩) (atomLeft ⟨11128,by decide⟩) (atomRight ⟨11128,by decide⟩) := by
  have hs : atomSpan ⟨11128,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11128,by decide⟩ = (⟨7676173,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11128,by decide⟩ = (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11128_0_0j0
  · exact n11128_0_0j1
  · exact n11128_0_0j2
  · exact n11128_0_0j3
  · exact n11128_0_0j4
  · exact n11128_0_0j5
  · exact n11128_0_0j6
  · exact n11128_0_0j7
  · exact n11128_0_0j8
  · exact n11128_0_0j9
  · exact n11128_0_0j10
private theorem n11129_0_0j0 : SpanFeatureComponent (atomOwner ⟨11129,by decide⟩) 138 (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) (⟨18196177,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11129_0_0v (by simp) n11129_0_0t0
private theorem n11129_0_0j1 : SpanFeatureComponent (atomOwner ⟨11129,by decide⟩) 138 (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) (⟨18196177,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11129_0_0v (by simp) n11129_0_0t1
private theorem n11129_0_0j2 : SpanFeatureComponent (atomOwner ⟨11129,by decide⟩) 138 (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) (⟨18196177,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11129_0_0v (by simp) n11129_0_0t2
private theorem n11129_0_0j3 : SpanFeatureComponent (atomOwner ⟨11129,by decide⟩) 138 (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) (⟨18196177,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11129_0_0v (by simp) n11129_0_0t3
private theorem n11129_0_0j5 : SpanFeatureComponent (atomOwner ⟨11129,by decide⟩) 138 (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) (⟨18196177,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11129_0_0v (by simp) n11129_0_0t5
private theorem n11129_0_0j6 : SpanFeatureComponent (atomOwner ⟨11129,by decide⟩) 138 (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) (⟨18196177,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11129_0_0v (fun _ => activeSpan138) n11129_0_0t6
private theorem n11129_0_0j7 : SpanFeatureComponent (atomOwner ⟨11129,by decide⟩) 138 (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) (⟨18196177,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11129_0_0v (by simp) n11129_0_0t7
private theorem n11129_0_0j8 : SpanFeatureComponent (atomOwner ⟨11129,by decide⟩) 138 (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) (⟨18196177,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11129_0_0v (by simp) n11129_0_0t8
private theorem n11129_0_0j9 : SpanFeatureComponent (atomOwner ⟨11129,by decide⟩) 138 (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) (⟨18196177,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11129_0_0v (by simp) n11129_0_0t9
private theorem n11129_0_0j4 : SpanFeatureComponent (atomOwner ⟨11129,by decide⟩) 138 (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) (⟨18196177,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11129_valid endpointValue11130_valid endpointPass11129_4
private theorem n11129_0_0j10 : SpanFeatureComponent (atomOwner ⟨11129,by decide⟩) 138 (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) (⟨18196177,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11129_valid endpointValue11130_valid endpointPass11129_10
theorem atomReplay11129 : Numerics.SpanFeatureBounds (atomOwner ⟨11129,by decide⟩) (atomSpan ⟨11129,by decide⟩) (atomLeft ⟨11129,by decide⟩) (atomRight ⟨11129,by decide⟩) := by
  have hs : atomSpan ⟨11129,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11129,by decide⟩ = (⟨3930287671,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11129,by decide⟩ = (⟨18196177,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11129_0_0j0
  · exact n11129_0_0j1
  · exact n11129_0_0j2
  · exact n11129_0_0j3
  · exact n11129_0_0j4
  · exact n11129_0_0j5
  · exact n11129_0_0j6
  · exact n11129_0_0j7
  · exact n11129_0_0j8
  · exact n11129_0_0j9
  · exact n11129_0_0j10
private theorem n11130_0_0j0 : SpanFeatureComponent (atomOwner ⟨11130,by decide⟩) 138 (⟨18196177,26214400,by decide,by decide⟩ : ℚ) (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11130_0_0v (by simp) n11130_0_0t0
private theorem n11130_0_0j1 : SpanFeatureComponent (atomOwner ⟨11130,by decide⟩) 138 (⟨18196177,26214400,by decide,by decide⟩ : ℚ) (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11130_0_0v (by simp) n11130_0_0t1
private theorem n11130_0_0j2 : SpanFeatureComponent (atomOwner ⟨11130,by decide⟩) 138 (⟨18196177,26214400,by decide,by decide⟩ : ℚ) (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11130_0_0v (by simp) n11130_0_0t2
private theorem n11130_0_0j3 : SpanFeatureComponent (atomOwner ⟨11130,by decide⟩) 138 (⟨18196177,26214400,by decide,by decide⟩ : ℚ) (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11130_0_0v (by simp) n11130_0_0t3
private theorem n11130_0_0j5 : SpanFeatureComponent (atomOwner ⟨11130,by decide⟩) 138 (⟨18196177,26214400,by decide,by decide⟩ : ℚ) (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11130_0_0v (by simp) n11130_0_0t5
private theorem n11130_0_0j6 : SpanFeatureComponent (atomOwner ⟨11130,by decide⟩) 138 (⟨18196177,26214400,by decide,by decide⟩ : ℚ) (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11130_0_0v (fun _ => activeSpan138) n11130_0_0t6
private theorem n11130_0_0j7 : SpanFeatureComponent (atomOwner ⟨11130,by decide⟩) 138 (⟨18196177,26214400,by decide,by decide⟩ : ℚ) (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11130_0_0v (by simp) n11130_0_0t7
private theorem n11130_0_0j8 : SpanFeatureComponent (atomOwner ⟨11130,by decide⟩) 138 (⟨18196177,26214400,by decide,by decide⟩ : ℚ) (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11130_0_0v (by simp) n11130_0_0t8
private theorem n11130_0_0j9 : SpanFeatureComponent (atomOwner ⟨11130,by decide⟩) 138 (⟨18196177,26214400,by decide,by decide⟩ : ℚ) (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11130_0_0v (by simp) n11130_0_0t9
private theorem n11130_0_0j4 : SpanFeatureComponent (atomOwner ⟨11130,by decide⟩) 138 (⟨18196177,26214400,by decide,by decide⟩ : ℚ) (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11130_valid endpointValue11131_valid endpointPass11130_4
private theorem n11130_0_0j10 : SpanFeatureComponent (atomOwner ⟨11130,by decide⟩) 138 (⟨18196177,26214400,by decide,by decide⟩ : ℚ) (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11130_valid endpointValue11131_valid endpointPass11130_10
theorem atomReplay11130 : Numerics.SpanFeatureBounds (atomOwner ⟨11130,by decide⟩) (atomSpan ⟨11130,by decide⟩) (atomLeft ⟨11130,by decide⟩) (atomRight ⟨11130,by decide⟩) := by
  have hs : atomSpan ⟨11130,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11130,by decide⟩ = (⟨18196177,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11130,by decide⟩ = (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11130_0_0j0
  · exact n11130_0_0j1
  · exact n11130_0_0j2
  · exact n11130_0_0j3
  · exact n11130_0_0j4
  · exact n11130_0_0j5
  · exact n11130_0_0j6
  · exact n11130_0_0j7
  · exact n11130_0_0j8
  · exact n11130_0_0j9
  · exact n11130_0_0j10
private theorem n11131_0_0j0 : SpanFeatureComponent (atomOwner ⟨11131,by decide⟩) 138 (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) (⟨61414777,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11131_0_0v (by simp) n11131_0_0t0
private theorem n11131_0_0j1 : SpanFeatureComponent (atomOwner ⟨11131,by decide⟩) 138 (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) (⟨61414777,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11131_0_0v (by simp) n11131_0_0t1
private theorem n11131_0_0j2 : SpanFeatureComponent (atomOwner ⟨11131,by decide⟩) 138 (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) (⟨61414777,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11131_0_0v (by simp) n11131_0_0t2
private theorem n11131_0_0j3 : SpanFeatureComponent (atomOwner ⟨11131,by decide⟩) 138 (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) (⟨61414777,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11131_0_0v (by simp) n11131_0_0t3
private theorem n11131_0_0j5 : SpanFeatureComponent (atomOwner ⟨11131,by decide⟩) 138 (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) (⟨61414777,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11131_0_0v (by simp) n11131_0_0t5
private theorem n11131_0_0j6 : SpanFeatureComponent (atomOwner ⟨11131,by decide⟩) 138 (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) (⟨61414777,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11131_0_0v (fun _ => activeSpan138) n11131_0_0t6
private theorem n11131_0_0j7 : SpanFeatureComponent (atomOwner ⟨11131,by decide⟩) 138 (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) (⟨61414777,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11131_0_0v (by simp) n11131_0_0t7
private theorem n11131_0_0j8 : SpanFeatureComponent (atomOwner ⟨11131,by decide⟩) 138 (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) (⟨61414777,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11131_0_0v (by simp) n11131_0_0t8
private theorem n11131_0_0j9 : SpanFeatureComponent (atomOwner ⟨11131,by decide⟩) 138 (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) (⟨61414777,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11131_0_0v (by simp) n11131_0_0t9
private theorem n11131_0_0j4 : SpanFeatureComponent (atomOwner ⟨11131,by decide⟩) 138 (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) (⟨61414777,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11131_valid endpointValue11132_valid endpointPass11131_4
private theorem n11131_0_0j10 : SpanFeatureComponent (atomOwner ⟨11131,by decide⟩) 138 (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) (⟨61414777,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11131_valid endpointValue11132_valid endpointPass11131_10
theorem atomReplay11131 : Numerics.SpanFeatureBounds (atomOwner ⟨11131,by decide⟩) (atomSpan ⟨11131,by decide⟩) (atomLeft ⟨11131,by decide⟩) (atomRight ⟨11131,by decide⟩) := by
  have hs : atomSpan ⟨11131,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11131,by decide⟩ = (⟨3930460253,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11131,by decide⟩ = (⟨61414777,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11131_0_0j0
  · exact n11131_0_0j1
  · exact n11131_0_0j2
  · exact n11131_0_0j3
  · exact n11131_0_0j4
  · exact n11131_0_0j5
  · exact n11131_0_0j6
  · exact n11131_0_0j7
  · exact n11131_0_0j8
  · exact n11131_0_0j9
  · exact n11131_0_0j10
private theorem n11132_0_0j0 : SpanFeatureComponent (atomOwner ⟨11132,by decide⟩) 138 (⟨61414777,88473600,by decide,by decide⟩ : ℚ) (⟨145578913,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11132_0_0v (by simp) n11132_0_0t0
private theorem n11132_0_0j1 : SpanFeatureComponent (atomOwner ⟨11132,by decide⟩) 138 (⟨61414777,88473600,by decide,by decide⟩ : ℚ) (⟨145578913,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11132_0_0v (by simp) n11132_0_0t1
private theorem n11132_0_0j2 : SpanFeatureComponent (atomOwner ⟨11132,by decide⟩) 138 (⟨61414777,88473600,by decide,by decide⟩ : ℚ) (⟨145578913,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11132_0_0v (by simp) n11132_0_0t2
private theorem n11132_0_0j3 : SpanFeatureComponent (atomOwner ⟨11132,by decide⟩) 138 (⟨61414777,88473600,by decide,by decide⟩ : ℚ) (⟨145578913,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11132_0_0v (by simp) n11132_0_0t3
private theorem n11132_0_0j5 : SpanFeatureComponent (atomOwner ⟨11132,by decide⟩) 138 (⟨61414777,88473600,by decide,by decide⟩ : ℚ) (⟨145578913,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11132_0_0v (by simp) n11132_0_0t5
private theorem n11132_0_0j6 : SpanFeatureComponent (atomOwner ⟨11132,by decide⟩) 138 (⟨61414777,88473600,by decide,by decide⟩ : ℚ) (⟨145578913,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11132_0_0v (fun _ => activeSpan138) n11132_0_0t6
private theorem n11132_0_0j7 : SpanFeatureComponent (atomOwner ⟨11132,by decide⟩) 138 (⟨61414777,88473600,by decide,by decide⟩ : ℚ) (⟨145578913,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11132_0_0v (by simp) n11132_0_0t7
private theorem n11132_0_0j8 : SpanFeatureComponent (atomOwner ⟨11132,by decide⟩) 138 (⟨61414777,88473600,by decide,by decide⟩ : ℚ) (⟨145578913,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11132_0_0v (by simp) n11132_0_0t8
private theorem n11132_0_0j9 : SpanFeatureComponent (atomOwner ⟨11132,by decide⟩) 138 (⟨61414777,88473600,by decide,by decide⟩ : ℚ) (⟨145578913,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11132_0_0v (by simp) n11132_0_0t9
private theorem n11132_0_0j4 : SpanFeatureComponent (atomOwner ⟨11132,by decide⟩) 138 (⟨61414777,88473600,by decide,by decide⟩ : ℚ) (⟨145578913,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11132_valid endpointValue11133_valid endpointPass11132_4
private theorem n11132_0_0j10 : SpanFeatureComponent (atomOwner ⟨11132,by decide⟩) 138 (⟨61414777,88473600,by decide,by decide⟩ : ℚ) (⟨145578913,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11132_valid endpointValue11133_valid endpointPass11132_10
theorem atomReplay11132 : Numerics.SpanFeatureBounds (atomOwner ⟨11132,by decide⟩) (atomSpan ⟨11132,by decide⟩) (atomLeft ⟨11132,by decide⟩) (atomRight ⟨11132,by decide⟩) := by
  have hs : atomSpan ⟨11132,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11132,by decide⟩ = (⟨61414777,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11132,by decide⟩ = (⟨145578913,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11132_0_0j0
  · exact n11132_0_0j1
  · exact n11132_0_0j2
  · exact n11132_0_0j3
  · exact n11132_0_0j4
  · exact n11132_0_0j5
  · exact n11132_0_0j6
  · exact n11132_0_0j7
  · exact n11132_0_0j8
  · exact n11132_0_0j9
  · exact n11132_0_0j10
private theorem n11133_0_0j0 : SpanFeatureComponent (atomOwner ⟨11133,by decide⟩) 138 (⟨145578913,209715200,by decide,by decide⟩ : ℚ) (⟨491339377,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11133_0_0v (by simp) n11133_0_0t0
private theorem n11133_0_0j1 : SpanFeatureComponent (atomOwner ⟨11133,by decide⟩) 138 (⟨145578913,209715200,by decide,by decide⟩ : ℚ) (⟨491339377,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11133_0_0v (by simp) n11133_0_0t1
private theorem n11133_0_0j2 : SpanFeatureComponent (atomOwner ⟨11133,by decide⟩) 138 (⟨145578913,209715200,by decide,by decide⟩ : ℚ) (⟨491339377,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11133_0_0v (by simp) n11133_0_0t2
private theorem n11133_0_0j3 : SpanFeatureComponent (atomOwner ⟨11133,by decide⟩) 138 (⟨145578913,209715200,by decide,by decide⟩ : ℚ) (⟨491339377,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11133_0_0v (by simp) n11133_0_0t3
private theorem n11133_0_0j5 : SpanFeatureComponent (atomOwner ⟨11133,by decide⟩) 138 (⟨145578913,209715200,by decide,by decide⟩ : ℚ) (⟨491339377,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11133_0_0v (by simp) n11133_0_0t5
private theorem n11133_0_0j6 : SpanFeatureComponent (atomOwner ⟨11133,by decide⟩) 138 (⟨145578913,209715200,by decide,by decide⟩ : ℚ) (⟨491339377,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11133_0_0v (fun _ => activeSpan138) n11133_0_0t6
private theorem n11133_0_0j7 : SpanFeatureComponent (atomOwner ⟨11133,by decide⟩) 138 (⟨145578913,209715200,by decide,by decide⟩ : ℚ) (⟨491339377,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11133_0_0v (by simp) n11133_0_0t7
private theorem n11133_0_0j8 : SpanFeatureComponent (atomOwner ⟨11133,by decide⟩) 138 (⟨145578913,209715200,by decide,by decide⟩ : ℚ) (⟨491339377,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11133_0_0v (by simp) n11133_0_0t8
private theorem n11133_0_0j9 : SpanFeatureComponent (atomOwner ⟨11133,by decide⟩) 138 (⟨145578913,209715200,by decide,by decide⟩ : ℚ) (⟨491339377,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11133_0_0v (by simp) n11133_0_0t9
private theorem n11133_0_0j4 : SpanFeatureComponent (atomOwner ⟨11133,by decide⟩) 138 (⟨145578913,209715200,by decide,by decide⟩ : ℚ) (⟨491339377,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11133_valid endpointValue11134_valid endpointPass11133_4
private theorem n11133_0_0j10 : SpanFeatureComponent (atomOwner ⟨11133,by decide⟩) 138 (⟨145578913,209715200,by decide,by decide⟩ : ℚ) (⟨491339377,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11133_valid endpointValue11134_valid endpointPass11133_10
theorem atomReplay11133 : Numerics.SpanFeatureBounds (atomOwner ⟨11133,by decide⟩) (atomSpan ⟨11133,by decide⟩) (atomLeft ⟨11133,by decide⟩) (atomRight ⟨11133,by decide⟩) := by
  have hs : atomSpan ⟨11133,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11133,by decide⟩ = (⟨145578913,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11133,by decide⟩ = (⟨491339377,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11133_0_0j0
  · exact n11133_0_0j1
  · exact n11133_0_0j2
  · exact n11133_0_0j3
  · exact n11133_0_0j4
  · exact n11133_0_0j5
  · exact n11133_0_0j6
  · exact n11133_0_0j7
  · exact n11133_0_0j8
  · exact n11133_0_0j9
  · exact n11133_0_0j10
private theorem n11134_0_0j0 : SpanFeatureComponent (atomOwner ⟨11134,by decide⟩) 138 (⟨491339377,707788800,by decide,by decide⟩ : ℚ) (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11134_0_0v (by simp) n11134_0_0t0
private theorem n11134_0_0j1 : SpanFeatureComponent (atomOwner ⟨11134,by decide⟩) 138 (⟨491339377,707788800,by decide,by decide⟩ : ℚ) (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11134_0_0v (by simp) n11134_0_0t1
private theorem n11134_0_0j2 : SpanFeatureComponent (atomOwner ⟨11134,by decide⟩) 138 (⟨491339377,707788800,by decide,by decide⟩ : ℚ) (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11134_0_0v (by simp) n11134_0_0t2
private theorem n11134_0_0j3 : SpanFeatureComponent (atomOwner ⟨11134,by decide⟩) 138 (⟨491339377,707788800,by decide,by decide⟩ : ℚ) (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11134_0_0v (by simp) n11134_0_0t3
private theorem n11134_0_0j5 : SpanFeatureComponent (atomOwner ⟨11134,by decide⟩) 138 (⟨491339377,707788800,by decide,by decide⟩ : ℚ) (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11134_0_0v (by simp) n11134_0_0t5
private theorem n11134_0_0j6 : SpanFeatureComponent (atomOwner ⟨11134,by decide⟩) 138 (⟨491339377,707788800,by decide,by decide⟩ : ℚ) (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11134_0_0v (fun _ => activeSpan138) n11134_0_0t6
private theorem n11134_0_0j7 : SpanFeatureComponent (atomOwner ⟨11134,by decide⟩) 138 (⟨491339377,707788800,by decide,by decide⟩ : ℚ) (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11134_0_0v (by simp) n11134_0_0t7
private theorem n11134_0_0j8 : SpanFeatureComponent (atomOwner ⟨11134,by decide⟩) 138 (⟨491339377,707788800,by decide,by decide⟩ : ℚ) (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11134_0_0v (by simp) n11134_0_0t8
private theorem n11134_0_0j9 : SpanFeatureComponent (atomOwner ⟨11134,by decide⟩) 138 (⟨491339377,707788800,by decide,by decide⟩ : ℚ) (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11134_0_0v (by simp) n11134_0_0t9
private theorem n11134_0_0j4 : SpanFeatureComponent (atomOwner ⟨11134,by decide⟩) 138 (⟨491339377,707788800,by decide,by decide⟩ : ℚ) (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11134_valid endpointValue11135_valid endpointPass11134_4
private theorem n11134_0_0j10 : SpanFeatureComponent (atomOwner ⟨11134,by decide⟩) 138 (⟨491339377,707788800,by decide,by decide⟩ : ℚ) (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11134_valid endpointValue11135_valid endpointPass11134_10
theorem atomReplay11134 : Numerics.SpanFeatureBounds (atomOwner ⟨11134,by decide⟩) (atomSpan ⟨11134,by decide⟩) (atomLeft ⟨11134,by decide⟩) (atomRight ⟨11134,by decide⟩) := by
  have hs : atomSpan ⟨11134,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11134,by decide⟩ = (⟨491339377,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11134,by decide⟩ = (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11134_0_0j0
  · exact n11134_0_0j1
  · exact n11134_0_0j2
  · exact n11134_0_0j3
  · exact n11134_0_0j4
  · exact n11134_0_0j5
  · exact n11134_0_0j6
  · exact n11134_0_0j7
  · exact n11134_0_0j8
  · exact n11134_0_0j9
  · exact n11134_0_0j10
private theorem n11135_0_0j0 : SpanFeatureComponent (atomOwner ⟨11135,by decide⟩) 138 (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) (⟨4443,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11135_0_0v (by simp) n11135_0_0t0
private theorem n11135_0_0j1 : SpanFeatureComponent (atomOwner ⟨11135,by decide⟩) 138 (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) (⟨4443,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11135_0_0v (by simp) n11135_0_0t1
private theorem n11135_0_0j2 : SpanFeatureComponent (atomOwner ⟨11135,by decide⟩) 138 (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) (⟨4443,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11135_0_0v (by simp) n11135_0_0t2
private theorem n11135_0_0j3 : SpanFeatureComponent (atomOwner ⟨11135,by decide⟩) 138 (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) (⟨4443,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11135_0_0v (by simp) n11135_0_0t3
private theorem n11135_0_0j5 : SpanFeatureComponent (atomOwner ⟨11135,by decide⟩) 138 (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) (⟨4443,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11135_0_0v (by simp) n11135_0_0t5
private theorem n11135_0_0j6 : SpanFeatureComponent (atomOwner ⟨11135,by decide⟩) 138 (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) (⟨4443,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11135_0_0v (fun _ => activeSpan138) n11135_0_0t6
private theorem n11135_0_0j7 : SpanFeatureComponent (atomOwner ⟨11135,by decide⟩) 138 (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) (⟨4443,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11135_0_0v (by simp) n11135_0_0t7
private theorem n11135_0_0j8 : SpanFeatureComponent (atomOwner ⟨11135,by decide⟩) 138 (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) (⟨4443,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11135_0_0v (by simp) n11135_0_0t8
private theorem n11135_0_0j9 : SpanFeatureComponent (atomOwner ⟨11135,by decide⟩) 138 (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) (⟨4443,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11135_0_0v (by simp) n11135_0_0t9
private theorem n11135_0_0j4 : SpanFeatureComponent (atomOwner ⟨11135,by decide⟩) 138 (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) (⟨4443,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11135_valid endpointValue11136_valid endpointPass11135_4
private theorem n11135_0_0j10 : SpanFeatureComponent (atomOwner ⟨11135,by decide⟩) 138 (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) (⟨4443,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11135_valid endpointValue11136_valid endpointPass11135_10
theorem atomReplay11135 : Numerics.SpanFeatureBounds (atomOwner ⟨11135,by decide⟩) (atomSpan ⟨11135,by decide⟩) (atomLeft ⟨11135,by decide⟩) (atomRight ⟨11135,by decide⟩) := by
  have hs : atomSpan ⟨11135,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11135,by decide⟩ = (⟨3930798817,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11135,by decide⟩ = (⟨4443,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11135_0_0j0
  · exact n11135_0_0j1
  · exact n11135_0_0j2
  · exact n11135_0_0j3
  · exact n11135_0_0j4
  · exact n11135_0_0j5
  · exact n11135_0_0j6
  · exact n11135_0_0j7
  · exact n11135_0_0j8
  · exact n11135_0_0j9
  · exact n11135_0_0j10

theorem replayPart347 : CoversIndices AtomReplayed 11104 11136 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11104 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11104
  · intro h
    exact atomReplay11105
  · intro h
    exact atomReplay11106
  · intro h
    exact atomReplay11107
  · intro h
    exact atomReplay11108
  · intro h
    exact atomReplay11109
  · intro h
    exact atomReplay11110
  · intro h
    exact atomReplay11111
  · intro h
    exact atomReplay11112
  · intro h
    exact atomReplay11113
  · intro h
    exact atomReplay11114
  · intro h
    exact atomReplay11115
  · intro h
    exact atomReplay11116
  · intro h
    exact atomReplay11117
  · intro h
    exact atomReplay11118
  · intro h
    exact atomReplay11119
  · intro h
    exact atomReplay11120
  · intro h
    exact atomReplay11121
  · intro h
    exact atomReplay11122
  · intro h
    exact atomReplay11123
  · intro h
    exact atomReplay11124
  · intro h
    exact atomReplay11125
  · intro h
    exact atomReplay11126
  · intro h
    exact atomReplay11127
  · intro h
    exact atomReplay11128
  · intro h
    exact atomReplay11129
  · intro h
    exact atomReplay11130
  · intro h
    exact atomReplay11131
  · intro h
    exact atomReplay11132
  · intro h
    exact atomReplay11133
  · intro h
    exact atomReplay11134
  · intro h
    exact atomReplay11135
end Frankl.CertificateFeature
