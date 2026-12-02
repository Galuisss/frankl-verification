import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part354
import Frankl.CertificateFeatureReplay.Part352
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11328_0_0j0 : SpanFeatureComponent (atomOwner ⟨11328,by decide⟩) 139 (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11328_0_0v (by simp) n11328_0_0t0
private theorem n11328_0_0j1 : SpanFeatureComponent (atomOwner ⟨11328,by decide⟩) 139 (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11328_0_0v (by simp) n11328_0_0t1
private theorem n11328_0_0j2 : SpanFeatureComponent (atomOwner ⟨11328,by decide⟩) 139 (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11328_0_0v (by simp) n11328_0_0t2
private theorem n11328_0_0j3 : SpanFeatureComponent (atomOwner ⟨11328,by decide⟩) 139 (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11328_0_0v (by simp) n11328_0_0t3
private theorem n11328_0_0j5 : SpanFeatureComponent (atomOwner ⟨11328,by decide⟩) 139 (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11328_0_0v (by simp) n11328_0_0t5
private theorem n11328_0_0j6 : SpanFeatureComponent (atomOwner ⟨11328,by decide⟩) 139 (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11328_0_0v (fun _ => activeSpan139) n11328_0_0t6
private theorem n11328_0_0j7 : SpanFeatureComponent (atomOwner ⟨11328,by decide⟩) 139 (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11328_0_0v (by simp) n11328_0_0t7
private theorem n11328_0_0j8 : SpanFeatureComponent (atomOwner ⟨11328,by decide⟩) 139 (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11328_0_0v (by simp) n11328_0_0t8
private theorem n11328_0_0j9 : SpanFeatureComponent (atomOwner ⟨11328,by decide⟩) 139 (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11328_0_0v (by simp) n11328_0_0t9
private theorem n11328_0_0j4 : SpanFeatureComponent (atomOwner ⟨11328,by decide⟩) 139 (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11328_valid endpointValue11329_valid endpointPass11328_4
private theorem n11328_0_0j10 : SpanFeatureComponent (atomOwner ⟨11328,by decide⟩) 139 (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11328_valid endpointValue11329_valid endpointPass11328_10
theorem atomReplay11328 : Numerics.SpanFeatureBounds (atomOwner ⟨11328,by decide⟩) (atomSpan ⟨11328,by decide⟩) (atomLeft ⟨11328,by decide⟩) (atomRight ⟨11328,by decide⟩) := by
  have hs : atomSpan ⟨11328,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11328,by decide⟩ = (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11328,by decide⟩ = (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11328_0_0j0
  · exact n11328_0_0j1
  · exact n11328_0_0j2
  · exact n11328_0_0j3
  · exact n11328_0_0j4
  · exact n11328_0_0j5
  · exact n11328_0_0j6
  · exact n11328_0_0j7
  · exact n11328_0_0j8
  · exact n11328_0_0j9
  · exact n11328_0_0j10
private theorem n11329_0_0j0 : SpanFeatureComponent (atomOwner ⟨11329,by decide⟩) 139 (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) (⟨18252083,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11329_0_0v (by simp) n11329_0_0t0
private theorem n11329_0_0j1 : SpanFeatureComponent (atomOwner ⟨11329,by decide⟩) 139 (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) (⟨18252083,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11329_0_0v (by simp) n11329_0_0t1
private theorem n11329_0_0j2 : SpanFeatureComponent (atomOwner ⟨11329,by decide⟩) 139 (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) (⟨18252083,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11329_0_0v (by simp) n11329_0_0t2
private theorem n11329_0_0j3 : SpanFeatureComponent (atomOwner ⟨11329,by decide⟩) 139 (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) (⟨18252083,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11329_0_0v (by simp) n11329_0_0t3
private theorem n11329_0_0j5 : SpanFeatureComponent (atomOwner ⟨11329,by decide⟩) 139 (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) (⟨18252083,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11329_0_0v (by simp) n11329_0_0t5
private theorem n11329_0_0j6 : SpanFeatureComponent (atomOwner ⟨11329,by decide⟩) 139 (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) (⟨18252083,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11329_0_0v (fun _ => activeSpan139) n11329_0_0t6
private theorem n11329_0_0j7 : SpanFeatureComponent (atomOwner ⟨11329,by decide⟩) 139 (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) (⟨18252083,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11329_0_0v (by simp) n11329_0_0t7
private theorem n11329_0_0j8 : SpanFeatureComponent (atomOwner ⟨11329,by decide⟩) 139 (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) (⟨18252083,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11329_0_0v (by simp) n11329_0_0t8
private theorem n11329_0_0j9 : SpanFeatureComponent (atomOwner ⟨11329,by decide⟩) 139 (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) (⟨18252083,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11329_0_0v (by simp) n11329_0_0t9
private theorem n11329_0_0j4 : SpanFeatureComponent (atomOwner ⟨11329,by decide⟩) 139 (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) (⟨18252083,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11329_valid endpointValue11330_valid endpointPass11329_4
private theorem n11329_0_0j10 : SpanFeatureComponent (atomOwner ⟨11329,by decide⟩) 139 (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) (⟨18252083,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11329_valid endpointValue11330_valid endpointPass11329_10
theorem atomReplay11329 : Numerics.SpanFeatureBounds (atomOwner ⟨11329,by decide⟩) (atomSpan ⟨11329,by decide⟩) (atomLeft ⟨11329,by decide⟩) (atomRight ⟨11329,by decide⟩) := by
  have hs : atomSpan ⟨11329,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11329,by decide⟩ = (⟨1261568389,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11329,by decide⟩ = (⟨18252083,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11329_0_0j0
  · exact n11329_0_0j1
  · exact n11329_0_0j2
  · exact n11329_0_0j3
  · exact n11329_0_0j4
  · exact n11329_0_0j5
  · exact n11329_0_0j6
  · exact n11329_0_0j7
  · exact n11329_0_0j8
  · exact n11329_0_0j9
  · exact n11329_0_0j10
private theorem n11330_0_0j0 : SpanFeatureComponent (atomOwner ⟨11330,by decide⟩) 139 (⟨18252083,26214400,by decide,by decide⟩ : ℚ) (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11330_0_0v (by simp) n11330_0_0t0
private theorem n11330_0_0j1 : SpanFeatureComponent (atomOwner ⟨11330,by decide⟩) 139 (⟨18252083,26214400,by decide,by decide⟩ : ℚ) (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11330_0_0v (by simp) n11330_0_0t1
private theorem n11330_0_0j2 : SpanFeatureComponent (atomOwner ⟨11330,by decide⟩) 139 (⟨18252083,26214400,by decide,by decide⟩ : ℚ) (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11330_0_0v (by simp) n11330_0_0t2
private theorem n11330_0_0j3 : SpanFeatureComponent (atomOwner ⟨11330,by decide⟩) 139 (⟨18252083,26214400,by decide,by decide⟩ : ℚ) (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11330_0_0v (by simp) n11330_0_0t3
private theorem n11330_0_0j5 : SpanFeatureComponent (atomOwner ⟨11330,by decide⟩) 139 (⟨18252083,26214400,by decide,by decide⟩ : ℚ) (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11330_0_0v (by simp) n11330_0_0t5
private theorem n11330_0_0j6 : SpanFeatureComponent (atomOwner ⟨11330,by decide⟩) 139 (⟨18252083,26214400,by decide,by decide⟩ : ℚ) (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11330_0_0v (fun _ => activeSpan139) n11330_0_0t6
private theorem n11330_0_0j7 : SpanFeatureComponent (atomOwner ⟨11330,by decide⟩) 139 (⟨18252083,26214400,by decide,by decide⟩ : ℚ) (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11330_0_0v (by simp) n11330_0_0t7
private theorem n11330_0_0j8 : SpanFeatureComponent (atomOwner ⟨11330,by decide⟩) 139 (⟨18252083,26214400,by decide,by decide⟩ : ℚ) (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11330_0_0v (by simp) n11330_0_0t8
private theorem n11330_0_0j9 : SpanFeatureComponent (atomOwner ⟨11330,by decide⟩) 139 (⟨18252083,26214400,by decide,by decide⟩ : ℚ) (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11330_0_0v (by simp) n11330_0_0t9
private theorem n11330_0_0j4 : SpanFeatureComponent (atomOwner ⟨11330,by decide⟩) 139 (⟨18252083,26214400,by decide,by decide⟩ : ℚ) (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11330_valid endpointValue11331_valid endpointPass11330_4
private theorem n11330_0_0j10 : SpanFeatureComponent (atomOwner ⟨11330,by decide⟩) 139 (⟨18252083,26214400,by decide,by decide⟩ : ℚ) (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11330_valid endpointValue11331_valid endpointPass11330_10
theorem atomReplay11330 : Numerics.SpanFeatureBounds (atomOwner ⟨11330,by decide⟩) (atomSpan ⟨11330,by decide⟩) (atomLeft ⟨11330,by decide⟩) (atomRight ⟨11330,by decide⟩) := by
  have hs : atomSpan ⟨11330,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11330,by decide⟩ = (⟨18252083,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11330,by decide⟩ = (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11330_0_0j0
  · exact n11330_0_0j1
  · exact n11330_0_0j2
  · exact n11330_0_0j3
  · exact n11330_0_0j4
  · exact n11330_0_0j5
  · exact n11330_0_0j6
  · exact n11330_0_0j7
  · exact n11330_0_0j8
  · exact n11330_0_0j9
  · exact n11330_0_0j10
private theorem n11331_0_0j0 : SpanFeatureComponent (atomOwner ⟨11331,by decide⟩) 139 (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11331_0_0v (by simp) n11331_0_0t0
private theorem n11331_0_0j1 : SpanFeatureComponent (atomOwner ⟨11331,by decide⟩) 139 (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11331_0_0v (by simp) n11331_0_0t1
private theorem n11331_0_0j2 : SpanFeatureComponent (atomOwner ⟨11331,by decide⟩) 139 (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11331_0_0v (by simp) n11331_0_0t2
private theorem n11331_0_0j3 : SpanFeatureComponent (atomOwner ⟨11331,by decide⟩) 139 (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11331_0_0v (by simp) n11331_0_0t3
private theorem n11331_0_0j5 : SpanFeatureComponent (atomOwner ⟨11331,by decide⟩) 139 (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11331_0_0v (by simp) n11331_0_0t5
private theorem n11331_0_0j6 : SpanFeatureComponent (atomOwner ⟨11331,by decide⟩) 139 (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11331_0_0v (fun _ => activeSpan139) n11331_0_0t6
private theorem n11331_0_0j7 : SpanFeatureComponent (atomOwner ⟨11331,by decide⟩) 139 (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11331_0_0v (by simp) n11331_0_0t7
private theorem n11331_0_0j8 : SpanFeatureComponent (atomOwner ⟨11331,by decide⟩) 139 (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11331_0_0v (by simp) n11331_0_0t8
private theorem n11331_0_0j9 : SpanFeatureComponent (atomOwner ⟨11331,by decide⟩) 139 (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11331_0_0v (by simp) n11331_0_0t9
private theorem n11331_0_0j4 : SpanFeatureComponent (atomOwner ⟨11331,by decide⟩) 139 (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11331_valid endpointValue11332_valid endpointPass11331_4
private theorem n11331_0_0j10 : SpanFeatureComponent (atomOwner ⟨11331,by decide⟩) 139 (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11331_valid endpointValue11332_valid endpointPass11331_10
theorem atomReplay11331 : Numerics.SpanFeatureBounds (atomOwner ⟨11331,by decide⟩) (atomSpan ⟨11331,by decide⟩) (atomLeft ⟨11331,by decide⟩) (atomRight ⟨11331,by decide⟩) := by
  have hs : atomSpan ⟨11331,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11331,by decide⟩ = (⟨6307997983,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11331,by decide⟩ = (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11331_0_0j0
  · exact n11331_0_0j1
  · exact n11331_0_0j2
  · exact n11331_0_0j3
  · exact n11331_0_0j4
  · exact n11331_0_0j5
  · exact n11331_0_0j6
  · exact n11331_0_0j7
  · exact n11331_0_0j8
  · exact n11331_0_0j9
  · exact n11331_0_0j10
private theorem n11332_0_0j0 : SpanFeatureComponent (atomOwner ⟨11332,by decide⟩) 139 (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11332_0_0v (by simp) n11332_0_0t0
private theorem n11332_0_0j1 : SpanFeatureComponent (atomOwner ⟨11332,by decide⟩) 139 (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11332_0_0v (by simp) n11332_0_0t1
private theorem n11332_0_0j2 : SpanFeatureComponent (atomOwner ⟨11332,by decide⟩) 139 (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11332_0_0v (by simp) n11332_0_0t2
private theorem n11332_0_0j3 : SpanFeatureComponent (atomOwner ⟨11332,by decide⟩) 139 (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11332_0_0v (by simp) n11332_0_0t3
private theorem n11332_0_0j5 : SpanFeatureComponent (atomOwner ⟨11332,by decide⟩) 139 (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11332_0_0v (by simp) n11332_0_0t5
private theorem n11332_0_0j6 : SpanFeatureComponent (atomOwner ⟨11332,by decide⟩) 139 (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11332_0_0v (fun _ => activeSpan139) n11332_0_0t6
private theorem n11332_0_0j7 : SpanFeatureComponent (atomOwner ⟨11332,by decide⟩) 139 (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11332_0_0v (by simp) n11332_0_0t7
private theorem n11332_0_0j8 : SpanFeatureComponent (atomOwner ⟨11332,by decide⟩) 139 (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11332_0_0v (by simp) n11332_0_0t8
private theorem n11332_0_0j9 : SpanFeatureComponent (atomOwner ⟨11332,by decide⟩) 139 (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11332_0_0v (by simp) n11332_0_0t9
private theorem n11332_0_0j4 : SpanFeatureComponent (atomOwner ⟨11332,by decide⟩) 139 (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11332_valid endpointValue11333_valid endpointPass11332_4
private theorem n11332_0_0j10 : SpanFeatureComponent (atomOwner ⟨11332,by decide⟩) 139 (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11332_valid endpointValue11333_valid endpointPass11332_10
theorem atomReplay11332 : Numerics.SpanFeatureBounds (atomOwner ⟨11332,by decide⟩) (atomSpan ⟨11332,by decide⟩) (atomLeft ⟨11332,by decide⟩) (atomRight ⟨11332,by decide⟩) := by
  have hs : atomSpan ⟨11332,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11332,by decide⟩ = (⟨3942547649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11332,by decide⟩ = (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11332_0_0j0
  · exact n11332_0_0j1
  · exact n11332_0_0j2
  · exact n11332_0_0j3
  · exact n11332_0_0j4
  · exact n11332_0_0j5
  · exact n11332_0_0j6
  · exact n11332_0_0j7
  · exact n11332_0_0j8
  · exact n11332_0_0j9
  · exact n11332_0_0j10
private theorem n11333_0_0j0 : SpanFeatureComponent (atomOwner ⟨11333,by decide⟩) 139 (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) (⟨94,135,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11333_0_0v (by simp) n11333_0_0t0
private theorem n11333_0_0j1 : SpanFeatureComponent (atomOwner ⟨11333,by decide⟩) 139 (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) (⟨94,135,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11333_0_0v (by simp) n11333_0_0t1
private theorem n11333_0_0j2 : SpanFeatureComponent (atomOwner ⟨11333,by decide⟩) 139 (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) (⟨94,135,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11333_0_0v (by simp) n11333_0_0t2
private theorem n11333_0_0j3 : SpanFeatureComponent (atomOwner ⟨11333,by decide⟩) 139 (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) (⟨94,135,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11333_0_0v (by simp) n11333_0_0t3
private theorem n11333_0_0j5 : SpanFeatureComponent (atomOwner ⟨11333,by decide⟩) 139 (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) (⟨94,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11333_0_0v (by simp) n11333_0_0t5
private theorem n11333_0_0j6 : SpanFeatureComponent (atomOwner ⟨11333,by decide⟩) 139 (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) (⟨94,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11333_0_0v (fun _ => activeSpan139) n11333_0_0t6
private theorem n11333_0_0j7 : SpanFeatureComponent (atomOwner ⟨11333,by decide⟩) 139 (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) (⟨94,135,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11333_0_0v (by simp) n11333_0_0t7
private theorem n11333_0_0j8 : SpanFeatureComponent (atomOwner ⟨11333,by decide⟩) 139 (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) (⟨94,135,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11333_0_0v (by simp) n11333_0_0t8
private theorem n11333_0_0j9 : SpanFeatureComponent (atomOwner ⟨11333,by decide⟩) 139 (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) (⟨94,135,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11333_0_0v (by simp) n11333_0_0t9
private theorem n11333_0_0j4 : SpanFeatureComponent (atomOwner ⟨11333,by decide⟩) 139 (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) (⟨94,135,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11333_valid endpointValue11334_valid endpointPass11333_4
private theorem n11333_0_0j10 : SpanFeatureComponent (atomOwner ⟨11333,by decide⟩) 139 (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) (⟨94,135,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11333_valid endpointValue11334_valid endpointPass11333_10
theorem atomReplay11333 : Numerics.SpanFeatureBounds (atomOwner ⟨11333,by decide⟩) (atomSpan ⟨11333,by decide⟩) (atomLeft ⟨11333,by decide⟩) (atomRight ⟨11333,by decide⟩) := by
  have hs : atomSpan ⟨11333,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11333,by decide⟩ = (⟨1168176787,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11333,by decide⟩ = (⟨94,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11333_0_0j0
  · exact n11333_0_0j1
  · exact n11333_0_0j2
  · exact n11333_0_0j3
  · exact n11333_0_0j4
  · exact n11333_0_0j5
  · exact n11333_0_0j6
  · exact n11333_0_0j7
  · exact n11333_0_0j8
  · exact n11333_0_0j9
  · exact n11333_0_0j10
private theorem n11334_0_0j0 : SpanFeatureComponent (atomOwner ⟨11334,by decide⟩) 139 (⟨94,135,by decide,by decide⟩ : ℚ) (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11334_0_0v (by simp) n11334_0_0t0
private theorem n11334_0_0j1 : SpanFeatureComponent (atomOwner ⟨11334,by decide⟩) 139 (⟨94,135,by decide,by decide⟩ : ℚ) (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11334_0_0v (by simp) n11334_0_0t1
private theorem n11334_0_0j2 : SpanFeatureComponent (atomOwner ⟨11334,by decide⟩) 139 (⟨94,135,by decide,by decide⟩ : ℚ) (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11334_0_0v (by simp) n11334_0_0t2
private theorem n11334_0_0j3 : SpanFeatureComponent (atomOwner ⟨11334,by decide⟩) 139 (⟨94,135,by decide,by decide⟩ : ℚ) (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11334_0_0v (by simp) n11334_0_0t3
private theorem n11334_0_0j5 : SpanFeatureComponent (atomOwner ⟨11334,by decide⟩) 139 (⟨94,135,by decide,by decide⟩ : ℚ) (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11334_0_0v (by simp) n11334_0_0t5
private theorem n11334_0_0j6 : SpanFeatureComponent (atomOwner ⟨11334,by decide⟩) 139 (⟨94,135,by decide,by decide⟩ : ℚ) (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11334_0_0v (fun _ => activeSpan139) n11334_0_0t6
private theorem n11334_0_0j7 : SpanFeatureComponent (atomOwner ⟨11334,by decide⟩) 139 (⟨94,135,by decide,by decide⟩ : ℚ) (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11334_0_0v (by simp) n11334_0_0t7
private theorem n11334_0_0j8 : SpanFeatureComponent (atomOwner ⟨11334,by decide⟩) 139 (⟨94,135,by decide,by decide⟩ : ℚ) (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11334_0_0v (by simp) n11334_0_0t8
private theorem n11334_0_0j9 : SpanFeatureComponent (atomOwner ⟨11334,by decide⟩) 139 (⟨94,135,by decide,by decide⟩ : ℚ) (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11334_0_0v (by simp) n11334_0_0t9
private theorem n11334_0_0j4 : SpanFeatureComponent (atomOwner ⟨11334,by decide⟩) 139 (⟨94,135,by decide,by decide⟩ : ℚ) (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11334_valid endpointValue11335_valid endpointPass11334_4
private theorem n11334_0_0j10 : SpanFeatureComponent (atomOwner ⟨11334,by decide⟩) 139 (⟨94,135,by decide,by decide⟩ : ℚ) (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11334_valid endpointValue11335_valid endpointPass11334_10
theorem atomReplay11334 : Numerics.SpanFeatureBounds (atomOwner ⟨11334,by decide⟩) (atomSpan ⟨11334,by decide⟩) (atomLeft ⟨11334,by decide⟩) (atomRight ⟨11334,by decide⟩) := by
  have hs : atomSpan ⟨11334,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11334,by decide⟩ = (⟨94,135,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11334,by decide⟩ = (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11334_0_0j0
  · exact n11334_0_0j1
  · exact n11334_0_0j2
  · exact n11334_0_0j3
  · exact n11334_0_0j4
  · exact n11334_0_0j5
  · exact n11334_0_0j6
  · exact n11334_0_0j7
  · exact n11334_0_0j8
  · exact n11334_0_0j9
  · exact n11334_0_0j10
private theorem n11335_0_0j0 : SpanFeatureComponent (atomOwner ⟨11335,by decide⟩) 139 (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) (⟨29205513,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11335_0_0v (by simp) n11335_0_0t0
private theorem n11335_0_0j1 : SpanFeatureComponent (atomOwner ⟨11335,by decide⟩) 139 (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) (⟨29205513,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11335_0_0v (by simp) n11335_0_0t1
private theorem n11335_0_0j2 : SpanFeatureComponent (atomOwner ⟨11335,by decide⟩) 139 (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) (⟨29205513,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11335_0_0v (by simp) n11335_0_0t2
private theorem n11335_0_0j3 : SpanFeatureComponent (atomOwner ⟨11335,by decide⟩) 139 (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) (⟨29205513,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11335_0_0v (by simp) n11335_0_0t3
private theorem n11335_0_0j5 : SpanFeatureComponent (atomOwner ⟨11335,by decide⟩) 139 (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) (⟨29205513,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11335_0_0v (by simp) n11335_0_0t5
private theorem n11335_0_0j6 : SpanFeatureComponent (atomOwner ⟨11335,by decide⟩) 139 (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) (⟨29205513,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11335_0_0v (fun _ => activeSpan139) n11335_0_0t6
private theorem n11335_0_0j7 : SpanFeatureComponent (atomOwner ⟨11335,by decide⟩) 139 (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) (⟨29205513,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11335_0_0v (by simp) n11335_0_0t7
private theorem n11335_0_0j8 : SpanFeatureComponent (atomOwner ⟨11335,by decide⟩) 139 (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) (⟨29205513,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11335_0_0v (by simp) n11335_0_0t8
private theorem n11335_0_0j9 : SpanFeatureComponent (atomOwner ⟨11335,by decide⟩) 139 (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) (⟨29205513,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11335_0_0v (by simp) n11335_0_0t9
private theorem n11335_0_0j4 : SpanFeatureComponent (atomOwner ⟨11335,by decide⟩) 139 (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) (⟨29205513,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11335_valid endpointValue11336_valid endpointPass11335_4
private theorem n11335_0_0j10 : SpanFeatureComponent (atomOwner ⟨11335,by decide⟩) 139 (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) (⟨29205513,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11335_valid endpointValue11336_valid endpointPass11335_10
theorem atomReplay11335 : Numerics.SpanFeatureBounds (atomOwner ⟨11335,by decide⟩) (atomSpan ⟨11335,by decide⟩) (atomLeft ⟨11335,by decide⟩) (atomRight ⟨11335,by decide⟩) := by
  have hs : atomSpan ⟨11335,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11335,by decide⟩ = (⟨31541559679,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11335,by decide⟩ = (⟨29205513,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11335_0_0j0
  · exact n11335_0_0j1
  · exact n11335_0_0j2
  · exact n11335_0_0j3
  · exact n11335_0_0j4
  · exact n11335_0_0j5
  · exact n11335_0_0j6
  · exact n11335_0_0j7
  · exact n11335_0_0j8
  · exact n11335_0_0j9
  · exact n11335_0_0j10
private theorem n11336_0_0j0 : SpanFeatureComponent (atomOwner ⟨11336,by decide⟩) 139 (⟨29205513,41943040,by decide,by decide⟩ : ℚ) (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11336_0_0v (by simp) n11336_0_0t0
private theorem n11336_0_0j1 : SpanFeatureComponent (atomOwner ⟨11336,by decide⟩) 139 (⟨29205513,41943040,by decide,by decide⟩ : ℚ) (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11336_0_0v (by simp) n11336_0_0t1
private theorem n11336_0_0j2 : SpanFeatureComponent (atomOwner ⟨11336,by decide⟩) 139 (⟨29205513,41943040,by decide,by decide⟩ : ℚ) (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11336_0_0v (by simp) n11336_0_0t2
private theorem n11336_0_0j3 : SpanFeatureComponent (atomOwner ⟨11336,by decide⟩) 139 (⟨29205513,41943040,by decide,by decide⟩ : ℚ) (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11336_0_0v (by simp) n11336_0_0t3
private theorem n11336_0_0j5 : SpanFeatureComponent (atomOwner ⟨11336,by decide⟩) 139 (⟨29205513,41943040,by decide,by decide⟩ : ℚ) (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11336_0_0v (by simp) n11336_0_0t5
private theorem n11336_0_0j6 : SpanFeatureComponent (atomOwner ⟨11336,by decide⟩) 139 (⟨29205513,41943040,by decide,by decide⟩ : ℚ) (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11336_0_0v (fun _ => activeSpan139) n11336_0_0t6
private theorem n11336_0_0j7 : SpanFeatureComponent (atomOwner ⟨11336,by decide⟩) 139 (⟨29205513,41943040,by decide,by decide⟩ : ℚ) (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11336_0_0v (by simp) n11336_0_0t7
private theorem n11336_0_0j8 : SpanFeatureComponent (atomOwner ⟨11336,by decide⟩) 139 (⟨29205513,41943040,by decide,by decide⟩ : ℚ) (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11336_0_0v (by simp) n11336_0_0t8
private theorem n11336_0_0j9 : SpanFeatureComponent (atomOwner ⟨11336,by decide⟩) 139 (⟨29205513,41943040,by decide,by decide⟩ : ℚ) (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11336_0_0v (by simp) n11336_0_0t9
private theorem n11336_0_0j4 : SpanFeatureComponent (atomOwner ⟨11336,by decide⟩) 139 (⟨29205513,41943040,by decide,by decide⟩ : ℚ) (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11336_valid endpointValue11337_valid endpointPass11336_4
private theorem n11336_0_0j10 : SpanFeatureComponent (atomOwner ⟨11336,by decide⟩) 139 (⟨29205513,41943040,by decide,by decide⟩ : ℚ) (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11336_valid endpointValue11337_valid endpointPass11336_10
theorem atomReplay11336 : Numerics.SpanFeatureBounds (atomOwner ⟨11336,by decide⟩) (atomSpan ⟨11336,by decide⟩) (atomLeft ⟨11336,by decide⟩) (atomRight ⟨11336,by decide⟩) := by
  have hs : atomSpan ⟨11336,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11336,by decide⟩ = (⟨29205513,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11336,by decide⟩ = (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11336_0_0j0
  · exact n11336_0_0j1
  · exact n11336_0_0j2
  · exact n11336_0_0j3
  · exact n11336_0_0j4
  · exact n11336_0_0j5
  · exact n11336_0_0j6
  · exact n11336_0_0j7
  · exact n11336_0_0j8
  · exact n11336_0_0j9
  · exact n11336_0_0j10
private theorem n11337_0_0j0 : SpanFeatureComponent (atomOwner ⟨11337,by decide⟩) 139 (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) (⟨492855391,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11337_0_0v (by simp) n11337_0_0t0
private theorem n11337_0_0j1 : SpanFeatureComponent (atomOwner ⟨11337,by decide⟩) 139 (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) (⟨492855391,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11337_0_0v (by simp) n11337_0_0t1
private theorem n11337_0_0j2 : SpanFeatureComponent (atomOwner ⟨11337,by decide⟩) 139 (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) (⟨492855391,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11337_0_0v (by simp) n11337_0_0t2
private theorem n11337_0_0j3 : SpanFeatureComponent (atomOwner ⟨11337,by decide⟩) 139 (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) (⟨492855391,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11337_0_0v (by simp) n11337_0_0t3
private theorem n11337_0_0j5 : SpanFeatureComponent (atomOwner ⟨11337,by decide⟩) 139 (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) (⟨492855391,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11337_0_0v (by simp) n11337_0_0t5
private theorem n11337_0_0j6 : SpanFeatureComponent (atomOwner ⟨11337,by decide⟩) 139 (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) (⟨492855391,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11337_0_0v (fun _ => activeSpan139) n11337_0_0t6
private theorem n11337_0_0j7 : SpanFeatureComponent (atomOwner ⟨11337,by decide⟩) 139 (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) (⟨492855391,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11337_0_0v (by simp) n11337_0_0t7
private theorem n11337_0_0j8 : SpanFeatureComponent (atomOwner ⟨11337,by decide⟩) 139 (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) (⟨492855391,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11337_0_0v (by simp) n11337_0_0t8
private theorem n11337_0_0j9 : SpanFeatureComponent (atomOwner ⟨11337,by decide⟩) 139 (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) (⟨492855391,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11337_0_0v (by simp) n11337_0_0t9
private theorem n11337_0_0j4 : SpanFeatureComponent (atomOwner ⟨11337,by decide⟩) 139 (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) (⟨492855391,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11337_valid endpointValue11338_valid endpointPass11337_4
private theorem n11337_0_0j10 : SpanFeatureComponent (atomOwner ⟨11337,by decide⟩) 139 (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) (⟨492855391,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11337_valid endpointValue11338_valid endpointPass11337_10
theorem atomReplay11337 : Numerics.SpanFeatureBounds (atomOwner ⟨11337,by decide⟩) (atomSpan ⟨11337,by decide⟩) (atomLeft ⟨11337,by decide⟩) (atomRight ⟨11337,by decide⟩) := by
  have hs : atomSpan ⟨11337,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11337,by decide⟩ = (⟨31542349157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11337,by decide⟩ = (⟨492855391,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11337_0_0j0
  · exact n11337_0_0j1
  · exact n11337_0_0j2
  · exact n11337_0_0j3
  · exact n11337_0_0j4
  · exact n11337_0_0j5
  · exact n11337_0_0j6
  · exact n11337_0_0j7
  · exact n11337_0_0j8
  · exact n11337_0_0j9
  · exact n11337_0_0j10
private theorem n11338_0_0j0 : SpanFeatureComponent (atomOwner ⟨11338,by decide⟩) 139 (⟨492855391,707788800,by decide,by decide⟩ : ℚ) (⟨233652901,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11338_0_0v (by simp) n11338_0_0t0
private theorem n11338_0_0j1 : SpanFeatureComponent (atomOwner ⟨11338,by decide⟩) 139 (⟨492855391,707788800,by decide,by decide⟩ : ℚ) (⟨233652901,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11338_0_0v (by simp) n11338_0_0t1
private theorem n11338_0_0j2 : SpanFeatureComponent (atomOwner ⟨11338,by decide⟩) 139 (⟨492855391,707788800,by decide,by decide⟩ : ℚ) (⟨233652901,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11338_0_0v (by simp) n11338_0_0t2
private theorem n11338_0_0j3 : SpanFeatureComponent (atomOwner ⟨11338,by decide⟩) 139 (⟨492855391,707788800,by decide,by decide⟩ : ℚ) (⟨233652901,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11338_0_0v (by simp) n11338_0_0t3
private theorem n11338_0_0j5 : SpanFeatureComponent (atomOwner ⟨11338,by decide⟩) 139 (⟨492855391,707788800,by decide,by decide⟩ : ℚ) (⟨233652901,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11338_0_0v (by simp) n11338_0_0t5
private theorem n11338_0_0j6 : SpanFeatureComponent (atomOwner ⟨11338,by decide⟩) 139 (⟨492855391,707788800,by decide,by decide⟩ : ℚ) (⟨233652901,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11338_0_0v (fun _ => activeSpan139) n11338_0_0t6
private theorem n11338_0_0j7 : SpanFeatureComponent (atomOwner ⟨11338,by decide⟩) 139 (⟨492855391,707788800,by decide,by decide⟩ : ℚ) (⟨233652901,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11338_0_0v (by simp) n11338_0_0t7
private theorem n11338_0_0j8 : SpanFeatureComponent (atomOwner ⟨11338,by decide⟩) 139 (⟨492855391,707788800,by decide,by decide⟩ : ℚ) (⟨233652901,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11338_0_0v (by simp) n11338_0_0t8
private theorem n11338_0_0j9 : SpanFeatureComponent (atomOwner ⟨11338,by decide⟩) 139 (⟨492855391,707788800,by decide,by decide⟩ : ℚ) (⟨233652901,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11338_0_0v (by simp) n11338_0_0t9
private theorem n11338_0_0j4 : SpanFeatureComponent (atomOwner ⟨11338,by decide⟩) 139 (⟨492855391,707788800,by decide,by decide⟩ : ℚ) (⟨233652901,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11338_valid endpointValue11339_valid endpointPass11338_4
private theorem n11338_0_0j10 : SpanFeatureComponent (atomOwner ⟨11338,by decide⟩) 139 (⟨492855391,707788800,by decide,by decide⟩ : ℚ) (⟨233652901,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11338_valid endpointValue11339_valid endpointPass11338_10
theorem atomReplay11338 : Numerics.SpanFeatureBounds (atomOwner ⟨11338,by decide⟩) (atomSpan ⟨11338,by decide⟩) (atomLeft ⟨11338,by decide⟩) (atomRight ⟨11338,by decide⟩) := by
  have hs : atomSpan ⟨11338,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11338,by decide⟩ = (⟨492855391,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11338,by decide⟩ = (⟨233652901,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11338_0_0j0
  · exact n11338_0_0j1
  · exact n11338_0_0j2
  · exact n11338_0_0j3
  · exact n11338_0_0j4
  · exact n11338_0_0j5
  · exact n11338_0_0j6
  · exact n11338_0_0j7
  · exact n11338_0_0j8
  · exact n11338_0_0j9
  · exact n11338_0_0j10
private theorem n11339_0_0j0 : SpanFeatureComponent (atomOwner ⟨11339,by decide⟩) 139 (⟨233652901,335544320,by decide,by decide⟩ : ℚ) (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11339_0_0v (by simp) n11339_0_0t0
private theorem n11339_0_0j1 : SpanFeatureComponent (atomOwner ⟨11339,by decide⟩) 139 (⟨233652901,335544320,by decide,by decide⟩ : ℚ) (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11339_0_0v (by simp) n11339_0_0t1
private theorem n11339_0_0j2 : SpanFeatureComponent (atomOwner ⟨11339,by decide⟩) 139 (⟨233652901,335544320,by decide,by decide⟩ : ℚ) (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11339_0_0v (by simp) n11339_0_0t2
private theorem n11339_0_0j3 : SpanFeatureComponent (atomOwner ⟨11339,by decide⟩) 139 (⟨233652901,335544320,by decide,by decide⟩ : ℚ) (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11339_0_0v (by simp) n11339_0_0t3
private theorem n11339_0_0j5 : SpanFeatureComponent (atomOwner ⟨11339,by decide⟩) 139 (⟨233652901,335544320,by decide,by decide⟩ : ℚ) (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11339_0_0v (by simp) n11339_0_0t5
private theorem n11339_0_0j6 : SpanFeatureComponent (atomOwner ⟨11339,by decide⟩) 139 (⟨233652901,335544320,by decide,by decide⟩ : ℚ) (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11339_0_0v (fun _ => activeSpan139) n11339_0_0t6
private theorem n11339_0_0j7 : SpanFeatureComponent (atomOwner ⟨11339,by decide⟩) 139 (⟨233652901,335544320,by decide,by decide⟩ : ℚ) (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11339_0_0v (by simp) n11339_0_0t7
private theorem n11339_0_0j8 : SpanFeatureComponent (atomOwner ⟨11339,by decide⟩) 139 (⟨233652901,335544320,by decide,by decide⟩ : ℚ) (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11339_0_0v (by simp) n11339_0_0t8
private theorem n11339_0_0j9 : SpanFeatureComponent (atomOwner ⟨11339,by decide⟩) 139 (⟨233652901,335544320,by decide,by decide⟩ : ℚ) (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11339_0_0v (by simp) n11339_0_0t9
private theorem n11339_0_0j4 : SpanFeatureComponent (atomOwner ⟨11339,by decide⟩) 139 (⟨233652901,335544320,by decide,by decide⟩ : ℚ) (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11339_valid endpointValue11340_valid endpointPass11339_4
private theorem n11339_0_0j10 : SpanFeatureComponent (atomOwner ⟨11339,by decide⟩) 139 (⟨233652901,335544320,by decide,by decide⟩ : ℚ) (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11339_valid endpointValue11340_valid endpointPass11339_10
theorem atomReplay11339 : Numerics.SpanFeatureBounds (atomOwner ⟨11339,by decide⟩) (atomSpan ⟨11339,by decide⟩) (atomLeft ⟨11339,by decide⟩) (atomRight ⟨11339,by decide⟩) := by
  have hs : atomSpan ⟨11339,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11339,by decide⟩ = (⟨233652901,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11339,by decide⟩ = (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11339_0_0j0
  · exact n11339_0_0j1
  · exact n11339_0_0j2
  · exact n11339_0_0j3
  · exact n11339_0_0j4
  · exact n11339_0_0j5
  · exact n11339_0_0j6
  · exact n11339_0_0j7
  · exact n11339_0_0j8
  · exact n11339_0_0j9
  · exact n11339_0_0j10
private theorem n11340_0_0j0 : SpanFeatureComponent (atomOwner ⟨11340,by decide⟩) 139 (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11340_0_0v (by simp) n11340_0_0t0
private theorem n11340_0_0j1 : SpanFeatureComponent (atomOwner ⟨11340,by decide⟩) 139 (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11340_0_0v (by simp) n11340_0_0t1
private theorem n11340_0_0j2 : SpanFeatureComponent (atomOwner ⟨11340,by decide⟩) 139 (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11340_0_0v (by simp) n11340_0_0t2
private theorem n11340_0_0j3 : SpanFeatureComponent (atomOwner ⟨11340,by decide⟩) 139 (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11340_0_0v (by simp) n11340_0_0t3
private theorem n11340_0_0j5 : SpanFeatureComponent (atomOwner ⟨11340,by decide⟩) 139 (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11340_0_0v (by simp) n11340_0_0t5
private theorem n11340_0_0j6 : SpanFeatureComponent (atomOwner ⟨11340,by decide⟩) 139 (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11340_0_0v (fun _ => activeSpan139) n11340_0_0t6
private theorem n11340_0_0j7 : SpanFeatureComponent (atomOwner ⟨11340,by decide⟩) 139 (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11340_0_0v (by simp) n11340_0_0t7
private theorem n11340_0_0j8 : SpanFeatureComponent (atomOwner ⟨11340,by decide⟩) 139 (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11340_0_0v (by simp) n11340_0_0t8
private theorem n11340_0_0j9 : SpanFeatureComponent (atomOwner ⟨11340,by decide⟩) 139 (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11340_0_0v (by simp) n11340_0_0t9
private theorem n11340_0_0j4 : SpanFeatureComponent (atomOwner ⟨11340,by decide⟩) 139 (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11340_valid endpointValue11341_valid endpointPass11340_4
private theorem n11340_0_0j10 : SpanFeatureComponent (atomOwner ⟨11340,by decide⟩) 139 (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11340_valid endpointValue11341_valid endpointPass11340_10
theorem atomReplay11340 : Numerics.SpanFeatureBounds (atomOwner ⟨11340,by decide⟩) (atomSpan ⟨11340,by decide⟩) (atomLeft ⟨11340,by decide⟩) (atomRight ⟨11340,by decide⟩) := by
  have hs : atomSpan ⟨11340,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11340,by decide⟩ = (⟨3942942373,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11340,by decide⟩ = (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11340_0_0j0
  · exact n11340_0_0j1
  · exact n11340_0_0j2
  · exact n11340_0_0j3
  · exact n11340_0_0j4
  · exact n11340_0_0j5
  · exact n11340_0_0j6
  · exact n11340_0_0j7
  · exact n11340_0_0j8
  · exact n11340_0_0j9
  · exact n11340_0_0j10
private theorem n11341_0_0j0 : SpanFeatureComponent (atomOwner ⟨11341,by decide⟩) 139 (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) (⟨2281853,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11341_0_0v (by simp) n11341_0_0t0
private theorem n11341_0_0j1 : SpanFeatureComponent (atomOwner ⟨11341,by decide⟩) 139 (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) (⟨2281853,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11341_0_0v (by simp) n11341_0_0t1
private theorem n11341_0_0j2 : SpanFeatureComponent (atomOwner ⟨11341,by decide⟩) 139 (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) (⟨2281853,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11341_0_0v (by simp) n11341_0_0t2
private theorem n11341_0_0j3 : SpanFeatureComponent (atomOwner ⟨11341,by decide⟩) 139 (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) (⟨2281853,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11341_0_0v (by simp) n11341_0_0t3
private theorem n11341_0_0j5 : SpanFeatureComponent (atomOwner ⟨11341,by decide⟩) 139 (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) (⟨2281853,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11341_0_0v (by simp) n11341_0_0t5
private theorem n11341_0_0j6 : SpanFeatureComponent (atomOwner ⟨11341,by decide⟩) 139 (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) (⟨2281853,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11341_0_0v (fun _ => activeSpan139) n11341_0_0t6
private theorem n11341_0_0j7 : SpanFeatureComponent (atomOwner ⟨11341,by decide⟩) 139 (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) (⟨2281853,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11341_0_0v (by simp) n11341_0_0t7
private theorem n11341_0_0j8 : SpanFeatureComponent (atomOwner ⟨11341,by decide⟩) 139 (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) (⟨2281853,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11341_0_0v (by simp) n11341_0_0t8
private theorem n11341_0_0j9 : SpanFeatureComponent (atomOwner ⟨11341,by decide⟩) 139 (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) (⟨2281853,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11341_0_0v (by simp) n11341_0_0t9
private theorem n11341_0_0j4 : SpanFeatureComponent (atomOwner ⟨11341,by decide⟩) 139 (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) (⟨2281853,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11341_valid endpointValue11342_valid endpointPass11341_4
private theorem n11341_0_0j10 : SpanFeatureComponent (atomOwner ⟨11341,by decide⟩) 139 (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) (⟨2281853,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11341_valid endpointValue11342_valid endpointPass11341_10
theorem atomReplay11341 : Numerics.SpanFeatureBounds (atomOwner ⟨11341,by decide⟩) (atomSpan ⟨11341,by decide⟩) (atomLeft ⟨11341,by decide⟩) (atomRight ⟨11341,by decide⟩) := by
  have hs : atomSpan ⟨11341,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11341,by decide⟩ = (⟨6308787413,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11341,by decide⟩ = (⟨2281853,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11341_0_0j0
  · exact n11341_0_0j1
  · exact n11341_0_0j2
  · exact n11341_0_0j3
  · exact n11341_0_0j4
  · exact n11341_0_0j5
  · exact n11341_0_0j6
  · exact n11341_0_0j7
  · exact n11341_0_0j8
  · exact n11341_0_0j9
  · exact n11341_0_0j10
private theorem n11342_0_0j0 : SpanFeatureComponent (atomOwner ⟨11342,by decide⟩) 139 (⟨2281853,3276800,by decide,by decide⟩ : ℚ) (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11342_0_0v (by simp) n11342_0_0t0
private theorem n11342_0_0j1 : SpanFeatureComponent (atomOwner ⟨11342,by decide⟩) 139 (⟨2281853,3276800,by decide,by decide⟩ : ℚ) (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11342_0_0v (by simp) n11342_0_0t1
private theorem n11342_0_0j2 : SpanFeatureComponent (atomOwner ⟨11342,by decide⟩) 139 (⟨2281853,3276800,by decide,by decide⟩ : ℚ) (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11342_0_0v (by simp) n11342_0_0t2
private theorem n11342_0_0j3 : SpanFeatureComponent (atomOwner ⟨11342,by decide⟩) 139 (⟨2281853,3276800,by decide,by decide⟩ : ℚ) (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11342_0_0v (by simp) n11342_0_0t3
private theorem n11342_0_0j5 : SpanFeatureComponent (atomOwner ⟨11342,by decide⟩) 139 (⟨2281853,3276800,by decide,by decide⟩ : ℚ) (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11342_0_0v (by simp) n11342_0_0t5
private theorem n11342_0_0j6 : SpanFeatureComponent (atomOwner ⟨11342,by decide⟩) 139 (⟨2281853,3276800,by decide,by decide⟩ : ℚ) (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11342_0_0v (fun _ => activeSpan139) n11342_0_0t6
private theorem n11342_0_0j7 : SpanFeatureComponent (atomOwner ⟨11342,by decide⟩) 139 (⟨2281853,3276800,by decide,by decide⟩ : ℚ) (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11342_0_0v (by simp) n11342_0_0t7
private theorem n11342_0_0j8 : SpanFeatureComponent (atomOwner ⟨11342,by decide⟩) 139 (⟨2281853,3276800,by decide,by decide⟩ : ℚ) (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11342_0_0v (by simp) n11342_0_0t8
private theorem n11342_0_0j9 : SpanFeatureComponent (atomOwner ⟨11342,by decide⟩) 139 (⟨2281853,3276800,by decide,by decide⟩ : ℚ) (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11342_0_0v (by simp) n11342_0_0t9
private theorem n11342_0_0j4 : SpanFeatureComponent (atomOwner ⟨11342,by decide⟩) 139 (⟨2281853,3276800,by decide,by decide⟩ : ℚ) (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11342_valid endpointValue11343_valid endpointPass11342_4
private theorem n11342_0_0j10 : SpanFeatureComponent (atomOwner ⟨11342,by decide⟩) 139 (⟨2281853,3276800,by decide,by decide⟩ : ℚ) (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11342_valid endpointValue11343_valid endpointPass11342_10
theorem atomReplay11342 : Numerics.SpanFeatureBounds (atomOwner ⟨11342,by decide⟩) (atomSpan ⟨11342,by decide⟩) (atomLeft ⟨11342,by decide⟩) (atomRight ⟨11342,by decide⟩) := by
  have hs : atomSpan ⟨11342,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11342,by decide⟩ = (⟨2281853,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11342,by decide⟩ = (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11342_0_0j0
  · exact n11342_0_0j1
  · exact n11342_0_0j2
  · exact n11342_0_0j3
  · exact n11342_0_0j4
  · exact n11342_0_0j5
  · exact n11342_0_0j6
  · exact n11342_0_0j7
  · exact n11342_0_0j8
  · exact n11342_0_0j9
  · exact n11342_0_0j10
private theorem n11343_0_0j0 : SpanFeatureComponent (atomOwner ⟨11343,by decide⟩) 139 (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11343_0_0v (by simp) n11343_0_0t0
private theorem n11343_0_0j1 : SpanFeatureComponent (atomOwner ⟨11343,by decide⟩) 139 (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11343_0_0v (by simp) n11343_0_0t1
private theorem n11343_0_0j2 : SpanFeatureComponent (atomOwner ⟨11343,by decide⟩) 139 (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11343_0_0v (by simp) n11343_0_0t2
private theorem n11343_0_0j3 : SpanFeatureComponent (atomOwner ⟨11343,by decide⟩) 139 (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11343_0_0v (by simp) n11343_0_0t3
private theorem n11343_0_0j5 : SpanFeatureComponent (atomOwner ⟨11343,by decide⟩) 139 (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11343_0_0v (by simp) n11343_0_0t5
private theorem n11343_0_0j6 : SpanFeatureComponent (atomOwner ⟨11343,by decide⟩) 139 (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11343_0_0v (fun _ => activeSpan139) n11343_0_0t6
private theorem n11343_0_0j7 : SpanFeatureComponent (atomOwner ⟨11343,by decide⟩) 139 (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11343_0_0v (by simp) n11343_0_0t7
private theorem n11343_0_0j8 : SpanFeatureComponent (atomOwner ⟨11343,by decide⟩) 139 (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11343_0_0v (by simp) n11343_0_0t8
private theorem n11343_0_0j9 : SpanFeatureComponent (atomOwner ⟨11343,by decide⟩) 139 (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11343_0_0v (by simp) n11343_0_0t9
private theorem n11343_0_0j4 : SpanFeatureComponent (atomOwner ⟨11343,by decide⟩) 139 (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11343_valid endpointValue11344_valid endpointPass11343_4
private theorem n11343_0_0j10 : SpanFeatureComponent (atomOwner ⟨11343,by decide⟩) 139 (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11343_valid endpointValue11344_valid endpointPass11343_10
theorem atomReplay11343 : Numerics.SpanFeatureBounds (atomOwner ⟨11343,by decide⟩) (atomSpan ⟨11343,by decide⟩) (atomLeft ⟨11343,by decide⟩) (atomRight ⟨11343,by decide⟩) := by
  have hs : atomSpan ⟨11343,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11343,by decide⟩ = (⟨31544735399,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11343,by decide⟩ = (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11343_0_0j0
  · exact n11343_0_0j1
  · exact n11343_0_0j2
  · exact n11343_0_0j3
  · exact n11343_0_0j4
  · exact n11343_0_0j5
  · exact n11343_0_0j6
  · exact n11343_0_0j7
  · exact n11343_0_0j8
  · exact n11343_0_0j9
  · exact n11343_0_0j10
private theorem n11344_0_0j0 : SpanFeatureComponent (atomOwner ⟨11344,by decide⟩) 139 (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11344_0_0v (by simp) n11344_0_0t0
private theorem n11344_0_0j1 : SpanFeatureComponent (atomOwner ⟨11344,by decide⟩) 139 (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11344_0_0v (by simp) n11344_0_0t1
private theorem n11344_0_0j2 : SpanFeatureComponent (atomOwner ⟨11344,by decide⟩) 139 (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11344_0_0v (by simp) n11344_0_0t2
private theorem n11344_0_0j3 : SpanFeatureComponent (atomOwner ⟨11344,by decide⟩) 139 (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11344_0_0v (by simp) n11344_0_0t3
private theorem n11344_0_0j5 : SpanFeatureComponent (atomOwner ⟨11344,by decide⟩) 139 (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11344_0_0v (by simp) n11344_0_0t5
private theorem n11344_0_0j6 : SpanFeatureComponent (atomOwner ⟨11344,by decide⟩) 139 (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11344_0_0v (fun _ => activeSpan139) n11344_0_0t6
private theorem n11344_0_0j7 : SpanFeatureComponent (atomOwner ⟨11344,by decide⟩) 139 (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11344_0_0v (by simp) n11344_0_0t7
private theorem n11344_0_0j8 : SpanFeatureComponent (atomOwner ⟨11344,by decide⟩) 139 (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11344_0_0v (by simp) n11344_0_0t8
private theorem n11344_0_0j9 : SpanFeatureComponent (atomOwner ⟨11344,by decide⟩) 139 (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11344_0_0v (by simp) n11344_0_0t9
private theorem n11344_0_0j4 : SpanFeatureComponent (atomOwner ⟨11344,by decide⟩) 139 (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11344_valid endpointValue11345_valid endpointPass11344_4
private theorem n11344_0_0j10 : SpanFeatureComponent (atomOwner ⟨11344,by decide⟩) 139 (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11344_valid endpointValue11345_valid endpointPass11344_10
theorem atomReplay11344 : Numerics.SpanFeatureBounds (atomOwner ⟨11344,by decide⟩) (atomSpan ⟨11344,by decide⟩) (atomLeft ⟨11344,by decide⟩) (atomRight ⟨11344,by decide⟩) := by
  have hs : atomSpan ⟨11344,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11344,by decide⟩ = (⟨788628391,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11344,by decide⟩ = (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11344_0_0j0
  · exact n11344_0_0j1
  · exact n11344_0_0j2
  · exact n11344_0_0j3
  · exact n11344_0_0j4
  · exact n11344_0_0j5
  · exact n11344_0_0j6
  · exact n11344_0_0j7
  · exact n11344_0_0j8
  · exact n11344_0_0j9
  · exact n11344_0_0j10
private theorem n11345_0_0j0 : SpanFeatureComponent (atomOwner ⟨11345,by decide⟩) 139 (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) (⟨98581057,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11345_0_0v (by simp) n11345_0_0t0
private theorem n11345_0_0j1 : SpanFeatureComponent (atomOwner ⟨11345,by decide⟩) 139 (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) (⟨98581057,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11345_0_0v (by simp) n11345_0_0t1
private theorem n11345_0_0j2 : SpanFeatureComponent (atomOwner ⟨11345,by decide⟩) 139 (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) (⟨98581057,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11345_0_0v (by simp) n11345_0_0t2
private theorem n11345_0_0j3 : SpanFeatureComponent (atomOwner ⟨11345,by decide⟩) 139 (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) (⟨98581057,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11345_0_0v (by simp) n11345_0_0t3
private theorem n11345_0_0j5 : SpanFeatureComponent (atomOwner ⟨11345,by decide⟩) 139 (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) (⟨98581057,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11345_0_0v (by simp) n11345_0_0t5
private theorem n11345_0_0j6 : SpanFeatureComponent (atomOwner ⟨11345,by decide⟩) 139 (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) (⟨98581057,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11345_0_0v (fun _ => activeSpan139) n11345_0_0t6
private theorem n11345_0_0j7 : SpanFeatureComponent (atomOwner ⟨11345,by decide⟩) 139 (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) (⟨98581057,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11345_0_0v (by simp) n11345_0_0t7
private theorem n11345_0_0j8 : SpanFeatureComponent (atomOwner ⟨11345,by decide⟩) 139 (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) (⟨98581057,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11345_0_0v (by simp) n11345_0_0t8
private theorem n11345_0_0j9 : SpanFeatureComponent (atomOwner ⟨11345,by decide⟩) 139 (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) (⟨98581057,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11345_0_0v (by simp) n11345_0_0t9
private theorem n11345_0_0j4 : SpanFeatureComponent (atomOwner ⟨11345,by decide⟩) 139 (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) (⟨98581057,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11345_valid endpointValue11346_valid endpointPass11345_4
private theorem n11345_0_0j10 : SpanFeatureComponent (atomOwner ⟨11345,by decide⟩) 139 (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) (⟨98581057,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11345_valid endpointValue11346_valid endpointPass11345_10
theorem atomReplay11345 : Numerics.SpanFeatureBounds (atomOwner ⟨11345,by decide⟩) (atomSpan ⟨11345,by decide⟩) (atomLeft ⟨11345,by decide⟩) (atomRight ⟨11345,by decide⟩) := by
  have hs : atomSpan ⟨11345,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11345,by decide⟩ = (⟨1168353207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11345,by decide⟩ = (⟨98581057,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11345_0_0j0
  · exact n11345_0_0j1
  · exact n11345_0_0j2
  · exact n11345_0_0j3
  · exact n11345_0_0j4
  · exact n11345_0_0j5
  · exact n11345_0_0j6
  · exact n11345_0_0j7
  · exact n11345_0_0j8
  · exact n11345_0_0j9
  · exact n11345_0_0j10
private theorem n11346_0_0j0 : SpanFeatureComponent (atomOwner ⟨11346,by decide⟩) 139 (⟨98581057,141557760,by decide,by decide⟩ : ℚ) (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11346_0_0v (by simp) n11346_0_0t0
private theorem n11346_0_0j1 : SpanFeatureComponent (atomOwner ⟨11346,by decide⟩) 139 (⟨98581057,141557760,by decide,by decide⟩ : ℚ) (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11346_0_0v (by simp) n11346_0_0t1
private theorem n11346_0_0j2 : SpanFeatureComponent (atomOwner ⟨11346,by decide⟩) 139 (⟨98581057,141557760,by decide,by decide⟩ : ℚ) (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11346_0_0v (by simp) n11346_0_0t2
private theorem n11346_0_0j3 : SpanFeatureComponent (atomOwner ⟨11346,by decide⟩) 139 (⟨98581057,141557760,by decide,by decide⟩ : ℚ) (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11346_0_0v (by simp) n11346_0_0t3
private theorem n11346_0_0j5 : SpanFeatureComponent (atomOwner ⟨11346,by decide⟩) 139 (⟨98581057,141557760,by decide,by decide⟩ : ℚ) (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11346_0_0v (by simp) n11346_0_0t5
private theorem n11346_0_0j6 : SpanFeatureComponent (atomOwner ⟨11346,by decide⟩) 139 (⟨98581057,141557760,by decide,by decide⟩ : ℚ) (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11346_0_0v (fun _ => activeSpan139) n11346_0_0t6
private theorem n11346_0_0j7 : SpanFeatureComponent (atomOwner ⟨11346,by decide⟩) 139 (⟨98581057,141557760,by decide,by decide⟩ : ℚ) (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11346_0_0v (by simp) n11346_0_0t7
private theorem n11346_0_0j8 : SpanFeatureComponent (atomOwner ⟨11346,by decide⟩) 139 (⟨98581057,141557760,by decide,by decide⟩ : ℚ) (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11346_0_0v (by simp) n11346_0_0t8
private theorem n11346_0_0j9 : SpanFeatureComponent (atomOwner ⟨11346,by decide⟩) 139 (⟨98581057,141557760,by decide,by decide⟩ : ℚ) (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11346_0_0v (by simp) n11346_0_0t9
private theorem n11346_0_0j4 : SpanFeatureComponent (atomOwner ⟨11346,by decide⟩) 139 (⟨98581057,141557760,by decide,by decide⟩ : ℚ) (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11346_valid endpointValue11347_valid endpointPass11346_4
private theorem n11346_0_0j10 : SpanFeatureComponent (atomOwner ⟨11346,by decide⟩) 139 (⟨98581057,141557760,by decide,by decide⟩ : ℚ) (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11346_valid endpointValue11347_valid endpointPass11346_10
theorem atomReplay11346 : Numerics.SpanFeatureBounds (atomOwner ⟨11346,by decide⟩) (atomSpan ⟨11346,by decide⟩) (atomLeft ⟨11346,by decide⟩) (atomRight ⟨11346,by decide⟩) := by
  have hs : atomSpan ⟨11346,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11346,by decide⟩ = (⟨98581057,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11346,by decide⟩ = (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11346_0_0j0
  · exact n11346_0_0j1
  · exact n11346_0_0j2
  · exact n11346_0_0j3
  · exact n11346_0_0j4
  · exact n11346_0_0j5
  · exact n11346_0_0j6
  · exact n11346_0_0j7
  · exact n11346_0_0j8
  · exact n11346_0_0j9
  · exact n11346_0_0j10
private theorem n11347_0_0j0 : SpanFeatureComponent (atomOwner ⟨11347,by decide⟩) 139 (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) (⟨146049739,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11347_0_0v (by simp) n11347_0_0t0
private theorem n11347_0_0j1 : SpanFeatureComponent (atomOwner ⟨11347,by decide⟩) 139 (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) (⟨146049739,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11347_0_0v (by simp) n11347_0_0t1
private theorem n11347_0_0j2 : SpanFeatureComponent (atomOwner ⟨11347,by decide⟩) 139 (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) (⟨146049739,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11347_0_0v (by simp) n11347_0_0t2
private theorem n11347_0_0j3 : SpanFeatureComponent (atomOwner ⟨11347,by decide⟩) 139 (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) (⟨146049739,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11347_0_0v (by simp) n11347_0_0t3
private theorem n11347_0_0j5 : SpanFeatureComponent (atomOwner ⟨11347,by decide⟩) 139 (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) (⟨146049739,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11347_0_0v (by simp) n11347_0_0t5
private theorem n11347_0_0j6 : SpanFeatureComponent (atomOwner ⟨11347,by decide⟩) 139 (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) (⟨146049739,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11347_0_0v (fun _ => activeSpan139) n11347_0_0t6
private theorem n11347_0_0j7 : SpanFeatureComponent (atomOwner ⟨11347,by decide⟩) 139 (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) (⟨146049739,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11347_0_0v (by simp) n11347_0_0t7
private theorem n11347_0_0j8 : SpanFeatureComponent (atomOwner ⟨11347,by decide⟩) 139 (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) (⟨146049739,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11347_0_0v (by simp) n11347_0_0t8
private theorem n11347_0_0j9 : SpanFeatureComponent (atomOwner ⟨11347,by decide⟩) 139 (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) (⟨146049739,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11347_0_0v (by simp) n11347_0_0t9
private theorem n11347_0_0j4 : SpanFeatureComponent (atomOwner ⟨11347,by decide⟩) 139 (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) (⟨146049739,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11347_valid endpointValue11348_valid endpointPass11347_4
private theorem n11347_0_0j10 : SpanFeatureComponent (atomOwner ⟨11347,by decide⟩) 139 (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) (⟨146049739,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11347_valid endpointValue11348_valid endpointPass11347_10
theorem atomReplay11347 : Numerics.SpanFeatureBounds (atomOwner ⟨11347,by decide⟩) (atomSpan ⟨11347,by decide⟩) (atomLeft ⟨11347,by decide⟩) (atomRight ⟨11347,by decide⟩) := by
  have hs : atomSpan ⟨11347,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11347,by decide⟩ = (⟨31546340587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11347,by decide⟩ = (⟨146049739,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11347_0_0j0
  · exact n11347_0_0j1
  · exact n11347_0_0j2
  · exact n11347_0_0j3
  · exact n11347_0_0j4
  · exact n11347_0_0j5
  · exact n11347_0_0j6
  · exact n11347_0_0j7
  · exact n11347_0_0j8
  · exact n11347_0_0j9
  · exact n11347_0_0j10
private theorem n11348_0_0j0 : SpanFeatureComponent (atomOwner ⟨11348,by decide⟩) 139 (⟨146049739,209715200,by decide,by decide⟩ : ℚ) (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11348_0_0v (by simp) n11348_0_0t0
private theorem n11348_0_0j1 : SpanFeatureComponent (atomOwner ⟨11348,by decide⟩) 139 (⟨146049739,209715200,by decide,by decide⟩ : ℚ) (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11348_0_0v (by simp) n11348_0_0t1
private theorem n11348_0_0j2 : SpanFeatureComponent (atomOwner ⟨11348,by decide⟩) 139 (⟨146049739,209715200,by decide,by decide⟩ : ℚ) (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11348_0_0v (by simp) n11348_0_0t2
private theorem n11348_0_0j3 : SpanFeatureComponent (atomOwner ⟨11348,by decide⟩) 139 (⟨146049739,209715200,by decide,by decide⟩ : ℚ) (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11348_0_0v (by simp) n11348_0_0t3
private theorem n11348_0_0j5 : SpanFeatureComponent (atomOwner ⟨11348,by decide⟩) 139 (⟨146049739,209715200,by decide,by decide⟩ : ℚ) (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11348_0_0v (by simp) n11348_0_0t5
private theorem n11348_0_0j6 : SpanFeatureComponent (atomOwner ⟨11348,by decide⟩) 139 (⟨146049739,209715200,by decide,by decide⟩ : ℚ) (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11348_0_0v (fun _ => activeSpan139) n11348_0_0t6
private theorem n11348_0_0j7 : SpanFeatureComponent (atomOwner ⟨11348,by decide⟩) 139 (⟨146049739,209715200,by decide,by decide⟩ : ℚ) (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11348_0_0v (by simp) n11348_0_0t7
private theorem n11348_0_0j8 : SpanFeatureComponent (atomOwner ⟨11348,by decide⟩) 139 (⟨146049739,209715200,by decide,by decide⟩ : ℚ) (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11348_0_0v (by simp) n11348_0_0t8
private theorem n11348_0_0j9 : SpanFeatureComponent (atomOwner ⟨11348,by decide⟩) 139 (⟨146049739,209715200,by decide,by decide⟩ : ℚ) (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11348_0_0v (by simp) n11348_0_0t9
private theorem n11348_0_0j4 : SpanFeatureComponent (atomOwner ⟨11348,by decide⟩) 139 (⟨146049739,209715200,by decide,by decide⟩ : ℚ) (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11348_valid endpointValue11349_valid endpointPass11348_4
private theorem n11348_0_0j10 : SpanFeatureComponent (atomOwner ⟨11348,by decide⟩) 139 (⟨146049739,209715200,by decide,by decide⟩ : ℚ) (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11348_valid endpointValue11349_valid endpointPass11348_10
theorem atomReplay11348 : Numerics.SpanFeatureBounds (atomOwner ⟨11348,by decide⟩) (atomSpan ⟨11348,by decide⟩) (atomLeft ⟨11348,by decide⟩) (atomRight ⟨11348,by decide⟩) := by
  have hs : atomSpan ⟨11348,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11348,by decide⟩ = (⟨146049739,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11348,by decide⟩ = (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11348_0_0j0
  · exact n11348_0_0j1
  · exact n11348_0_0j2
  · exact n11348_0_0j3
  · exact n11348_0_0j4
  · exact n11348_0_0j5
  · exact n11348_0_0j6
  · exact n11348_0_0j7
  · exact n11348_0_0j8
  · exact n11348_0_0j9
  · exact n11348_0_0j10
private theorem n11349_0_0j0 : SpanFeatureComponent (atomOwner ⟨11349,by decide⟩) 139 (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) (⟨7702039,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11349_0_0v (by simp) n11349_0_0t0
private theorem n11349_0_0j1 : SpanFeatureComponent (atomOwner ⟨11349,by decide⟩) 139 (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) (⟨7702039,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11349_0_0v (by simp) n11349_0_0t1
private theorem n11349_0_0j2 : SpanFeatureComponent (atomOwner ⟨11349,by decide⟩) 139 (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) (⟨7702039,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11349_0_0v (by simp) n11349_0_0t2
private theorem n11349_0_0j3 : SpanFeatureComponent (atomOwner ⟨11349,by decide⟩) 139 (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) (⟨7702039,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11349_0_0v (by simp) n11349_0_0t3
private theorem n11349_0_0j5 : SpanFeatureComponent (atomOwner ⟨11349,by decide⟩) 139 (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) (⟨7702039,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11349_0_0v (by simp) n11349_0_0t5
private theorem n11349_0_0j6 : SpanFeatureComponent (atomOwner ⟨11349,by decide⟩) 139 (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) (⟨7702039,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11349_0_0v (fun _ => activeSpan139) n11349_0_0t6
private theorem n11349_0_0j7 : SpanFeatureComponent (atomOwner ⟨11349,by decide⟩) 139 (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) (⟨7702039,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11349_0_0v (by simp) n11349_0_0t7
private theorem n11349_0_0j8 : SpanFeatureComponent (atomOwner ⟨11349,by decide⟩) 139 (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) (⟨7702039,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11349_0_0v (by simp) n11349_0_0t8
private theorem n11349_0_0j9 : SpanFeatureComponent (atomOwner ⟨11349,by decide⟩) 139 (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) (⟨7702039,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11349_0_0v (by simp) n11349_0_0t9
private theorem n11349_0_0j4 : SpanFeatureComponent (atomOwner ⟨11349,by decide⟩) 139 (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) (⟨7702039,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11349_valid endpointValue11350_valid endpointPass11349_4
private theorem n11349_0_0j10 : SpanFeatureComponent (atomOwner ⟨11349,by decide⟩) 139 (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) (⟨7702039,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11349_valid endpointValue11350_valid endpointPass11349_10
theorem atomReplay11349 : Numerics.SpanFeatureBounds (atomOwner ⟨11349,by decide⟩) (atomSpan ⟨11349,by decide⟩) (atomLeft ⟨11349,by decide⟩) (atomRight ⟨11349,by decide⟩) := by
  have hs : atomSpan ⟨11349,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11349,by decide⟩ = (⟨6309429469,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11349,by decide⟩ = (⟨7702039,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11349_0_0j0
  · exact n11349_0_0j1
  · exact n11349_0_0j2
  · exact n11349_0_0j3
  · exact n11349_0_0j4
  · exact n11349_0_0j5
  · exact n11349_0_0j6
  · exact n11349_0_0j7
  · exact n11349_0_0j8
  · exact n11349_0_0j9
  · exact n11349_0_0j10
private theorem n11350_0_0j0 : SpanFeatureComponent (atomOwner ⟨11350,by decide⟩) 139 (⟨7702039,11059200,by decide,by decide⟩ : ℚ) (⟨233688569,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11350_0_0v (by simp) n11350_0_0t0
private theorem n11350_0_0j1 : SpanFeatureComponent (atomOwner ⟨11350,by decide⟩) 139 (⟨7702039,11059200,by decide,by decide⟩ : ℚ) (⟨233688569,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11350_0_0v (by simp) n11350_0_0t1
private theorem n11350_0_0j2 : SpanFeatureComponent (atomOwner ⟨11350,by decide⟩) 139 (⟨7702039,11059200,by decide,by decide⟩ : ℚ) (⟨233688569,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11350_0_0v (by simp) n11350_0_0t2
private theorem n11350_0_0j3 : SpanFeatureComponent (atomOwner ⟨11350,by decide⟩) 139 (⟨7702039,11059200,by decide,by decide⟩ : ℚ) (⟨233688569,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11350_0_0v (by simp) n11350_0_0t3
private theorem n11350_0_0j5 : SpanFeatureComponent (atomOwner ⟨11350,by decide⟩) 139 (⟨7702039,11059200,by decide,by decide⟩ : ℚ) (⟨233688569,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11350_0_0v (by simp) n11350_0_0t5
private theorem n11350_0_0j6 : SpanFeatureComponent (atomOwner ⟨11350,by decide⟩) 139 (⟨7702039,11059200,by decide,by decide⟩ : ℚ) (⟨233688569,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11350_0_0v (fun _ => activeSpan139) n11350_0_0t6
private theorem n11350_0_0j7 : SpanFeatureComponent (atomOwner ⟨11350,by decide⟩) 139 (⟨7702039,11059200,by decide,by decide⟩ : ℚ) (⟨233688569,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11350_0_0v (by simp) n11350_0_0t7
private theorem n11350_0_0j8 : SpanFeatureComponent (atomOwner ⟨11350,by decide⟩) 139 (⟨7702039,11059200,by decide,by decide⟩ : ℚ) (⟨233688569,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11350_0_0v (by simp) n11350_0_0t8
private theorem n11350_0_0j9 : SpanFeatureComponent (atomOwner ⟨11350,by decide⟩) 139 (⟨7702039,11059200,by decide,by decide⟩ : ℚ) (⟨233688569,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11350_0_0v (by simp) n11350_0_0t9
private theorem n11350_0_0j4 : SpanFeatureComponent (atomOwner ⟨11350,by decide⟩) 139 (⟨7702039,11059200,by decide,by decide⟩ : ℚ) (⟨233688569,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11350_valid endpointValue11351_valid endpointPass11350_4
private theorem n11350_0_0j10 : SpanFeatureComponent (atomOwner ⟨11350,by decide⟩) 139 (⟨7702039,11059200,by decide,by decide⟩ : ℚ) (⟨233688569,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11350_valid endpointValue11351_valid endpointPass11350_10
theorem atomReplay11350 : Numerics.SpanFeatureBounds (atomOwner ⟨11350,by decide⟩) (atomSpan ⟨11350,by decide⟩) (atomLeft ⟨11350,by decide⟩) (atomRight ⟨11350,by decide⟩) := by
  have hs : atomSpan ⟨11350,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11350,by decide⟩ = (⟨7702039,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11350,by decide⟩ = (⟨233688569,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11350_0_0j0
  · exact n11350_0_0j1
  · exact n11350_0_0j2
  · exact n11350_0_0j3
  · exact n11350_0_0j4
  · exact n11350_0_0j5
  · exact n11350_0_0j6
  · exact n11350_0_0j7
  · exact n11350_0_0j8
  · exact n11350_0_0j9
  · exact n11350_0_0j10
private theorem n11351_0_0j0 : SpanFeatureComponent (atomOwner ⟨11351,by decide⟩) 139 (⟨233688569,335544320,by decide,by decide⟩ : ℚ) (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11351_0_0v (by simp) n11351_0_0t0
private theorem n11351_0_0j1 : SpanFeatureComponent (atomOwner ⟨11351,by decide⟩) 139 (⟨233688569,335544320,by decide,by decide⟩ : ℚ) (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11351_0_0v (by simp) n11351_0_0t1
private theorem n11351_0_0j2 : SpanFeatureComponent (atomOwner ⟨11351,by decide⟩) 139 (⟨233688569,335544320,by decide,by decide⟩ : ℚ) (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11351_0_0v (by simp) n11351_0_0t2
private theorem n11351_0_0j3 : SpanFeatureComponent (atomOwner ⟨11351,by decide⟩) 139 (⟨233688569,335544320,by decide,by decide⟩ : ℚ) (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11351_0_0v (by simp) n11351_0_0t3
private theorem n11351_0_0j5 : SpanFeatureComponent (atomOwner ⟨11351,by decide⟩) 139 (⟨233688569,335544320,by decide,by decide⟩ : ℚ) (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11351_0_0v (by simp) n11351_0_0t5
private theorem n11351_0_0j6 : SpanFeatureComponent (atomOwner ⟨11351,by decide⟩) 139 (⟨233688569,335544320,by decide,by decide⟩ : ℚ) (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11351_0_0v (fun _ => activeSpan139) n11351_0_0t6
private theorem n11351_0_0j7 : SpanFeatureComponent (atomOwner ⟨11351,by decide⟩) 139 (⟨233688569,335544320,by decide,by decide⟩ : ℚ) (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11351_0_0v (by simp) n11351_0_0t7
private theorem n11351_0_0j8 : SpanFeatureComponent (atomOwner ⟨11351,by decide⟩) 139 (⟨233688569,335544320,by decide,by decide⟩ : ℚ) (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11351_0_0v (by simp) n11351_0_0t8
private theorem n11351_0_0j9 : SpanFeatureComponent (atomOwner ⟨11351,by decide⟩) 139 (⟨233688569,335544320,by decide,by decide⟩ : ℚ) (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11351_0_0v (by simp) n11351_0_0t9
private theorem n11351_0_0j4 : SpanFeatureComponent (atomOwner ⟨11351,by decide⟩) 139 (⟨233688569,335544320,by decide,by decide⟩ : ℚ) (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11351_valid endpointValue11352_valid endpointPass11351_4
private theorem n11351_0_0j10 : SpanFeatureComponent (atomOwner ⟨11351,by decide⟩) 139 (⟨233688569,335544320,by decide,by decide⟩ : ℚ) (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11351_valid endpointValue11352_valid endpointPass11351_10
theorem atomReplay11351 : Numerics.SpanFeatureBounds (atomOwner ⟨11351,by decide⟩) (atomSpan ⟨11351,by decide⟩) (atomLeft ⟨11351,by decide⟩) (atomRight ⟨11351,by decide⟩) := by
  have hs : atomSpan ⟨11351,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11351,by decide⟩ = (⟨233688569,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11351,by decide⟩ = (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11351_0_0j0
  · exact n11351_0_0j1
  · exact n11351_0_0j2
  · exact n11351_0_0j3
  · exact n11351_0_0j4
  · exact n11351_0_0j5
  · exact n11351_0_0j6
  · exact n11351_0_0j7
  · exact n11351_0_0j8
  · exact n11351_0_0j9
  · exact n11351_0_0j10
private theorem n11352_0_0j0 : SpanFeatureComponent (atomOwner ⟨11352,by decide⟩) 139 (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11352_0_0v (by simp) n11352_0_0t0
private theorem n11352_0_0j1 : SpanFeatureComponent (atomOwner ⟨11352,by decide⟩) 139 (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11352_0_0v (by simp) n11352_0_0t1
private theorem n11352_0_0j2 : SpanFeatureComponent (atomOwner ⟨11352,by decide⟩) 139 (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11352_0_0v (by simp) n11352_0_0t2
private theorem n11352_0_0j3 : SpanFeatureComponent (atomOwner ⟨11352,by decide⟩) 139 (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11352_0_0v (by simp) n11352_0_0t3
private theorem n11352_0_0j5 : SpanFeatureComponent (atomOwner ⟨11352,by decide⟩) 139 (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11352_0_0v (by simp) n11352_0_0t5
private theorem n11352_0_0j6 : SpanFeatureComponent (atomOwner ⟨11352,by decide⟩) 139 (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11352_0_0v (fun _ => activeSpan139) n11352_0_0t6
private theorem n11352_0_0j7 : SpanFeatureComponent (atomOwner ⟨11352,by decide⟩) 139 (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11352_0_0v (by simp) n11352_0_0t7
private theorem n11352_0_0j8 : SpanFeatureComponent (atomOwner ⟨11352,by decide⟩) 139 (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11352_0_0v (by simp) n11352_0_0t8
private theorem n11352_0_0j9 : SpanFeatureComponent (atomOwner ⟨11352,by decide⟩) 139 (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11352_0_0v (by simp) n11352_0_0t9
private theorem n11352_0_0j4 : SpanFeatureComponent (atomOwner ⟨11352,by decide⟩) 139 (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11352_valid endpointValue11353_valid endpointPass11352_4
private theorem n11352_0_0j10 : SpanFeatureComponent (atomOwner ⟨11352,by decide⟩) 139 (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11352_valid endpointValue11353_valid endpointPass11352_10
theorem atomReplay11352 : Numerics.SpanFeatureBounds (atomOwner ⟨11352,by decide⟩) (atomSpan ⟨11352,by decide⟩) (atomLeft ⟨11352,by decide⟩) (atomRight ⟨11352,by decide⟩) := by
  have hs : atomSpan ⟨11352,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11352,by decide⟩ = (⟨3943545319,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11352,by decide⟩ = (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11352_0_0j0
  · exact n11352_0_0j1
  · exact n11352_0_0j2
  · exact n11352_0_0j3
  · exact n11352_0_0j4
  · exact n11352_0_0j5
  · exact n11352_0_0j6
  · exact n11352_0_0j7
  · exact n11352_0_0j8
  · exact n11352_0_0j9
  · exact n11352_0_0j10
private theorem n11353_0_0j0 : SpanFeatureComponent (atomOwner ⟨11353,by decide⟩) 139 (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) (⟨730305,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11353_0_0v (by simp) n11353_0_0t0
private theorem n11353_0_0j1 : SpanFeatureComponent (atomOwner ⟨11353,by decide⟩) 139 (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) (⟨730305,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11353_0_0v (by simp) n11353_0_0t1
private theorem n11353_0_0j2 : SpanFeatureComponent (atomOwner ⟨11353,by decide⟩) 139 (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) (⟨730305,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11353_0_0v (by simp) n11353_0_0t2
private theorem n11353_0_0j3 : SpanFeatureComponent (atomOwner ⟨11353,by decide⟩) 139 (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) (⟨730305,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11353_0_0v (by simp) n11353_0_0t3
private theorem n11353_0_0j5 : SpanFeatureComponent (atomOwner ⟨11353,by decide⟩) 139 (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) (⟨730305,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11353_0_0v (by simp) n11353_0_0t5
private theorem n11353_0_0j6 : SpanFeatureComponent (atomOwner ⟨11353,by decide⟩) 139 (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) (⟨730305,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11353_0_0v (fun _ => activeSpan139) n11353_0_0t6
private theorem n11353_0_0j7 : SpanFeatureComponent (atomOwner ⟨11353,by decide⟩) 139 (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) (⟨730305,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11353_0_0v (by simp) n11353_0_0t7
private theorem n11353_0_0j8 : SpanFeatureComponent (atomOwner ⟨11353,by decide⟩) 139 (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) (⟨730305,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11353_0_0v (by simp) n11353_0_0t8
private theorem n11353_0_0j9 : SpanFeatureComponent (atomOwner ⟨11353,by decide⟩) 139 (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) (⟨730305,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11353_0_0v (by simp) n11353_0_0t9
private theorem n11353_0_0j4 : SpanFeatureComponent (atomOwner ⟨11353,by decide⟩) 139 (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) (⟨730305,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11353_valid endpointValue11354_valid endpointPass11353_4
private theorem n11353_0_0j10 : SpanFeatureComponent (atomOwner ⟨11353,by decide⟩) 139 (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) (⟨730305,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11353_valid endpointValue11354_valid endpointPass11353_10
theorem atomReplay11353 : Numerics.SpanFeatureBounds (atomOwner ⟨11353,by decide⟩) (atomSpan ⟨11353,by decide⟩) (atomLeft ⟨11353,by decide⟩) (atomRight ⟨11353,by decide⟩) := by
  have hs : atomSpan ⟨11353,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11353,by decide⟩ = (⟨31548768949,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11353,by decide⟩ = (⟨730305,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11353_0_0j0
  · exact n11353_0_0j1
  · exact n11353_0_0j2
  · exact n11353_0_0j3
  · exact n11353_0_0j4
  · exact n11353_0_0j5
  · exact n11353_0_0j6
  · exact n11353_0_0j7
  · exact n11353_0_0j8
  · exact n11353_0_0j9
  · exact n11353_0_0j10
private theorem n11354_0_0j0 : SpanFeatureComponent (atomOwner ⟨11354,by decide⟩) 139 (⟨730305,1048576,by decide,by decide⟩ : ℚ) (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11354_0_0v (by simp) n11354_0_0t0
private theorem n11354_0_0j1 : SpanFeatureComponent (atomOwner ⟨11354,by decide⟩) 139 (⟨730305,1048576,by decide,by decide⟩ : ℚ) (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11354_0_0v (by simp) n11354_0_0t1
private theorem n11354_0_0j2 : SpanFeatureComponent (atomOwner ⟨11354,by decide⟩) 139 (⟨730305,1048576,by decide,by decide⟩ : ℚ) (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11354_0_0v (by simp) n11354_0_0t2
private theorem n11354_0_0j3 : SpanFeatureComponent (atomOwner ⟨11354,by decide⟩) 139 (⟨730305,1048576,by decide,by decide⟩ : ℚ) (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11354_0_0v (by simp) n11354_0_0t3
private theorem n11354_0_0j5 : SpanFeatureComponent (atomOwner ⟨11354,by decide⟩) 139 (⟨730305,1048576,by decide,by decide⟩ : ℚ) (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11354_0_0v (by simp) n11354_0_0t5
private theorem n11354_0_0j6 : SpanFeatureComponent (atomOwner ⟨11354,by decide⟩) 139 (⟨730305,1048576,by decide,by decide⟩ : ℚ) (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11354_0_0v (fun _ => activeSpan139) n11354_0_0t6
private theorem n11354_0_0j7 : SpanFeatureComponent (atomOwner ⟨11354,by decide⟩) 139 (⟨730305,1048576,by decide,by decide⟩ : ℚ) (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11354_0_0v (by simp) n11354_0_0t7
private theorem n11354_0_0j8 : SpanFeatureComponent (atomOwner ⟨11354,by decide⟩) 139 (⟨730305,1048576,by decide,by decide⟩ : ℚ) (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11354_0_0v (by simp) n11354_0_0t8
private theorem n11354_0_0j9 : SpanFeatureComponent (atomOwner ⟨11354,by decide⟩) 139 (⟨730305,1048576,by decide,by decide⟩ : ℚ) (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11354_0_0v (by simp) n11354_0_0t9
private theorem n11354_0_0j4 : SpanFeatureComponent (atomOwner ⟨11354,by decide⟩) 139 (⟨730305,1048576,by decide,by decide⟩ : ℚ) (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11354_valid endpointValue11355_valid endpointPass11354_4
private theorem n11354_0_0j10 : SpanFeatureComponent (atomOwner ⟨11354,by decide⟩) 139 (⟨730305,1048576,by decide,by decide⟩ : ℚ) (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11354_valid endpointValue11355_valid endpointPass11354_10
theorem atomReplay11354 : Numerics.SpanFeatureBounds (atomOwner ⟨11354,by decide⟩) (atomSpan ⟨11354,by decide⟩) (atomLeft ⟨11354,by decide⟩) (atomRight ⟨11354,by decide⟩) := by
  have hs : atomSpan ⟨11354,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11354,by decide⟩ = (⟨730305,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11354,by decide⟩ = (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11354_0_0j0
  · exact n11354_0_0j1
  · exact n11354_0_0j2
  · exact n11354_0_0j3
  · exact n11354_0_0j4
  · exact n11354_0_0j5
  · exact n11354_0_0j6
  · exact n11354_0_0j7
  · exact n11354_0_0j8
  · exact n11354_0_0j9
  · exact n11354_0_0j10
private theorem n11355_0_0j0 : SpanFeatureComponent (atomOwner ⟨11355,by decide⟩) 139 (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11355_0_0v (by simp) n11355_0_0t0
private theorem n11355_0_0j1 : SpanFeatureComponent (atomOwner ⟨11355,by decide⟩) 139 (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11355_0_0v (by simp) n11355_0_0t1
private theorem n11355_0_0j2 : SpanFeatureComponent (atomOwner ⟨11355,by decide⟩) 139 (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11355_0_0v (by simp) n11355_0_0t2
private theorem n11355_0_0j3 : SpanFeatureComponent (atomOwner ⟨11355,by decide⟩) 139 (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11355_0_0v (by simp) n11355_0_0t3
private theorem n11355_0_0j5 : SpanFeatureComponent (atomOwner ⟨11355,by decide⟩) 139 (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11355_0_0v (by simp) n11355_0_0t5
private theorem n11355_0_0j6 : SpanFeatureComponent (atomOwner ⟨11355,by decide⟩) 139 (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11355_0_0v (fun _ => activeSpan139) n11355_0_0t6
private theorem n11355_0_0j7 : SpanFeatureComponent (atomOwner ⟨11355,by decide⟩) 139 (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11355_0_0v (by simp) n11355_0_0t7
private theorem n11355_0_0j8 : SpanFeatureComponent (atomOwner ⟨11355,by decide⟩) 139 (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11355_0_0v (by simp) n11355_0_0t8
private theorem n11355_0_0j9 : SpanFeatureComponent (atomOwner ⟨11355,by decide⟩) 139 (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11355_0_0v (by simp) n11355_0_0t9
private theorem n11355_0_0j4 : SpanFeatureComponent (atomOwner ⟨11355,by decide⟩) 139 (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11355_valid endpointValue11356_valid endpointPass11355_4
private theorem n11355_0_0j10 : SpanFeatureComponent (atomOwner ⟨11355,by decide⟩) 139 (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11355_valid endpointValue11356_valid endpointPass11355_10
theorem atomReplay11355 : Numerics.SpanFeatureBounds (atomOwner ⟨11355,by decide⟩) (atomSpan ⟨11355,by decide⟩) (atomLeft ⟨11355,by decide⟩) (atomRight ⟨11355,by decide⟩) := by
  have hs : atomSpan ⟨11355,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11355,by decide⟩ = (⟨31549583699,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11355,by decide⟩ = (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11355_0_0j0
  · exact n11355_0_0j1
  · exact n11355_0_0j2
  · exact n11355_0_0j3
  · exact n11355_0_0j4
  · exact n11355_0_0j5
  · exact n11355_0_0j6
  · exact n11355_0_0j7
  · exact n11355_0_0j8
  · exact n11355_0_0j9
  · exact n11355_0_0j10
private theorem n11356_0_0j0 : SpanFeatureComponent (atomOwner ⟨11356,by decide⟩) 139 (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11356_0_0v (by simp) n11356_0_0t0
private theorem n11356_0_0j1 : SpanFeatureComponent (atomOwner ⟨11356,by decide⟩) 139 (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11356_0_0v (by simp) n11356_0_0t1
private theorem n11356_0_0j2 : SpanFeatureComponent (atomOwner ⟨11356,by decide⟩) 139 (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11356_0_0v (by simp) n11356_0_0t2
private theorem n11356_0_0j3 : SpanFeatureComponent (atomOwner ⟨11356,by decide⟩) 139 (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11356_0_0v (by simp) n11356_0_0t3
private theorem n11356_0_0j5 : SpanFeatureComponent (atomOwner ⟨11356,by decide⟩) 139 (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11356_0_0v (by simp) n11356_0_0t5
private theorem n11356_0_0j6 : SpanFeatureComponent (atomOwner ⟨11356,by decide⟩) 139 (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11356_0_0v (fun _ => activeSpan139) n11356_0_0t6
private theorem n11356_0_0j7 : SpanFeatureComponent (atomOwner ⟨11356,by decide⟩) 139 (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11356_0_0v (by simp) n11356_0_0t7
private theorem n11356_0_0j8 : SpanFeatureComponent (atomOwner ⟨11356,by decide⟩) 139 (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11356_0_0v (by simp) n11356_0_0t8
private theorem n11356_0_0j9 : SpanFeatureComponent (atomOwner ⟨11356,by decide⟩) 139 (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11356_0_0v (by simp) n11356_0_0t9
private theorem n11356_0_0j4 : SpanFeatureComponent (atomOwner ⟨11356,by decide⟩) 139 (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11356_valid endpointValue11357_valid endpointPass11356_4
private theorem n11356_0_0j10 : SpanFeatureComponent (atomOwner ⟨11356,by decide⟩) 139 (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11356_valid endpointValue11357_valid endpointPass11356_10
theorem atomReplay11356 : Numerics.SpanFeatureBounds (atomOwner ⟨11356,by decide⟩) (atomSpan ⟨11356,by decide⟩) (atomLeft ⟨11356,by decide⟩) (atomRight ⟨11356,by decide⟩) := by
  have hs : atomSpan ⟨11356,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11356,by decide⟩ = (⟨788749801,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11356,by decide⟩ = (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11356_0_0j0
  · exact n11356_0_0j1
  · exact n11356_0_0j2
  · exact n11356_0_0j3
  · exact n11356_0_0j4
  · exact n11356_0_0j5
  · exact n11356_0_0j6
  · exact n11356_0_0j7
  · exact n11356_0_0j8
  · exact n11356_0_0j9
  · exact n11356_0_0j10
private theorem n11357_0_0j0 : SpanFeatureComponent (atomOwner ⟨11357,by decide⟩) 139 (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) (⟨61622677,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11357_0_0v (by simp) n11357_0_0t0
private theorem n11357_0_0j1 : SpanFeatureComponent (atomOwner ⟨11357,by decide⟩) 139 (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) (⟨61622677,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11357_0_0v (by simp) n11357_0_0t1
private theorem n11357_0_0j2 : SpanFeatureComponent (atomOwner ⟨11357,by decide⟩) 139 (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) (⟨61622677,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11357_0_0v (by simp) n11357_0_0t2
private theorem n11357_0_0j3 : SpanFeatureComponent (atomOwner ⟨11357,by decide⟩) 139 (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) (⟨61622677,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11357_0_0v (by simp) n11357_0_0t3
private theorem n11357_0_0j5 : SpanFeatureComponent (atomOwner ⟨11357,by decide⟩) 139 (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) (⟨61622677,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11357_0_0v (by simp) n11357_0_0t5
private theorem n11357_0_0j6 : SpanFeatureComponent (atomOwner ⟨11357,by decide⟩) 139 (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) (⟨61622677,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11357_0_0v (fun _ => activeSpan139) n11357_0_0t6
private theorem n11357_0_0j7 : SpanFeatureComponent (atomOwner ⟨11357,by decide⟩) 139 (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) (⟨61622677,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11357_0_0v (by simp) n11357_0_0t7
private theorem n11357_0_0j8 : SpanFeatureComponent (atomOwner ⟨11357,by decide⟩) 139 (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) (⟨61622677,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11357_0_0v (by simp) n11357_0_0t8
private theorem n11357_0_0j9 : SpanFeatureComponent (atomOwner ⟨11357,by decide⟩) 139 (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) (⟨61622677,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11357_0_0v (by simp) n11357_0_0t9
private theorem n11357_0_0j4 : SpanFeatureComponent (atomOwner ⟨11357,by decide⟩) 139 (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) (⟨61622677,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11357_valid endpointValue11358_valid endpointPass11357_4
private theorem n11357_0_0j10 : SpanFeatureComponent (atomOwner ⟨11357,by decide⟩) 139 (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) (⟨61622677,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11357_valid endpointValue11358_valid endpointPass11357_10
theorem atomReplay11357 : Numerics.SpanFeatureBounds (atomOwner ⟨11357,by decide⟩) (atomSpan ⟨11357,by decide⟩) (atomLeft ⟨11357,by decide⟩) (atomRight ⟨11357,by decide⟩) := by
  have hs : atomSpan ⟨11357,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11357,by decide⟩ = (⟨1168533371,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11357,by decide⟩ = (⟨61622677,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11357_0_0j0
  · exact n11357_0_0j1
  · exact n11357_0_0j2
  · exact n11357_0_0j3
  · exact n11357_0_0j4
  · exact n11357_0_0j5
  · exact n11357_0_0j6
  · exact n11357_0_0j7
  · exact n11357_0_0j8
  · exact n11357_0_0j9
  · exact n11357_0_0j10
private theorem n11358_0_0j0 : SpanFeatureComponent (atomOwner ⟨11358,by decide⟩) 139 (⟨61622677,88473600,by decide,by decide⟩ : ℚ) (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11358_0_0v (by simp) n11358_0_0t0
private theorem n11358_0_0j1 : SpanFeatureComponent (atomOwner ⟨11358,by decide⟩) 139 (⟨61622677,88473600,by decide,by decide⟩ : ℚ) (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11358_0_0v (by simp) n11358_0_0t1
private theorem n11358_0_0j2 : SpanFeatureComponent (atomOwner ⟨11358,by decide⟩) 139 (⟨61622677,88473600,by decide,by decide⟩ : ℚ) (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11358_0_0v (by simp) n11358_0_0t2
private theorem n11358_0_0j3 : SpanFeatureComponent (atomOwner ⟨11358,by decide⟩) 139 (⟨61622677,88473600,by decide,by decide⟩ : ℚ) (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11358_0_0v (by simp) n11358_0_0t3
private theorem n11358_0_0j5 : SpanFeatureComponent (atomOwner ⟨11358,by decide⟩) 139 (⟨61622677,88473600,by decide,by decide⟩ : ℚ) (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11358_0_0v (by simp) n11358_0_0t5
private theorem n11358_0_0j6 : SpanFeatureComponent (atomOwner ⟨11358,by decide⟩) 139 (⟨61622677,88473600,by decide,by decide⟩ : ℚ) (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11358_0_0v (fun _ => activeSpan139) n11358_0_0t6
private theorem n11358_0_0j7 : SpanFeatureComponent (atomOwner ⟨11358,by decide⟩) 139 (⟨61622677,88473600,by decide,by decide⟩ : ℚ) (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11358_0_0v (by simp) n11358_0_0t7
private theorem n11358_0_0j8 : SpanFeatureComponent (atomOwner ⟨11358,by decide⟩) 139 (⟨61622677,88473600,by decide,by decide⟩ : ℚ) (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11358_0_0v (by simp) n11358_0_0t8
private theorem n11358_0_0j9 : SpanFeatureComponent (atomOwner ⟨11358,by decide⟩) 139 (⟨61622677,88473600,by decide,by decide⟩ : ℚ) (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11358_0_0v (by simp) n11358_0_0t9
private theorem n11358_0_0j4 : SpanFeatureComponent (atomOwner ⟨11358,by decide⟩) 139 (⟨61622677,88473600,by decide,by decide⟩ : ℚ) (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11358_valid endpointValue11359_valid endpointPass11358_4
private theorem n11358_0_0j10 : SpanFeatureComponent (atomOwner ⟨11358,by decide⟩) 139 (⟨61622677,88473600,by decide,by decide⟩ : ℚ) (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11358_valid endpointValue11359_valid endpointPass11358_10
theorem atomReplay11358 : Numerics.SpanFeatureBounds (atomOwner ⟨11358,by decide⟩) (atomSpan ⟨11358,by decide⟩) (atomLeft ⟨11358,by decide⟩) (atomRight ⟨11358,by decide⟩) := by
  have hs : atomSpan ⟨11358,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11358,by decide⟩ = (⟨61622677,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11358,by decide⟩ = (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11358_0_0j0
  · exact n11358_0_0j1
  · exact n11358_0_0j2
  · exact n11358_0_0j3
  · exact n11358_0_0j4
  · exact n11358_0_0j5
  · exact n11358_0_0j6
  · exact n11358_0_0j7
  · exact n11358_0_0j8
  · exact n11358_0_0j9
  · exact n11358_0_0j10
private theorem n11359_0_0j0 : SpanFeatureComponent (atomOwner ⟨11359,by decide⟩) 139 (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) (⟨146072369,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11359_0_0v (by simp) n11359_0_0t0
private theorem n11359_0_0j1 : SpanFeatureComponent (atomOwner ⟨11359,by decide⟩) 139 (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) (⟨146072369,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11359_0_0v (by simp) n11359_0_0t1
private theorem n11359_0_0j2 : SpanFeatureComponent (atomOwner ⟨11359,by decide⟩) 139 (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) (⟨146072369,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11359_0_0v (by simp) n11359_0_0t2
private theorem n11359_0_0j3 : SpanFeatureComponent (atomOwner ⟨11359,by decide⟩) 139 (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) (⟨146072369,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11359_0_0v (by simp) n11359_0_0t3
private theorem n11359_0_0j5 : SpanFeatureComponent (atomOwner ⟨11359,by decide⟩) 139 (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) (⟨146072369,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11359_0_0v (by simp) n11359_0_0t5
private theorem n11359_0_0j6 : SpanFeatureComponent (atomOwner ⟨11359,by decide⟩) 139 (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) (⟨146072369,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11359_0_0v (fun _ => activeSpan139) n11359_0_0t6
private theorem n11359_0_0j7 : SpanFeatureComponent (atomOwner ⟨11359,by decide⟩) 139 (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) (⟨146072369,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11359_0_0v (by simp) n11359_0_0t7
private theorem n11359_0_0j8 : SpanFeatureComponent (atomOwner ⟨11359,by decide⟩) 139 (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) (⟨146072369,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11359_0_0v (by simp) n11359_0_0t8
private theorem n11359_0_0j9 : SpanFeatureComponent (atomOwner ⟨11359,by decide⟩) 139 (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) (⟨146072369,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11359_0_0v (by simp) n11359_0_0t9
private theorem n11359_0_0j4 : SpanFeatureComponent (atomOwner ⟨11359,by decide⟩) 139 (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) (⟨146072369,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11359_valid endpointValue11360_valid endpointPass11359_4
private theorem n11359_0_0j10 : SpanFeatureComponent (atomOwner ⟨11359,by decide⟩) 139 (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) (⟨146072369,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11359_valid endpointValue11360_valid endpointPass11359_10
theorem atomReplay11359 : Numerics.SpanFeatureBounds (atomOwner ⟨11359,by decide⟩) (atomSpan ⟨11359,by decide⟩) (atomLeft ⟨11359,by decide⟩) (atomRight ⟨11359,by decide⟩) := by
  have hs : atomSpan ⟨11359,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11359,by decide⟩ = (⟨6310244171,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11359,by decide⟩ = (⟨146072369,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11359_0_0j0
  · exact n11359_0_0j1
  · exact n11359_0_0j2
  · exact n11359_0_0j3
  · exact n11359_0_0j4
  · exact n11359_0_0j5
  · exact n11359_0_0j6
  · exact n11359_0_0j7
  · exact n11359_0_0j8
  · exact n11359_0_0j9
  · exact n11359_0_0j10

theorem replayPart354 : CoversIndices AtomReplayed 11328 11360 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11328 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11328
  · intro h
    exact atomReplay11329
  · intro h
    exact atomReplay11330
  · intro h
    exact atomReplay11331
  · intro h
    exact atomReplay11332
  · intro h
    exact atomReplay11333
  · intro h
    exact atomReplay11334
  · intro h
    exact atomReplay11335
  · intro h
    exact atomReplay11336
  · intro h
    exact atomReplay11337
  · intro h
    exact atomReplay11338
  · intro h
    exact atomReplay11339
  · intro h
    exact atomReplay11340
  · intro h
    exact atomReplay11341
  · intro h
    exact atomReplay11342
  · intro h
    exact atomReplay11343
  · intro h
    exact atomReplay11344
  · intro h
    exact atomReplay11345
  · intro h
    exact atomReplay11346
  · intro h
    exact atomReplay11347
  · intro h
    exact atomReplay11348
  · intro h
    exact atomReplay11349
  · intro h
    exact atomReplay11350
  · intro h
    exact atomReplay11351
  · intro h
    exact atomReplay11352
  · intro h
    exact atomReplay11353
  · intro h
    exact atomReplay11354
  · intro h
    exact atomReplay11355
  · intro h
    exact atomReplay11356
  · intro h
    exact atomReplay11357
  · intro h
    exact atomReplay11358
  · intro h
    exact atomReplay11359
end Frankl.CertificateFeature
