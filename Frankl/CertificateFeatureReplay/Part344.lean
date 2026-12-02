import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part344
import Frankl.CertificateFeatureReplay.Part342
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part050
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11008_0_0j0 : SpanFeatureComponent (atomOwner ⟨11008,by decide⟩) 138 (⟨119557,172800,by decide,by decide⟩ : ℚ) (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11008_0_0v (by simp) n11008_0_0t0
private theorem n11008_0_0j1 : SpanFeatureComponent (atomOwner ⟨11008,by decide⟩) 138 (⟨119557,172800,by decide,by decide⟩ : ℚ) (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11008_0_0v (by simp) n11008_0_0t1
private theorem n11008_0_0j2 : SpanFeatureComponent (atomOwner ⟨11008,by decide⟩) 138 (⟨119557,172800,by decide,by decide⟩ : ℚ) (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11008_0_0v (by simp) n11008_0_0t2
private theorem n11008_0_0j3 : SpanFeatureComponent (atomOwner ⟨11008,by decide⟩) 138 (⟨119557,172800,by decide,by decide⟩ : ℚ) (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11008_0_0v (by simp) n11008_0_0t3
private theorem n11008_0_0j5 : SpanFeatureComponent (atomOwner ⟨11008,by decide⟩) 138 (⟨119557,172800,by decide,by decide⟩ : ℚ) (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11008_0_0v (by simp) n11008_0_0t5
private theorem n11008_0_0j6 : SpanFeatureComponent (atomOwner ⟨11008,by decide⟩) 138 (⟨119557,172800,by decide,by decide⟩ : ℚ) (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11008_0_0v (fun _ => activeSpan138) n11008_0_0t6
private theorem n11008_0_0j7 : SpanFeatureComponent (atomOwner ⟨11008,by decide⟩) 138 (⟨119557,172800,by decide,by decide⟩ : ℚ) (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11008_0_0v (by simp) n11008_0_0t7
private theorem n11008_0_0j8 : SpanFeatureComponent (atomOwner ⟨11008,by decide⟩) 138 (⟨119557,172800,by decide,by decide⟩ : ℚ) (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11008_0_0v (by simp) n11008_0_0t8
private theorem n11008_0_0j9 : SpanFeatureComponent (atomOwner ⟨11008,by decide⟩) 138 (⟨119557,172800,by decide,by decide⟩ : ℚ) (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11008_0_0v (by simp) n11008_0_0t9
private theorem n11008_0_0j4 : SpanFeatureComponent (atomOwner ⟨11008,by decide⟩) 138 (⟨119557,172800,by decide,by decide⟩ : ℚ) (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11008_valid endpointValue11009_valid endpointPass11008_4
private theorem n11008_0_0j10 : SpanFeatureComponent (atomOwner ⟨11008,by decide⟩) 138 (⟨119557,172800,by decide,by decide⟩ : ℚ) (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11008_valid endpointValue11009_valid endpointPass11008_10
theorem atomReplay11008 : Numerics.SpanFeatureBounds (atomOwner ⟨11008,by decide⟩) (atomSpan ⟨11008,by decide⟩) (atomLeft ⟨11008,by decide⟩) (atomRight ⟨11008,by decide⟩) := by
  have hs : atomSpan ⟨11008,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11008,by decide⟩ = (⟨119557,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11008,by decide⟩ = (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11008_0_0j0
  · exact n11008_0_0j1
  · exact n11008_0_0j2
  · exact n11008_0_0j3
  · exact n11008_0_0j4
  · exact n11008_0_0j5
  · exact n11008_0_0j6
  · exact n11008_0_0j7
  · exact n11008_0_0j8
  · exact n11008_0_0j9
  · exact n11008_0_0j10
private theorem n11009_0_0j0 : SpanFeatureComponent (atomOwner ⟨11009,by decide⟩) 138 (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) (⟨18138237,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11009_0_0v (by simp) n11009_0_0t0
private theorem n11009_0_0j1 : SpanFeatureComponent (atomOwner ⟨11009,by decide⟩) 138 (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) (⟨18138237,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11009_0_0v (by simp) n11009_0_0t1
private theorem n11009_0_0j2 : SpanFeatureComponent (atomOwner ⟨11009,by decide⟩) 138 (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) (⟨18138237,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11009_0_0v (by simp) n11009_0_0t2
private theorem n11009_0_0j3 : SpanFeatureComponent (atomOwner ⟨11009,by decide⟩) 138 (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) (⟨18138237,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11009_0_0v (by simp) n11009_0_0t3
private theorem n11009_0_0j5 : SpanFeatureComponent (atomOwner ⟨11009,by decide⟩) 138 (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) (⟨18138237,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11009_0_0v (by simp) n11009_0_0t5
private theorem n11009_0_0j6 : SpanFeatureComponent (atomOwner ⟨11009,by decide⟩) 138 (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) (⟨18138237,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11009_0_0v (fun _ => activeSpan138) n11009_0_0t6
private theorem n11009_0_0j7 : SpanFeatureComponent (atomOwner ⟨11009,by decide⟩) 138 (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) (⟨18138237,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11009_0_0v (by simp) n11009_0_0t7
private theorem n11009_0_0j8 : SpanFeatureComponent (atomOwner ⟨11009,by decide⟩) 138 (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) (⟨18138237,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11009_0_0v (by simp) n11009_0_0t8
private theorem n11009_0_0j9 : SpanFeatureComponent (atomOwner ⟨11009,by decide⟩) 138 (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) (⟨18138237,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11009_0_0v (by simp) n11009_0_0t9
private theorem n11009_0_0j4 : SpanFeatureComponent (atomOwner ⟨11009,by decide⟩) 138 (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) (⟨18138237,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11009_valid endpointValue11010_valid endpointPass11009_4
private theorem n11009_0_0j10 : SpanFeatureComponent (atomOwner ⟨11009,by decide⟩) 138 (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) (⟨18138237,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11009_valid endpointValue11010_valid endpointPass11009_10
theorem atomReplay11009 : Numerics.SpanFeatureBounds (atomOwner ⟨11009,by decide⟩) (atomSpan ⟨11009,by decide⟩) (atomLeft ⟨11009,by decide⟩) (atomRight ⟨11009,by decide⟩) := by
  have hs : atomSpan ⟨11009,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11009,by decide⟩ = (⟨3917751391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11009,by decide⟩ = (⟨18138237,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11009_0_0j0
  · exact n11009_0_0j1
  · exact n11009_0_0j2
  · exact n11009_0_0j3
  · exact n11009_0_0j4
  · exact n11009_0_0j5
  · exact n11009_0_0j6
  · exact n11009_0_0j7
  · exact n11009_0_0j8
  · exact n11009_0_0j9
  · exact n11009_0_0j10
private theorem n11010_0_0j0 : SpanFeatureComponent (atomOwner ⟨11010,by decide⟩) 138 (⟨18138237,26214400,by decide,by decide⟩ : ℚ) (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11010_0_0v (by simp) n11010_0_0t0
private theorem n11010_0_0j1 : SpanFeatureComponent (atomOwner ⟨11010,by decide⟩) 138 (⟨18138237,26214400,by decide,by decide⟩ : ℚ) (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11010_0_0v (by simp) n11010_0_0t1
private theorem n11010_0_0j2 : SpanFeatureComponent (atomOwner ⟨11010,by decide⟩) 138 (⟨18138237,26214400,by decide,by decide⟩ : ℚ) (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11010_0_0v (by simp) n11010_0_0t2
private theorem n11010_0_0j3 : SpanFeatureComponent (atomOwner ⟨11010,by decide⟩) 138 (⟨18138237,26214400,by decide,by decide⟩ : ℚ) (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11010_0_0v (by simp) n11010_0_0t3
private theorem n11010_0_0j5 : SpanFeatureComponent (atomOwner ⟨11010,by decide⟩) 138 (⟨18138237,26214400,by decide,by decide⟩ : ℚ) (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11010_0_0v (by simp) n11010_0_0t5
private theorem n11010_0_0j6 : SpanFeatureComponent (atomOwner ⟨11010,by decide⟩) 138 (⟨18138237,26214400,by decide,by decide⟩ : ℚ) (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11010_0_0v (fun _ => activeSpan138) n11010_0_0t6
private theorem n11010_0_0j7 : SpanFeatureComponent (atomOwner ⟨11010,by decide⟩) 138 (⟨18138237,26214400,by decide,by decide⟩ : ℚ) (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11010_0_0v (by simp) n11010_0_0t7
private theorem n11010_0_0j8 : SpanFeatureComponent (atomOwner ⟨11010,by decide⟩) 138 (⟨18138237,26214400,by decide,by decide⟩ : ℚ) (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11010_0_0v (by simp) n11010_0_0t8
private theorem n11010_0_0j9 : SpanFeatureComponent (atomOwner ⟨11010,by decide⟩) 138 (⟨18138237,26214400,by decide,by decide⟩ : ℚ) (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11010_0_0v (by simp) n11010_0_0t9
private theorem n11010_0_0j4 : SpanFeatureComponent (atomOwner ⟨11010,by decide⟩) 138 (⟨18138237,26214400,by decide,by decide⟩ : ℚ) (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11010_valid endpointValue11011_valid endpointPass11010_4
private theorem n11010_0_0j10 : SpanFeatureComponent (atomOwner ⟨11010,by decide⟩) 138 (⟨18138237,26214400,by decide,by decide⟩ : ℚ) (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11010_valid endpointValue11011_valid endpointPass11010_10
theorem atomReplay11010 : Numerics.SpanFeatureBounds (atomOwner ⟨11010,by decide⟩) (atomSpan ⟨11010,by decide⟩) (atomLeft ⟨11010,by decide⟩) (atomRight ⟨11010,by decide⟩) := by
  have hs : atomSpan ⟨11010,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11010,by decide⟩ = (⟨18138237,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11010,by decide⟩ = (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11010_0_0j0
  · exact n11010_0_0j1
  · exact n11010_0_0j2
  · exact n11010_0_0j3
  · exact n11010_0_0j4
  · exact n11010_0_0j5
  · exact n11010_0_0j6
  · exact n11010_0_0j7
  · exact n11010_0_0j8
  · exact n11010_0_0j9
  · exact n11010_0_0j10
private theorem n11011_0_0j0 : SpanFeatureComponent (atomOwner ⟨11011,by decide⟩) 138 (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) (⟨61219927,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11011_0_0v (by simp) n11011_0_0t0
private theorem n11011_0_0j1 : SpanFeatureComponent (atomOwner ⟨11011,by decide⟩) 138 (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) (⟨61219927,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11011_0_0v (by simp) n11011_0_0t1
private theorem n11011_0_0j2 : SpanFeatureComponent (atomOwner ⟨11011,by decide⟩) 138 (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) (⟨61219927,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11011_0_0v (by simp) n11011_0_0t2
private theorem n11011_0_0j3 : SpanFeatureComponent (atomOwner ⟨11011,by decide⟩) 138 (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) (⟨61219927,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11011_0_0v (by simp) n11011_0_0t3
private theorem n11011_0_0j5 : SpanFeatureComponent (atomOwner ⟨11011,by decide⟩) 138 (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) (⟨61219927,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11011_0_0v (by simp) n11011_0_0t5
private theorem n11011_0_0j6 : SpanFeatureComponent (atomOwner ⟨11011,by decide⟩) 138 (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) (⟨61219927,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11011_0_0v (fun _ => activeSpan138) n11011_0_0t6
private theorem n11011_0_0j7 : SpanFeatureComponent (atomOwner ⟨11011,by decide⟩) 138 (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) (⟨61219927,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11011_0_0v (by simp) n11011_0_0t7
private theorem n11011_0_0j8 : SpanFeatureComponent (atomOwner ⟨11011,by decide⟩) 138 (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) (⟨61219927,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11011_0_0v (by simp) n11011_0_0t8
private theorem n11011_0_0j9 : SpanFeatureComponent (atomOwner ⟨11011,by decide⟩) 138 (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) (⟨61219927,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11011_0_0v (by simp) n11011_0_0t9
private theorem n11011_0_0j4 : SpanFeatureComponent (atomOwner ⟨11011,by decide⟩) 138 (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) (⟨61219927,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11011_valid endpointValue11012_valid endpointPass11011_4
private theorem n11011_0_0j10 : SpanFeatureComponent (atomOwner ⟨11011,by decide⟩) 138 (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) (⟨61219927,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11011_valid endpointValue11012_valid endpointPass11011_10
theorem atomReplay11011 : Numerics.SpanFeatureBounds (atomOwner ⟨11011,by decide⟩) (atomSpan ⟨11011,by decide⟩) (atomLeft ⟨11011,by decide⟩) (atomRight ⟨11011,by decide⟩) := by
  have hs : atomSpan ⟨11011,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11011,by decide⟩ = (⟨3917967173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11011,by decide⟩ = (⟨61219927,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11011_0_0j0
  · exact n11011_0_0j1
  · exact n11011_0_0j2
  · exact n11011_0_0j3
  · exact n11011_0_0j4
  · exact n11011_0_0j5
  · exact n11011_0_0j6
  · exact n11011_0_0j7
  · exact n11011_0_0j8
  · exact n11011_0_0j9
  · exact n11011_0_0j10
private theorem n11012_0_0j0 : SpanFeatureComponent (atomOwner ⟨11012,by decide⟩) 138 (⟨61219927,88473600,by decide,by decide⟩ : ℚ) (⟨145117913,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11012_0_0v (by simp) n11012_0_0t0
private theorem n11012_0_0j1 : SpanFeatureComponent (atomOwner ⟨11012,by decide⟩) 138 (⟨61219927,88473600,by decide,by decide⟩ : ℚ) (⟨145117913,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11012_0_0v (by simp) n11012_0_0t1
private theorem n11012_0_0j2 : SpanFeatureComponent (atomOwner ⟨11012,by decide⟩) 138 (⟨61219927,88473600,by decide,by decide⟩ : ℚ) (⟨145117913,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11012_0_0v (by simp) n11012_0_0t2
private theorem n11012_0_0j3 : SpanFeatureComponent (atomOwner ⟨11012,by decide⟩) 138 (⟨61219927,88473600,by decide,by decide⟩ : ℚ) (⟨145117913,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11012_0_0v (by simp) n11012_0_0t3
private theorem n11012_0_0j5 : SpanFeatureComponent (atomOwner ⟨11012,by decide⟩) 138 (⟨61219927,88473600,by decide,by decide⟩ : ℚ) (⟨145117913,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11012_0_0v (by simp) n11012_0_0t5
private theorem n11012_0_0j6 : SpanFeatureComponent (atomOwner ⟨11012,by decide⟩) 138 (⟨61219927,88473600,by decide,by decide⟩ : ℚ) (⟨145117913,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11012_0_0v (fun _ => activeSpan138) n11012_0_0t6
private theorem n11012_0_0j7 : SpanFeatureComponent (atomOwner ⟨11012,by decide⟩) 138 (⟨61219927,88473600,by decide,by decide⟩ : ℚ) (⟨145117913,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11012_0_0v (by simp) n11012_0_0t7
private theorem n11012_0_0j8 : SpanFeatureComponent (atomOwner ⟨11012,by decide⟩) 138 (⟨61219927,88473600,by decide,by decide⟩ : ℚ) (⟨145117913,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11012_0_0v (by simp) n11012_0_0t8
private theorem n11012_0_0j9 : SpanFeatureComponent (atomOwner ⟨11012,by decide⟩) 138 (⟨61219927,88473600,by decide,by decide⟩ : ℚ) (⟨145117913,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11012_0_0v (by simp) n11012_0_0t9
private theorem n11012_0_0j4 : SpanFeatureComponent (atomOwner ⟨11012,by decide⟩) 138 (⟨61219927,88473600,by decide,by decide⟩ : ℚ) (⟨145117913,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11012_valid endpointValue11013_valid endpointPass11012_4
private theorem n11012_0_0j10 : SpanFeatureComponent (atomOwner ⟨11012,by decide⟩) 138 (⟨61219927,88473600,by decide,by decide⟩ : ℚ) (⟨145117913,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11012_valid endpointValue11013_valid endpointPass11012_10
theorem atomReplay11012 : Numerics.SpanFeatureBounds (atomOwner ⟨11012,by decide⟩) (atomSpan ⟨11012,by decide⟩) (atomLeft ⟨11012,by decide⟩) (atomRight ⟨11012,by decide⟩) := by
  have hs : atomSpan ⟨11012,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11012,by decide⟩ = (⟨61219927,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11012,by decide⟩ = (⟨145117913,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11012_0_0j0
  · exact n11012_0_0j1
  · exact n11012_0_0j2
  · exact n11012_0_0j3
  · exact n11012_0_0j4
  · exact n11012_0_0j5
  · exact n11012_0_0j6
  · exact n11012_0_0j7
  · exact n11012_0_0j8
  · exact n11012_0_0j9
  · exact n11012_0_0j10
private theorem n11013_0_0j0 : SpanFeatureComponent (atomOwner ⟨11013,by decide⟩) 138 (⟨145117913,209715200,by decide,by decide⟩ : ℚ) (⟨489786517,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11013_0_0v (by simp) n11013_0_0t0
private theorem n11013_0_0j1 : SpanFeatureComponent (atomOwner ⟨11013,by decide⟩) 138 (⟨145117913,209715200,by decide,by decide⟩ : ℚ) (⟨489786517,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11013_0_0v (by simp) n11013_0_0t1
private theorem n11013_0_0j2 : SpanFeatureComponent (atomOwner ⟨11013,by decide⟩) 138 (⟨145117913,209715200,by decide,by decide⟩ : ℚ) (⟨489786517,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11013_0_0v (by simp) n11013_0_0t2
private theorem n11013_0_0j3 : SpanFeatureComponent (atomOwner ⟨11013,by decide⟩) 138 (⟨145117913,209715200,by decide,by decide⟩ : ℚ) (⟨489786517,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11013_0_0v (by simp) n11013_0_0t3
private theorem n11013_0_0j5 : SpanFeatureComponent (atomOwner ⟨11013,by decide⟩) 138 (⟨145117913,209715200,by decide,by decide⟩ : ℚ) (⟨489786517,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11013_0_0v (by simp) n11013_0_0t5
private theorem n11013_0_0j6 : SpanFeatureComponent (atomOwner ⟨11013,by decide⟩) 138 (⟨145117913,209715200,by decide,by decide⟩ : ℚ) (⟨489786517,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11013_0_0v (fun _ => activeSpan138) n11013_0_0t6
private theorem n11013_0_0j7 : SpanFeatureComponent (atomOwner ⟨11013,by decide⟩) 138 (⟨145117913,209715200,by decide,by decide⟩ : ℚ) (⟨489786517,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11013_0_0v (by simp) n11013_0_0t7
private theorem n11013_0_0j8 : SpanFeatureComponent (atomOwner ⟨11013,by decide⟩) 138 (⟨145117913,209715200,by decide,by decide⟩ : ℚ) (⟨489786517,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11013_0_0v (by simp) n11013_0_0t8
private theorem n11013_0_0j9 : SpanFeatureComponent (atomOwner ⟨11013,by decide⟩) 138 (⟨145117913,209715200,by decide,by decide⟩ : ℚ) (⟨489786517,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11013_0_0v (by simp) n11013_0_0t9
private theorem n11013_0_0j4 : SpanFeatureComponent (atomOwner ⟨11013,by decide⟩) 138 (⟨145117913,209715200,by decide,by decide⟩ : ℚ) (⟨489786517,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11013_valid endpointValue11014_valid endpointPass11013_4
private theorem n11013_0_0j10 : SpanFeatureComponent (atomOwner ⟨11013,by decide⟩) 138 (⟨145117913,209715200,by decide,by decide⟩ : ℚ) (⟨489786517,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11013_valid endpointValue11014_valid endpointPass11013_10
theorem atomReplay11013 : Numerics.SpanFeatureBounds (atomOwner ⟨11013,by decide⟩) (atomSpan ⟨11013,by decide⟩) (atomLeft ⟨11013,by decide⟩) (atomRight ⟨11013,by decide⟩) := by
  have hs : atomSpan ⟨11013,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11013,by decide⟩ = (⟨145117913,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11013,by decide⟩ = (⟨489786517,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11013_0_0j0
  · exact n11013_0_0j1
  · exact n11013_0_0j2
  · exact n11013_0_0j3
  · exact n11013_0_0j4
  · exact n11013_0_0j5
  · exact n11013_0_0j6
  · exact n11013_0_0j7
  · exact n11013_0_0j8
  · exact n11013_0_0j9
  · exact n11013_0_0j10
private theorem n11014_0_0j0 : SpanFeatureComponent (atomOwner ⟨11014,by decide⟩) 138 (⟨489786517,707788800,by decide,by decide⟩ : ℚ) (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11014_0_0v (by simp) n11014_0_0t0
private theorem n11014_0_0j1 : SpanFeatureComponent (atomOwner ⟨11014,by decide⟩) 138 (⟨489786517,707788800,by decide,by decide⟩ : ℚ) (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11014_0_0v (by simp) n11014_0_0t1
private theorem n11014_0_0j2 : SpanFeatureComponent (atomOwner ⟨11014,by decide⟩) 138 (⟨489786517,707788800,by decide,by decide⟩ : ℚ) (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11014_0_0v (by simp) n11014_0_0t2
private theorem n11014_0_0j3 : SpanFeatureComponent (atomOwner ⟨11014,by decide⟩) 138 (⟨489786517,707788800,by decide,by decide⟩ : ℚ) (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11014_0_0v (by simp) n11014_0_0t3
private theorem n11014_0_0j5 : SpanFeatureComponent (atomOwner ⟨11014,by decide⟩) 138 (⟨489786517,707788800,by decide,by decide⟩ : ℚ) (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11014_0_0v (by simp) n11014_0_0t5
private theorem n11014_0_0j6 : SpanFeatureComponent (atomOwner ⟨11014,by decide⟩) 138 (⟨489786517,707788800,by decide,by decide⟩ : ℚ) (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11014_0_0v (fun _ => activeSpan138) n11014_0_0t6
private theorem n11014_0_0j7 : SpanFeatureComponent (atomOwner ⟨11014,by decide⟩) 138 (⟨489786517,707788800,by decide,by decide⟩ : ℚ) (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11014_0_0v (by simp) n11014_0_0t7
private theorem n11014_0_0j8 : SpanFeatureComponent (atomOwner ⟨11014,by decide⟩) 138 (⟨489786517,707788800,by decide,by decide⟩ : ℚ) (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11014_0_0v (by simp) n11014_0_0t8
private theorem n11014_0_0j9 : SpanFeatureComponent (atomOwner ⟨11014,by decide⟩) 138 (⟨489786517,707788800,by decide,by decide⟩ : ℚ) (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11014_0_0v (by simp) n11014_0_0t9
private theorem n11014_0_0j4 : SpanFeatureComponent (atomOwner ⟨11014,by decide⟩) 138 (⟨489786517,707788800,by decide,by decide⟩ : ℚ) (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11014_valid endpointValue11015_valid endpointPass11014_4
private theorem n11014_0_0j10 : SpanFeatureComponent (atomOwner ⟨11014,by decide⟩) 138 (⟨489786517,707788800,by decide,by decide⟩ : ℚ) (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11014_valid endpointValue11015_valid endpointPass11014_10
theorem atomReplay11014 : Numerics.SpanFeatureBounds (atomOwner ⟨11014,by decide⟩) (atomSpan ⟨11014,by decide⟩) (atomLeft ⟨11014,by decide⟩) (atomRight ⟨11014,by decide⟩) := by
  have hs : atomSpan ⟨11014,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11014,by decide⟩ = (⟨489786517,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11014,by decide⟩ = (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11014_0_0j0
  · exact n11014_0_0j1
  · exact n11014_0_0j2
  · exact n11014_0_0j3
  · exact n11014_0_0j4
  · exact n11014_0_0j5
  · exact n11014_0_0j6
  · exact n11014_0_0j7
  · exact n11014_0_0j8
  · exact n11014_0_0j9
  · exact n11014_0_0j10
private theorem n11015_0_0j0 : SpanFeatureComponent (atomOwner ⟨11015,by decide⟩) 138 (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) (⟨283457,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11015_0_0v (by simp) n11015_0_0t0
private theorem n11015_0_0j1 : SpanFeatureComponent (atomOwner ⟨11015,by decide⟩) 138 (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) (⟨283457,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11015_0_0v (by simp) n11015_0_0t1
private theorem n11015_0_0j2 : SpanFeatureComponent (atomOwner ⟨11015,by decide⟩) 138 (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) (⟨283457,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11015_0_0v (by simp) n11015_0_0t2
private theorem n11015_0_0j3 : SpanFeatureComponent (atomOwner ⟨11015,by decide⟩) 138 (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) (⟨283457,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11015_0_0v (by simp) n11015_0_0t3
private theorem n11015_0_0j5 : SpanFeatureComponent (atomOwner ⟨11015,by decide⟩) 138 (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) (⟨283457,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11015_0_0v (by simp) n11015_0_0t5
private theorem n11015_0_0j6 : SpanFeatureComponent (atomOwner ⟨11015,by decide⟩) 138 (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) (⟨283457,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11015_0_0v (fun _ => activeSpan138) n11015_0_0t6
private theorem n11015_0_0j7 : SpanFeatureComponent (atomOwner ⟨11015,by decide⟩) 138 (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) (⟨283457,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11015_0_0v (by simp) n11015_0_0t7
private theorem n11015_0_0j8 : SpanFeatureComponent (atomOwner ⟨11015,by decide⟩) 138 (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) (⟨283457,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11015_0_0v (by simp) n11015_0_0t8
private theorem n11015_0_0j9 : SpanFeatureComponent (atomOwner ⟨11015,by decide⟩) 138 (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) (⟨283457,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11015_0_0v (by simp) n11015_0_0t9
private theorem n11015_0_0j4 : SpanFeatureComponent (atomOwner ⟨11015,by decide⟩) 138 (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) (⟨283457,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11015_valid endpointValue11016_valid endpointPass11015_4
private theorem n11015_0_0j10 : SpanFeatureComponent (atomOwner ⟨11015,by decide⟩) 138 (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) (⟨283457,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11015_valid endpointValue11016_valid endpointPass11015_10
theorem atomReplay11015 : Numerics.SpanFeatureBounds (atomOwner ⟨11015,by decide⟩) (atomSpan ⟨11015,by decide⟩) (atomLeft ⟨11015,by decide⟩) (atomRight ⟨11015,by decide⟩) := by
  have hs : atomSpan ⟨11015,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11015,by decide⟩ = (⟨3918400777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11015,by decide⟩ = (⟨283457,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11015_0_0j0
  · exact n11015_0_0j1
  · exact n11015_0_0j2
  · exact n11015_0_0j3
  · exact n11015_0_0j4
  · exact n11015_0_0j5
  · exact n11015_0_0j6
  · exact n11015_0_0j7
  · exact n11015_0_0j8
  · exact n11015_0_0j9
  · exact n11015_0_0j10
private theorem n11016_0_0j0 : SpanFeatureComponent (atomOwner ⟨11016,by decide⟩) 138 (⟨283457,409600,by decide,by decide⟩ : ℚ) (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11016_0_0v (by simp) n11016_0_0t0
private theorem n11016_0_0j1 : SpanFeatureComponent (atomOwner ⟨11016,by decide⟩) 138 (⟨283457,409600,by decide,by decide⟩ : ℚ) (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11016_0_0v (by simp) n11016_0_0t1
private theorem n11016_0_0j2 : SpanFeatureComponent (atomOwner ⟨11016,by decide⟩) 138 (⟨283457,409600,by decide,by decide⟩ : ℚ) (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11016_0_0v (by simp) n11016_0_0t2
private theorem n11016_0_0j3 : SpanFeatureComponent (atomOwner ⟨11016,by decide⟩) 138 (⟨283457,409600,by decide,by decide⟩ : ℚ) (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11016_0_0v (by simp) n11016_0_0t3
private theorem n11016_0_0j5 : SpanFeatureComponent (atomOwner ⟨11016,by decide⟩) 138 (⟨283457,409600,by decide,by decide⟩ : ℚ) (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11016_0_0v (by simp) n11016_0_0t5
private theorem n11016_0_0j6 : SpanFeatureComponent (atomOwner ⟨11016,by decide⟩) 138 (⟨283457,409600,by decide,by decide⟩ : ℚ) (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11016_0_0v (fun _ => activeSpan138) n11016_0_0t6
private theorem n11016_0_0j7 : SpanFeatureComponent (atomOwner ⟨11016,by decide⟩) 138 (⟨283457,409600,by decide,by decide⟩ : ℚ) (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11016_0_0v (by simp) n11016_0_0t7
private theorem n11016_0_0j8 : SpanFeatureComponent (atomOwner ⟨11016,by decide⟩) 138 (⟨283457,409600,by decide,by decide⟩ : ℚ) (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11016_0_0v (by simp) n11016_0_0t8
private theorem n11016_0_0j9 : SpanFeatureComponent (atomOwner ⟨11016,by decide⟩) 138 (⟨283457,409600,by decide,by decide⟩ : ℚ) (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11016_0_0v (by simp) n11016_0_0t9
private theorem n11016_0_0j4 : SpanFeatureComponent (atomOwner ⟨11016,by decide⟩) 138 (⟨283457,409600,by decide,by decide⟩ : ℚ) (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11016_valid endpointValue11017_valid endpointPass11016_4
private theorem n11016_0_0j10 : SpanFeatureComponent (atomOwner ⟨11016,by decide⟩) 138 (⟨283457,409600,by decide,by decide⟩ : ℚ) (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11016_valid endpointValue11017_valid endpointPass11016_10
theorem atomReplay11016 : Numerics.SpanFeatureBounds (atomOwner ⟨11016,by decide⟩) (atomSpan ⟨11016,by decide⟩) (atomLeft ⟨11016,by decide⟩) (atomRight ⟨11016,by decide⟩) := by
  have hs : atomSpan ⟨11016,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11016,by decide⟩ = (⟨283457,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11016,by decide⟩ = (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11016_0_0j0
  · exact n11016_0_0j1
  · exact n11016_0_0j2
  · exact n11016_0_0j3
  · exact n11016_0_0j4
  · exact n11016_0_0j5
  · exact n11016_0_0j6
  · exact n11016_0_0j7
  · exact n11016_0_0j8
  · exact n11016_0_0j9
  · exact n11016_0_0j10
private theorem n11017_0_0j0 : SpanFeatureComponent (atomOwner ⟨11017,by decide⟩) 138 (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) (⟨489840947,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11017_0_0v (by simp) n11017_0_0t0
private theorem n11017_0_0j1 : SpanFeatureComponent (atomOwner ⟨11017,by decide⟩) 138 (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) (⟨489840947,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11017_0_0v (by simp) n11017_0_0t1
private theorem n11017_0_0j2 : SpanFeatureComponent (atomOwner ⟨11017,by decide⟩) 138 (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) (⟨489840947,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11017_0_0v (by simp) n11017_0_0t2
private theorem n11017_0_0j3 : SpanFeatureComponent (atomOwner ⟨11017,by decide⟩) 138 (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) (⟨489840947,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11017_0_0v (by simp) n11017_0_0t3
private theorem n11017_0_0j5 : SpanFeatureComponent (atomOwner ⟨11017,by decide⟩) 138 (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) (⟨489840947,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11017_0_0v (by simp) n11017_0_0t5
private theorem n11017_0_0j6 : SpanFeatureComponent (atomOwner ⟨11017,by decide⟩) 138 (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) (⟨489840947,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11017_0_0v (fun _ => activeSpan138) n11017_0_0t6
private theorem n11017_0_0j7 : SpanFeatureComponent (atomOwner ⟨11017,by decide⟩) 138 (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) (⟨489840947,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11017_0_0v (by simp) n11017_0_0t7
private theorem n11017_0_0j8 : SpanFeatureComponent (atomOwner ⟨11017,by decide⟩) 138 (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) (⟨489840947,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11017_0_0v (by simp) n11017_0_0t8
private theorem n11017_0_0j9 : SpanFeatureComponent (atomOwner ⟨11017,by decide⟩) 138 (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) (⟨489840947,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11017_0_0v (by simp) n11017_0_0t9
private theorem n11017_0_0j4 : SpanFeatureComponent (atomOwner ⟨11017,by decide⟩) 138 (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) (⟨489840947,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11017_valid endpointValue11018_valid endpointPass11017_4
private theorem n11017_0_0j10 : SpanFeatureComponent (atomOwner ⟨11017,by decide⟩) 138 (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) (⟨489840947,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11017_valid endpointValue11018_valid endpointPass11017_10
theorem atomReplay11017 : Numerics.SpanFeatureBounds (atomOwner ⟨11017,by decide⟩) (atomSpan ⟨11017,by decide⟩) (atomLeft ⟨11017,by decide⟩) (atomRight ⟨11017,by decide⟩) := by
  have hs : atomSpan ⟨11017,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11017,by decide⟩ = (⟨3918618503,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11017,by decide⟩ = (⟨489840947,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11017_0_0j0
  · exact n11017_0_0j1
  · exact n11017_0_0j2
  · exact n11017_0_0j3
  · exact n11017_0_0j4
  · exact n11017_0_0j5
  · exact n11017_0_0j6
  · exact n11017_0_0j7
  · exact n11017_0_0j8
  · exact n11017_0_0j9
  · exact n11017_0_0j10
private theorem n11018_0_0j0 : SpanFeatureComponent (atomOwner ⟨11018,by decide⟩) 138 (⟨489840947,707788800,by decide,by decide⟩ : ℚ) (⟨145142103,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11018_0_0v (by simp) n11018_0_0t0
private theorem n11018_0_0j1 : SpanFeatureComponent (atomOwner ⟨11018,by decide⟩) 138 (⟨489840947,707788800,by decide,by decide⟩ : ℚ) (⟨145142103,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11018_0_0v (by simp) n11018_0_0t1
private theorem n11018_0_0j2 : SpanFeatureComponent (atomOwner ⟨11018,by decide⟩) 138 (⟨489840947,707788800,by decide,by decide⟩ : ℚ) (⟨145142103,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11018_0_0v (by simp) n11018_0_0t2
private theorem n11018_0_0j3 : SpanFeatureComponent (atomOwner ⟨11018,by decide⟩) 138 (⟨489840947,707788800,by decide,by decide⟩ : ℚ) (⟨145142103,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11018_0_0v (by simp) n11018_0_0t3
private theorem n11018_0_0j5 : SpanFeatureComponent (atomOwner ⟨11018,by decide⟩) 138 (⟨489840947,707788800,by decide,by decide⟩ : ℚ) (⟨145142103,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11018_0_0v (by simp) n11018_0_0t5
private theorem n11018_0_0j6 : SpanFeatureComponent (atomOwner ⟨11018,by decide⟩) 138 (⟨489840947,707788800,by decide,by decide⟩ : ℚ) (⟨145142103,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11018_0_0v (fun _ => activeSpan138) n11018_0_0t6
private theorem n11018_0_0j7 : SpanFeatureComponent (atomOwner ⟨11018,by decide⟩) 138 (⟨489840947,707788800,by decide,by decide⟩ : ℚ) (⟨145142103,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11018_0_0v (by simp) n11018_0_0t7
private theorem n11018_0_0j8 : SpanFeatureComponent (atomOwner ⟨11018,by decide⟩) 138 (⟨489840947,707788800,by decide,by decide⟩ : ℚ) (⟨145142103,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11018_0_0v (by simp) n11018_0_0t8
private theorem n11018_0_0j9 : SpanFeatureComponent (atomOwner ⟨11018,by decide⟩) 138 (⟨489840947,707788800,by decide,by decide⟩ : ℚ) (⟨145142103,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11018_0_0v (by simp) n11018_0_0t9
private theorem n11018_0_0j4 : SpanFeatureComponent (atomOwner ⟨11018,by decide⟩) 138 (⟨489840947,707788800,by decide,by decide⟩ : ℚ) (⟨145142103,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11018_valid endpointValue11019_valid endpointPass11018_4
private theorem n11018_0_0j10 : SpanFeatureComponent (atomOwner ⟨11018,by decide⟩) 138 (⟨489840947,707788800,by decide,by decide⟩ : ℚ) (⟨145142103,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11018_valid endpointValue11019_valid endpointPass11018_10
theorem atomReplay11018 : Numerics.SpanFeatureBounds (atomOwner ⟨11018,by decide⟩) (atomSpan ⟨11018,by decide⟩) (atomLeft ⟨11018,by decide⟩) (atomRight ⟨11018,by decide⟩) := by
  have hs : atomSpan ⟨11018,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11018,by decide⟩ = (⟨489840947,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11018,by decide⟩ = (⟨145142103,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11018_0_0j0
  · exact n11018_0_0j1
  · exact n11018_0_0j2
  · exact n11018_0_0j3
  · exact n11018_0_0j4
  · exact n11018_0_0j5
  · exact n11018_0_0j6
  · exact n11018_0_0j7
  · exact n11018_0_0j8
  · exact n11018_0_0j9
  · exact n11018_0_0j10
private theorem n11019_0_0j0 : SpanFeatureComponent (atomOwner ⟨11019,by decide⟩) 138 (⟨145142103,209715200,by decide,by decide⟩ : ℚ) (⟨61233533,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11019_0_0v (by simp) n11019_0_0t0
private theorem n11019_0_0j1 : SpanFeatureComponent (atomOwner ⟨11019,by decide⟩) 138 (⟨145142103,209715200,by decide,by decide⟩ : ℚ) (⟨61233533,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11019_0_0v (by simp) n11019_0_0t1
private theorem n11019_0_0j2 : SpanFeatureComponent (atomOwner ⟨11019,by decide⟩) 138 (⟨145142103,209715200,by decide,by decide⟩ : ℚ) (⟨61233533,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11019_0_0v (by simp) n11019_0_0t2
private theorem n11019_0_0j3 : SpanFeatureComponent (atomOwner ⟨11019,by decide⟩) 138 (⟨145142103,209715200,by decide,by decide⟩ : ℚ) (⟨61233533,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11019_0_0v (by simp) n11019_0_0t3
private theorem n11019_0_0j5 : SpanFeatureComponent (atomOwner ⟨11019,by decide⟩) 138 (⟨145142103,209715200,by decide,by decide⟩ : ℚ) (⟨61233533,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11019_0_0v (by simp) n11019_0_0t5
private theorem n11019_0_0j6 : SpanFeatureComponent (atomOwner ⟨11019,by decide⟩) 138 (⟨145142103,209715200,by decide,by decide⟩ : ℚ) (⟨61233533,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11019_0_0v (fun _ => activeSpan138) n11019_0_0t6
private theorem n11019_0_0j7 : SpanFeatureComponent (atomOwner ⟨11019,by decide⟩) 138 (⟨145142103,209715200,by decide,by decide⟩ : ℚ) (⟨61233533,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11019_0_0v (by simp) n11019_0_0t7
private theorem n11019_0_0j8 : SpanFeatureComponent (atomOwner ⟨11019,by decide⟩) 138 (⟨145142103,209715200,by decide,by decide⟩ : ℚ) (⟨61233533,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11019_0_0v (by simp) n11019_0_0t8
private theorem n11019_0_0j9 : SpanFeatureComponent (atomOwner ⟨11019,by decide⟩) 138 (⟨145142103,209715200,by decide,by decide⟩ : ℚ) (⟨61233533,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11019_0_0v (by simp) n11019_0_0t9
private theorem n11019_0_0j4 : SpanFeatureComponent (atomOwner ⟨11019,by decide⟩) 138 (⟨145142103,209715200,by decide,by decide⟩ : ℚ) (⟨61233533,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11019_valid endpointValue11020_valid endpointPass11019_4
private theorem n11019_0_0j10 : SpanFeatureComponent (atomOwner ⟨11019,by decide⟩) 138 (⟨145142103,209715200,by decide,by decide⟩ : ℚ) (⟨61233533,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11019_valid endpointValue11020_valid endpointPass11019_10
theorem atomReplay11019 : Numerics.SpanFeatureBounds (atomOwner ⟨11019,by decide⟩) (atomSpan ⟨11019,by decide⟩) (atomLeft ⟨11019,by decide⟩) (atomRight ⟨11019,by decide⟩) := by
  have hs : atomSpan ⟨11019,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11019,by decide⟩ = (⟨145142103,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11019,by decide⟩ = (⟨61233533,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11019_0_0j0
  · exact n11019_0_0j1
  · exact n11019_0_0j2
  · exact n11019_0_0j3
  · exact n11019_0_0j4
  · exact n11019_0_0j5
  · exact n11019_0_0j6
  · exact n11019_0_0j7
  · exact n11019_0_0j8
  · exact n11019_0_0j9
  · exact n11019_0_0j10
private theorem n11020_0_0j0 : SpanFeatureComponent (atomOwner ⟨11020,by decide⟩) 138 (⟨61233533,88473600,by decide,by decide⟩ : ℚ) (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11020_0_0v (by simp) n11020_0_0t0
private theorem n11020_0_0j1 : SpanFeatureComponent (atomOwner ⟨11020,by decide⟩) 138 (⟨61233533,88473600,by decide,by decide⟩ : ℚ) (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11020_0_0v (by simp) n11020_0_0t1
private theorem n11020_0_0j2 : SpanFeatureComponent (atomOwner ⟨11020,by decide⟩) 138 (⟨61233533,88473600,by decide,by decide⟩ : ℚ) (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11020_0_0v (by simp) n11020_0_0t2
private theorem n11020_0_0j3 : SpanFeatureComponent (atomOwner ⟨11020,by decide⟩) 138 (⟨61233533,88473600,by decide,by decide⟩ : ℚ) (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11020_0_0v (by simp) n11020_0_0t3
private theorem n11020_0_0j5 : SpanFeatureComponent (atomOwner ⟨11020,by decide⟩) 138 (⟨61233533,88473600,by decide,by decide⟩ : ℚ) (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11020_0_0v (by simp) n11020_0_0t5
private theorem n11020_0_0j6 : SpanFeatureComponent (atomOwner ⟨11020,by decide⟩) 138 (⟨61233533,88473600,by decide,by decide⟩ : ℚ) (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11020_0_0v (fun _ => activeSpan138) n11020_0_0t6
private theorem n11020_0_0j7 : SpanFeatureComponent (atomOwner ⟨11020,by decide⟩) 138 (⟨61233533,88473600,by decide,by decide⟩ : ℚ) (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11020_0_0v (by simp) n11020_0_0t7
private theorem n11020_0_0j8 : SpanFeatureComponent (atomOwner ⟨11020,by decide⟩) 138 (⟨61233533,88473600,by decide,by decide⟩ : ℚ) (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11020_0_0v (by simp) n11020_0_0t8
private theorem n11020_0_0j9 : SpanFeatureComponent (atomOwner ⟨11020,by decide⟩) 138 (⟨61233533,88473600,by decide,by decide⟩ : ℚ) (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11020_0_0v (by simp) n11020_0_0t9
private theorem n11020_0_0j4 : SpanFeatureComponent (atomOwner ⟨11020,by decide⟩) 138 (⟨61233533,88473600,by decide,by decide⟩ : ℚ) (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11020_valid endpointValue11021_valid endpointPass11020_4
private theorem n11020_0_0j10 : SpanFeatureComponent (atomOwner ⟨11020,by decide⟩) 138 (⟨61233533,88473600,by decide,by decide⟩ : ℚ) (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11020_valid endpointValue11021_valid endpointPass11020_10
theorem atomReplay11020 : Numerics.SpanFeatureBounds (atomOwner ⟨11020,by decide⟩) (atomSpan ⟨11020,by decide⟩) (atomLeft ⟨11020,by decide⟩) (atomRight ⟨11020,by decide⟩) := by
  have hs : atomSpan ⟨11020,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11020,by decide⟩ = (⟨61233533,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11020,by decide⟩ = (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11020_0_0j0
  · exact n11020_0_0j1
  · exact n11020_0_0j2
  · exact n11020_0_0j3
  · exact n11020_0_0j4
  · exact n11020_0_0j5
  · exact n11020_0_0j6
  · exact n11020_0_0j7
  · exact n11020_0_0j8
  · exact n11020_0_0j9
  · exact n11020_0_0j10
private theorem n11021_0_0j0 : SpanFeatureComponent (atomOwner ⟨11021,by decide⟩) 138 (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) (⟨18144283,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11021_0_0v (by simp) n11021_0_0t0
private theorem n11021_0_0j1 : SpanFeatureComponent (atomOwner ⟨11021,by decide⟩) 138 (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) (⟨18144283,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11021_0_0v (by simp) n11021_0_0t1
private theorem n11021_0_0j2 : SpanFeatureComponent (atomOwner ⟨11021,by decide⟩) 138 (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) (⟨18144283,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11021_0_0v (by simp) n11021_0_0t2
private theorem n11021_0_0j3 : SpanFeatureComponent (atomOwner ⟨11021,by decide⟩) 138 (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) (⟨18144283,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11021_0_0v (by simp) n11021_0_0t3
private theorem n11021_0_0j5 : SpanFeatureComponent (atomOwner ⟨11021,by decide⟩) 138 (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) (⟨18144283,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11021_0_0v (by simp) n11021_0_0t5
private theorem n11021_0_0j6 : SpanFeatureComponent (atomOwner ⟨11021,by decide⟩) 138 (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) (⟨18144283,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11021_0_0v (fun _ => activeSpan138) n11021_0_0t6
private theorem n11021_0_0j7 : SpanFeatureComponent (atomOwner ⟨11021,by decide⟩) 138 (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) (⟨18144283,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11021_0_0v (by simp) n11021_0_0t7
private theorem n11021_0_0j8 : SpanFeatureComponent (atomOwner ⟨11021,by decide⟩) 138 (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) (⟨18144283,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11021_0_0v (by simp) n11021_0_0t8
private theorem n11021_0_0j9 : SpanFeatureComponent (atomOwner ⟨11021,by decide⟩) 138 (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) (⟨18144283,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11021_0_0v (by simp) n11021_0_0t9
private theorem n11021_0_0j4 : SpanFeatureComponent (atomOwner ⟨11021,by decide⟩) 138 (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) (⟨18144283,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11021_valid endpointValue11022_valid endpointPass11021_4
private theorem n11021_0_0j10 : SpanFeatureComponent (atomOwner ⟨11021,by decide⟩) 138 (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) (⟨18144283,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11021_valid endpointValue11022_valid endpointPass11021_10
theorem atomReplay11021 : Numerics.SpanFeatureBounds (atomOwner ⟨11021,by decide⟩) (atomSpan ⟨11021,by decide⟩) (atomLeft ⟨11021,by decide⟩) (atomRight ⟨11021,by decide⟩) := by
  have hs : atomSpan ⟨11021,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11021,by decide⟩ = (⟨3919055563,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11021,by decide⟩ = (⟨18144283,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11021_0_0j0
  · exact n11021_0_0j1
  · exact n11021_0_0j2
  · exact n11021_0_0j3
  · exact n11021_0_0j4
  · exact n11021_0_0j5
  · exact n11021_0_0j6
  · exact n11021_0_0j7
  · exact n11021_0_0j8
  · exact n11021_0_0j9
  · exact n11021_0_0j10
private theorem n11022_0_0j0 : SpanFeatureComponent (atomOwner ⟨11022,by decide⟩) 138 (⟨18144283,26214400,by decide,by decide⟩ : ℚ) (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11022_0_0v (by simp) n11022_0_0t0
private theorem n11022_0_0j1 : SpanFeatureComponent (atomOwner ⟨11022,by decide⟩) 138 (⟨18144283,26214400,by decide,by decide⟩ : ℚ) (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11022_0_0v (by simp) n11022_0_0t1
private theorem n11022_0_0j2 : SpanFeatureComponent (atomOwner ⟨11022,by decide⟩) 138 (⟨18144283,26214400,by decide,by decide⟩ : ℚ) (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11022_0_0v (by simp) n11022_0_0t2
private theorem n11022_0_0j3 : SpanFeatureComponent (atomOwner ⟨11022,by decide⟩) 138 (⟨18144283,26214400,by decide,by decide⟩ : ℚ) (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11022_0_0v (by simp) n11022_0_0t3
private theorem n11022_0_0j5 : SpanFeatureComponent (atomOwner ⟨11022,by decide⟩) 138 (⟨18144283,26214400,by decide,by decide⟩ : ℚ) (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11022_0_0v (by simp) n11022_0_0t5
private theorem n11022_0_0j6 : SpanFeatureComponent (atomOwner ⟨11022,by decide⟩) 138 (⟨18144283,26214400,by decide,by decide⟩ : ℚ) (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11022_0_0v (fun _ => activeSpan138) n11022_0_0t6
private theorem n11022_0_0j7 : SpanFeatureComponent (atomOwner ⟨11022,by decide⟩) 138 (⟨18144283,26214400,by decide,by decide⟩ : ℚ) (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11022_0_0v (by simp) n11022_0_0t7
private theorem n11022_0_0j8 : SpanFeatureComponent (atomOwner ⟨11022,by decide⟩) 138 (⟨18144283,26214400,by decide,by decide⟩ : ℚ) (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11022_0_0v (by simp) n11022_0_0t8
private theorem n11022_0_0j9 : SpanFeatureComponent (atomOwner ⟨11022,by decide⟩) 138 (⟨18144283,26214400,by decide,by decide⟩ : ℚ) (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11022_0_0v (by simp) n11022_0_0t9
private theorem n11022_0_0j4 : SpanFeatureComponent (atomOwner ⟨11022,by decide⟩) 138 (⟨18144283,26214400,by decide,by decide⟩ : ℚ) (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11022_valid endpointValue11023_valid endpointPass11022_4
private theorem n11022_0_0j10 : SpanFeatureComponent (atomOwner ⟨11022,by decide⟩) 138 (⟨18144283,26214400,by decide,by decide⟩ : ℚ) (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11022_valid endpointValue11023_valid endpointPass11022_10
theorem atomReplay11022 : Numerics.SpanFeatureBounds (atomOwner ⟨11022,by decide⟩) (atomSpan ⟨11022,by decide⟩) (atomLeft ⟨11022,by decide⟩) (atomRight ⟨11022,by decide⟩) := by
  have hs : atomSpan ⟨11022,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11022,by decide⟩ = (⟨18144283,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11022,by decide⟩ = (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11022_0_0j0
  · exact n11022_0_0j1
  · exact n11022_0_0j2
  · exact n11022_0_0j3
  · exact n11022_0_0j4
  · exact n11022_0_0j5
  · exact n11022_0_0j6
  · exact n11022_0_0j7
  · exact n11022_0_0j8
  · exact n11022_0_0j9
  · exact n11022_0_0j10
private theorem n11023_0_0j0 : SpanFeatureComponent (atomOwner ⟨11023,by decide⟩) 138 (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) (⟨956881,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11023_0_0v (by simp) n11023_0_0t0
private theorem n11023_0_0j1 : SpanFeatureComponent (atomOwner ⟨11023,by decide⟩) 138 (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) (⟨956881,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11023_0_0v (by simp) n11023_0_0t1
private theorem n11023_0_0j2 : SpanFeatureComponent (atomOwner ⟨11023,by decide⟩) 138 (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) (⟨956881,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11023_0_0v (by simp) n11023_0_0t2
private theorem n11023_0_0j3 : SpanFeatureComponent (atomOwner ⟨11023,by decide⟩) 138 (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) (⟨956881,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11023_0_0v (by simp) n11023_0_0t3
private theorem n11023_0_0j5 : SpanFeatureComponent (atomOwner ⟨11023,by decide⟩) 138 (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) (⟨956881,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11023_0_0v (by simp) n11023_0_0t5
private theorem n11023_0_0j6 : SpanFeatureComponent (atomOwner ⟨11023,by decide⟩) 138 (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) (⟨956881,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11023_0_0v (fun _ => activeSpan138) n11023_0_0t6
private theorem n11023_0_0j7 : SpanFeatureComponent (atomOwner ⟨11023,by decide⟩) 138 (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) (⟨956881,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11023_0_0v (by simp) n11023_0_0t7
private theorem n11023_0_0j8 : SpanFeatureComponent (atomOwner ⟨11023,by decide⟩) 138 (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) (⟨956881,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11023_0_0v (by simp) n11023_0_0t8
private theorem n11023_0_0j9 : SpanFeatureComponent (atomOwner ⟨11023,by decide⟩) 138 (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) (⟨956881,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11023_0_0v (by simp) n11023_0_0t9
private theorem n11023_0_0j4 : SpanFeatureComponent (atomOwner ⟨11023,by decide⟩) 138 (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) (⟨956881,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11023_valid endpointValue11024_valid endpointPass11023_4
private theorem n11023_0_0j10 : SpanFeatureComponent (atomOwner ⟨11023,by decide⟩) 138 (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) (⟨956881,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11023_valid endpointValue11024_valid endpointPass11023_10
theorem atomReplay11023 : Numerics.SpanFeatureBounds (atomOwner ⟨11023,by decide⟩) (atomSpan ⟨11023,by decide⟩) (atomLeft ⟨11023,by decide⟩) (atomRight ⟨11023,by decide⟩) := by
  have hs : atomSpan ⟨11023,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11023,by decide⟩ = (⟨3919274801,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11023,by decide⟩ = (⟨956881,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11023_0_0j0
  · exact n11023_0_0j1
  · exact n11023_0_0j2
  · exact n11023_0_0j3
  · exact n11023_0_0j4
  · exact n11023_0_0j5
  · exact n11023_0_0j6
  · exact n11023_0_0j7
  · exact n11023_0_0j8
  · exact n11023_0_0j9
  · exact n11023_0_0j10
private theorem n11024_0_0j0 : SpanFeatureComponent (atomOwner ⟨11024,by decide⟩) 138 (⟨956881,1382400,by decide,by decide⟩ : ℚ) (⟨145166461,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11024_0_0v (by simp) n11024_0_0t0
private theorem n11024_0_0j1 : SpanFeatureComponent (atomOwner ⟨11024,by decide⟩) 138 (⟨956881,1382400,by decide,by decide⟩ : ℚ) (⟨145166461,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11024_0_0v (by simp) n11024_0_0t1
private theorem n11024_0_0j2 : SpanFeatureComponent (atomOwner ⟨11024,by decide⟩) 138 (⟨956881,1382400,by decide,by decide⟩ : ℚ) (⟨145166461,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11024_0_0v (by simp) n11024_0_0t2
private theorem n11024_0_0j3 : SpanFeatureComponent (atomOwner ⟨11024,by decide⟩) 138 (⟨956881,1382400,by decide,by decide⟩ : ℚ) (⟨145166461,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11024_0_0v (by simp) n11024_0_0t3
private theorem n11024_0_0j5 : SpanFeatureComponent (atomOwner ⟨11024,by decide⟩) 138 (⟨956881,1382400,by decide,by decide⟩ : ℚ) (⟨145166461,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11024_0_0v (by simp) n11024_0_0t5
private theorem n11024_0_0j6 : SpanFeatureComponent (atomOwner ⟨11024,by decide⟩) 138 (⟨956881,1382400,by decide,by decide⟩ : ℚ) (⟨145166461,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11024_0_0v (fun _ => activeSpan138) n11024_0_0t6
private theorem n11024_0_0j7 : SpanFeatureComponent (atomOwner ⟨11024,by decide⟩) 138 (⟨956881,1382400,by decide,by decide⟩ : ℚ) (⟨145166461,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11024_0_0v (by simp) n11024_0_0t7
private theorem n11024_0_0j8 : SpanFeatureComponent (atomOwner ⟨11024,by decide⟩) 138 (⟨956881,1382400,by decide,by decide⟩ : ℚ) (⟨145166461,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11024_0_0v (by simp) n11024_0_0t8
private theorem n11024_0_0j9 : SpanFeatureComponent (atomOwner ⟨11024,by decide⟩) 138 (⟨956881,1382400,by decide,by decide⟩ : ℚ) (⟨145166461,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11024_0_0v (by simp) n11024_0_0t9
private theorem n11024_0_0j4 : SpanFeatureComponent (atomOwner ⟨11024,by decide⟩) 138 (⟨956881,1382400,by decide,by decide⟩ : ℚ) (⟨145166461,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11024_valid endpointValue11025_valid endpointPass11024_4
private theorem n11024_0_0j10 : SpanFeatureComponent (atomOwner ⟨11024,by decide⟩) 138 (⟨956881,1382400,by decide,by decide⟩ : ℚ) (⟨145166461,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11024_valid endpointValue11025_valid endpointPass11024_10
theorem atomReplay11024 : Numerics.SpanFeatureBounds (atomOwner ⟨11024,by decide⟩) (atomSpan ⟨11024,by decide⟩) (atomLeft ⟨11024,by decide⟩) (atomRight ⟨11024,by decide⟩) := by
  have hs : atomSpan ⟨11024,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11024,by decide⟩ = (⟨956881,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11024,by decide⟩ = (⟨145166461,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11024_0_0j0
  · exact n11024_0_0j1
  · exact n11024_0_0j2
  · exact n11024_0_0j3
  · exact n11024_0_0j4
  · exact n11024_0_0j5
  · exact n11024_0_0j6
  · exact n11024_0_0j7
  · exact n11024_0_0j8
  · exact n11024_0_0j9
  · exact n11024_0_0j10
private theorem n11025_0_0j0 : SpanFeatureComponent (atomOwner ⟨11025,by decide⟩) 138 (⟨145166461,209715200,by decide,by decide⟩ : ℚ) (⟨489950551,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11025_0_0v (by simp) n11025_0_0t0
private theorem n11025_0_0j1 : SpanFeatureComponent (atomOwner ⟨11025,by decide⟩) 138 (⟨145166461,209715200,by decide,by decide⟩ : ℚ) (⟨489950551,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11025_0_0v (by simp) n11025_0_0t1
private theorem n11025_0_0j2 : SpanFeatureComponent (atomOwner ⟨11025,by decide⟩) 138 (⟨145166461,209715200,by decide,by decide⟩ : ℚ) (⟨489950551,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11025_0_0v (by simp) n11025_0_0t2
private theorem n11025_0_0j3 : SpanFeatureComponent (atomOwner ⟨11025,by decide⟩) 138 (⟨145166461,209715200,by decide,by decide⟩ : ℚ) (⟨489950551,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11025_0_0v (by simp) n11025_0_0t3
private theorem n11025_0_0j5 : SpanFeatureComponent (atomOwner ⟨11025,by decide⟩) 138 (⟨145166461,209715200,by decide,by decide⟩ : ℚ) (⟨489950551,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11025_0_0v (by simp) n11025_0_0t5
private theorem n11025_0_0j6 : SpanFeatureComponent (atomOwner ⟨11025,by decide⟩) 138 (⟨145166461,209715200,by decide,by decide⟩ : ℚ) (⟨489950551,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11025_0_0v (fun _ => activeSpan138) n11025_0_0t6
private theorem n11025_0_0j7 : SpanFeatureComponent (atomOwner ⟨11025,by decide⟩) 138 (⟨145166461,209715200,by decide,by decide⟩ : ℚ) (⟨489950551,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11025_0_0v (by simp) n11025_0_0t7
private theorem n11025_0_0j8 : SpanFeatureComponent (atomOwner ⟨11025,by decide⟩) 138 (⟨145166461,209715200,by decide,by decide⟩ : ℚ) (⟨489950551,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11025_0_0v (by simp) n11025_0_0t8
private theorem n11025_0_0j9 : SpanFeatureComponent (atomOwner ⟨11025,by decide⟩) 138 (⟨145166461,209715200,by decide,by decide⟩ : ℚ) (⟨489950551,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11025_0_0v (by simp) n11025_0_0t9
private theorem n11025_0_0j4 : SpanFeatureComponent (atomOwner ⟨11025,by decide⟩) 138 (⟨145166461,209715200,by decide,by decide⟩ : ℚ) (⟨489950551,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11025_valid endpointValue11026_valid endpointPass11025_4
private theorem n11025_0_0j10 : SpanFeatureComponent (atomOwner ⟨11025,by decide⟩) 138 (⟨145166461,209715200,by decide,by decide⟩ : ℚ) (⟨489950551,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11025_valid endpointValue11026_valid endpointPass11025_10
theorem atomReplay11025 : Numerics.SpanFeatureBounds (atomOwner ⟨11025,by decide⟩) (atomSpan ⟨11025,by decide⟩) (atomLeft ⟨11025,by decide⟩) (atomRight ⟨11025,by decide⟩) := by
  have hs : atomSpan ⟨11025,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11025,by decide⟩ = (⟨145166461,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11025,by decide⟩ = (⟨489950551,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11025_0_0j0
  · exact n11025_0_0j1
  · exact n11025_0_0j2
  · exact n11025_0_0j3
  · exact n11025_0_0j4
  · exact n11025_0_0j5
  · exact n11025_0_0j6
  · exact n11025_0_0j7
  · exact n11025_0_0j8
  · exact n11025_0_0j9
  · exact n11025_0_0j10
private theorem n11026_0_0j0 : SpanFeatureComponent (atomOwner ⟨11026,by decide⟩) 138 (⟨489950551,707788800,by decide,by decide⟩ : ℚ) (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11026_0_0v (by simp) n11026_0_0t0
private theorem n11026_0_0j1 : SpanFeatureComponent (atomOwner ⟨11026,by decide⟩) 138 (⟨489950551,707788800,by decide,by decide⟩ : ℚ) (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11026_0_0v (by simp) n11026_0_0t1
private theorem n11026_0_0j2 : SpanFeatureComponent (atomOwner ⟨11026,by decide⟩) 138 (⟨489950551,707788800,by decide,by decide⟩ : ℚ) (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11026_0_0v (by simp) n11026_0_0t2
private theorem n11026_0_0j3 : SpanFeatureComponent (atomOwner ⟨11026,by decide⟩) 138 (⟨489950551,707788800,by decide,by decide⟩ : ℚ) (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11026_0_0v (by simp) n11026_0_0t3
private theorem n11026_0_0j5 : SpanFeatureComponent (atomOwner ⟨11026,by decide⟩) 138 (⟨489950551,707788800,by decide,by decide⟩ : ℚ) (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11026_0_0v (by simp) n11026_0_0t5
private theorem n11026_0_0j6 : SpanFeatureComponent (atomOwner ⟨11026,by decide⟩) 138 (⟨489950551,707788800,by decide,by decide⟩ : ℚ) (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11026_0_0v (fun _ => activeSpan138) n11026_0_0t6
private theorem n11026_0_0j7 : SpanFeatureComponent (atomOwner ⟨11026,by decide⟩) 138 (⟨489950551,707788800,by decide,by decide⟩ : ℚ) (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11026_0_0v (by simp) n11026_0_0t7
private theorem n11026_0_0j8 : SpanFeatureComponent (atomOwner ⟨11026,by decide⟩) 138 (⟨489950551,707788800,by decide,by decide⟩ : ℚ) (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11026_0_0v (by simp) n11026_0_0t8
private theorem n11026_0_0j9 : SpanFeatureComponent (atomOwner ⟨11026,by decide⟩) 138 (⟨489950551,707788800,by decide,by decide⟩ : ℚ) (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11026_0_0v (by simp) n11026_0_0t9
private theorem n11026_0_0j4 : SpanFeatureComponent (atomOwner ⟨11026,by decide⟩) 138 (⟨489950551,707788800,by decide,by decide⟩ : ℚ) (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11026_valid endpointValue11027_valid endpointPass11026_4
private theorem n11026_0_0j10 : SpanFeatureComponent (atomOwner ⟨11026,by decide⟩) 138 (⟨489950551,707788800,by decide,by decide⟩ : ℚ) (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11026_valid endpointValue11027_valid endpointPass11026_10
theorem atomReplay11026 : Numerics.SpanFeatureBounds (atomOwner ⟨11026,by decide⟩) (atomSpan ⟨11026,by decide⟩) (atomLeft ⟨11026,by decide⟩) (atomRight ⟨11026,by decide⟩) := by
  have hs : atomSpan ⟨11026,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11026,by decide⟩ = (⟨489950551,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11026,by decide⟩ = (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11026_0_0j0
  · exact n11026_0_0j1
  · exact n11026_0_0j2
  · exact n11026_0_0j3
  · exact n11026_0_0j4
  · exact n11026_0_0j5
  · exact n11026_0_0j6
  · exact n11026_0_0j7
  · exact n11026_0_0j8
  · exact n11026_0_0j9
  · exact n11026_0_0j10
private theorem n11027_0_0j0 : SpanFeatureComponent (atomOwner ⟨11027,by decide⟩) 138 (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) (⟨2268417,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11027_0_0v (by simp) n11027_0_0t0
private theorem n11027_0_0j1 : SpanFeatureComponent (atomOwner ⟨11027,by decide⟩) 138 (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) (⟨2268417,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11027_0_0v (by simp) n11027_0_0t1
private theorem n11027_0_0j2 : SpanFeatureComponent (atomOwner ⟨11027,by decide⟩) 138 (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) (⟨2268417,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11027_0_0v (by simp) n11027_0_0t2
private theorem n11027_0_0j3 : SpanFeatureComponent (atomOwner ⟨11027,by decide⟩) 138 (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) (⟨2268417,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11027_0_0v (by simp) n11027_0_0t3
private theorem n11027_0_0j5 : SpanFeatureComponent (atomOwner ⟨11027,by decide⟩) 138 (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) (⟨2268417,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11027_0_0v (by simp) n11027_0_0t5
private theorem n11027_0_0j6 : SpanFeatureComponent (atomOwner ⟨11027,by decide⟩) 138 (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) (⟨2268417,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11027_0_0v (fun _ => activeSpan138) n11027_0_0t6
private theorem n11027_0_0j7 : SpanFeatureComponent (atomOwner ⟨11027,by decide⟩) 138 (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) (⟨2268417,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11027_0_0v (by simp) n11027_0_0t7
private theorem n11027_0_0j8 : SpanFeatureComponent (atomOwner ⟨11027,by decide⟩) 138 (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) (⟨2268417,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11027_0_0v (by simp) n11027_0_0t8
private theorem n11027_0_0j9 : SpanFeatureComponent (atomOwner ⟨11027,by decide⟩) 138 (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) (⟨2268417,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11027_0_0v (by simp) n11027_0_0t9
private theorem n11027_0_0j4 : SpanFeatureComponent (atomOwner ⟨11027,by decide⟩) 138 (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) (⟨2268417,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11027_valid endpointValue11028_valid endpointPass11027_4
private theorem n11027_0_0j10 : SpanFeatureComponent (atomOwner ⟨11027,by decide⟩) 138 (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) (⟨2268417,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11027_valid endpointValue11028_valid endpointPass11027_10
theorem atomReplay11027 : Numerics.SpanFeatureBounds (atomOwner ⟨11027,by decide⟩) (atomSpan ⟨11027,by decide⟩) (atomLeft ⟨11027,by decide⟩) (atomRight ⟨11027,by decide⟩) := by
  have hs : atomSpan ⟨11027,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11027,by decide⟩ = (⟨3919714453,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11027,by decide⟩ = (⟨2268417,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11027_0_0j0
  · exact n11027_0_0j1
  · exact n11027_0_0j2
  · exact n11027_0_0j3
  · exact n11027_0_0j4
  · exact n11027_0_0j5
  · exact n11027_0_0j6
  · exact n11027_0_0j7
  · exact n11027_0_0j8
  · exact n11027_0_0j9
  · exact n11027_0_0j10
private theorem n11028_0_0j0 : SpanFeatureComponent (atomOwner ⟨11028,by decide⟩) 138 (⟨2268417,3276800,by decide,by decide⟩ : ℚ) (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11028_0_0v (by simp) n11028_0_0t0
private theorem n11028_0_0j1 : SpanFeatureComponent (atomOwner ⟨11028,by decide⟩) 138 (⟨2268417,3276800,by decide,by decide⟩ : ℚ) (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11028_0_0v (by simp) n11028_0_0t1
private theorem n11028_0_0j2 : SpanFeatureComponent (atomOwner ⟨11028,by decide⟩) 138 (⟨2268417,3276800,by decide,by decide⟩ : ℚ) (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11028_0_0v (by simp) n11028_0_0t2
private theorem n11028_0_0j3 : SpanFeatureComponent (atomOwner ⟨11028,by decide⟩) 138 (⟨2268417,3276800,by decide,by decide⟩ : ℚ) (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11028_0_0v (by simp) n11028_0_0t3
private theorem n11028_0_0j5 : SpanFeatureComponent (atomOwner ⟨11028,by decide⟩) 138 (⟨2268417,3276800,by decide,by decide⟩ : ℚ) (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11028_0_0v (by simp) n11028_0_0t5
private theorem n11028_0_0j6 : SpanFeatureComponent (atomOwner ⟨11028,by decide⟩) 138 (⟨2268417,3276800,by decide,by decide⟩ : ℚ) (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11028_0_0v (fun _ => activeSpan138) n11028_0_0t6
private theorem n11028_0_0j7 : SpanFeatureComponent (atomOwner ⟨11028,by decide⟩) 138 (⟨2268417,3276800,by decide,by decide⟩ : ℚ) (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11028_0_0v (by simp) n11028_0_0t7
private theorem n11028_0_0j8 : SpanFeatureComponent (atomOwner ⟨11028,by decide⟩) 138 (⟨2268417,3276800,by decide,by decide⟩ : ℚ) (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11028_0_0v (by simp) n11028_0_0t8
private theorem n11028_0_0j9 : SpanFeatureComponent (atomOwner ⟨11028,by decide⟩) 138 (⟨2268417,3276800,by decide,by decide⟩ : ℚ) (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11028_0_0v (by simp) n11028_0_0t9
private theorem n11028_0_0j4 : SpanFeatureComponent (atomOwner ⟨11028,by decide⟩) 138 (⟨2268417,3276800,by decide,by decide⟩ : ℚ) (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11028_valid endpointValue11029_valid endpointPass11028_4
private theorem n11028_0_0j10 : SpanFeatureComponent (atomOwner ⟨11028,by decide⟩) 138 (⟨2268417,3276800,by decide,by decide⟩ : ℚ) (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11028_valid endpointValue11029_valid endpointPass11028_10
theorem atomReplay11028 : Numerics.SpanFeatureBounds (atomOwner ⟨11028,by decide⟩) (atomSpan ⟨11028,by decide⟩) (atomLeft ⟨11028,by decide⟩) (atomRight ⟨11028,by decide⟩) := by
  have hs : atomSpan ⟨11028,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11028,by decide⟩ = (⟨2268417,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11028,by decide⟩ = (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11028_0_0j0
  · exact n11028_0_0j1
  · exact n11028_0_0j2
  · exact n11028_0_0j3
  · exact n11028_0_0j4
  · exact n11028_0_0j5
  · exact n11028_0_0j6
  · exact n11028_0_0j7
  · exact n11028_0_0j8
  · exact n11028_0_0j9
  · exact n11028_0_0j10
private theorem n11029_0_0j0 : SpanFeatureComponent (atomOwner ⟨11029,by decide⟩) 138 (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) (⟨490005629,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11029_0_0v (by simp) n11029_0_0t0
private theorem n11029_0_0j1 : SpanFeatureComponent (atomOwner ⟨11029,by decide⟩) 138 (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) (⟨490005629,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11029_0_0v (by simp) n11029_0_0t1
private theorem n11029_0_0j2 : SpanFeatureComponent (atomOwner ⟨11029,by decide⟩) 138 (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) (⟨490005629,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11029_0_0v (by simp) n11029_0_0t2
private theorem n11029_0_0j3 : SpanFeatureComponent (atomOwner ⟨11029,by decide⟩) 138 (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) (⟨490005629,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11029_0_0v (by simp) n11029_0_0t3
private theorem n11029_0_0j5 : SpanFeatureComponent (atomOwner ⟨11029,by decide⟩) 138 (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) (⟨490005629,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11029_0_0v (by simp) n11029_0_0t5
private theorem n11029_0_0j6 : SpanFeatureComponent (atomOwner ⟨11029,by decide⟩) 138 (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) (⟨490005629,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11029_0_0v (fun _ => activeSpan138) n11029_0_0t6
private theorem n11029_0_0j7 : SpanFeatureComponent (atomOwner ⟨11029,by decide⟩) 138 (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) (⟨490005629,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11029_0_0v (by simp) n11029_0_0t7
private theorem n11029_0_0j8 : SpanFeatureComponent (atomOwner ⟨11029,by decide⟩) 138 (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) (⟨490005629,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11029_0_0v (by simp) n11029_0_0t8
private theorem n11029_0_0j9 : SpanFeatureComponent (atomOwner ⟨11029,by decide⟩) 138 (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) (⟨490005629,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11029_0_0v (by simp) n11029_0_0t9
private theorem n11029_0_0j4 : SpanFeatureComponent (atomOwner ⟨11029,by decide⟩) 138 (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) (⟨490005629,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11029_valid endpointValue11030_valid endpointPass11029_4
private theorem n11029_0_0j10 : SpanFeatureComponent (atomOwner ⟨11029,by decide⟩) 138 (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) (⟨490005629,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11029_valid endpointValue11030_valid endpointPass11029_10
theorem atomReplay11029 : Numerics.SpanFeatureBounds (atomOwner ⟨11029,by decide⟩) (atomSpan ⟨11029,by decide⟩) (atomLeft ⟨11029,by decide⟩) (atomRight ⟨11029,by decide⟩) := by
  have hs : atomSpan ⟨11029,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11029,by decide⟩ = (⟨3919934771,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11029,by decide⟩ = (⟨490005629,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11029_0_0j0
  · exact n11029_0_0j1
  · exact n11029_0_0j2
  · exact n11029_0_0j3
  · exact n11029_0_0j4
  · exact n11029_0_0j5
  · exact n11029_0_0j6
  · exact n11029_0_0j7
  · exact n11029_0_0j8
  · exact n11029_0_0j9
  · exact n11029_0_0j10
private theorem n11030_0_0j0 : SpanFeatureComponent (atomOwner ⟨11030,by decide⟩) 138 (⟨490005629,707788800,by decide,by decide⟩ : ℚ) (⟨145190939,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11030_0_0v (by simp) n11030_0_0t0
private theorem n11030_0_0j1 : SpanFeatureComponent (atomOwner ⟨11030,by decide⟩) 138 (⟨490005629,707788800,by decide,by decide⟩ : ℚ) (⟨145190939,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11030_0_0v (by simp) n11030_0_0t1
private theorem n11030_0_0j2 : SpanFeatureComponent (atomOwner ⟨11030,by decide⟩) 138 (⟨490005629,707788800,by decide,by decide⟩ : ℚ) (⟨145190939,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11030_0_0v (by simp) n11030_0_0t2
private theorem n11030_0_0j3 : SpanFeatureComponent (atomOwner ⟨11030,by decide⟩) 138 (⟨490005629,707788800,by decide,by decide⟩ : ℚ) (⟨145190939,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11030_0_0v (by simp) n11030_0_0t3
private theorem n11030_0_0j5 : SpanFeatureComponent (atomOwner ⟨11030,by decide⟩) 138 (⟨490005629,707788800,by decide,by decide⟩ : ℚ) (⟨145190939,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11030_0_0v (by simp) n11030_0_0t5
private theorem n11030_0_0j6 : SpanFeatureComponent (atomOwner ⟨11030,by decide⟩) 138 (⟨490005629,707788800,by decide,by decide⟩ : ℚ) (⟨145190939,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11030_0_0v (fun _ => activeSpan138) n11030_0_0t6
private theorem n11030_0_0j7 : SpanFeatureComponent (atomOwner ⟨11030,by decide⟩) 138 (⟨490005629,707788800,by decide,by decide⟩ : ℚ) (⟨145190939,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11030_0_0v (by simp) n11030_0_0t7
private theorem n11030_0_0j8 : SpanFeatureComponent (atomOwner ⟨11030,by decide⟩) 138 (⟨490005629,707788800,by decide,by decide⟩ : ℚ) (⟨145190939,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11030_0_0v (by simp) n11030_0_0t8
private theorem n11030_0_0j9 : SpanFeatureComponent (atomOwner ⟨11030,by decide⟩) 138 (⟨490005629,707788800,by decide,by decide⟩ : ℚ) (⟨145190939,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11030_0_0v (by simp) n11030_0_0t9
private theorem n11030_0_0j4 : SpanFeatureComponent (atomOwner ⟨11030,by decide⟩) 138 (⟨490005629,707788800,by decide,by decide⟩ : ℚ) (⟨145190939,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11030_valid endpointValue11031_valid endpointPass11030_4
private theorem n11030_0_0j10 : SpanFeatureComponent (atomOwner ⟨11030,by decide⟩) 138 (⟨490005629,707788800,by decide,by decide⟩ : ℚ) (⟨145190939,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11030_valid endpointValue11031_valid endpointPass11030_10
theorem atomReplay11030 : Numerics.SpanFeatureBounds (atomOwner ⟨11030,by decide⟩) (atomSpan ⟨11030,by decide⟩) (atomLeft ⟨11030,by decide⟩) (atomRight ⟨11030,by decide⟩) := by
  have hs : atomSpan ⟨11030,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11030,by decide⟩ = (⟨490005629,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11030,by decide⟩ = (⟨145190939,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11030_0_0j0
  · exact n11030_0_0j1
  · exact n11030_0_0j2
  · exact n11030_0_0j3
  · exact n11030_0_0j4
  · exact n11030_0_0j5
  · exact n11030_0_0j6
  · exact n11030_0_0j7
  · exact n11030_0_0j8
  · exact n11030_0_0j9
  · exact n11030_0_0j10
private theorem n11031_0_0j0 : SpanFeatureComponent (atomOwner ⟨11031,by decide⟩) 138 (⟨145190939,209715200,by decide,by decide⟩ : ℚ) (⟨7656769,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11031_0_0v (by simp) n11031_0_0t0
private theorem n11031_0_0j1 : SpanFeatureComponent (atomOwner ⟨11031,by decide⟩) 138 (⟨145190939,209715200,by decide,by decide⟩ : ℚ) (⟨7656769,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11031_0_0v (by simp) n11031_0_0t1
private theorem n11031_0_0j2 : SpanFeatureComponent (atomOwner ⟨11031,by decide⟩) 138 (⟨145190939,209715200,by decide,by decide⟩ : ℚ) (⟨7656769,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11031_0_0v (by simp) n11031_0_0t2
private theorem n11031_0_0j3 : SpanFeatureComponent (atomOwner ⟨11031,by decide⟩) 138 (⟨145190939,209715200,by decide,by decide⟩ : ℚ) (⟨7656769,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11031_0_0v (by simp) n11031_0_0t3
private theorem n11031_0_0j5 : SpanFeatureComponent (atomOwner ⟨11031,by decide⟩) 138 (⟨145190939,209715200,by decide,by decide⟩ : ℚ) (⟨7656769,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11031_0_0v (by simp) n11031_0_0t5
private theorem n11031_0_0j6 : SpanFeatureComponent (atomOwner ⟨11031,by decide⟩) 138 (⟨145190939,209715200,by decide,by decide⟩ : ℚ) (⟨7656769,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11031_0_0v (fun _ => activeSpan138) n11031_0_0t6
private theorem n11031_0_0j7 : SpanFeatureComponent (atomOwner ⟨11031,by decide⟩) 138 (⟨145190939,209715200,by decide,by decide⟩ : ℚ) (⟨7656769,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11031_0_0v (by simp) n11031_0_0t7
private theorem n11031_0_0j8 : SpanFeatureComponent (atomOwner ⟨11031,by decide⟩) 138 (⟨145190939,209715200,by decide,by decide⟩ : ℚ) (⟨7656769,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11031_0_0v (by simp) n11031_0_0t8
private theorem n11031_0_0j9 : SpanFeatureComponent (atomOwner ⟨11031,by decide⟩) 138 (⟨145190939,209715200,by decide,by decide⟩ : ℚ) (⟨7656769,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11031_0_0v (by simp) n11031_0_0t9
private theorem n11031_0_0j4 : SpanFeatureComponent (atomOwner ⟨11031,by decide⟩) 138 (⟨145190939,209715200,by decide,by decide⟩ : ℚ) (⟨7656769,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11031_valid endpointValue11032_valid endpointPass11031_4
private theorem n11031_0_0j10 : SpanFeatureComponent (atomOwner ⟨11031,by decide⟩) 138 (⟨145190939,209715200,by decide,by decide⟩ : ℚ) (⟨7656769,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11031_valid endpointValue11032_valid endpointPass11031_10
theorem atomReplay11031 : Numerics.SpanFeatureBounds (atomOwner ⟨11031,by decide⟩) (atomSpan ⟨11031,by decide⟩) (atomLeft ⟨11031,by decide⟩) (atomRight ⟨11031,by decide⟩) := by
  have hs : atomSpan ⟨11031,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11031,by decide⟩ = (⟨145190939,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11031,by decide⟩ = (⟨7656769,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11031_0_0j0
  · exact n11031_0_0j1
  · exact n11031_0_0j2
  · exact n11031_0_0j3
  · exact n11031_0_0j4
  · exact n11031_0_0j5
  · exact n11031_0_0j6
  · exact n11031_0_0j7
  · exact n11031_0_0j8
  · exact n11031_0_0j9
  · exact n11031_0_0j10
private theorem n11032_0_0j0 : SpanFeatureComponent (atomOwner ⟨11032,by decide⟩) 138 (⟨7656769,11059200,by decide,by decide⟩ : ℚ) (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11032_0_0v (by simp) n11032_0_0t0
private theorem n11032_0_0j1 : SpanFeatureComponent (atomOwner ⟨11032,by decide⟩) 138 (⟨7656769,11059200,by decide,by decide⟩ : ℚ) (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11032_0_0v (by simp) n11032_0_0t1
private theorem n11032_0_0j2 : SpanFeatureComponent (atomOwner ⟨11032,by decide⟩) 138 (⟨7656769,11059200,by decide,by decide⟩ : ℚ) (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11032_0_0v (by simp) n11032_0_0t2
private theorem n11032_0_0j3 : SpanFeatureComponent (atomOwner ⟨11032,by decide⟩) 138 (⟨7656769,11059200,by decide,by decide⟩ : ℚ) (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11032_0_0v (by simp) n11032_0_0t3
private theorem n11032_0_0j5 : SpanFeatureComponent (atomOwner ⟨11032,by decide⟩) 138 (⟨7656769,11059200,by decide,by decide⟩ : ℚ) (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11032_0_0v (by simp) n11032_0_0t5
private theorem n11032_0_0j6 : SpanFeatureComponent (atomOwner ⟨11032,by decide⟩) 138 (⟨7656769,11059200,by decide,by decide⟩ : ℚ) (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11032_0_0v (fun _ => activeSpan138) n11032_0_0t6
private theorem n11032_0_0j7 : SpanFeatureComponent (atomOwner ⟨11032,by decide⟩) 138 (⟨7656769,11059200,by decide,by decide⟩ : ℚ) (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11032_0_0v (by simp) n11032_0_0t7
private theorem n11032_0_0j8 : SpanFeatureComponent (atomOwner ⟨11032,by decide⟩) 138 (⟨7656769,11059200,by decide,by decide⟩ : ℚ) (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11032_0_0v (by simp) n11032_0_0t8
private theorem n11032_0_0j9 : SpanFeatureComponent (atomOwner ⟨11032,by decide⟩) 138 (⟨7656769,11059200,by decide,by decide⟩ : ℚ) (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11032_0_0v (by simp) n11032_0_0t9
private theorem n11032_0_0j4 : SpanFeatureComponent (atomOwner ⟨11032,by decide⟩) 138 (⟨7656769,11059200,by decide,by decide⟩ : ℚ) (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11032_valid endpointValue11033_valid endpointPass11032_4
private theorem n11032_0_0j10 : SpanFeatureComponent (atomOwner ⟨11032,by decide⟩) 138 (⟨7656769,11059200,by decide,by decide⟩ : ℚ) (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11032_valid endpointValue11033_valid endpointPass11032_10
theorem atomReplay11032 : Numerics.SpanFeatureBounds (atomOwner ⟨11032,by decide⟩) (atomSpan ⟨11032,by decide⟩) (atomLeft ⟨11032,by decide⟩) (atomRight ⟨11032,by decide⟩) := by
  have hs : atomSpan ⟨11032,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11032,by decide⟩ = (⟨7656769,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11032,by decide⟩ = (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11032_0_0j0
  · exact n11032_0_0j1
  · exact n11032_0_0j2
  · exact n11032_0_0j3
  · exact n11032_0_0j4
  · exact n11032_0_0j5
  · exact n11032_0_0j6
  · exact n11032_0_0j7
  · exact n11032_0_0j8
  · exact n11032_0_0j9
  · exact n11032_0_0j10
private theorem n11033_0_0j0 : SpanFeatureComponent (atomOwner ⟨11033,by decide⟩) 138 (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) (⟨18150401,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11033_0_0v (by simp) n11033_0_0t0
private theorem n11033_0_0j1 : SpanFeatureComponent (atomOwner ⟨11033,by decide⟩) 138 (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) (⟨18150401,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11033_0_0v (by simp) n11033_0_0t1
private theorem n11033_0_0j2 : SpanFeatureComponent (atomOwner ⟨11033,by decide⟩) 138 (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) (⟨18150401,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11033_0_0v (by simp) n11033_0_0t2
private theorem n11033_0_0j3 : SpanFeatureComponent (atomOwner ⟨11033,by decide⟩) 138 (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) (⟨18150401,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11033_0_0v (by simp) n11033_0_0t3
private theorem n11033_0_0j5 : SpanFeatureComponent (atomOwner ⟨11033,by decide⟩) 138 (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) (⟨18150401,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11033_0_0v (by simp) n11033_0_0t5
private theorem n11033_0_0j6 : SpanFeatureComponent (atomOwner ⟨11033,by decide⟩) 138 (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) (⟨18150401,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11033_0_0v (fun _ => activeSpan138) n11033_0_0t6
private theorem n11033_0_0j7 : SpanFeatureComponent (atomOwner ⟨11033,by decide⟩) 138 (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) (⟨18150401,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11033_0_0v (by simp) n11033_0_0t7
private theorem n11033_0_0j8 : SpanFeatureComponent (atomOwner ⟨11033,by decide⟩) 138 (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) (⟨18150401,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11033_0_0v (by simp) n11033_0_0t8
private theorem n11033_0_0j9 : SpanFeatureComponent (atomOwner ⟨11033,by decide⟩) 138 (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) (⟨18150401,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11033_0_0v (by simp) n11033_0_0t9
private theorem n11033_0_0j4 : SpanFeatureComponent (atomOwner ⟨11033,by decide⟩) 138 (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) (⟨18150401,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11033_valid endpointValue11034_valid endpointPass11033_4
private theorem n11033_0_0j10 : SpanFeatureComponent (atomOwner ⟨11033,by decide⟩) 138 (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) (⟨18150401,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11033_valid endpointValue11034_valid endpointPass11033_10
theorem atomReplay11033 : Numerics.SpanFeatureBounds (atomOwner ⟨11033,by decide⟩) (atomSpan ⟨11033,by decide⟩) (atomLeft ⟨11033,by decide⟩) (atomRight ⟨11033,by decide⟩) := by
  have hs : atomSpan ⟨11033,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11033,by decide⟩ = (⟨3920376151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11033,by decide⟩ = (⟨18150401,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11033_0_0j0
  · exact n11033_0_0j1
  · exact n11033_0_0j2
  · exact n11033_0_0j3
  · exact n11033_0_0j4
  · exact n11033_0_0j5
  · exact n11033_0_0j6
  · exact n11033_0_0j7
  · exact n11033_0_0j8
  · exact n11033_0_0j9
  · exact n11033_0_0j10
private theorem n11034_0_0j0 : SpanFeatureComponent (atomOwner ⟨11034,by decide⟩) 138 (⟨18150401,26214400,by decide,by decide⟩ : ℚ) (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11034_0_0v (by simp) n11034_0_0t0
private theorem n11034_0_0j1 : SpanFeatureComponent (atomOwner ⟨11034,by decide⟩) 138 (⟨18150401,26214400,by decide,by decide⟩ : ℚ) (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11034_0_0v (by simp) n11034_0_0t1
private theorem n11034_0_0j2 : SpanFeatureComponent (atomOwner ⟨11034,by decide⟩) 138 (⟨18150401,26214400,by decide,by decide⟩ : ℚ) (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11034_0_0v (by simp) n11034_0_0t2
private theorem n11034_0_0j3 : SpanFeatureComponent (atomOwner ⟨11034,by decide⟩) 138 (⟨18150401,26214400,by decide,by decide⟩ : ℚ) (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11034_0_0v (by simp) n11034_0_0t3
private theorem n11034_0_0j5 : SpanFeatureComponent (atomOwner ⟨11034,by decide⟩) 138 (⟨18150401,26214400,by decide,by decide⟩ : ℚ) (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11034_0_0v (by simp) n11034_0_0t5
private theorem n11034_0_0j6 : SpanFeatureComponent (atomOwner ⟨11034,by decide⟩) 138 (⟨18150401,26214400,by decide,by decide⟩ : ℚ) (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11034_0_0v (fun _ => activeSpan138) n11034_0_0t6
private theorem n11034_0_0j7 : SpanFeatureComponent (atomOwner ⟨11034,by decide⟩) 138 (⟨18150401,26214400,by decide,by decide⟩ : ℚ) (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11034_0_0v (by simp) n11034_0_0t7
private theorem n11034_0_0j8 : SpanFeatureComponent (atomOwner ⟨11034,by decide⟩) 138 (⟨18150401,26214400,by decide,by decide⟩ : ℚ) (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11034_0_0v (by simp) n11034_0_0t8
private theorem n11034_0_0j9 : SpanFeatureComponent (atomOwner ⟨11034,by decide⟩) 138 (⟨18150401,26214400,by decide,by decide⟩ : ℚ) (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11034_0_0v (by simp) n11034_0_0t9
private theorem n11034_0_0j4 : SpanFeatureComponent (atomOwner ⟨11034,by decide⟩) 138 (⟨18150401,26214400,by decide,by decide⟩ : ℚ) (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11034_valid endpointValue11035_valid endpointPass11034_4
private theorem n11034_0_0j10 : SpanFeatureComponent (atomOwner ⟨11034,by decide⟩) 138 (⟨18150401,26214400,by decide,by decide⟩ : ℚ) (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11034_valid endpointValue11035_valid endpointPass11034_10
theorem atomReplay11034 : Numerics.SpanFeatureBounds (atomOwner ⟨11034,by decide⟩) (atomSpan ⟨11034,by decide⟩) (atomLeft ⟨11034,by decide⟩) (atomRight ⟨11034,by decide⟩) := by
  have hs : atomSpan ⟨11034,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11034,by decide⟩ = (⟨18150401,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11034,by decide⟩ = (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11034_0_0j0
  · exact n11034_0_0j1
  · exact n11034_0_0j2
  · exact n11034_0_0j3
  · exact n11034_0_0j4
  · exact n11034_0_0j5
  · exact n11034_0_0j6
  · exact n11034_0_0j7
  · exact n11034_0_0j8
  · exact n11034_0_0j9
  · exact n11034_0_0j10
private theorem n11035_0_0j0 : SpanFeatureComponent (atomOwner ⟨11035,by decide⟩) 138 (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) (⟨61261057,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11035_0_0v (by simp) n11035_0_0t0
private theorem n11035_0_0j1 : SpanFeatureComponent (atomOwner ⟨11035,by decide⟩) 138 (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) (⟨61261057,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11035_0_0v (by simp) n11035_0_0t1
private theorem n11035_0_0j2 : SpanFeatureComponent (atomOwner ⟨11035,by decide⟩) 138 (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) (⟨61261057,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11035_0_0v (by simp) n11035_0_0t2
private theorem n11035_0_0j3 : SpanFeatureComponent (atomOwner ⟨11035,by decide⟩) 138 (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) (⟨61261057,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11035_0_0v (by simp) n11035_0_0t3
private theorem n11035_0_0j5 : SpanFeatureComponent (atomOwner ⟨11035,by decide⟩) 138 (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) (⟨61261057,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11035_0_0v (by simp) n11035_0_0t5
private theorem n11035_0_0j6 : SpanFeatureComponent (atomOwner ⟨11035,by decide⟩) 138 (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) (⟨61261057,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11035_0_0v (fun _ => activeSpan138) n11035_0_0t6
private theorem n11035_0_0j7 : SpanFeatureComponent (atomOwner ⟨11035,by decide⟩) 138 (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) (⟨61261057,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11035_0_0v (by simp) n11035_0_0t7
private theorem n11035_0_0j8 : SpanFeatureComponent (atomOwner ⟨11035,by decide⟩) 138 (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) (⟨61261057,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11035_0_0v (by simp) n11035_0_0t8
private theorem n11035_0_0j9 : SpanFeatureComponent (atomOwner ⟨11035,by decide⟩) 138 (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) (⟨61261057,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11035_0_0v (by simp) n11035_0_0t9
private theorem n11035_0_0j4 : SpanFeatureComponent (atomOwner ⟨11035,by decide⟩) 138 (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) (⟨61261057,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11035_valid endpointValue11036_valid endpointPass11035_4
private theorem n11035_0_0j10 : SpanFeatureComponent (atomOwner ⟨11035,by decide⟩) 138 (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) (⟨61261057,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11035_valid endpointValue11036_valid endpointPass11035_10
theorem atomReplay11035 : Numerics.SpanFeatureBounds (atomOwner ⟨11035,by decide⟩) (atomSpan ⟨11035,by decide⟩) (atomLeft ⟨11035,by decide⟩) (atomRight ⟨11035,by decide⟩) := by
  have hs : atomSpan ⟨11035,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11035,by decide⟩ = (⟨3920597117,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11035,by decide⟩ = (⟨61261057,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11035_0_0j0
  · exact n11035_0_0j1
  · exact n11035_0_0j2
  · exact n11035_0_0j3
  · exact n11035_0_0j4
  · exact n11035_0_0j5
  · exact n11035_0_0j6
  · exact n11035_0_0j7
  · exact n11035_0_0j8
  · exact n11035_0_0j9
  · exact n11035_0_0j10
private theorem n11036_0_0j0 : SpanFeatureComponent (atomOwner ⟨11036,by decide⟩) 138 (⟨61261057,88473600,by decide,by decide⟩ : ℚ) (⟨145215489,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11036_0_0v (by simp) n11036_0_0t0
private theorem n11036_0_0j1 : SpanFeatureComponent (atomOwner ⟨11036,by decide⟩) 138 (⟨61261057,88473600,by decide,by decide⟩ : ℚ) (⟨145215489,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11036_0_0v (by simp) n11036_0_0t1
private theorem n11036_0_0j2 : SpanFeatureComponent (atomOwner ⟨11036,by decide⟩) 138 (⟨61261057,88473600,by decide,by decide⟩ : ℚ) (⟨145215489,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11036_0_0v (by simp) n11036_0_0t2
private theorem n11036_0_0j3 : SpanFeatureComponent (atomOwner ⟨11036,by decide⟩) 138 (⟨61261057,88473600,by decide,by decide⟩ : ℚ) (⟨145215489,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11036_0_0v (by simp) n11036_0_0t3
private theorem n11036_0_0j5 : SpanFeatureComponent (atomOwner ⟨11036,by decide⟩) 138 (⟨61261057,88473600,by decide,by decide⟩ : ℚ) (⟨145215489,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11036_0_0v (by simp) n11036_0_0t5
private theorem n11036_0_0j6 : SpanFeatureComponent (atomOwner ⟨11036,by decide⟩) 138 (⟨61261057,88473600,by decide,by decide⟩ : ℚ) (⟨145215489,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11036_0_0v (fun _ => activeSpan138) n11036_0_0t6
private theorem n11036_0_0j7 : SpanFeatureComponent (atomOwner ⟨11036,by decide⟩) 138 (⟨61261057,88473600,by decide,by decide⟩ : ℚ) (⟨145215489,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11036_0_0v (by simp) n11036_0_0t7
private theorem n11036_0_0j8 : SpanFeatureComponent (atomOwner ⟨11036,by decide⟩) 138 (⟨61261057,88473600,by decide,by decide⟩ : ℚ) (⟨145215489,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11036_0_0v (by simp) n11036_0_0t8
private theorem n11036_0_0j9 : SpanFeatureComponent (atomOwner ⟨11036,by decide⟩) 138 (⟨61261057,88473600,by decide,by decide⟩ : ℚ) (⟨145215489,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11036_0_0v (by simp) n11036_0_0t9
private theorem n11036_0_0j4 : SpanFeatureComponent (atomOwner ⟨11036,by decide⟩) 138 (⟨61261057,88473600,by decide,by decide⟩ : ℚ) (⟨145215489,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11036_valid endpointValue11037_valid endpointPass11036_4
private theorem n11036_0_0j10 : SpanFeatureComponent (atomOwner ⟨11036,by decide⟩) 138 (⟨61261057,88473600,by decide,by decide⟩ : ℚ) (⟨145215489,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11036_valid endpointValue11037_valid endpointPass11036_10
theorem atomReplay11036 : Numerics.SpanFeatureBounds (atomOwner ⟨11036,by decide⟩) (atomSpan ⟨11036,by decide⟩) (atomLeft ⟨11036,by decide⟩) (atomRight ⟨11036,by decide⟩) := by
  have hs : atomSpan ⟨11036,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11036,by decide⟩ = (⟨61261057,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11036,by decide⟩ = (⟨145215489,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11036_0_0j0
  · exact n11036_0_0j1
  · exact n11036_0_0j2
  · exact n11036_0_0j3
  · exact n11036_0_0j4
  · exact n11036_0_0j5
  · exact n11036_0_0j6
  · exact n11036_0_0j7
  · exact n11036_0_0j8
  · exact n11036_0_0j9
  · exact n11036_0_0j10
private theorem n11037_0_0j0 : SpanFeatureComponent (atomOwner ⟨11037,by decide⟩) 138 (⟨145215489,209715200,by decide,by decide⟩ : ℚ) (⟨490116097,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11037_0_0v (by simp) n11037_0_0t0
private theorem n11037_0_0j1 : SpanFeatureComponent (atomOwner ⟨11037,by decide⟩) 138 (⟨145215489,209715200,by decide,by decide⟩ : ℚ) (⟨490116097,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11037_0_0v (by simp) n11037_0_0t1
private theorem n11037_0_0j2 : SpanFeatureComponent (atomOwner ⟨11037,by decide⟩) 138 (⟨145215489,209715200,by decide,by decide⟩ : ℚ) (⟨490116097,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11037_0_0v (by simp) n11037_0_0t2
private theorem n11037_0_0j3 : SpanFeatureComponent (atomOwner ⟨11037,by decide⟩) 138 (⟨145215489,209715200,by decide,by decide⟩ : ℚ) (⟨490116097,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11037_0_0v (by simp) n11037_0_0t3
private theorem n11037_0_0j5 : SpanFeatureComponent (atomOwner ⟨11037,by decide⟩) 138 (⟨145215489,209715200,by decide,by decide⟩ : ℚ) (⟨490116097,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11037_0_0v (by simp) n11037_0_0t5
private theorem n11037_0_0j6 : SpanFeatureComponent (atomOwner ⟨11037,by decide⟩) 138 (⟨145215489,209715200,by decide,by decide⟩ : ℚ) (⟨490116097,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11037_0_0v (fun _ => activeSpan138) n11037_0_0t6
private theorem n11037_0_0j7 : SpanFeatureComponent (atomOwner ⟨11037,by decide⟩) 138 (⟨145215489,209715200,by decide,by decide⟩ : ℚ) (⟨490116097,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11037_0_0v (by simp) n11037_0_0t7
private theorem n11037_0_0j8 : SpanFeatureComponent (atomOwner ⟨11037,by decide⟩) 138 (⟨145215489,209715200,by decide,by decide⟩ : ℚ) (⟨490116097,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11037_0_0v (by simp) n11037_0_0t8
private theorem n11037_0_0j9 : SpanFeatureComponent (atomOwner ⟨11037,by decide⟩) 138 (⟨145215489,209715200,by decide,by decide⟩ : ℚ) (⟨490116097,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11037_0_0v (by simp) n11037_0_0t9
private theorem n11037_0_0j4 : SpanFeatureComponent (atomOwner ⟨11037,by decide⟩) 138 (⟨145215489,209715200,by decide,by decide⟩ : ℚ) (⟨490116097,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11037_valid endpointValue11038_valid endpointPass11037_4
private theorem n11037_0_0j10 : SpanFeatureComponent (atomOwner ⟨11037,by decide⟩) 138 (⟨145215489,209715200,by decide,by decide⟩ : ℚ) (⟨490116097,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11037_valid endpointValue11038_valid endpointPass11037_10
theorem atomReplay11037 : Numerics.SpanFeatureBounds (atomOwner ⟨11037,by decide⟩) (atomSpan ⟨11037,by decide⟩) (atomLeft ⟨11037,by decide⟩) (atomRight ⟨11037,by decide⟩) := by
  have hs : atomSpan ⟨11037,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11037,by decide⟩ = (⟨145215489,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11037,by decide⟩ = (⟨490116097,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11037_0_0j0
  · exact n11037_0_0j1
  · exact n11037_0_0j2
  · exact n11037_0_0j3
  · exact n11037_0_0j4
  · exact n11037_0_0j5
  · exact n11037_0_0j6
  · exact n11037_0_0j7
  · exact n11037_0_0j8
  · exact n11037_0_0j9
  · exact n11037_0_0j10
private theorem n11038_0_0j0 : SpanFeatureComponent (atomOwner ⟨11038,by decide⟩) 138 (⟨490116097,707788800,by decide,by decide⟩ : ℚ) (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11038_0_0v (by simp) n11038_0_0t0
private theorem n11038_0_0j1 : SpanFeatureComponent (atomOwner ⟨11038,by decide⟩) 138 (⟨490116097,707788800,by decide,by decide⟩ : ℚ) (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11038_0_0v (by simp) n11038_0_0t1
private theorem n11038_0_0j2 : SpanFeatureComponent (atomOwner ⟨11038,by decide⟩) 138 (⟨490116097,707788800,by decide,by decide⟩ : ℚ) (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11038_0_0v (by simp) n11038_0_0t2
private theorem n11038_0_0j3 : SpanFeatureComponent (atomOwner ⟨11038,by decide⟩) 138 (⟨490116097,707788800,by decide,by decide⟩ : ℚ) (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11038_0_0v (by simp) n11038_0_0t3
private theorem n11038_0_0j5 : SpanFeatureComponent (atomOwner ⟨11038,by decide⟩) 138 (⟨490116097,707788800,by decide,by decide⟩ : ℚ) (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11038_0_0v (by simp) n11038_0_0t5
private theorem n11038_0_0j6 : SpanFeatureComponent (atomOwner ⟨11038,by decide⟩) 138 (⟨490116097,707788800,by decide,by decide⟩ : ℚ) (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11038_0_0v (fun _ => activeSpan138) n11038_0_0t6
private theorem n11038_0_0j7 : SpanFeatureComponent (atomOwner ⟨11038,by decide⟩) 138 (⟨490116097,707788800,by decide,by decide⟩ : ℚ) (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11038_0_0v (by simp) n11038_0_0t7
private theorem n11038_0_0j8 : SpanFeatureComponent (atomOwner ⟨11038,by decide⟩) 138 (⟨490116097,707788800,by decide,by decide⟩ : ℚ) (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11038_0_0v (by simp) n11038_0_0t8
private theorem n11038_0_0j9 : SpanFeatureComponent (atomOwner ⟨11038,by decide⟩) 138 (⟨490116097,707788800,by decide,by decide⟩ : ℚ) (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11038_0_0v (by simp) n11038_0_0t9
private theorem n11038_0_0j4 : SpanFeatureComponent (atomOwner ⟨11038,by decide⟩) 138 (⟨490116097,707788800,by decide,by decide⟩ : ℚ) (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11038_valid endpointValue11039_valid endpointPass11038_4
private theorem n11038_0_0j10 : SpanFeatureComponent (atomOwner ⟨11038,by decide⟩) 138 (⟨490116097,707788800,by decide,by decide⟩ : ℚ) (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11038_valid endpointValue11039_valid endpointPass11038_10
theorem atomReplay11038 : Numerics.SpanFeatureBounds (atomOwner ⟨11038,by decide⟩) (atomSpan ⟨11038,by decide⟩) (atomLeft ⟨11038,by decide⟩) (atomRight ⟨11038,by decide⟩) := by
  have hs : atomSpan ⟨11038,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11038,by decide⟩ = (⟨490116097,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11038,by decide⟩ = (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11038_0_0j0
  · exact n11038_0_0j1
  · exact n11038_0_0j2
  · exact n11038_0_0j3
  · exact n11038_0_0j4
  · exact n11038_0_0j5
  · exact n11038_0_0j6
  · exact n11038_0_0j7
  · exact n11038_0_0j8
  · exact n11038_0_0j9
  · exact n11038_0_0j10
private theorem n11039_0_0j0 : SpanFeatureComponent (atomOwner ⟨11039,by decide⟩) 138 (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) (⟨277,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11039_0_0v (by simp) n11039_0_0t0
private theorem n11039_0_0j1 : SpanFeatureComponent (atomOwner ⟨11039,by decide⟩) 138 (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) (⟨277,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11039_0_0v (by simp) n11039_0_0t1
private theorem n11039_0_0j2 : SpanFeatureComponent (atomOwner ⟨11039,by decide⟩) 138 (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) (⟨277,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11039_0_0v (by simp) n11039_0_0t2
private theorem n11039_0_0j3 : SpanFeatureComponent (atomOwner ⟨11039,by decide⟩) 138 (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) (⟨277,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11039_0_0v (by simp) n11039_0_0t3
private theorem n11039_0_0j5 : SpanFeatureComponent (atomOwner ⟨11039,by decide⟩) 138 (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) (⟨277,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11039_0_0v (by simp) n11039_0_0t5
private theorem n11039_0_0j6 : SpanFeatureComponent (atomOwner ⟨11039,by decide⟩) 138 (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) (⟨277,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11039_0_0v (fun _ => activeSpan138) n11039_0_0t6
private theorem n11039_0_0j7 : SpanFeatureComponent (atomOwner ⟨11039,by decide⟩) 138 (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) (⟨277,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11039_0_0v (by simp) n11039_0_0t7
private theorem n11039_0_0j8 : SpanFeatureComponent (atomOwner ⟨11039,by decide⟩) 138 (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) (⟨277,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11039_0_0v (by simp) n11039_0_0t8
private theorem n11039_0_0j9 : SpanFeatureComponent (atomOwner ⟨11039,by decide⟩) 138 (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) (⟨277,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11039_0_0v (by simp) n11039_0_0t9
private theorem n11039_0_0j4 : SpanFeatureComponent (atomOwner ⟨11039,by decide⟩) 138 (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) (⟨277,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11039_valid endpointValue11040_valid endpointPass11039_4
private theorem n11039_0_0j10 : SpanFeatureComponent (atomOwner ⟨11039,by decide⟩) 138 (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) (⟨277,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11039_valid endpointValue11040_valid endpointPass11039_10
theorem atomReplay11039 : Numerics.SpanFeatureBounds (atomOwner ⟨11039,by decide⟩) (atomSpan ⟨11039,by decide⟩) (atomLeft ⟨11039,by decide⟩) (atomRight ⟨11039,by decide⟩) := by
  have hs : atomSpan ⟨11039,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11039,by decide⟩ = (⟨3921039361,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11039,by decide⟩ = (⟨277,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11039_0_0j0
  · exact n11039_0_0j1
  · exact n11039_0_0j2
  · exact n11039_0_0j3
  · exact n11039_0_0j4
  · exact n11039_0_0j5
  · exact n11039_0_0j6
  · exact n11039_0_0j7
  · exact n11039_0_0j8
  · exact n11039_0_0j9
  · exact n11039_0_0j10

theorem replayPart344 : CoversIndices AtomReplayed 11008 11040 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11008 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11008
  · intro h
    exact atomReplay11009
  · intro h
    exact atomReplay11010
  · intro h
    exact atomReplay11011
  · intro h
    exact atomReplay11012
  · intro h
    exact atomReplay11013
  · intro h
    exact atomReplay11014
  · intro h
    exact atomReplay11015
  · intro h
    exact atomReplay11016
  · intro h
    exact atomReplay11017
  · intro h
    exact atomReplay11018
  · intro h
    exact atomReplay11019
  · intro h
    exact atomReplay11020
  · intro h
    exact atomReplay11021
  · intro h
    exact atomReplay11022
  · intro h
    exact atomReplay11023
  · intro h
    exact atomReplay11024
  · intro h
    exact atomReplay11025
  · intro h
    exact atomReplay11026
  · intro h
    exact atomReplay11027
  · intro h
    exact atomReplay11028
  · intro h
    exact atomReplay11029
  · intro h
    exact atomReplay11030
  · intro h
    exact atomReplay11031
  · intro h
    exact atomReplay11032
  · intro h
    exact atomReplay11033
  · intro h
    exact atomReplay11034
  · intro h
    exact atomReplay11035
  · intro h
    exact atomReplay11036
  · intro h
    exact atomReplay11037
  · intro h
    exact atomReplay11038
  · intro h
    exact atomReplay11039
end Frankl.CertificateFeature
