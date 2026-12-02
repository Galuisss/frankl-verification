import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part335
import Frankl.CertificateFeatureReplay.Part333
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10720_0_0j0 : SpanFeatureComponent (atomOwner ⟨10720,by decide⟩) 137 (⟨18049319,26214400,by decide,by decide⟩ : ℚ) (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10720_0_0v (by simp) n10720_0_0t0
private theorem n10720_0_0j1 : SpanFeatureComponent (atomOwner ⟨10720,by decide⟩) 137 (⟨18049319,26214400,by decide,by decide⟩ : ℚ) (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10720_0_0v (by simp) n10720_0_0t1
private theorem n10720_0_0j2 : SpanFeatureComponent (atomOwner ⟨10720,by decide⟩) 137 (⟨18049319,26214400,by decide,by decide⟩ : ℚ) (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10720_0_0v (by simp) n10720_0_0t2
private theorem n10720_0_0j3 : SpanFeatureComponent (atomOwner ⟨10720,by decide⟩) 137 (⟨18049319,26214400,by decide,by decide⟩ : ℚ) (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10720_0_0v (by simp) n10720_0_0t3
private theorem n10720_0_0j5 : SpanFeatureComponent (atomOwner ⟨10720,by decide⟩) 137 (⟨18049319,26214400,by decide,by decide⟩ : ℚ) (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10720_0_0v (by simp) n10720_0_0t5
private theorem n10720_0_0j6 : SpanFeatureComponent (atomOwner ⟨10720,by decide⟩) 137 (⟨18049319,26214400,by decide,by decide⟩ : ℚ) (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10720_0_0v (fun _ => activeSpan137) n10720_0_0t6
private theorem n10720_0_0j7 : SpanFeatureComponent (atomOwner ⟨10720,by decide⟩) 137 (⟨18049319,26214400,by decide,by decide⟩ : ℚ) (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10720_0_0v (by simp) n10720_0_0t7
private theorem n10720_0_0j8 : SpanFeatureComponent (atomOwner ⟨10720,by decide⟩) 137 (⟨18049319,26214400,by decide,by decide⟩ : ℚ) (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10720_0_0v (by simp) n10720_0_0t8
private theorem n10720_0_0j9 : SpanFeatureComponent (atomOwner ⟨10720,by decide⟩) 137 (⟨18049319,26214400,by decide,by decide⟩ : ℚ) (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10720_0_0v (by simp) n10720_0_0t9
private theorem n10720_0_0j4 : SpanFeatureComponent (atomOwner ⟨10720,by decide⟩) 137 (⟨18049319,26214400,by decide,by decide⟩ : ℚ) (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10720_valid endpointValue10721_valid endpointPass10720_4
private theorem n10720_0_0j10 : SpanFeatureComponent (atomOwner ⟨10720,by decide⟩) 137 (⟨18049319,26214400,by decide,by decide⟩ : ℚ) (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10720_valid endpointValue10721_valid endpointPass10720_10
theorem atomReplay10720 : Numerics.SpanFeatureBounds (atomOwner ⟨10720,by decide⟩) (atomSpan ⟨10720,by decide⟩) (atomLeft ⟨10720,by decide⟩) (atomRight ⟨10720,by decide⟩) := by
  have hs : atomSpan ⟨10720,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10720,by decide⟩ = (⟨18049319,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10720,by decide⟩ = (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10720_0_0j0
  · exact n10720_0_0j1
  · exact n10720_0_0j2
  · exact n10720_0_0j3
  · exact n10720_0_0j4
  · exact n10720_0_0j5
  · exact n10720_0_0j6
  · exact n10720_0_0j7
  · exact n10720_0_0j8
  · exact n10720_0_0j9
  · exact n10720_0_0j10
private theorem n10721_0_0j0 : SpanFeatureComponent (atomOwner ⟨10721,by decide⟩) 137 (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) (⟨7614953,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10721_0_0v (by simp) n10721_0_0t0
private theorem n10721_0_0j1 : SpanFeatureComponent (atomOwner ⟨10721,by decide⟩) 137 (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) (⟨7614953,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10721_0_0v (by simp) n10721_0_0t1
private theorem n10721_0_0j2 : SpanFeatureComponent (atomOwner ⟨10721,by decide⟩) 137 (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) (⟨7614953,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10721_0_0v (by simp) n10721_0_0t2
private theorem n10721_0_0j3 : SpanFeatureComponent (atomOwner ⟨10721,by decide⟩) 137 (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) (⟨7614953,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10721_0_0v (by simp) n10721_0_0t3
private theorem n10721_0_0j5 : SpanFeatureComponent (atomOwner ⟨10721,by decide⟩) 137 (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) (⟨7614953,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10721_0_0v (by simp) n10721_0_0t5
private theorem n10721_0_0j6 : SpanFeatureComponent (atomOwner ⟨10721,by decide⟩) 137 (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) (⟨7614953,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10721_0_0v (fun _ => activeSpan137) n10721_0_0t6
private theorem n10721_0_0j7 : SpanFeatureComponent (atomOwner ⟨10721,by decide⟩) 137 (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) (⟨7614953,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10721_0_0v (by simp) n10721_0_0t7
private theorem n10721_0_0j8 : SpanFeatureComponent (atomOwner ⟨10721,by decide⟩) 137 (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) (⟨7614953,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10721_0_0v (by simp) n10721_0_0t8
private theorem n10721_0_0j9 : SpanFeatureComponent (atomOwner ⟨10721,by decide⟩) 137 (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) (⟨7614953,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10721_0_0v (by simp) n10721_0_0t9
private theorem n10721_0_0j4 : SpanFeatureComponent (atomOwner ⟨10721,by decide⟩) 137 (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) (⟨7614953,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10721_valid endpointValue10722_valid endpointPass10721_4
private theorem n10721_0_0j10 : SpanFeatureComponent (atomOwner ⟨10721,by decide⟩) 137 (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) (⟨7614953,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10721_valid endpointValue10722_valid endpointPass10721_10
theorem atomReplay10721 : Numerics.SpanFeatureBounds (atomOwner ⟨10721,by decide⟩) (atomSpan ⟨10721,by decide⟩) (atomLeft ⟨10721,by decide⟩) (atomRight ⟨10721,by decide⟩) := by
  have hs : atomSpan ⟨10721,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10721,by decide⟩ = (⟨779750917,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10721,by decide⟩ = (⟨7614953,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10721_0_0j0
  · exact n10721_0_0j1
  · exact n10721_0_0j2
  · exact n10721_0_0j3
  · exact n10721_0_0j4
  · exact n10721_0_0j5
  · exact n10721_0_0j6
  · exact n10721_0_0j7
  · exact n10721_0_0j8
  · exact n10721_0_0j9
  · exact n10721_0_0j10
private theorem n10722_0_0j0 : SpanFeatureComponent (atomOwner ⟨10722,by decide⟩) 137 (⟨7614953,11059200,by decide,by decide⟩ : ℚ) (⟨144405813,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10722_0_0v (by simp) n10722_0_0t0
private theorem n10722_0_0j1 : SpanFeatureComponent (atomOwner ⟨10722,by decide⟩) 137 (⟨7614953,11059200,by decide,by decide⟩ : ℚ) (⟨144405813,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10722_0_0v (by simp) n10722_0_0t1
private theorem n10722_0_0j2 : SpanFeatureComponent (atomOwner ⟨10722,by decide⟩) 137 (⟨7614953,11059200,by decide,by decide⟩ : ℚ) (⟨144405813,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10722_0_0v (by simp) n10722_0_0t2
private theorem n10722_0_0j3 : SpanFeatureComponent (atomOwner ⟨10722,by decide⟩) 137 (⟨7614953,11059200,by decide,by decide⟩ : ℚ) (⟨144405813,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10722_0_0v (by simp) n10722_0_0t3
private theorem n10722_0_0j5 : SpanFeatureComponent (atomOwner ⟨10722,by decide⟩) 137 (⟨7614953,11059200,by decide,by decide⟩ : ℚ) (⟨144405813,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10722_0_0v (by simp) n10722_0_0t5
private theorem n10722_0_0j6 : SpanFeatureComponent (atomOwner ⟨10722,by decide⟩) 137 (⟨7614953,11059200,by decide,by decide⟩ : ℚ) (⟨144405813,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10722_0_0v (fun _ => activeSpan137) n10722_0_0t6
private theorem n10722_0_0j7 : SpanFeatureComponent (atomOwner ⟨10722,by decide⟩) 137 (⟨7614953,11059200,by decide,by decide⟩ : ℚ) (⟨144405813,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10722_0_0v (by simp) n10722_0_0t7
private theorem n10722_0_0j8 : SpanFeatureComponent (atomOwner ⟨10722,by decide⟩) 137 (⟨7614953,11059200,by decide,by decide⟩ : ℚ) (⟨144405813,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10722_0_0v (by simp) n10722_0_0t8
private theorem n10722_0_0j9 : SpanFeatureComponent (atomOwner ⟨10722,by decide⟩) 137 (⟨7614953,11059200,by decide,by decide⟩ : ℚ) (⟨144405813,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10722_0_0v (by simp) n10722_0_0t9
private theorem n10722_0_0j4 : SpanFeatureComponent (atomOwner ⟨10722,by decide⟩) 137 (⟨7614953,11059200,by decide,by decide⟩ : ℚ) (⟨144405813,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10722_valid endpointValue10723_valid endpointPass10722_4
private theorem n10722_0_0j10 : SpanFeatureComponent (atomOwner ⟨10722,by decide⟩) 137 (⟨7614953,11059200,by decide,by decide⟩ : ℚ) (⟨144405813,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10722_valid endpointValue10723_valid endpointPass10722_10
theorem atomReplay10722 : Numerics.SpanFeatureBounds (atomOwner ⟨10722,by decide⟩) (atomSpan ⟨10722,by decide⟩) (atomLeft ⟨10722,by decide⟩) (atomRight ⟨10722,by decide⟩) := by
  have hs : atomSpan ⟨10722,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10722,by decide⟩ = (⟨7614953,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10722,by decide⟩ = (⟨144405813,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10722_0_0j0
  · exact n10722_0_0j1
  · exact n10722_0_0j2
  · exact n10722_0_0j3
  · exact n10722_0_0j4
  · exact n10722_0_0j5
  · exact n10722_0_0j6
  · exact n10722_0_0j7
  · exact n10722_0_0j8
  · exact n10722_0_0j9
  · exact n10722_0_0j10
private theorem n10723_0_0j0 : SpanFeatureComponent (atomOwner ⟨10723,by decide⟩) 137 (⟨144405813,209715200,by decide,by decide⟩ : ℚ) (⟨487382203,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10723_0_0v (by simp) n10723_0_0t0
private theorem n10723_0_0j1 : SpanFeatureComponent (atomOwner ⟨10723,by decide⟩) 137 (⟨144405813,209715200,by decide,by decide⟩ : ℚ) (⟨487382203,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10723_0_0v (by simp) n10723_0_0t1
private theorem n10723_0_0j2 : SpanFeatureComponent (atomOwner ⟨10723,by decide⟩) 137 (⟨144405813,209715200,by decide,by decide⟩ : ℚ) (⟨487382203,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10723_0_0v (by simp) n10723_0_0t2
private theorem n10723_0_0j3 : SpanFeatureComponent (atomOwner ⟨10723,by decide⟩) 137 (⟨144405813,209715200,by decide,by decide⟩ : ℚ) (⟨487382203,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10723_0_0v (by simp) n10723_0_0t3
private theorem n10723_0_0j5 : SpanFeatureComponent (atomOwner ⟨10723,by decide⟩) 137 (⟨144405813,209715200,by decide,by decide⟩ : ℚ) (⟨487382203,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10723_0_0v (by simp) n10723_0_0t5
private theorem n10723_0_0j6 : SpanFeatureComponent (atomOwner ⟨10723,by decide⟩) 137 (⟨144405813,209715200,by decide,by decide⟩ : ℚ) (⟨487382203,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10723_0_0v (fun _ => activeSpan137) n10723_0_0t6
private theorem n10723_0_0j7 : SpanFeatureComponent (atomOwner ⟨10723,by decide⟩) 137 (⟨144405813,209715200,by decide,by decide⟩ : ℚ) (⟨487382203,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10723_0_0v (by simp) n10723_0_0t7
private theorem n10723_0_0j8 : SpanFeatureComponent (atomOwner ⟨10723,by decide⟩) 137 (⟨144405813,209715200,by decide,by decide⟩ : ℚ) (⟨487382203,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10723_0_0v (by simp) n10723_0_0t8
private theorem n10723_0_0j9 : SpanFeatureComponent (atomOwner ⟨10723,by decide⟩) 137 (⟨144405813,209715200,by decide,by decide⟩ : ℚ) (⟨487382203,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10723_0_0v (by simp) n10723_0_0t9
private theorem n10723_0_0j4 : SpanFeatureComponent (atomOwner ⟨10723,by decide⟩) 137 (⟨144405813,209715200,by decide,by decide⟩ : ℚ) (⟨487382203,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10723_valid endpointValue10724_valid endpointPass10723_4
private theorem n10723_0_0j10 : SpanFeatureComponent (atomOwner ⟨10723,by decide⟩) 137 (⟨144405813,209715200,by decide,by decide⟩ : ℚ) (⟨487382203,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10723_valid endpointValue10724_valid endpointPass10723_10
theorem atomReplay10723 : Numerics.SpanFeatureBounds (atomOwner ⟨10723,by decide⟩) (atomSpan ⟨10723,by decide⟩) (atomLeft ⟨10723,by decide⟩) (atomRight ⟨10723,by decide⟩) := by
  have hs : atomSpan ⟨10723,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10723,by decide⟩ = (⟨144405813,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10723,by decide⟩ = (⟨487382203,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10723_0_0j0
  · exact n10723_0_0j1
  · exact n10723_0_0j2
  · exact n10723_0_0j3
  · exact n10723_0_0j4
  · exact n10723_0_0j5
  · exact n10723_0_0j6
  · exact n10723_0_0j7
  · exact n10723_0_0j8
  · exact n10723_0_0j9
  · exact n10723_0_0j10
private theorem n10724_0_0j0 : SpanFeatureComponent (atomOwner ⟨10724,by decide⟩) 137 (⟨487382203,707788800,by decide,by decide⟩ : ℚ) (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10724_0_0v (by simp) n10724_0_0t0
private theorem n10724_0_0j1 : SpanFeatureComponent (atomOwner ⟨10724,by decide⟩) 137 (⟨487382203,707788800,by decide,by decide⟩ : ℚ) (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10724_0_0v (by simp) n10724_0_0t1
private theorem n10724_0_0j2 : SpanFeatureComponent (atomOwner ⟨10724,by decide⟩) 137 (⟨487382203,707788800,by decide,by decide⟩ : ℚ) (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10724_0_0v (by simp) n10724_0_0t2
private theorem n10724_0_0j3 : SpanFeatureComponent (atomOwner ⟨10724,by decide⟩) 137 (⟨487382203,707788800,by decide,by decide⟩ : ℚ) (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10724_0_0v (by simp) n10724_0_0t3
private theorem n10724_0_0j5 : SpanFeatureComponent (atomOwner ⟨10724,by decide⟩) 137 (⟨487382203,707788800,by decide,by decide⟩ : ℚ) (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10724_0_0v (by simp) n10724_0_0t5
private theorem n10724_0_0j6 : SpanFeatureComponent (atomOwner ⟨10724,by decide⟩) 137 (⟨487382203,707788800,by decide,by decide⟩ : ℚ) (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10724_0_0v (fun _ => activeSpan137) n10724_0_0t6
private theorem n10724_0_0j7 : SpanFeatureComponent (atomOwner ⟨10724,by decide⟩) 137 (⟨487382203,707788800,by decide,by decide⟩ : ℚ) (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10724_0_0v (by simp) n10724_0_0t7
private theorem n10724_0_0j8 : SpanFeatureComponent (atomOwner ⟨10724,by decide⟩) 137 (⟨487382203,707788800,by decide,by decide⟩ : ℚ) (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10724_0_0v (by simp) n10724_0_0t8
private theorem n10724_0_0j9 : SpanFeatureComponent (atomOwner ⟨10724,by decide⟩) 137 (⟨487382203,707788800,by decide,by decide⟩ : ℚ) (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10724_0_0v (by simp) n10724_0_0t9
private theorem n10724_0_0j4 : SpanFeatureComponent (atomOwner ⟨10724,by decide⟩) 137 (⟨487382203,707788800,by decide,by decide⟩ : ℚ) (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10724_valid endpointValue10725_valid endpointPass10724_4
private theorem n10724_0_0j10 : SpanFeatureComponent (atomOwner ⟨10724,by decide⟩) 137 (⟨487382203,707788800,by decide,by decide⟩ : ℚ) (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10724_valid endpointValue10725_valid endpointPass10724_10
theorem atomReplay10724 : Numerics.SpanFeatureBounds (atomOwner ⟨10724,by decide⟩) (atomSpan ⟨10724,by decide⟩) (atomLeft ⟨10724,by decide⟩) (atomRight ⟨10724,by decide⟩) := by
  have hs : atomSpan ⟨10724,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10724,by decide⟩ = (⟨487382203,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10724,by decide⟩ = (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10724_0_0j0
  · exact n10724_0_0j1
  · exact n10724_0_0j2
  · exact n10724_0_0j3
  · exact n10724_0_0j4
  · exact n10724_0_0j5
  · exact n10724_0_0j6
  · exact n10724_0_0j7
  · exact n10724_0_0j8
  · exact n10724_0_0j9
  · exact n10724_0_0j10
private theorem n10725_0_0j0 : SpanFeatureComponent (atomOwner ⟨10725,by decide⟩) 137 (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) (⟨451303,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10725_0_0v (by simp) n10725_0_0t0
private theorem n10725_0_0j1 : SpanFeatureComponent (atomOwner ⟨10725,by decide⟩) 137 (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) (⟨451303,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10725_0_0v (by simp) n10725_0_0t1
private theorem n10725_0_0j2 : SpanFeatureComponent (atomOwner ⟨10725,by decide⟩) 137 (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) (⟨451303,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10725_0_0v (by simp) n10725_0_0t2
private theorem n10725_0_0j3 : SpanFeatureComponent (atomOwner ⟨10725,by decide⟩) 137 (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) (⟨451303,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10725_0_0v (by simp) n10725_0_0t3
private theorem n10725_0_0j5 : SpanFeatureComponent (atomOwner ⟨10725,by decide⟩) 137 (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) (⟨451303,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10725_0_0v (by simp) n10725_0_0t5
private theorem n10725_0_0j6 : SpanFeatureComponent (atomOwner ⟨10725,by decide⟩) 137 (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) (⟨451303,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10725_0_0v (fun _ => activeSpan137) n10725_0_0t6
private theorem n10725_0_0j7 : SpanFeatureComponent (atomOwner ⟨10725,by decide⟩) 137 (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) (⟨451303,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10725_0_0v (by simp) n10725_0_0t7
private theorem n10725_0_0j8 : SpanFeatureComponent (atomOwner ⟨10725,by decide⟩) 137 (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) (⟨451303,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10725_0_0v (by simp) n10725_0_0t8
private theorem n10725_0_0j9 : SpanFeatureComponent (atomOwner ⟨10725,by decide⟩) 137 (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) (⟨451303,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10725_0_0v (by simp) n10725_0_0t9
private theorem n10725_0_0j4 : SpanFeatureComponent (atomOwner ⟨10725,by decide⟩) 137 (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) (⟨451303,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10725_valid endpointValue10726_valid endpointPass10725_4
private theorem n10725_0_0j10 : SpanFeatureComponent (atomOwner ⟨10725,by decide⟩) 137 (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) (⟨451303,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10725_valid endpointValue10726_valid endpointPass10725_10
theorem atomReplay10725 : Numerics.SpanFeatureBounds (atomOwner ⟨10725,by decide⟩) (atomSpan ⟨10725,by decide⟩) (atomLeft ⟨10725,by decide⟩) (atomRight ⟨10725,by decide⟩) := by
  have hs : atomSpan ⟨10725,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10725,by decide⟩ = (⟨3899157949,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10725,by decide⟩ = (⟨451303,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10725_0_0j0
  · exact n10725_0_0j1
  · exact n10725_0_0j2
  · exact n10725_0_0j3
  · exact n10725_0_0j4
  · exact n10725_0_0j5
  · exact n10725_0_0j6
  · exact n10725_0_0j7
  · exact n10725_0_0j8
  · exact n10725_0_0j9
  · exact n10725_0_0j10
private theorem n10726_0_0j0 : SpanFeatureComponent (atomOwner ⟨10726,by decide⟩) 137 (⟨451303,655360,by decide,by decide⟩ : ℚ) (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10726_0_0v (by simp) n10726_0_0t0
private theorem n10726_0_0j1 : SpanFeatureComponent (atomOwner ⟨10726,by decide⟩) 137 (⟨451303,655360,by decide,by decide⟩ : ℚ) (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10726_0_0v (by simp) n10726_0_0t1
private theorem n10726_0_0j2 : SpanFeatureComponent (atomOwner ⟨10726,by decide⟩) 137 (⟨451303,655360,by decide,by decide⟩ : ℚ) (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10726_0_0v (by simp) n10726_0_0t2
private theorem n10726_0_0j3 : SpanFeatureComponent (atomOwner ⟨10726,by decide⟩) 137 (⟨451303,655360,by decide,by decide⟩ : ℚ) (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10726_0_0v (by simp) n10726_0_0t3
private theorem n10726_0_0j5 : SpanFeatureComponent (atomOwner ⟨10726,by decide⟩) 137 (⟨451303,655360,by decide,by decide⟩ : ℚ) (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10726_0_0v (by simp) n10726_0_0t5
private theorem n10726_0_0j6 : SpanFeatureComponent (atomOwner ⟨10726,by decide⟩) 137 (⟨451303,655360,by decide,by decide⟩ : ℚ) (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10726_0_0v (fun _ => activeSpan137) n10726_0_0t6
private theorem n10726_0_0j7 : SpanFeatureComponent (atomOwner ⟨10726,by decide⟩) 137 (⟨451303,655360,by decide,by decide⟩ : ℚ) (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10726_0_0v (by simp) n10726_0_0t7
private theorem n10726_0_0j8 : SpanFeatureComponent (atomOwner ⟨10726,by decide⟩) 137 (⟨451303,655360,by decide,by decide⟩ : ℚ) (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10726_0_0v (by simp) n10726_0_0t8
private theorem n10726_0_0j9 : SpanFeatureComponent (atomOwner ⟨10726,by decide⟩) 137 (⟨451303,655360,by decide,by decide⟩ : ℚ) (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10726_0_0v (by simp) n10726_0_0t9
private theorem n10726_0_0j4 : SpanFeatureComponent (atomOwner ⟨10726,by decide⟩) 137 (⟨451303,655360,by decide,by decide⟩ : ℚ) (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10726_valid endpointValue10727_valid endpointPass10726_4
private theorem n10726_0_0j10 : SpanFeatureComponent (atomOwner ⟨10726,by decide⟩) 137 (⟨451303,655360,by decide,by decide⟩ : ℚ) (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10726_valid endpointValue10727_valid endpointPass10726_10
theorem atomReplay10726 : Numerics.SpanFeatureBounds (atomOwner ⟨10726,by decide⟩) (atomSpan ⟨10726,by decide⟩) (atomLeft ⟨10726,by decide⟩) (atomRight ⟨10726,by decide⟩) := by
  have hs : atomSpan ⟨10726,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10726,by decide⟩ = (⟨451303,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10726,by decide⟩ = (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10726_0_0j0
  · exact n10726_0_0j1
  · exact n10726_0_0j2
  · exact n10726_0_0j3
  · exact n10726_0_0j4
  · exact n10726_0_0j5
  · exact n10726_0_0j6
  · exact n10726_0_0j7
  · exact n10726_0_0j8
  · exact n10726_0_0j9
  · exact n10726_0_0j10
private theorem n10727_0_0j0 : SpanFeatureComponent (atomOwner ⟨10727,by decide⟩) 137 (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) (⟨487432097,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10727_0_0v (by simp) n10727_0_0t0
private theorem n10727_0_0j1 : SpanFeatureComponent (atomOwner ⟨10727,by decide⟩) 137 (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) (⟨487432097,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10727_0_0v (by simp) n10727_0_0t1
private theorem n10727_0_0j2 : SpanFeatureComponent (atomOwner ⟨10727,by decide⟩) 137 (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) (⟨487432097,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10727_0_0v (by simp) n10727_0_0t2
private theorem n10727_0_0j3 : SpanFeatureComponent (atomOwner ⟨10727,by decide⟩) 137 (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) (⟨487432097,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10727_0_0v (by simp) n10727_0_0t3
private theorem n10727_0_0j5 : SpanFeatureComponent (atomOwner ⟨10727,by decide⟩) 137 (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) (⟨487432097,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10727_0_0v (by simp) n10727_0_0t5
private theorem n10727_0_0j6 : SpanFeatureComponent (atomOwner ⟨10727,by decide⟩) 137 (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) (⟨487432097,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10727_0_0v (fun _ => activeSpan137) n10727_0_0t6
private theorem n10727_0_0j7 : SpanFeatureComponent (atomOwner ⟨10727,by decide⟩) 137 (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) (⟨487432097,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10727_0_0v (by simp) n10727_0_0t7
private theorem n10727_0_0j8 : SpanFeatureComponent (atomOwner ⟨10727,by decide⟩) 137 (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) (⟨487432097,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10727_0_0v (by simp) n10727_0_0t8
private theorem n10727_0_0j9 : SpanFeatureComponent (atomOwner ⟨10727,by decide⟩) 137 (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) (⟨487432097,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10727_0_0v (by simp) n10727_0_0t9
private theorem n10727_0_0j4 : SpanFeatureComponent (atomOwner ⟨10727,by decide⟩) 137 (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) (⟨487432097,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10727_valid endpointValue10728_valid endpointPass10727_4
private theorem n10727_0_0j10 : SpanFeatureComponent (atomOwner ⟨10727,by decide⟩) 137 (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) (⟨487432097,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10727_valid endpointValue10728_valid endpointPass10727_10
theorem atomReplay10727 : Numerics.SpanFeatureBounds (atomOwner ⟨10727,by decide⟩) (atomSpan ⟨10727,by decide⟩) (atomLeft ⟨10727,by decide⟩) (atomRight ⟨10727,by decide⟩) := by
  have hs : atomSpan ⟨10727,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10727,by decide⟩ = (⟨3899357531,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10727,by decide⟩ = (⟨487432097,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10727_0_0j0
  · exact n10727_0_0j1
  · exact n10727_0_0j2
  · exact n10727_0_0j3
  · exact n10727_0_0j4
  · exact n10727_0_0j5
  · exact n10727_0_0j6
  · exact n10727_0_0j7
  · exact n10727_0_0j8
  · exact n10727_0_0j9
  · exact n10727_0_0j10
private theorem n10728_0_0j0 : SpanFeatureComponent (atomOwner ⟨10728,by decide⟩) 137 (⟨487432097,707788800,by decide,by decide⟩ : ℚ) (⟨144427987,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10728_0_0v (by simp) n10728_0_0t0
private theorem n10728_0_0j1 : SpanFeatureComponent (atomOwner ⟨10728,by decide⟩) 137 (⟨487432097,707788800,by decide,by decide⟩ : ℚ) (⟨144427987,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10728_0_0v (by simp) n10728_0_0t1
private theorem n10728_0_0j2 : SpanFeatureComponent (atomOwner ⟨10728,by decide⟩) 137 (⟨487432097,707788800,by decide,by decide⟩ : ℚ) (⟨144427987,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10728_0_0v (by simp) n10728_0_0t2
private theorem n10728_0_0j3 : SpanFeatureComponent (atomOwner ⟨10728,by decide⟩) 137 (⟨487432097,707788800,by decide,by decide⟩ : ℚ) (⟨144427987,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10728_0_0v (by simp) n10728_0_0t3
private theorem n10728_0_0j5 : SpanFeatureComponent (atomOwner ⟨10728,by decide⟩) 137 (⟨487432097,707788800,by decide,by decide⟩ : ℚ) (⟨144427987,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10728_0_0v (by simp) n10728_0_0t5
private theorem n10728_0_0j6 : SpanFeatureComponent (atomOwner ⟨10728,by decide⟩) 137 (⟨487432097,707788800,by decide,by decide⟩ : ℚ) (⟨144427987,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10728_0_0v (fun _ => activeSpan137) n10728_0_0t6
private theorem n10728_0_0j7 : SpanFeatureComponent (atomOwner ⟨10728,by decide⟩) 137 (⟨487432097,707788800,by decide,by decide⟩ : ℚ) (⟨144427987,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10728_0_0v (by simp) n10728_0_0t7
private theorem n10728_0_0j8 : SpanFeatureComponent (atomOwner ⟨10728,by decide⟩) 137 (⟨487432097,707788800,by decide,by decide⟩ : ℚ) (⟨144427987,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10728_0_0v (by simp) n10728_0_0t8
private theorem n10728_0_0j9 : SpanFeatureComponent (atomOwner ⟨10728,by decide⟩) 137 (⟨487432097,707788800,by decide,by decide⟩ : ℚ) (⟨144427987,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10728_0_0v (by simp) n10728_0_0t9
private theorem n10728_0_0j4 : SpanFeatureComponent (atomOwner ⟨10728,by decide⟩) 137 (⟨487432097,707788800,by decide,by decide⟩ : ℚ) (⟨144427987,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10728_valid endpointValue10729_valid endpointPass10728_4
private theorem n10728_0_0j10 : SpanFeatureComponent (atomOwner ⟨10728,by decide⟩) 137 (⟨487432097,707788800,by decide,by decide⟩ : ℚ) (⟨144427987,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10728_valid endpointValue10729_valid endpointPass10728_10
theorem atomReplay10728 : Numerics.SpanFeatureBounds (atomOwner ⟨10728,by decide⟩) (atomSpan ⟨10728,by decide⟩) (atomLeft ⟨10728,by decide⟩) (atomRight ⟨10728,by decide⟩) := by
  have hs : atomSpan ⟨10728,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10728,by decide⟩ = (⟨487432097,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10728,by decide⟩ = (⟨144427987,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10728_0_0j0
  · exact n10728_0_0j1
  · exact n10728_0_0j2
  · exact n10728_0_0j3
  · exact n10728_0_0j4
  · exact n10728_0_0j5
  · exact n10728_0_0j6
  · exact n10728_0_0j7
  · exact n10728_0_0j8
  · exact n10728_0_0j9
  · exact n10728_0_0j10
private theorem n10729_0_0j0 : SpanFeatureComponent (atomOwner ⟨10729,by decide⟩) 137 (⟨144427987,209715200,by decide,by decide⟩ : ℚ) (⟨3719,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10729_0_0v (by simp) n10729_0_0t0
private theorem n10729_0_0j1 : SpanFeatureComponent (atomOwner ⟨10729,by decide⟩) 137 (⟨144427987,209715200,by decide,by decide⟩ : ℚ) (⟨3719,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10729_0_0v (by simp) n10729_0_0t1
private theorem n10729_0_0j2 : SpanFeatureComponent (atomOwner ⟨10729,by decide⟩) 137 (⟨144427987,209715200,by decide,by decide⟩ : ℚ) (⟨3719,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10729_0_0v (by simp) n10729_0_0t2
private theorem n10729_0_0j3 : SpanFeatureComponent (atomOwner ⟨10729,by decide⟩) 137 (⟨144427987,209715200,by decide,by decide⟩ : ℚ) (⟨3719,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10729_0_0v (by simp) n10729_0_0t3
private theorem n10729_0_0j5 : SpanFeatureComponent (atomOwner ⟨10729,by decide⟩) 137 (⟨144427987,209715200,by decide,by decide⟩ : ℚ) (⟨3719,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10729_0_0v (by simp) n10729_0_0t5
private theorem n10729_0_0j6 : SpanFeatureComponent (atomOwner ⟨10729,by decide⟩) 137 (⟨144427987,209715200,by decide,by decide⟩ : ℚ) (⟨3719,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10729_0_0v (fun _ => activeSpan137) n10729_0_0t6
private theorem n10729_0_0j7 : SpanFeatureComponent (atomOwner ⟨10729,by decide⟩) 137 (⟨144427987,209715200,by decide,by decide⟩ : ℚ) (⟨3719,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10729_0_0v (by simp) n10729_0_0t7
private theorem n10729_0_0j8 : SpanFeatureComponent (atomOwner ⟨10729,by decide⟩) 137 (⟨144427987,209715200,by decide,by decide⟩ : ℚ) (⟨3719,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10729_0_0v (by simp) n10729_0_0t8
private theorem n10729_0_0j9 : SpanFeatureComponent (atomOwner ⟨10729,by decide⟩) 137 (⟨144427987,209715200,by decide,by decide⟩ : ℚ) (⟨3719,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10729_0_0v (by simp) n10729_0_0t9
private theorem n10729_0_0j4 : SpanFeatureComponent (atomOwner ⟨10729,by decide⟩) 137 (⟨144427987,209715200,by decide,by decide⟩ : ℚ) (⟨3719,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10729_valid endpointValue10730_valid endpointPass10729_4
private theorem n10729_0_0j10 : SpanFeatureComponent (atomOwner ⟨10729,by decide⟩) 137 (⟨144427987,209715200,by decide,by decide⟩ : ℚ) (⟨3719,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10729_valid endpointValue10730_valid endpointPass10729_10
theorem atomReplay10729 : Numerics.SpanFeatureBounds (atomOwner ⟨10729,by decide⟩) (atomSpan ⟨10729,by decide⟩) (atomLeft ⟨10729,by decide⟩) (atomRight ⟨10729,by decide⟩) := by
  have hs : atomSpan ⟨10729,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10729,by decide⟩ = (⟨144427987,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10729,by decide⟩ = (⟨3719,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10729_0_0j0
  · exact n10729_0_0j1
  · exact n10729_0_0j2
  · exact n10729_0_0j3
  · exact n10729_0_0j4
  · exact n10729_0_0j5
  · exact n10729_0_0j6
  · exact n10729_0_0j7
  · exact n10729_0_0j8
  · exact n10729_0_0j9
  · exact n10729_0_0j10
private theorem n10730_0_0j0 : SpanFeatureComponent (atomOwner ⟨10730,by decide⟩) 137 (⟨3719,5400,by decide,by decide⟩ : ℚ) (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10730_0_0v (by simp) n10730_0_0t0
private theorem n10730_0_0j1 : SpanFeatureComponent (atomOwner ⟨10730,by decide⟩) 137 (⟨3719,5400,by decide,by decide⟩ : ℚ) (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10730_0_0v (by simp) n10730_0_0t1
private theorem n10730_0_0j2 : SpanFeatureComponent (atomOwner ⟨10730,by decide⟩) 137 (⟨3719,5400,by decide,by decide⟩ : ℚ) (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10730_0_0v (by simp) n10730_0_0t2
private theorem n10730_0_0j3 : SpanFeatureComponent (atomOwner ⟨10730,by decide⟩) 137 (⟨3719,5400,by decide,by decide⟩ : ℚ) (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10730_0_0v (by simp) n10730_0_0t3
private theorem n10730_0_0j5 : SpanFeatureComponent (atomOwner ⟨10730,by decide⟩) 137 (⟨3719,5400,by decide,by decide⟩ : ℚ) (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10730_0_0v (by simp) n10730_0_0t5
private theorem n10730_0_0j6 : SpanFeatureComponent (atomOwner ⟨10730,by decide⟩) 137 (⟨3719,5400,by decide,by decide⟩ : ℚ) (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10730_0_0v (fun _ => activeSpan137) n10730_0_0t6
private theorem n10730_0_0j7 : SpanFeatureComponent (atomOwner ⟨10730,by decide⟩) 137 (⟨3719,5400,by decide,by decide⟩ : ℚ) (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10730_0_0v (by simp) n10730_0_0t7
private theorem n10730_0_0j8 : SpanFeatureComponent (atomOwner ⟨10730,by decide⟩) 137 (⟨3719,5400,by decide,by decide⟩ : ℚ) (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10730_0_0v (by simp) n10730_0_0t8
private theorem n10730_0_0j9 : SpanFeatureComponent (atomOwner ⟨10730,by decide⟩) 137 (⟨3719,5400,by decide,by decide⟩ : ℚ) (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10730_0_0v (by simp) n10730_0_0t9
private theorem n10730_0_0j4 : SpanFeatureComponent (atomOwner ⟨10730,by decide⟩) 137 (⟨3719,5400,by decide,by decide⟩ : ℚ) (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10730_valid endpointValue10731_valid endpointPass10730_4
private theorem n10730_0_0j10 : SpanFeatureComponent (atomOwner ⟨10730,by decide⟩) 137 (⟨3719,5400,by decide,by decide⟩ : ℚ) (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10730_valid endpointValue10731_valid endpointPass10730_10
theorem atomReplay10730 : Numerics.SpanFeatureBounds (atomOwner ⟨10730,by decide⟩) (atomSpan ⟨10730,by decide⟩) (atomLeft ⟨10730,by decide⟩) (atomRight ⟨10730,by decide⟩) := by
  have hs : atomSpan ⟨10730,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10730,by decide⟩ = (⟨3719,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10730,by decide⟩ = (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10730_0_0j0
  · exact n10730_0_0j1
  · exact n10730_0_0j2
  · exact n10730_0_0j3
  · exact n10730_0_0j4
  · exact n10730_0_0j5
  · exact n10730_0_0j6
  · exact n10730_0_0j7
  · exact n10730_0_0j8
  · exact n10730_0_0j9
  · exact n10730_0_0j10
private theorem n10731_0_0j0 : SpanFeatureComponent (atomOwner ⟨10731,by decide⟩) 137 (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) (⟨18054861,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10731_0_0v (by simp) n10731_0_0t0
private theorem n10731_0_0j1 : SpanFeatureComponent (atomOwner ⟨10731,by decide⟩) 137 (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) (⟨18054861,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10731_0_0v (by simp) n10731_0_0t1
private theorem n10731_0_0j2 : SpanFeatureComponent (atomOwner ⟨10731,by decide⟩) 137 (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) (⟨18054861,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10731_0_0v (by simp) n10731_0_0t2
private theorem n10731_0_0j3 : SpanFeatureComponent (atomOwner ⟨10731,by decide⟩) 137 (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) (⟨18054861,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10731_0_0v (by simp) n10731_0_0t3
private theorem n10731_0_0j5 : SpanFeatureComponent (atomOwner ⟨10731,by decide⟩) 137 (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) (⟨18054861,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10731_0_0v (by simp) n10731_0_0t5
private theorem n10731_0_0j6 : SpanFeatureComponent (atomOwner ⟨10731,by decide⟩) 137 (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) (⟨18054861,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10731_0_0v (fun _ => activeSpan137) n10731_0_0t6
private theorem n10731_0_0j7 : SpanFeatureComponent (atomOwner ⟨10731,by decide⟩) 137 (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) (⟨18054861,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10731_0_0v (by simp) n10731_0_0t7
private theorem n10731_0_0j8 : SpanFeatureComponent (atomOwner ⟨10731,by decide⟩) 137 (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) (⟨18054861,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10731_0_0v (by simp) n10731_0_0t8
private theorem n10731_0_0j9 : SpanFeatureComponent (atomOwner ⟨10731,by decide⟩) 137 (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) (⟨18054861,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10731_0_0v (by simp) n10731_0_0t9
private theorem n10731_0_0j4 : SpanFeatureComponent (atomOwner ⟨10731,by decide⟩) 137 (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) (⟨18054861,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10731_valid endpointValue10732_valid endpointPass10731_4
private theorem n10731_0_0j10 : SpanFeatureComponent (atomOwner ⟨10731,by decide⟩) 137 (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) (⟨18054861,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10731_valid endpointValue10732_valid endpointPass10731_10
theorem atomReplay10731 : Numerics.SpanFeatureBounds (atomOwner ⟨10731,by decide⟩) (atomSpan ⟨10731,by decide⟩) (atomLeft ⟨10731,by decide⟩) (atomRight ⟨10731,by decide⟩) := by
  have hs : atomSpan ⟨10731,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10731,by decide⟩ = (⟨779950451,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10731,by decide⟩ = (⟨18054861,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10731_0_0j0
  · exact n10731_0_0j1
  · exact n10731_0_0j2
  · exact n10731_0_0j3
  · exact n10731_0_0j4
  · exact n10731_0_0j5
  · exact n10731_0_0j6
  · exact n10731_0_0j7
  · exact n10731_0_0j8
  · exact n10731_0_0j9
  · exact n10731_0_0j10
private theorem n10732_0_0j0 : SpanFeatureComponent (atomOwner ⟨10732,by decide⟩) 137 (⟨18054861,26214400,by decide,by decide⟩ : ℚ) (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10732_0_0v (by simp) n10732_0_0t0
private theorem n10732_0_0j1 : SpanFeatureComponent (atomOwner ⟨10732,by decide⟩) 137 (⟨18054861,26214400,by decide,by decide⟩ : ℚ) (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10732_0_0v (by simp) n10732_0_0t1
private theorem n10732_0_0j2 : SpanFeatureComponent (atomOwner ⟨10732,by decide⟩) 137 (⟨18054861,26214400,by decide,by decide⟩ : ℚ) (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10732_0_0v (by simp) n10732_0_0t2
private theorem n10732_0_0j3 : SpanFeatureComponent (atomOwner ⟨10732,by decide⟩) 137 (⟨18054861,26214400,by decide,by decide⟩ : ℚ) (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10732_0_0v (by simp) n10732_0_0t3
private theorem n10732_0_0j5 : SpanFeatureComponent (atomOwner ⟨10732,by decide⟩) 137 (⟨18054861,26214400,by decide,by decide⟩ : ℚ) (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10732_0_0v (by simp) n10732_0_0t5
private theorem n10732_0_0j6 : SpanFeatureComponent (atomOwner ⟨10732,by decide⟩) 137 (⟨18054861,26214400,by decide,by decide⟩ : ℚ) (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10732_0_0v (fun _ => activeSpan137) n10732_0_0t6
private theorem n10732_0_0j7 : SpanFeatureComponent (atomOwner ⟨10732,by decide⟩) 137 (⟨18054861,26214400,by decide,by decide⟩ : ℚ) (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10732_0_0v (by simp) n10732_0_0t7
private theorem n10732_0_0j8 : SpanFeatureComponent (atomOwner ⟨10732,by decide⟩) 137 (⟨18054861,26214400,by decide,by decide⟩ : ℚ) (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10732_0_0v (by simp) n10732_0_0t8
private theorem n10732_0_0j9 : SpanFeatureComponent (atomOwner ⟨10732,by decide⟩) 137 (⟨18054861,26214400,by decide,by decide⟩ : ℚ) (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10732_0_0v (by simp) n10732_0_0t9
private theorem n10732_0_0j4 : SpanFeatureComponent (atomOwner ⟨10732,by decide⟩) 137 (⟨18054861,26214400,by decide,by decide⟩ : ℚ) (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10732_valid endpointValue10733_valid endpointPass10732_4
private theorem n10732_0_0j10 : SpanFeatureComponent (atomOwner ⟨10732,by decide⟩) 137 (⟨18054861,26214400,by decide,by decide⟩ : ℚ) (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10732_valid endpointValue10733_valid endpointPass10732_10
theorem atomReplay10732 : Numerics.SpanFeatureBounds (atomOwner ⟨10732,by decide⟩) (atomSpan ⟨10732,by decide⟩) (atomLeft ⟨10732,by decide⟩) (atomRight ⟨10732,by decide⟩) := by
  have hs : atomSpan ⟨10732,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10732,by decide⟩ = (⟨18054861,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10732,by decide⟩ = (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10732_0_0j0
  · exact n10732_0_0j1
  · exact n10732_0_0j2
  · exact n10732_0_0j3
  · exact n10732_0_0j4
  · exact n10732_0_0j5
  · exact n10732_0_0j6
  · exact n10732_0_0j7
  · exact n10732_0_0j8
  · exact n10732_0_0j9
  · exact n10732_0_0j10
private theorem n10733_0_0j0 : SpanFeatureComponent (atomOwner ⟨10733,by decide⟩) 137 (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) (⟨60938191,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10733_0_0v (by simp) n10733_0_0t0
private theorem n10733_0_0j1 : SpanFeatureComponent (atomOwner ⟨10733,by decide⟩) 137 (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) (⟨60938191,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10733_0_0v (by simp) n10733_0_0t1
private theorem n10733_0_0j2 : SpanFeatureComponent (atomOwner ⟨10733,by decide⟩) 137 (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) (⟨60938191,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10733_0_0v (by simp) n10733_0_0t2
private theorem n10733_0_0j3 : SpanFeatureComponent (atomOwner ⟨10733,by decide⟩) 137 (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) (⟨60938191,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10733_0_0v (by simp) n10733_0_0t3
private theorem n10733_0_0j5 : SpanFeatureComponent (atomOwner ⟨10733,by decide⟩) 137 (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) (⟨60938191,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10733_0_0v (by simp) n10733_0_0t5
private theorem n10733_0_0j6 : SpanFeatureComponent (atomOwner ⟨10733,by decide⟩) 137 (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) (⟨60938191,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10733_0_0v (fun _ => activeSpan137) n10733_0_0t6
private theorem n10733_0_0j7 : SpanFeatureComponent (atomOwner ⟨10733,by decide⟩) 137 (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) (⟨60938191,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10733_0_0v (by simp) n10733_0_0t7
private theorem n10733_0_0j8 : SpanFeatureComponent (atomOwner ⟨10733,by decide⟩) 137 (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) (⟨60938191,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10733_0_0v (by simp) n10733_0_0t8
private theorem n10733_0_0j9 : SpanFeatureComponent (atomOwner ⟨10733,by decide⟩) 137 (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) (⟨60938191,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10733_0_0v (by simp) n10733_0_0t9
private theorem n10733_0_0j4 : SpanFeatureComponent (atomOwner ⟨10733,by decide⟩) 137 (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) (⟨60938191,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10733_valid endpointValue10734_valid endpointPass10733_4
private theorem n10733_0_0j10 : SpanFeatureComponent (atomOwner ⟨10733,by decide⟩) 137 (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) (⟨60938191,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10733_valid endpointValue10734_valid endpointPass10733_10
theorem atomReplay10733 : Numerics.SpanFeatureBounds (atomOwner ⟨10733,by decide⟩) (atomSpan ⟨10733,by decide⟩) (atomLeft ⟨10733,by decide⟩) (atomRight ⟨10733,by decide⟩) := by
  have hs : atomSpan ⟨10733,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10733,by decide⟩ = (⟨3899947301,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10733,by decide⟩ = (⟨60938191,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10733_0_0j0
  · exact n10733_0_0j1
  · exact n10733_0_0j2
  · exact n10733_0_0j3
  · exact n10733_0_0j4
  · exact n10733_0_0j5
  · exact n10733_0_0j6
  · exact n10733_0_0j7
  · exact n10733_0_0j8
  · exact n10733_0_0j9
  · exact n10733_0_0j10
private theorem n10734_0_0j0 : SpanFeatureComponent (atomOwner ⟨10734,by decide⟩) 137 (⟨60938191,88473600,by decide,by decide⟩ : ℚ) (⟨144449657,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10734_0_0v (by simp) n10734_0_0t0
private theorem n10734_0_0j1 : SpanFeatureComponent (atomOwner ⟨10734,by decide⟩) 137 (⟨60938191,88473600,by decide,by decide⟩ : ℚ) (⟨144449657,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10734_0_0v (by simp) n10734_0_0t1
private theorem n10734_0_0j2 : SpanFeatureComponent (atomOwner ⟨10734,by decide⟩) 137 (⟨60938191,88473600,by decide,by decide⟩ : ℚ) (⟨144449657,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10734_0_0v (by simp) n10734_0_0t2
private theorem n10734_0_0j3 : SpanFeatureComponent (atomOwner ⟨10734,by decide⟩) 137 (⟨60938191,88473600,by decide,by decide⟩ : ℚ) (⟨144449657,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10734_0_0v (by simp) n10734_0_0t3
private theorem n10734_0_0j5 : SpanFeatureComponent (atomOwner ⟨10734,by decide⟩) 137 (⟨60938191,88473600,by decide,by decide⟩ : ℚ) (⟨144449657,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10734_0_0v (by simp) n10734_0_0t5
private theorem n10734_0_0j6 : SpanFeatureComponent (atomOwner ⟨10734,by decide⟩) 137 (⟨60938191,88473600,by decide,by decide⟩ : ℚ) (⟨144449657,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10734_0_0v (fun _ => activeSpan137) n10734_0_0t6
private theorem n10734_0_0j7 : SpanFeatureComponent (atomOwner ⟨10734,by decide⟩) 137 (⟨60938191,88473600,by decide,by decide⟩ : ℚ) (⟨144449657,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10734_0_0v (by simp) n10734_0_0t7
private theorem n10734_0_0j8 : SpanFeatureComponent (atomOwner ⟨10734,by decide⟩) 137 (⟨60938191,88473600,by decide,by decide⟩ : ℚ) (⟨144449657,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10734_0_0v (by simp) n10734_0_0t8
private theorem n10734_0_0j9 : SpanFeatureComponent (atomOwner ⟨10734,by decide⟩) 137 (⟨60938191,88473600,by decide,by decide⟩ : ℚ) (⟨144449657,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10734_0_0v (by simp) n10734_0_0t9
private theorem n10734_0_0j4 : SpanFeatureComponent (atomOwner ⟨10734,by decide⟩) 137 (⟨60938191,88473600,by decide,by decide⟩ : ℚ) (⟨144449657,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10734_valid endpointValue10735_valid endpointPass10734_4
private theorem n10734_0_0j10 : SpanFeatureComponent (atomOwner ⟨10734,by decide⟩) 137 (⟨60938191,88473600,by decide,by decide⟩ : ℚ) (⟨144449657,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10734_valid endpointValue10735_valid endpointPass10734_10
theorem atomReplay10734 : Numerics.SpanFeatureBounds (atomOwner ⟨10734,by decide⟩) (atomSpan ⟨10734,by decide⟩) (atomLeft ⟨10734,by decide⟩) (atomRight ⟨10734,by decide⟩) := by
  have hs : atomSpan ⟨10734,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10734,by decide⟩ = (⟨60938191,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10734,by decide⟩ = (⟨144449657,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10734_0_0j0
  · exact n10734_0_0j1
  · exact n10734_0_0j2
  · exact n10734_0_0j3
  · exact n10734_0_0j4
  · exact n10734_0_0j5
  · exact n10734_0_0j6
  · exact n10734_0_0j7
  · exact n10734_0_0j8
  · exact n10734_0_0j9
  · exact n10734_0_0j10
private theorem n10735_0_0j0 : SpanFeatureComponent (atomOwner ⟨10735,by decide⟩) 137 (⟨144449657,209715200,by decide,by decide⟩ : ℚ) (⟨97505921,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10735_0_0v (by simp) n10735_0_0t0
private theorem n10735_0_0j1 : SpanFeatureComponent (atomOwner ⟨10735,by decide⟩) 137 (⟨144449657,209715200,by decide,by decide⟩ : ℚ) (⟨97505921,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10735_0_0v (by simp) n10735_0_0t1
private theorem n10735_0_0j2 : SpanFeatureComponent (atomOwner ⟨10735,by decide⟩) 137 (⟨144449657,209715200,by decide,by decide⟩ : ℚ) (⟨97505921,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10735_0_0v (by simp) n10735_0_0t2
private theorem n10735_0_0j3 : SpanFeatureComponent (atomOwner ⟨10735,by decide⟩) 137 (⟨144449657,209715200,by decide,by decide⟩ : ℚ) (⟨97505921,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10735_0_0v (by simp) n10735_0_0t3
private theorem n10735_0_0j5 : SpanFeatureComponent (atomOwner ⟨10735,by decide⟩) 137 (⟨144449657,209715200,by decide,by decide⟩ : ℚ) (⟨97505921,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10735_0_0v (by simp) n10735_0_0t5
private theorem n10735_0_0j6 : SpanFeatureComponent (atomOwner ⟨10735,by decide⟩) 137 (⟨144449657,209715200,by decide,by decide⟩ : ℚ) (⟨97505921,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10735_0_0v (fun _ => activeSpan137) n10735_0_0t6
private theorem n10735_0_0j7 : SpanFeatureComponent (atomOwner ⟨10735,by decide⟩) 137 (⟨144449657,209715200,by decide,by decide⟩ : ℚ) (⟨97505921,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10735_0_0v (by simp) n10735_0_0t7
private theorem n10735_0_0j8 : SpanFeatureComponent (atomOwner ⟨10735,by decide⟩) 137 (⟨144449657,209715200,by decide,by decide⟩ : ℚ) (⟨97505921,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10735_0_0v (by simp) n10735_0_0t8
private theorem n10735_0_0j9 : SpanFeatureComponent (atomOwner ⟨10735,by decide⟩) 137 (⟨144449657,209715200,by decide,by decide⟩ : ℚ) (⟨97505921,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10735_0_0v (by simp) n10735_0_0t9
private theorem n10735_0_0j4 : SpanFeatureComponent (atomOwner ⟨10735,by decide⟩) 137 (⟨144449657,209715200,by decide,by decide⟩ : ℚ) (⟨97505921,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10735_valid endpointValue10736_valid endpointPass10735_4
private theorem n10735_0_0j10 : SpanFeatureComponent (atomOwner ⟨10735,by decide⟩) 137 (⟨144449657,209715200,by decide,by decide⟩ : ℚ) (⟨97505921,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10735_valid endpointValue10736_valid endpointPass10735_10
theorem atomReplay10735 : Numerics.SpanFeatureBounds (atomOwner ⟨10735,by decide⟩) (atomSpan ⟨10735,by decide⟩) (atomLeft ⟨10735,by decide⟩) (atomRight ⟨10735,by decide⟩) := by
  have hs : atomSpan ⟨10735,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10735,by decide⟩ = (⟨144449657,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10735,by decide⟩ = (⟨97505921,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10735_0_0j0
  · exact n10735_0_0j1
  · exact n10735_0_0j2
  · exact n10735_0_0j3
  · exact n10735_0_0j4
  · exact n10735_0_0j5
  · exact n10735_0_0j6
  · exact n10735_0_0j7
  · exact n10735_0_0j8
  · exact n10735_0_0j9
  · exact n10735_0_0j10
private theorem n10736_0_0j0 : SpanFeatureComponent (atomOwner ⟨10736,by decide⟩) 137 (⟨97505921,141557760,by decide,by decide⟩ : ℚ) (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10736_0_0v (by simp) n10736_0_0t0
private theorem n10736_0_0j1 : SpanFeatureComponent (atomOwner ⟨10736,by decide⟩) 137 (⟨97505921,141557760,by decide,by decide⟩ : ℚ) (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10736_0_0v (by simp) n10736_0_0t1
private theorem n10736_0_0j2 : SpanFeatureComponent (atomOwner ⟨10736,by decide⟩) 137 (⟨97505921,141557760,by decide,by decide⟩ : ℚ) (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10736_0_0v (by simp) n10736_0_0t2
private theorem n10736_0_0j3 : SpanFeatureComponent (atomOwner ⟨10736,by decide⟩) 137 (⟨97505921,141557760,by decide,by decide⟩ : ℚ) (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10736_0_0v (by simp) n10736_0_0t3
private theorem n10736_0_0j5 : SpanFeatureComponent (atomOwner ⟨10736,by decide⟩) 137 (⟨97505921,141557760,by decide,by decide⟩ : ℚ) (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10736_0_0v (by simp) n10736_0_0t5
private theorem n10736_0_0j6 : SpanFeatureComponent (atomOwner ⟨10736,by decide⟩) 137 (⟨97505921,141557760,by decide,by decide⟩ : ℚ) (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10736_0_0v (fun _ => activeSpan137) n10736_0_0t6
private theorem n10736_0_0j7 : SpanFeatureComponent (atomOwner ⟨10736,by decide⟩) 137 (⟨97505921,141557760,by decide,by decide⟩ : ℚ) (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10736_0_0v (by simp) n10736_0_0t7
private theorem n10736_0_0j8 : SpanFeatureComponent (atomOwner ⟨10736,by decide⟩) 137 (⟨97505921,141557760,by decide,by decide⟩ : ℚ) (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10736_0_0v (by simp) n10736_0_0t8
private theorem n10736_0_0j9 : SpanFeatureComponent (atomOwner ⟨10736,by decide⟩) 137 (⟨97505921,141557760,by decide,by decide⟩ : ℚ) (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10736_0_0v (by simp) n10736_0_0t9
private theorem n10736_0_0j4 : SpanFeatureComponent (atomOwner ⟨10736,by decide⟩) 137 (⟨97505921,141557760,by decide,by decide⟩ : ℚ) (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10736_valid endpointValue10737_valid endpointPass10736_4
private theorem n10736_0_0j10 : SpanFeatureComponent (atomOwner ⟨10736,by decide⟩) 137 (⟨97505921,141557760,by decide,by decide⟩ : ℚ) (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10736_valid endpointValue10737_valid endpointPass10736_10
theorem atomReplay10736 : Numerics.SpanFeatureBounds (atomOwner ⟨10736,by decide⟩) (atomSpan ⟨10736,by decide⟩) (atomLeft ⟨10736,by decide⟩) (atomRight ⟨10736,by decide⟩) := by
  have hs : atomSpan ⟨10736,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10736,by decide⟩ = (⟨97505921,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10736,by decide⟩ = (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10736_0_0j0
  · exact n10736_0_0j1
  · exact n10736_0_0j2
  · exact n10736_0_0j3
  · exact n10736_0_0j4
  · exact n10736_0_0j5
  · exact n10736_0_0j6
  · exact n10736_0_0j7
  · exact n10736_0_0j8
  · exact n10736_0_0j9
  · exact n10736_0_0j10
private theorem n10737_0_0j0 : SpanFeatureComponent (atomOwner ⟨10737,by decide⟩) 137 (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) (⟨282149,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10737_0_0v (by simp) n10737_0_0t0
private theorem n10737_0_0j1 : SpanFeatureComponent (atomOwner ⟨10737,by decide⟩) 137 (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) (⟨282149,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10737_0_0v (by simp) n10737_0_0t1
private theorem n10737_0_0j2 : SpanFeatureComponent (atomOwner ⟨10737,by decide⟩) 137 (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) (⟨282149,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10737_0_0v (by simp) n10737_0_0t2
private theorem n10737_0_0j3 : SpanFeatureComponent (atomOwner ⟨10737,by decide⟩) 137 (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) (⟨282149,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10737_0_0v (by simp) n10737_0_0t3
private theorem n10737_0_0j5 : SpanFeatureComponent (atomOwner ⟨10737,by decide⟩) 137 (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) (⟨282149,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10737_0_0v (by simp) n10737_0_0t5
private theorem n10737_0_0j6 : SpanFeatureComponent (atomOwner ⟨10737,by decide⟩) 137 (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) (⟨282149,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10737_0_0v (fun _ => activeSpan137) n10737_0_0t6
private theorem n10737_0_0j7 : SpanFeatureComponent (atomOwner ⟨10737,by decide⟩) 137 (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) (⟨282149,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10737_0_0v (by simp) n10737_0_0t7
private theorem n10737_0_0j8 : SpanFeatureComponent (atomOwner ⟨10737,by decide⟩) 137 (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) (⟨282149,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10737_0_0v (by simp) n10737_0_0t8
private theorem n10737_0_0j9 : SpanFeatureComponent (atomOwner ⟨10737,by decide⟩) 137 (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) (⟨282149,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10737_0_0v (by simp) n10737_0_0t9
private theorem n10737_0_0j4 : SpanFeatureComponent (atomOwner ⟨10737,by decide⟩) 137 (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) (⟨282149,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10737_valid endpointValue10738_valid endpointPass10737_4
private theorem n10737_0_0j10 : SpanFeatureComponent (atomOwner ⟨10737,by decide⟩) 137 (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) (⟨282149,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10737_valid endpointValue10738_valid endpointPass10737_10
theorem atomReplay10737 : Numerics.SpanFeatureBounds (atomOwner ⟨10737,by decide⟩) (atomSpan ⟨10737,by decide⟩) (atomLeft ⟨10737,by decide⟩) (atomRight ⟨10737,by decide⟩) := by
  have hs : atomSpan ⟨10737,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10737,by decide⟩ = (⟨3900332521,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10737,by decide⟩ = (⟨282149,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10737_0_0j0
  · exact n10737_0_0j1
  · exact n10737_0_0j2
  · exact n10737_0_0j3
  · exact n10737_0_0j4
  · exact n10737_0_0j5
  · exact n10737_0_0j6
  · exact n10737_0_0j7
  · exact n10737_0_0j8
  · exact n10737_0_0j9
  · exact n10737_0_0j10
private theorem n10738_0_0j0 : SpanFeatureComponent (atomOwner ⟨10738,by decide⟩) 137 (⟨282149,409600,by decide,by decide⟩ : ℚ) (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10738_0_0v (by simp) n10738_0_0t0
private theorem n10738_0_0j1 : SpanFeatureComponent (atomOwner ⟨10738,by decide⟩) 137 (⟨282149,409600,by decide,by decide⟩ : ℚ) (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10738_0_0v (by simp) n10738_0_0t1
private theorem n10738_0_0j2 : SpanFeatureComponent (atomOwner ⟨10738,by decide⟩) 137 (⟨282149,409600,by decide,by decide⟩ : ℚ) (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10738_0_0v (by simp) n10738_0_0t2
private theorem n10738_0_0j3 : SpanFeatureComponent (atomOwner ⟨10738,by decide⟩) 137 (⟨282149,409600,by decide,by decide⟩ : ℚ) (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10738_0_0v (by simp) n10738_0_0t3
private theorem n10738_0_0j5 : SpanFeatureComponent (atomOwner ⟨10738,by decide⟩) 137 (⟨282149,409600,by decide,by decide⟩ : ℚ) (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10738_0_0v (by simp) n10738_0_0t5
private theorem n10738_0_0j6 : SpanFeatureComponent (atomOwner ⟨10738,by decide⟩) 137 (⟨282149,409600,by decide,by decide⟩ : ℚ) (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10738_0_0v (fun _ => activeSpan137) n10738_0_0t6
private theorem n10738_0_0j7 : SpanFeatureComponent (atomOwner ⟨10738,by decide⟩) 137 (⟨282149,409600,by decide,by decide⟩ : ℚ) (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10738_0_0v (by simp) n10738_0_0t7
private theorem n10738_0_0j8 : SpanFeatureComponent (atomOwner ⟨10738,by decide⟩) 137 (⟨282149,409600,by decide,by decide⟩ : ℚ) (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10738_0_0v (by simp) n10738_0_0t8
private theorem n10738_0_0j9 : SpanFeatureComponent (atomOwner ⟨10738,by decide⟩) 137 (⟨282149,409600,by decide,by decide⟩ : ℚ) (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10738_0_0v (by simp) n10738_0_0t9
private theorem n10738_0_0j4 : SpanFeatureComponent (atomOwner ⟨10738,by decide⟩) 137 (⟨282149,409600,by decide,by decide⟩ : ℚ) (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10738_valid endpointValue10739_valid endpointPass10738_4
private theorem n10738_0_0j10 : SpanFeatureComponent (atomOwner ⟨10738,by decide⟩) 137 (⟨282149,409600,by decide,by decide⟩ : ℚ) (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10738_valid endpointValue10739_valid endpointPass10738_10
theorem atomReplay10738 : Numerics.SpanFeatureBounds (atomOwner ⟨10738,by decide⟩) (atomSpan ⟨10738,by decide⟩) (atomLeft ⟨10738,by decide⟩) (atomRight ⟨10738,by decide⟩) := by
  have hs : atomSpan ⟨10738,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10738,by decide⟩ = (⟨282149,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10738,by decide⟩ = (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10738_0_0j0
  · exact n10738_0_0j1
  · exact n10738_0_0j2
  · exact n10738_0_0j3
  · exact n10738_0_0j4
  · exact n10738_0_0j5
  · exact n10738_0_0j6
  · exact n10738_0_0j7
  · exact n10738_0_0j8
  · exact n10738_0_0j9
  · exact n10738_0_0j10
private theorem n10739_0_0j0 : SpanFeatureComponent (atomOwner ⟨10739,by decide⟩) 137 (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) (⟨487577123,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10739_0_0v (by simp) n10739_0_0t0
private theorem n10739_0_0j1 : SpanFeatureComponent (atomOwner ⟨10739,by decide⟩) 137 (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) (⟨487577123,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10739_0_0v (by simp) n10739_0_0t1
private theorem n10739_0_0j2 : SpanFeatureComponent (atomOwner ⟨10739,by decide⟩) 137 (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) (⟨487577123,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10739_0_0v (by simp) n10739_0_0t2
private theorem n10739_0_0j3 : SpanFeatureComponent (atomOwner ⟨10739,by decide⟩) 137 (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) (⟨487577123,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10739_0_0v (by simp) n10739_0_0t3
private theorem n10739_0_0j5 : SpanFeatureComponent (atomOwner ⟨10739,by decide⟩) 137 (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) (⟨487577123,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10739_0_0v (by simp) n10739_0_0t5
private theorem n10739_0_0j6 : SpanFeatureComponent (atomOwner ⟨10739,by decide⟩) 137 (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) (⟨487577123,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10739_0_0v (fun _ => activeSpan137) n10739_0_0t6
private theorem n10739_0_0j7 : SpanFeatureComponent (atomOwner ⟨10739,by decide⟩) 137 (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) (⟨487577123,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10739_0_0v (by simp) n10739_0_0t7
private theorem n10739_0_0j8 : SpanFeatureComponent (atomOwner ⟨10739,by decide⟩) 137 (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) (⟨487577123,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10739_0_0v (by simp) n10739_0_0t8
private theorem n10739_0_0j9 : SpanFeatureComponent (atomOwner ⟨10739,by decide⟩) 137 (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) (⟨487577123,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10739_0_0v (by simp) n10739_0_0t9
private theorem n10739_0_0j4 : SpanFeatureComponent (atomOwner ⟨10739,by decide⟩) 137 (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) (⟨487577123,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10739_valid endpointValue10740_valid endpointPass10739_4
private theorem n10739_0_0j10 : SpanFeatureComponent (atomOwner ⟨10739,by decide⟩) 137 (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) (⟨487577123,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10739_valid endpointValue10740_valid endpointPass10739_10
theorem atomReplay10739 : Numerics.SpanFeatureBounds (atomOwner ⟨10739,by decide⟩) (atomSpan ⟨10739,by decide⟩) (atomLeft ⟨10739,by decide⟩) (atomRight ⟨10739,by decide⟩) := by
  have hs : atomSpan ⟨10739,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10739,by decide⟩ = (⟨3900522599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10739,by decide⟩ = (⟨487577123,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10739_0_0j0
  · exact n10739_0_0j1
  · exact n10739_0_0j2
  · exact n10739_0_0j3
  · exact n10739_0_0j4
  · exact n10739_0_0j5
  · exact n10739_0_0j6
  · exact n10739_0_0j7
  · exact n10739_0_0j8
  · exact n10739_0_0j9
  · exact n10739_0_0j10
private theorem n10740_0_0j0 : SpanFeatureComponent (atomOwner ⟨10740,by decide⟩) 137 (⟨487577123,707788800,by decide,by decide⟩ : ℚ) (⟨5778831,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10740_0_0v (by simp) n10740_0_0t0
private theorem n10740_0_0j1 : SpanFeatureComponent (atomOwner ⟨10740,by decide⟩) 137 (⟨487577123,707788800,by decide,by decide⟩ : ℚ) (⟨5778831,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10740_0_0v (by simp) n10740_0_0t1
private theorem n10740_0_0j2 : SpanFeatureComponent (atomOwner ⟨10740,by decide⟩) 137 (⟨487577123,707788800,by decide,by decide⟩ : ℚ) (⟨5778831,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10740_0_0v (by simp) n10740_0_0t2
private theorem n10740_0_0j3 : SpanFeatureComponent (atomOwner ⟨10740,by decide⟩) 137 (⟨487577123,707788800,by decide,by decide⟩ : ℚ) (⟨5778831,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10740_0_0v (by simp) n10740_0_0t3
private theorem n10740_0_0j5 : SpanFeatureComponent (atomOwner ⟨10740,by decide⟩) 137 (⟨487577123,707788800,by decide,by decide⟩ : ℚ) (⟨5778831,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10740_0_0v (by simp) n10740_0_0t5
private theorem n10740_0_0j6 : SpanFeatureComponent (atomOwner ⟨10740,by decide⟩) 137 (⟨487577123,707788800,by decide,by decide⟩ : ℚ) (⟨5778831,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10740_0_0v (fun _ => activeSpan137) n10740_0_0t6
private theorem n10740_0_0j7 : SpanFeatureComponent (atomOwner ⟨10740,by decide⟩) 137 (⟨487577123,707788800,by decide,by decide⟩ : ℚ) (⟨5778831,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10740_0_0v (by simp) n10740_0_0t7
private theorem n10740_0_0j8 : SpanFeatureComponent (atomOwner ⟨10740,by decide⟩) 137 (⟨487577123,707788800,by decide,by decide⟩ : ℚ) (⟨5778831,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10740_0_0v (by simp) n10740_0_0t8
private theorem n10740_0_0j9 : SpanFeatureComponent (atomOwner ⟨10740,by decide⟩) 137 (⟨487577123,707788800,by decide,by decide⟩ : ℚ) (⟨5778831,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10740_0_0v (by simp) n10740_0_0t9
private theorem n10740_0_0j4 : SpanFeatureComponent (atomOwner ⟨10740,by decide⟩) 137 (⟨487577123,707788800,by decide,by decide⟩ : ℚ) (⟨5778831,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10740_valid endpointValue10741_valid endpointPass10740_4
private theorem n10740_0_0j10 : SpanFeatureComponent (atomOwner ⟨10740,by decide⟩) 137 (⟨487577123,707788800,by decide,by decide⟩ : ℚ) (⟨5778831,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10740_valid endpointValue10741_valid endpointPass10740_10
theorem atomReplay10740 : Numerics.SpanFeatureBounds (atomOwner ⟨10740,by decide⟩) (atomSpan ⟨10740,by decide⟩) (atomLeft ⟨10740,by decide⟩) (atomRight ⟨10740,by decide⟩) := by
  have hs : atomSpan ⟨10740,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10740,by decide⟩ = (⟨487577123,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10740,by decide⟩ = (⟨5778831,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10740_0_0j0
  · exact n10740_0_0j1
  · exact n10740_0_0j2
  · exact n10740_0_0j3
  · exact n10740_0_0j4
  · exact n10740_0_0j5
  · exact n10740_0_0j6
  · exact n10740_0_0j7
  · exact n10740_0_0j8
  · exact n10740_0_0j9
  · exact n10740_0_0j10
private theorem n10741_0_0j0 : SpanFeatureComponent (atomOwner ⟨10741,by decide⟩) 137 (⟨5778831,8388608,by decide,by decide⟩ : ℚ) (⟨60950069,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10741_0_0v (by simp) n10741_0_0t0
private theorem n10741_0_0j1 : SpanFeatureComponent (atomOwner ⟨10741,by decide⟩) 137 (⟨5778831,8388608,by decide,by decide⟩ : ℚ) (⟨60950069,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10741_0_0v (by simp) n10741_0_0t1
private theorem n10741_0_0j2 : SpanFeatureComponent (atomOwner ⟨10741,by decide⟩) 137 (⟨5778831,8388608,by decide,by decide⟩ : ℚ) (⟨60950069,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10741_0_0v (by simp) n10741_0_0t2
private theorem n10741_0_0j3 : SpanFeatureComponent (atomOwner ⟨10741,by decide⟩) 137 (⟨5778831,8388608,by decide,by decide⟩ : ℚ) (⟨60950069,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10741_0_0v (by simp) n10741_0_0t3
private theorem n10741_0_0j5 : SpanFeatureComponent (atomOwner ⟨10741,by decide⟩) 137 (⟨5778831,8388608,by decide,by decide⟩ : ℚ) (⟨60950069,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10741_0_0v (by simp) n10741_0_0t5
private theorem n10741_0_0j6 : SpanFeatureComponent (atomOwner ⟨10741,by decide⟩) 137 (⟨5778831,8388608,by decide,by decide⟩ : ℚ) (⟨60950069,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10741_0_0v (fun _ => activeSpan137) n10741_0_0t6
private theorem n10741_0_0j7 : SpanFeatureComponent (atomOwner ⟨10741,by decide⟩) 137 (⟨5778831,8388608,by decide,by decide⟩ : ℚ) (⟨60950069,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10741_0_0v (by simp) n10741_0_0t7
private theorem n10741_0_0j8 : SpanFeatureComponent (atomOwner ⟨10741,by decide⟩) 137 (⟨5778831,8388608,by decide,by decide⟩ : ℚ) (⟨60950069,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10741_0_0v (by simp) n10741_0_0t8
private theorem n10741_0_0j9 : SpanFeatureComponent (atomOwner ⟨10741,by decide⟩) 137 (⟨5778831,8388608,by decide,by decide⟩ : ℚ) (⟨60950069,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10741_0_0v (by simp) n10741_0_0t9
private theorem n10741_0_0j4 : SpanFeatureComponent (atomOwner ⟨10741,by decide⟩) 137 (⟨5778831,8388608,by decide,by decide⟩ : ℚ) (⟨60950069,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10741_valid endpointValue10742_valid endpointPass10741_4
private theorem n10741_0_0j10 : SpanFeatureComponent (atomOwner ⟨10741,by decide⟩) 137 (⟨5778831,8388608,by decide,by decide⟩ : ℚ) (⟨60950069,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10741_valid endpointValue10742_valid endpointPass10741_10
theorem atomReplay10741 : Numerics.SpanFeatureBounds (atomOwner ⟨10741,by decide⟩) (atomSpan ⟨10741,by decide⟩) (atomLeft ⟨10741,by decide⟩) (atomRight ⟨10741,by decide⟩) := by
  have hs : atomSpan ⟨10741,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10741,by decide⟩ = (⟨5778831,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10741,by decide⟩ = (⟨60950069,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10741_0_0j0
  · exact n10741_0_0j1
  · exact n10741_0_0j2
  · exact n10741_0_0j3
  · exact n10741_0_0j4
  · exact n10741_0_0j5
  · exact n10741_0_0j6
  · exact n10741_0_0j7
  · exact n10741_0_0j8
  · exact n10741_0_0j9
  · exact n10741_0_0j10
private theorem n10742_0_0j0 : SpanFeatureComponent (atomOwner ⟨10742,by decide⟩) 137 (⟨60950069,88473600,by decide,by decide⟩ : ℚ) (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10742_0_0v (by simp) n10742_0_0t0
private theorem n10742_0_0j1 : SpanFeatureComponent (atomOwner ⟨10742,by decide⟩) 137 (⟨60950069,88473600,by decide,by decide⟩ : ℚ) (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10742_0_0v (by simp) n10742_0_0t1
private theorem n10742_0_0j2 : SpanFeatureComponent (atomOwner ⟨10742,by decide⟩) 137 (⟨60950069,88473600,by decide,by decide⟩ : ℚ) (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10742_0_0v (by simp) n10742_0_0t2
private theorem n10742_0_0j3 : SpanFeatureComponent (atomOwner ⟨10742,by decide⟩) 137 (⟨60950069,88473600,by decide,by decide⟩ : ℚ) (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10742_0_0v (by simp) n10742_0_0t3
private theorem n10742_0_0j5 : SpanFeatureComponent (atomOwner ⟨10742,by decide⟩) 137 (⟨60950069,88473600,by decide,by decide⟩ : ℚ) (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10742_0_0v (by simp) n10742_0_0t5
private theorem n10742_0_0j6 : SpanFeatureComponent (atomOwner ⟨10742,by decide⟩) 137 (⟨60950069,88473600,by decide,by decide⟩ : ℚ) (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10742_0_0v (fun _ => activeSpan137) n10742_0_0t6
private theorem n10742_0_0j7 : SpanFeatureComponent (atomOwner ⟨10742,by decide⟩) 137 (⟨60950069,88473600,by decide,by decide⟩ : ℚ) (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10742_0_0v (by simp) n10742_0_0t7
private theorem n10742_0_0j8 : SpanFeatureComponent (atomOwner ⟨10742,by decide⟩) 137 (⟨60950069,88473600,by decide,by decide⟩ : ℚ) (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10742_0_0v (by simp) n10742_0_0t8
private theorem n10742_0_0j9 : SpanFeatureComponent (atomOwner ⟨10742,by decide⟩) 137 (⟨60950069,88473600,by decide,by decide⟩ : ℚ) (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10742_0_0v (by simp) n10742_0_0t9
private theorem n10742_0_0j4 : SpanFeatureComponent (atomOwner ⟨10742,by decide⟩) 137 (⟨60950069,88473600,by decide,by decide⟩ : ℚ) (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10742_valid endpointValue10743_valid endpointPass10742_4
private theorem n10742_0_0j10 : SpanFeatureComponent (atomOwner ⟨10742,by decide⟩) 137 (⟨60950069,88473600,by decide,by decide⟩ : ℚ) (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10742_valid endpointValue10743_valid endpointPass10742_10
theorem atomReplay10742 : Numerics.SpanFeatureBounds (atomOwner ⟨10742,by decide⟩) (atomSpan ⟨10742,by decide⟩) (atomLeft ⟨10742,by decide⟩) (atomRight ⟨10742,by decide⟩) := by
  have hs : atomSpan ⟨10742,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10742,by decide⟩ = (⟨60950069,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10742,by decide⟩ = (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10742_0_0j0
  · exact n10742_0_0j1
  · exact n10742_0_0j2
  · exact n10742_0_0j3
  · exact n10742_0_0j4
  · exact n10742_0_0j5
  · exact n10742_0_0j6
  · exact n10742_0_0j7
  · exact n10742_0_0j8
  · exact n10742_0_0j9
  · exact n10742_0_0j10
private theorem n10743_0_0j0 : SpanFeatureComponent (atomOwner ⟨10743,by decide⟩) 137 (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) (⟨18060139,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10743_0_0v (by simp) n10743_0_0t0
private theorem n10743_0_0j1 : SpanFeatureComponent (atomOwner ⟨10743,by decide⟩) 137 (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) (⟨18060139,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10743_0_0v (by simp) n10743_0_0t1
private theorem n10743_0_0j2 : SpanFeatureComponent (atomOwner ⟨10743,by decide⟩) 137 (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) (⟨18060139,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10743_0_0v (by simp) n10743_0_0t2
private theorem n10743_0_0j3 : SpanFeatureComponent (atomOwner ⟨10743,by decide⟩) 137 (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) (⟨18060139,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10743_0_0v (by simp) n10743_0_0t3
private theorem n10743_0_0j5 : SpanFeatureComponent (atomOwner ⟨10743,by decide⟩) 137 (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) (⟨18060139,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10743_0_0v (by simp) n10743_0_0t5
private theorem n10743_0_0j6 : SpanFeatureComponent (atomOwner ⟨10743,by decide⟩) 137 (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) (⟨18060139,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10743_0_0v (fun _ => activeSpan137) n10743_0_0t6
private theorem n10743_0_0j7 : SpanFeatureComponent (atomOwner ⟨10743,by decide⟩) 137 (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) (⟨18060139,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10743_0_0v (by simp) n10743_0_0t7
private theorem n10743_0_0j8 : SpanFeatureComponent (atomOwner ⟨10743,by decide⟩) 137 (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) (⟨18060139,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10743_0_0v (by simp) n10743_0_0t8
private theorem n10743_0_0j9 : SpanFeatureComponent (atomOwner ⟨10743,by decide⟩) 137 (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) (⟨18060139,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10743_0_0v (by simp) n10743_0_0t9
private theorem n10743_0_0j4 : SpanFeatureComponent (atomOwner ⟨10743,by decide⟩) 137 (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) (⟨18060139,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10743_valid endpointValue10744_valid endpointPass10743_4
private theorem n10743_0_0j10 : SpanFeatureComponent (atomOwner ⟨10743,by decide⟩) 137 (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) (⟨18060139,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10743_valid endpointValue10744_valid endpointPass10743_10
theorem atomReplay10743 : Numerics.SpanFeatureBounds (atomOwner ⟨10743,by decide⟩) (atomSpan ⟨10743,by decide⟩) (atomLeft ⟨10743,by decide⟩) (atomRight ⟨10743,by decide⟩) := by
  have hs : atomSpan ⟨10743,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10743,by decide⟩ = (⟨3900897451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10743,by decide⟩ = (⟨18060139,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10743_0_0j0
  · exact n10743_0_0j1
  · exact n10743_0_0j2
  · exact n10743_0_0j3
  · exact n10743_0_0j4
  · exact n10743_0_0j5
  · exact n10743_0_0j6
  · exact n10743_0_0j7
  · exact n10743_0_0j8
  · exact n10743_0_0j9
  · exact n10743_0_0j10
private theorem n10744_0_0j0 : SpanFeatureComponent (atomOwner ⟨10744,by decide⟩) 137 (⟨18060139,26214400,by decide,by decide⟩ : ℚ) (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10744_0_0v (by simp) n10744_0_0t0
private theorem n10744_0_0j1 : SpanFeatureComponent (atomOwner ⟨10744,by decide⟩) 137 (⟨18060139,26214400,by decide,by decide⟩ : ℚ) (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10744_0_0v (by simp) n10744_0_0t1
private theorem n10744_0_0j2 : SpanFeatureComponent (atomOwner ⟨10744,by decide⟩) 137 (⟨18060139,26214400,by decide,by decide⟩ : ℚ) (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10744_0_0v (by simp) n10744_0_0t2
private theorem n10744_0_0j3 : SpanFeatureComponent (atomOwner ⟨10744,by decide⟩) 137 (⟨18060139,26214400,by decide,by decide⟩ : ℚ) (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10744_0_0v (by simp) n10744_0_0t3
private theorem n10744_0_0j5 : SpanFeatureComponent (atomOwner ⟨10744,by decide⟩) 137 (⟨18060139,26214400,by decide,by decide⟩ : ℚ) (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10744_0_0v (by simp) n10744_0_0t5
private theorem n10744_0_0j6 : SpanFeatureComponent (atomOwner ⟨10744,by decide⟩) 137 (⟨18060139,26214400,by decide,by decide⟩ : ℚ) (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10744_0_0v (fun _ => activeSpan137) n10744_0_0t6
private theorem n10744_0_0j7 : SpanFeatureComponent (atomOwner ⟨10744,by decide⟩) 137 (⟨18060139,26214400,by decide,by decide⟩ : ℚ) (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10744_0_0v (by simp) n10744_0_0t7
private theorem n10744_0_0j8 : SpanFeatureComponent (atomOwner ⟨10744,by decide⟩) 137 (⟨18060139,26214400,by decide,by decide⟩ : ℚ) (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10744_0_0v (by simp) n10744_0_0t8
private theorem n10744_0_0j9 : SpanFeatureComponent (atomOwner ⟨10744,by decide⟩) 137 (⟨18060139,26214400,by decide,by decide⟩ : ℚ) (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10744_0_0v (by simp) n10744_0_0t9
private theorem n10744_0_0j4 : SpanFeatureComponent (atomOwner ⟨10744,by decide⟩) 137 (⟨18060139,26214400,by decide,by decide⟩ : ℚ) (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10744_valid endpointValue10745_valid endpointPass10744_4
private theorem n10744_0_0j10 : SpanFeatureComponent (atomOwner ⟨10744,by decide⟩) 137 (⟨18060139,26214400,by decide,by decide⟩ : ℚ) (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10744_valid endpointValue10745_valid endpointPass10744_10
theorem atomReplay10744 : Numerics.SpanFeatureBounds (atomOwner ⟨10744,by decide⟩) (atomSpan ⟨10744,by decide⟩) (atomLeft ⟨10744,by decide⟩) (atomRight ⟨10744,by decide⟩) := by
  have hs : atomSpan ⟨10744,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10744,by decide⟩ = (⟨18060139,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10744,by decide⟩ = (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10744_0_0j0
  · exact n10744_0_0j1
  · exact n10744_0_0j2
  · exact n10744_0_0j3
  · exact n10744_0_0j4
  · exact n10744_0_0j5
  · exact n10744_0_0j6
  · exact n10744_0_0j7
  · exact n10744_0_0j8
  · exact n10744_0_0j9
  · exact n10744_0_0j10
private theorem n10745_0_0j0 : SpanFeatureComponent (atomOwner ⟨10745,by decide⟩) 137 (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) (⟨190487,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10745_0_0v (by simp) n10745_0_0t0
private theorem n10745_0_0j1 : SpanFeatureComponent (atomOwner ⟨10745,by decide⟩) 137 (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) (⟨190487,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10745_0_0v (by simp) n10745_0_0t1
private theorem n10745_0_0j2 : SpanFeatureComponent (atomOwner ⟨10745,by decide⟩) 137 (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) (⟨190487,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10745_0_0v (by simp) n10745_0_0t2
private theorem n10745_0_0j3 : SpanFeatureComponent (atomOwner ⟨10745,by decide⟩) 137 (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) (⟨190487,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10745_0_0v (by simp) n10745_0_0t3
private theorem n10745_0_0j5 : SpanFeatureComponent (atomOwner ⟨10745,by decide⟩) 137 (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) (⟨190487,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10745_0_0v (by simp) n10745_0_0t5
private theorem n10745_0_0j6 : SpanFeatureComponent (atomOwner ⟨10745,by decide⟩) 137 (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) (⟨190487,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10745_0_0v (fun _ => activeSpan137) n10745_0_0t6
private theorem n10745_0_0j7 : SpanFeatureComponent (atomOwner ⟨10745,by decide⟩) 137 (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) (⟨190487,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10745_0_0v (by simp) n10745_0_0t7
private theorem n10745_0_0j8 : SpanFeatureComponent (atomOwner ⟨10745,by decide⟩) 137 (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) (⟨190487,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10745_0_0v (by simp) n10745_0_0t8
private theorem n10745_0_0j9 : SpanFeatureComponent (atomOwner ⟨10745,by decide⟩) 137 (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) (⟨190487,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10745_0_0v (by simp) n10745_0_0t9
private theorem n10745_0_0j4 : SpanFeatureComponent (atomOwner ⟨10745,by decide⟩) 137 (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) (⟨190487,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10745_valid endpointValue10746_valid endpointPass10745_4
private theorem n10745_0_0j10 : SpanFeatureComponent (atomOwner ⟨10745,by decide⟩) 137 (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) (⟨190487,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10745_valid endpointValue10746_valid endpointPass10745_10
theorem atomReplay10745 : Numerics.SpanFeatureBounds (atomOwner ⟨10745,by decide⟩) (atomSpan ⟨10745,by decide⟩) (atomLeft ⟨10745,by decide⟩) (atomRight ⟨10745,by decide⟩) := by
  have hs : atomSpan ⟨10745,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10745,by decide⟩ = (⟨3901082129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10745,by decide⟩ = (⟨190487,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10745_0_0j0
  · exact n10745_0_0j1
  · exact n10745_0_0j2
  · exact n10745_0_0j3
  · exact n10745_0_0j4
  · exact n10745_0_0j5
  · exact n10745_0_0j6
  · exact n10745_0_0j7
  · exact n10745_0_0j8
  · exact n10745_0_0j9
  · exact n10745_0_0j10
private theorem n10746_0_0j0 : SpanFeatureComponent (atomOwner ⟨10746,by decide⟩) 137 (⟨190487,276480,by decide,by decide⟩ : ℚ) (⟨144491293,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10746_0_0v (by simp) n10746_0_0t0
private theorem n10746_0_0j1 : SpanFeatureComponent (atomOwner ⟨10746,by decide⟩) 137 (⟨190487,276480,by decide,by decide⟩ : ℚ) (⟨144491293,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10746_0_0v (by simp) n10746_0_0t1
private theorem n10746_0_0j2 : SpanFeatureComponent (atomOwner ⟨10746,by decide⟩) 137 (⟨190487,276480,by decide,by decide⟩ : ℚ) (⟨144491293,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10746_0_0v (by simp) n10746_0_0t2
private theorem n10746_0_0j3 : SpanFeatureComponent (atomOwner ⟨10746,by decide⟩) 137 (⟨190487,276480,by decide,by decide⟩ : ℚ) (⟨144491293,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10746_0_0v (by simp) n10746_0_0t3
private theorem n10746_0_0j5 : SpanFeatureComponent (atomOwner ⟨10746,by decide⟩) 137 (⟨190487,276480,by decide,by decide⟩ : ℚ) (⟨144491293,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10746_0_0v (by simp) n10746_0_0t5
private theorem n10746_0_0j6 : SpanFeatureComponent (atomOwner ⟨10746,by decide⟩) 137 (⟨190487,276480,by decide,by decide⟩ : ℚ) (⟨144491293,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10746_0_0v (fun _ => activeSpan137) n10746_0_0t6
private theorem n10746_0_0j7 : SpanFeatureComponent (atomOwner ⟨10746,by decide⟩) 137 (⟨190487,276480,by decide,by decide⟩ : ℚ) (⟨144491293,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10746_0_0v (by simp) n10746_0_0t7
private theorem n10746_0_0j8 : SpanFeatureComponent (atomOwner ⟨10746,by decide⟩) 137 (⟨190487,276480,by decide,by decide⟩ : ℚ) (⟨144491293,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10746_0_0v (by simp) n10746_0_0t8
private theorem n10746_0_0j9 : SpanFeatureComponent (atomOwner ⟨10746,by decide⟩) 137 (⟨190487,276480,by decide,by decide⟩ : ℚ) (⟨144491293,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10746_0_0v (by simp) n10746_0_0t9
private theorem n10746_0_0j4 : SpanFeatureComponent (atomOwner ⟨10746,by decide⟩) 137 (⟨190487,276480,by decide,by decide⟩ : ℚ) (⟨144491293,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10746_valid endpointValue10747_valid endpointPass10746_4
private theorem n10746_0_0j10 : SpanFeatureComponent (atomOwner ⟨10746,by decide⟩) 137 (⟨190487,276480,by decide,by decide⟩ : ℚ) (⟨144491293,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10746_valid endpointValue10747_valid endpointPass10746_10
theorem atomReplay10746 : Numerics.SpanFeatureBounds (atomOwner ⟨10746,by decide⟩) (atomSpan ⟨10746,by decide⟩) (atomLeft ⟨10746,by decide⟩) (atomRight ⟨10746,by decide⟩) := by
  have hs : atomSpan ⟨10746,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10746,by decide⟩ = (⟨190487,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10746,by decide⟩ = (⟨144491293,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10746_0_0j0
  · exact n10746_0_0j1
  · exact n10746_0_0j2
  · exact n10746_0_0j3
  · exact n10746_0_0j4
  · exact n10746_0_0j5
  · exact n10746_0_0j6
  · exact n10746_0_0j7
  · exact n10746_0_0j8
  · exact n10746_0_0j9
  · exact n10746_0_0j10
private theorem n10747_0_0j0 : SpanFeatureComponent (atomOwner ⟨10747,by decide⟩) 137 (⟨144491293,209715200,by decide,by decide⟩ : ℚ) (⟨487669447,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10747_0_0v (by simp) n10747_0_0t0
private theorem n10747_0_0j1 : SpanFeatureComponent (atomOwner ⟨10747,by decide⟩) 137 (⟨144491293,209715200,by decide,by decide⟩ : ℚ) (⟨487669447,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10747_0_0v (by simp) n10747_0_0t1
private theorem n10747_0_0j2 : SpanFeatureComponent (atomOwner ⟨10747,by decide⟩) 137 (⟨144491293,209715200,by decide,by decide⟩ : ℚ) (⟨487669447,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10747_0_0v (by simp) n10747_0_0t2
private theorem n10747_0_0j3 : SpanFeatureComponent (atomOwner ⟨10747,by decide⟩) 137 (⟨144491293,209715200,by decide,by decide⟩ : ℚ) (⟨487669447,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10747_0_0v (by simp) n10747_0_0t3
private theorem n10747_0_0j5 : SpanFeatureComponent (atomOwner ⟨10747,by decide⟩) 137 (⟨144491293,209715200,by decide,by decide⟩ : ℚ) (⟨487669447,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10747_0_0v (by simp) n10747_0_0t5
private theorem n10747_0_0j6 : SpanFeatureComponent (atomOwner ⟨10747,by decide⟩) 137 (⟨144491293,209715200,by decide,by decide⟩ : ℚ) (⟨487669447,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10747_0_0v (fun _ => activeSpan137) n10747_0_0t6
private theorem n10747_0_0j7 : SpanFeatureComponent (atomOwner ⟨10747,by decide⟩) 137 (⟨144491293,209715200,by decide,by decide⟩ : ℚ) (⟨487669447,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10747_0_0v (by simp) n10747_0_0t7
private theorem n10747_0_0j8 : SpanFeatureComponent (atomOwner ⟨10747,by decide⟩) 137 (⟨144491293,209715200,by decide,by decide⟩ : ℚ) (⟨487669447,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10747_0_0v (by simp) n10747_0_0t8
private theorem n10747_0_0j9 : SpanFeatureComponent (atomOwner ⟨10747,by decide⟩) 137 (⟨144491293,209715200,by decide,by decide⟩ : ℚ) (⟨487669447,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10747_0_0v (by simp) n10747_0_0t9
private theorem n10747_0_0j4 : SpanFeatureComponent (atomOwner ⟨10747,by decide⟩) 137 (⟨144491293,209715200,by decide,by decide⟩ : ℚ) (⟨487669447,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10747_valid endpointValue10748_valid endpointPass10747_4
private theorem n10747_0_0j10 : SpanFeatureComponent (atomOwner ⟨10747,by decide⟩) 137 (⟨144491293,209715200,by decide,by decide⟩ : ℚ) (⟨487669447,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10747_valid endpointValue10748_valid endpointPass10747_10
theorem atomReplay10747 : Numerics.SpanFeatureBounds (atomOwner ⟨10747,by decide⟩) (atomSpan ⟨10747,by decide⟩) (atomLeft ⟨10747,by decide⟩) (atomRight ⟨10747,by decide⟩) := by
  have hs : atomSpan ⟨10747,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10747,by decide⟩ = (⟨144491293,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10747,by decide⟩ = (⟨487669447,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10747_0_0j0
  · exact n10747_0_0j1
  · exact n10747_0_0j2
  · exact n10747_0_0j3
  · exact n10747_0_0j4
  · exact n10747_0_0j5
  · exact n10747_0_0j6
  · exact n10747_0_0j7
  · exact n10747_0_0j8
  · exact n10747_0_0j9
  · exact n10747_0_0j10
private theorem n10748_0_0j0 : SpanFeatureComponent (atomOwner ⟨10748,by decide⟩) 137 (⟨487669447,707788800,by decide,by decide⟩ : ℚ) (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10748_0_0v (by simp) n10748_0_0t0
private theorem n10748_0_0j1 : SpanFeatureComponent (atomOwner ⟨10748,by decide⟩) 137 (⟨487669447,707788800,by decide,by decide⟩ : ℚ) (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10748_0_0v (by simp) n10748_0_0t1
private theorem n10748_0_0j2 : SpanFeatureComponent (atomOwner ⟨10748,by decide⟩) 137 (⟨487669447,707788800,by decide,by decide⟩ : ℚ) (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10748_0_0v (by simp) n10748_0_0t2
private theorem n10748_0_0j3 : SpanFeatureComponent (atomOwner ⟨10748,by decide⟩) 137 (⟨487669447,707788800,by decide,by decide⟩ : ℚ) (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10748_0_0v (by simp) n10748_0_0t3
private theorem n10748_0_0j5 : SpanFeatureComponent (atomOwner ⟨10748,by decide⟩) 137 (⟨487669447,707788800,by decide,by decide⟩ : ℚ) (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10748_0_0v (by simp) n10748_0_0t5
private theorem n10748_0_0j6 : SpanFeatureComponent (atomOwner ⟨10748,by decide⟩) 137 (⟨487669447,707788800,by decide,by decide⟩ : ℚ) (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10748_0_0v (fun _ => activeSpan137) n10748_0_0t6
private theorem n10748_0_0j7 : SpanFeatureComponent (atomOwner ⟨10748,by decide⟩) 137 (⟨487669447,707788800,by decide,by decide⟩ : ℚ) (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10748_0_0v (by simp) n10748_0_0t7
private theorem n10748_0_0j8 : SpanFeatureComponent (atomOwner ⟨10748,by decide⟩) 137 (⟨487669447,707788800,by decide,by decide⟩ : ℚ) (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10748_0_0v (by simp) n10748_0_0t8
private theorem n10748_0_0j9 : SpanFeatureComponent (atomOwner ⟨10748,by decide⟩) 137 (⟨487669447,707788800,by decide,by decide⟩ : ℚ) (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10748_0_0v (by simp) n10748_0_0t9
private theorem n10748_0_0j4 : SpanFeatureComponent (atomOwner ⟨10748,by decide⟩) 137 (⟨487669447,707788800,by decide,by decide⟩ : ℚ) (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10748_valid endpointValue10749_valid endpointPass10748_4
private theorem n10748_0_0j10 : SpanFeatureComponent (atomOwner ⟨10748,by decide⟩) 137 (⟨487669447,707788800,by decide,by decide⟩ : ℚ) (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10748_valid endpointValue10749_valid endpointPass10748_10
theorem atomReplay10748 : Numerics.SpanFeatureBounds (atomOwner ⟨10748,by decide⟩) (atomSpan ⟨10748,by decide⟩) (atomLeft ⟨10748,by decide⟩) (atomRight ⟨10748,by decide⟩) := by
  have hs : atomSpan ⟨10748,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10748,by decide⟩ = (⟨487669447,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10748,by decide⟩ = (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10748_0_0j0
  · exact n10748_0_0j1
  · exact n10748_0_0j2
  · exact n10748_0_0j3
  · exact n10748_0_0j4
  · exact n10748_0_0j5
  · exact n10748_0_0j6
  · exact n10748_0_0j7
  · exact n10748_0_0j8
  · exact n10748_0_0j9
  · exact n10748_0_0j10
private theorem n10749_0_0j0 : SpanFeatureComponent (atomOwner ⟨10749,by decide⟩) 137 (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) (⟨2257833,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10749_0_0v (by simp) n10749_0_0t0
private theorem n10749_0_0j1 : SpanFeatureComponent (atomOwner ⟨10749,by decide⟩) 137 (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) (⟨2257833,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10749_0_0v (by simp) n10749_0_0t1
private theorem n10749_0_0j2 : SpanFeatureComponent (atomOwner ⟨10749,by decide⟩) 137 (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) (⟨2257833,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10749_0_0v (by simp) n10749_0_0t2
private theorem n10749_0_0j3 : SpanFeatureComponent (atomOwner ⟨10749,by decide⟩) 137 (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) (⟨2257833,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10749_0_0v (by simp) n10749_0_0t3
private theorem n10749_0_0j5 : SpanFeatureComponent (atomOwner ⟨10749,by decide⟩) 137 (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) (⟨2257833,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10749_0_0v (by simp) n10749_0_0t5
private theorem n10749_0_0j6 : SpanFeatureComponent (atomOwner ⟨10749,by decide⟩) 137 (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) (⟨2257833,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10749_0_0v (fun _ => activeSpan137) n10749_0_0t6
private theorem n10749_0_0j7 : SpanFeatureComponent (atomOwner ⟨10749,by decide⟩) 137 (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) (⟨2257833,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10749_0_0v (by simp) n10749_0_0t7
private theorem n10749_0_0j8 : SpanFeatureComponent (atomOwner ⟨10749,by decide⟩) 137 (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) (⟨2257833,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10749_0_0v (by simp) n10749_0_0t8
private theorem n10749_0_0j9 : SpanFeatureComponent (atomOwner ⟨10749,by decide⟩) 137 (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) (⟨2257833,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10749_0_0v (by simp) n10749_0_0t9
private theorem n10749_0_0j4 : SpanFeatureComponent (atomOwner ⟨10749,by decide⟩) 137 (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) (⟨2257833,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10749_valid endpointValue10750_valid endpointPass10749_4
private theorem n10749_0_0j10 : SpanFeatureComponent (atomOwner ⟨10749,by decide⟩) 137 (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) (⟨2257833,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10749_valid endpointValue10750_valid endpointPass10749_10
theorem atomReplay10749 : Numerics.SpanFeatureBounds (atomOwner ⟨10749,by decide⟩) (atomSpan ⟨10749,by decide⟩) (atomLeft ⟨10749,by decide⟩) (atomRight ⟨10749,by decide⟩) := by
  have hs : atomSpan ⟨10749,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10749,by decide⟩ = (⟨3901445749,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10749,by decide⟩ = (⟨2257833,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10749_0_0j0
  · exact n10749_0_0j1
  · exact n10749_0_0j2
  · exact n10749_0_0j3
  · exact n10749_0_0j4
  · exact n10749_0_0j5
  · exact n10749_0_0j6
  · exact n10749_0_0j7
  · exact n10749_0_0j8
  · exact n10749_0_0j9
  · exact n10749_0_0j10
private theorem n10750_0_0j0 : SpanFeatureComponent (atomOwner ⟨10750,by decide⟩) 137 (⟨2257833,3276800,by decide,by decide⟩ : ℚ) (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10750_0_0v (by simp) n10750_0_0t0
private theorem n10750_0_0j1 : SpanFeatureComponent (atomOwner ⟨10750,by decide⟩) 137 (⟨2257833,3276800,by decide,by decide⟩ : ℚ) (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10750_0_0v (by simp) n10750_0_0t1
private theorem n10750_0_0j2 : SpanFeatureComponent (atomOwner ⟨10750,by decide⟩) 137 (⟨2257833,3276800,by decide,by decide⟩ : ℚ) (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10750_0_0v (by simp) n10750_0_0t2
private theorem n10750_0_0j3 : SpanFeatureComponent (atomOwner ⟨10750,by decide⟩) 137 (⟨2257833,3276800,by decide,by decide⟩ : ℚ) (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10750_0_0v (by simp) n10750_0_0t3
private theorem n10750_0_0j5 : SpanFeatureComponent (atomOwner ⟨10750,by decide⟩) 137 (⟨2257833,3276800,by decide,by decide⟩ : ℚ) (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10750_0_0v (by simp) n10750_0_0t5
private theorem n10750_0_0j6 : SpanFeatureComponent (atomOwner ⟨10750,by decide⟩) 137 (⟨2257833,3276800,by decide,by decide⟩ : ℚ) (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10750_0_0v (fun _ => activeSpan137) n10750_0_0t6
private theorem n10750_0_0j7 : SpanFeatureComponent (atomOwner ⟨10750,by decide⟩) 137 (⟨2257833,3276800,by decide,by decide⟩ : ℚ) (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10750_0_0v (by simp) n10750_0_0t7
private theorem n10750_0_0j8 : SpanFeatureComponent (atomOwner ⟨10750,by decide⟩) 137 (⟨2257833,3276800,by decide,by decide⟩ : ℚ) (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10750_0_0v (by simp) n10750_0_0t8
private theorem n10750_0_0j9 : SpanFeatureComponent (atomOwner ⟨10750,by decide⟩) 137 (⟨2257833,3276800,by decide,by decide⟩ : ℚ) (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10750_0_0v (by simp) n10750_0_0t9
private theorem n10750_0_0j4 : SpanFeatureComponent (atomOwner ⟨10750,by decide⟩) 137 (⟨2257833,3276800,by decide,by decide⟩ : ℚ) (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10750_valid endpointValue10751_valid endpointPass10750_4
private theorem n10750_0_0j10 : SpanFeatureComponent (atomOwner ⟨10750,by decide⟩) 137 (⟨2257833,3276800,by decide,by decide⟩ : ℚ) (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10750_valid endpointValue10751_valid endpointPass10750_10
theorem atomReplay10750 : Numerics.SpanFeatureBounds (atomOwner ⟨10750,by decide⟩) (atomSpan ⟨10750,by decide⟩) (atomLeft ⟨10750,by decide⟩) (atomRight ⟨10750,by decide⟩) := by
  have hs : atomSpan ⟨10750,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10750,by decide⟩ = (⟨2257833,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10750,by decide⟩ = (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10750_0_0j0
  · exact n10750_0_0j1
  · exact n10750_0_0j2
  · exact n10750_0_0j3
  · exact n10750_0_0j4
  · exact n10750_0_0j5
  · exact n10750_0_0j6
  · exact n10750_0_0j7
  · exact n10750_0_0j8
  · exact n10750_0_0j9
  · exact n10750_0_0j10
private theorem n10751_0_0j0 : SpanFeatureComponent (atomOwner ⟨10751,by decide⟩) 137 (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) (⟨487714157,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10751_0_0v (by simp) n10751_0_0t0
private theorem n10751_0_0j1 : SpanFeatureComponent (atomOwner ⟨10751,by decide⟩) 137 (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) (⟨487714157,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10751_0_0v (by simp) n10751_0_0t1
private theorem n10751_0_0j2 : SpanFeatureComponent (atomOwner ⟨10751,by decide⟩) 137 (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) (⟨487714157,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10751_0_0v (by simp) n10751_0_0t2
private theorem n10751_0_0j3 : SpanFeatureComponent (atomOwner ⟨10751,by decide⟩) 137 (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) (⟨487714157,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10751_0_0v (by simp) n10751_0_0t3
private theorem n10751_0_0j5 : SpanFeatureComponent (atomOwner ⟨10751,by decide⟩) 137 (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) (⟨487714157,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10751_0_0v (by simp) n10751_0_0t5
private theorem n10751_0_0j6 : SpanFeatureComponent (atomOwner ⟨10751,by decide⟩) 137 (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) (⟨487714157,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10751_0_0v (fun _ => activeSpan137) n10751_0_0t6
private theorem n10751_0_0j7 : SpanFeatureComponent (atomOwner ⟨10751,by decide⟩) 137 (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) (⟨487714157,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10751_0_0v (by simp) n10751_0_0t7
private theorem n10751_0_0j8 : SpanFeatureComponent (atomOwner ⟨10751,by decide⟩) 137 (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) (⟨487714157,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10751_0_0v (by simp) n10751_0_0t8
private theorem n10751_0_0j9 : SpanFeatureComponent (atomOwner ⟨10751,by decide⟩) 137 (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) (⟨487714157,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10751_0_0v (by simp) n10751_0_0t9
private theorem n10751_0_0j4 : SpanFeatureComponent (atomOwner ⟨10751,by decide⟩) 137 (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) (⟨487714157,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10751_valid endpointValue10752_valid endpointPass10751_4
private theorem n10751_0_0j10 : SpanFeatureComponent (atomOwner ⟨10751,by decide⟩) 137 (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) (⟨487714157,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10751_valid endpointValue10752_valid endpointPass10751_10
theorem atomReplay10751 : Numerics.SpanFeatureBounds (atomOwner ⟨10751,by decide⟩) (atomSpan ⟨10751,by decide⟩) (atomLeft ⟨10751,by decide⟩) (atomRight ⟨10751,by decide⟩) := by
  have hs : atomSpan ⟨10751,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10751,by decide⟩ = (⟨780324919,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10751,by decide⟩ = (⟨487714157,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10751_0_0j0
  · exact n10751_0_0j1
  · exact n10751_0_0j2
  · exact n10751_0_0j3
  · exact n10751_0_0j4
  · exact n10751_0_0j5
  · exact n10751_0_0j6
  · exact n10751_0_0j7
  · exact n10751_0_0j8
  · exact n10751_0_0j9
  · exact n10751_0_0j10

theorem replayPart335 : CoversIndices AtomReplayed 10720 10752 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10720 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10720
  · intro h
    exact atomReplay10721
  · intro h
    exact atomReplay10722
  · intro h
    exact atomReplay10723
  · intro h
    exact atomReplay10724
  · intro h
    exact atomReplay10725
  · intro h
    exact atomReplay10726
  · intro h
    exact atomReplay10727
  · intro h
    exact atomReplay10728
  · intro h
    exact atomReplay10729
  · intro h
    exact atomReplay10730
  · intro h
    exact atomReplay10731
  · intro h
    exact atomReplay10732
  · intro h
    exact atomReplay10733
  · intro h
    exact atomReplay10734
  · intro h
    exact atomReplay10735
  · intro h
    exact atomReplay10736
  · intro h
    exact atomReplay10737
  · intro h
    exact atomReplay10738
  · intro h
    exact atomReplay10739
  · intro h
    exact atomReplay10740
  · intro h
    exact atomReplay10741
  · intro h
    exact atomReplay10742
  · intro h
    exact atomReplay10743
  · intro h
    exact atomReplay10744
  · intro h
    exact atomReplay10745
  · intro h
    exact atomReplay10746
  · intro h
    exact atomReplay10747
  · intro h
    exact atomReplay10748
  · intro h
    exact atomReplay10749
  · intro h
    exact atomReplay10750
  · intro h
    exact atomReplay10751
end Frankl.CertificateFeature
