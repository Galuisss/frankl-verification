import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part044
import Frankl.CertificateFeatureReplay.Part042
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1408_0_0j0 : SpanFeatureComponent (atomOwner ⟨1408,by decide⟩) 121 (⟨104869,172800,by decide,by decide⟩ : ℚ) (⟨53699671,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1408_0_0v (by simp) n1408_0_0t0
private theorem n1408_0_0j1 : SpanFeatureComponent (atomOwner ⟨1408,by decide⟩) 121 (⟨104869,172800,by decide,by decide⟩ : ℚ) (⟨53699671,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1408_0_0v (by simp) n1408_0_0t1
private theorem n1408_0_0j2 : SpanFeatureComponent (atomOwner ⟨1408,by decide⟩) 121 (⟨104869,172800,by decide,by decide⟩ : ℚ) (⟨53699671,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1408_0_0v (by simp) n1408_0_0t2
private theorem n1408_0_0j3 : SpanFeatureComponent (atomOwner ⟨1408,by decide⟩) 121 (⟨104869,172800,by decide,by decide⟩ : ℚ) (⟨53699671,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1408_0_0v (by simp) n1408_0_0t3
private theorem n1408_0_0j5 : SpanFeatureComponent (atomOwner ⟨1408,by decide⟩) 121 (⟨104869,172800,by decide,by decide⟩ : ℚ) (⟨53699671,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1408_0_0v (by simp) n1408_0_0t5
private theorem n1408_0_0j6 : SpanFeatureComponent (atomOwner ⟨1408,by decide⟩) 121 (⟨104869,172800,by decide,by decide⟩ : ℚ) (⟨53699671,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1408_0_0v (fun _ => activeSpan121) n1408_0_0t6
private theorem n1408_0_0j7 : SpanFeatureComponent (atomOwner ⟨1408,by decide⟩) 121 (⟨104869,172800,by decide,by decide⟩ : ℚ) (⟨53699671,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1408_0_0v (by simp) n1408_0_0t7
private theorem n1408_0_0j8 : SpanFeatureComponent (atomOwner ⟨1408,by decide⟩) 121 (⟨104869,172800,by decide,by decide⟩ : ℚ) (⟨53699671,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1408_0_0v (by simp) n1408_0_0t8
private theorem n1408_0_0j9 : SpanFeatureComponent (atomOwner ⟨1408,by decide⟩) 121 (⟨104869,172800,by decide,by decide⟩ : ℚ) (⟨53699671,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1408_0_0v (by simp) n1408_0_0t9
private theorem n1408_0_0j4 : SpanFeatureComponent (atomOwner ⟨1408,by decide⟩) 121 (⟨104869,172800,by decide,by decide⟩ : ℚ) (⟨53699671,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1408_valid endpointValue1409_valid endpointPass1408_4
private theorem n1408_0_0j10 : SpanFeatureComponent (atomOwner ⟨1408,by decide⟩) 121 (⟨104869,172800,by decide,by decide⟩ : ℚ) (⟨53699671,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1408_valid endpointValue1409_valid endpointPass1408_10
theorem atomReplay1408 : Numerics.SpanFeatureBounds (atomOwner ⟨1408,by decide⟩) (atomSpan ⟨1408,by decide⟩) (atomLeft ⟨1408,by decide⟩) (atomRight ⟨1408,by decide⟩) := by
  have hs : atomSpan ⟨1408,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1408,by decide⟩ = (⟨104869,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1408,by decide⟩ = (⟨53699671,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1408_0_0j0
  · exact n1408_0_0j1
  · exact n1408_0_0j2
  · exact n1408_0_0j3
  · exact n1408_0_0j4
  · exact n1408_0_0j5
  · exact n1408_0_0j6
  · exact n1408_0_0j7
  · exact n1408_0_0j8
  · exact n1408_0_0j9
  · exact n1408_0_0j10
private theorem n1409_0_0j0 : SpanFeatureComponent (atomOwner ⟨1409,by decide⟩) 121 (⟨53699671,88473600,by decide,by decide⟩ : ℚ) (⟨248641,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1409_0_0v (by simp) n1409_0_0t0
private theorem n1409_0_0j1 : SpanFeatureComponent (atomOwner ⟨1409,by decide⟩) 121 (⟨53699671,88473600,by decide,by decide⟩ : ℚ) (⟨248641,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1409_0_0v (by simp) n1409_0_0t1
private theorem n1409_0_0j2 : SpanFeatureComponent (atomOwner ⟨1409,by decide⟩) 121 (⟨53699671,88473600,by decide,by decide⟩ : ℚ) (⟨248641,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1409_0_0v (by simp) n1409_0_0t2
private theorem n1409_0_0j3 : SpanFeatureComponent (atomOwner ⟨1409,by decide⟩) 121 (⟨53699671,88473600,by decide,by decide⟩ : ℚ) (⟨248641,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1409_0_0v (by simp) n1409_0_0t3
private theorem n1409_0_0j5 : SpanFeatureComponent (atomOwner ⟨1409,by decide⟩) 121 (⟨53699671,88473600,by decide,by decide⟩ : ℚ) (⟨248641,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1409_0_0v (by simp) n1409_0_0t5
private theorem n1409_0_0j6 : SpanFeatureComponent (atomOwner ⟨1409,by decide⟩) 121 (⟨53699671,88473600,by decide,by decide⟩ : ℚ) (⟨248641,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1409_0_0v (fun _ => activeSpan121) n1409_0_0t6
private theorem n1409_0_0j7 : SpanFeatureComponent (atomOwner ⟨1409,by decide⟩) 121 (⟨53699671,88473600,by decide,by decide⟩ : ℚ) (⟨248641,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1409_0_0v (by simp) n1409_0_0t7
private theorem n1409_0_0j8 : SpanFeatureComponent (atomOwner ⟨1409,by decide⟩) 121 (⟨53699671,88473600,by decide,by decide⟩ : ℚ) (⟨248641,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1409_0_0v (by simp) n1409_0_0t8
private theorem n1409_0_0j9 : SpanFeatureComponent (atomOwner ⟨1409,by decide⟩) 121 (⟨53699671,88473600,by decide,by decide⟩ : ℚ) (⟨248641,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1409_0_0v (by simp) n1409_0_0t9
private theorem n1409_0_0j4 : SpanFeatureComponent (atomOwner ⟨1409,by decide⟩) 121 (⟨53699671,88473600,by decide,by decide⟩ : ℚ) (⟨248641,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1409_valid endpointValue1410_valid endpointPass1409_4
private theorem n1409_0_0j10 : SpanFeatureComponent (atomOwner ⟨1409,by decide⟩) 121 (⟨53699671,88473600,by decide,by decide⟩ : ℚ) (⟨248641,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1409_valid endpointValue1410_valid endpointPass1409_10
theorem atomReplay1409 : Numerics.SpanFeatureBounds (atomOwner ⟨1409,by decide⟩) (atomSpan ⟨1409,by decide⟩) (atomLeft ⟨1409,by decide⟩) (atomRight ⟨1409,by decide⟩) := by
  have hs : atomSpan ⟨1409,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1409,by decide⟩ = (⟨53699671,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1409,by decide⟩ = (⟨248641,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1409_0_0j0
  · exact n1409_0_0j1
  · exact n1409_0_0j2
  · exact n1409_0_0j3
  · exact n1409_0_0j4
  · exact n1409_0_0j5
  · exact n1409_0_0j6
  · exact n1409_0_0j7
  · exact n1409_0_0j8
  · exact n1409_0_0j9
  · exact n1409_0_0j10
private theorem n1410_0_0j0 : SpanFeatureComponent (atomOwner ⟨1410,by decide⟩) 121 (⟨248641,409600,by decide,by decide⟩ : ℚ) (⟨53713277,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1410_0_0v (by simp) n1410_0_0t0
private theorem n1410_0_0j1 : SpanFeatureComponent (atomOwner ⟨1410,by decide⟩) 121 (⟨248641,409600,by decide,by decide⟩ : ℚ) (⟨53713277,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1410_0_0v (by simp) n1410_0_0t1
private theorem n1410_0_0j2 : SpanFeatureComponent (atomOwner ⟨1410,by decide⟩) 121 (⟨248641,409600,by decide,by decide⟩ : ℚ) (⟨53713277,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1410_0_0v (by simp) n1410_0_0t2
private theorem n1410_0_0j3 : SpanFeatureComponent (atomOwner ⟨1410,by decide⟩) 121 (⟨248641,409600,by decide,by decide⟩ : ℚ) (⟨53713277,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1410_0_0v (by simp) n1410_0_0t3
private theorem n1410_0_0j5 : SpanFeatureComponent (atomOwner ⟨1410,by decide⟩) 121 (⟨248641,409600,by decide,by decide⟩ : ℚ) (⟨53713277,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1410_0_0v (by simp) n1410_0_0t5
private theorem n1410_0_0j6 : SpanFeatureComponent (atomOwner ⟨1410,by decide⟩) 121 (⟨248641,409600,by decide,by decide⟩ : ℚ) (⟨53713277,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1410_0_0v (fun _ => activeSpan121) n1410_0_0t6
private theorem n1410_0_0j7 : SpanFeatureComponent (atomOwner ⟨1410,by decide⟩) 121 (⟨248641,409600,by decide,by decide⟩ : ℚ) (⟨53713277,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1410_0_0v (by simp) n1410_0_0t7
private theorem n1410_0_0j8 : SpanFeatureComponent (atomOwner ⟨1410,by decide⟩) 121 (⟨248641,409600,by decide,by decide⟩ : ℚ) (⟨53713277,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1410_0_0v (by simp) n1410_0_0t8
private theorem n1410_0_0j9 : SpanFeatureComponent (atomOwner ⟨1410,by decide⟩) 121 (⟨248641,409600,by decide,by decide⟩ : ℚ) (⟨53713277,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1410_0_0v (by simp) n1410_0_0t9
private theorem n1410_0_0j4 : SpanFeatureComponent (atomOwner ⟨1410,by decide⟩) 121 (⟨248641,409600,by decide,by decide⟩ : ℚ) (⟨53713277,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1410_valid endpointValue1411_valid endpointPass1410_4
private theorem n1410_0_0j10 : SpanFeatureComponent (atomOwner ⟨1410,by decide⟩) 121 (⟨248641,409600,by decide,by decide⟩ : ℚ) (⟨53713277,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1410_valid endpointValue1411_valid endpointPass1410_10
theorem atomReplay1410 : Numerics.SpanFeatureBounds (atomOwner ⟨1410,by decide⟩) (atomSpan ⟨1410,by decide⟩) (atomLeft ⟨1410,by decide⟩) (atomRight ⟨1410,by decide⟩) := by
  have hs : atomSpan ⟨1410,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1410,by decide⟩ = (⟨248641,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1410,by decide⟩ = (⟨53713277,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1410_0_0j0
  · exact n1410_0_0j1
  · exact n1410_0_0j2
  · exact n1410_0_0j3
  · exact n1410_0_0j4
  · exact n1410_0_0j5
  · exact n1410_0_0j6
  · exact n1410_0_0j7
  · exact n1410_0_0j8
  · exact n1410_0_0j9
  · exact n1410_0_0j10
private theorem n1411_0_0j0 : SpanFeatureComponent (atomOwner ⟨1411,by decide⟩) 121 (⟨53713277,88473600,by decide,by decide⟩ : ℚ) (⟨839377,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1411_0_0v (by simp) n1411_0_0t0
private theorem n1411_0_0j1 : SpanFeatureComponent (atomOwner ⟨1411,by decide⟩) 121 (⟨53713277,88473600,by decide,by decide⟩ : ℚ) (⟨839377,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1411_0_0v (by simp) n1411_0_0t1
private theorem n1411_0_0j2 : SpanFeatureComponent (atomOwner ⟨1411,by decide⟩) 121 (⟨53713277,88473600,by decide,by decide⟩ : ℚ) (⟨839377,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1411_0_0v (by simp) n1411_0_0t2
private theorem n1411_0_0j3 : SpanFeatureComponent (atomOwner ⟨1411,by decide⟩) 121 (⟨53713277,88473600,by decide,by decide⟩ : ℚ) (⟨839377,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1411_0_0v (by simp) n1411_0_0t3
private theorem n1411_0_0j5 : SpanFeatureComponent (atomOwner ⟨1411,by decide⟩) 121 (⟨53713277,88473600,by decide,by decide⟩ : ℚ) (⟨839377,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1411_0_0v (by simp) n1411_0_0t5
private theorem n1411_0_0j6 : SpanFeatureComponent (atomOwner ⟨1411,by decide⟩) 121 (⟨53713277,88473600,by decide,by decide⟩ : ℚ) (⟨839377,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1411_0_0v (fun _ => activeSpan121) n1411_0_0t6
private theorem n1411_0_0j7 : SpanFeatureComponent (atomOwner ⟨1411,by decide⟩) 121 (⟨53713277,88473600,by decide,by decide⟩ : ℚ) (⟨839377,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1411_0_0v (by simp) n1411_0_0t7
private theorem n1411_0_0j8 : SpanFeatureComponent (atomOwner ⟨1411,by decide⟩) 121 (⟨53713277,88473600,by decide,by decide⟩ : ℚ) (⟨839377,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1411_0_0v (by simp) n1411_0_0t8
private theorem n1411_0_0j9 : SpanFeatureComponent (atomOwner ⟨1411,by decide⟩) 121 (⟨53713277,88473600,by decide,by decide⟩ : ℚ) (⟨839377,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1411_0_0v (by simp) n1411_0_0t9
private theorem n1411_0_0j4 : SpanFeatureComponent (atomOwner ⟨1411,by decide⟩) 121 (⟨53713277,88473600,by decide,by decide⟩ : ℚ) (⟨839377,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1411_valid endpointValue1412_valid endpointPass1411_4
private theorem n1411_0_0j10 : SpanFeatureComponent (atomOwner ⟨1411,by decide⟩) 121 (⟨53713277,88473600,by decide,by decide⟩ : ℚ) (⟨839377,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1411_valid endpointValue1412_valid endpointPass1411_10
theorem atomReplay1411 : Numerics.SpanFeatureBounds (atomOwner ⟨1411,by decide⟩) (atomSpan ⟨1411,by decide⟩) (atomLeft ⟨1411,by decide⟩) (atomRight ⟨1411,by decide⟩) := by
  have hs : atomSpan ⟨1411,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1411,by decide⟩ = (⟨53713277,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1411,by decide⟩ = (⟨839377,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1411_0_0j0
  · exact n1411_0_0j1
  · exact n1411_0_0j2
  · exact n1411_0_0j3
  · exact n1411_0_0j4
  · exact n1411_0_0j5
  · exact n1411_0_0j6
  · exact n1411_0_0j7
  · exact n1411_0_0j8
  · exact n1411_0_0j9
  · exact n1411_0_0j10
private theorem n1412_0_0j0 : SpanFeatureComponent (atomOwner ⟨1412,by decide⟩) 121 (⟨839377,1382400,by decide,by decide⟩ : ℚ) (⟨1989889,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1412_0_0v (by simp) n1412_0_0t0
private theorem n1412_0_0j1 : SpanFeatureComponent (atomOwner ⟨1412,by decide⟩) 121 (⟨839377,1382400,by decide,by decide⟩ : ℚ) (⟨1989889,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1412_0_0v (by simp) n1412_0_0t1
private theorem n1412_0_0j2 : SpanFeatureComponent (atomOwner ⟨1412,by decide⟩) 121 (⟨839377,1382400,by decide,by decide⟩ : ℚ) (⟨1989889,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1412_0_0v (by simp) n1412_0_0t2
private theorem n1412_0_0j3 : SpanFeatureComponent (atomOwner ⟨1412,by decide⟩) 121 (⟨839377,1382400,by decide,by decide⟩ : ℚ) (⟨1989889,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1412_0_0v (by simp) n1412_0_0t3
private theorem n1412_0_0j5 : SpanFeatureComponent (atomOwner ⟨1412,by decide⟩) 121 (⟨839377,1382400,by decide,by decide⟩ : ℚ) (⟨1989889,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1412_0_0v (by simp) n1412_0_0t5
private theorem n1412_0_0j6 : SpanFeatureComponent (atomOwner ⟨1412,by decide⟩) 121 (⟨839377,1382400,by decide,by decide⟩ : ℚ) (⟨1989889,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1412_0_0v (fun _ => activeSpan121) n1412_0_0t6
private theorem n1412_0_0j7 : SpanFeatureComponent (atomOwner ⟨1412,by decide⟩) 121 (⟨839377,1382400,by decide,by decide⟩ : ℚ) (⟨1989889,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1412_0_0v (by simp) n1412_0_0t7
private theorem n1412_0_0j8 : SpanFeatureComponent (atomOwner ⟨1412,by decide⟩) 121 (⟨839377,1382400,by decide,by decide⟩ : ℚ) (⟨1989889,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1412_0_0v (by simp) n1412_0_0t8
private theorem n1412_0_0j9 : SpanFeatureComponent (atomOwner ⟨1412,by decide⟩) 121 (⟨839377,1382400,by decide,by decide⟩ : ℚ) (⟨1989889,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1412_0_0v (by simp) n1412_0_0t9
private theorem n1412_0_0j4 : SpanFeatureComponent (atomOwner ⟨1412,by decide⟩) 121 (⟨839377,1382400,by decide,by decide⟩ : ℚ) (⟨1989889,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1412_valid endpointValue1413_valid endpointPass1412_4
private theorem n1412_0_0j10 : SpanFeatureComponent (atomOwner ⟨1412,by decide⟩) 121 (⟨839377,1382400,by decide,by decide⟩ : ℚ) (⟨1989889,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1412_valid endpointValue1413_valid endpointPass1412_10
theorem atomReplay1412 : Numerics.SpanFeatureBounds (atomOwner ⟨1412,by decide⟩) (atomSpan ⟨1412,by decide⟩) (atomLeft ⟨1412,by decide⟩) (atomRight ⟨1412,by decide⟩) := by
  have hs : atomSpan ⟨1412,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1412,by decide⟩ = (⟨839377,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1412,by decide⟩ = (⟨1989889,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1412_0_0j0
  · exact n1412_0_0j1
  · exact n1412_0_0j2
  · exact n1412_0_0j3
  · exact n1412_0_0j4
  · exact n1412_0_0j5
  · exact n1412_0_0j6
  · exact n1412_0_0j7
  · exact n1412_0_0j8
  · exact n1412_0_0j9
  · exact n1412_0_0j10
private theorem n1413_0_0j0 : SpanFeatureComponent (atomOwner ⟨1413,by decide⟩) 121 (⟨1989889,3276800,by decide,by decide⟩ : ℚ) (⟨6716737,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1413_0_0v (by simp) n1413_0_0t0
private theorem n1413_0_0j1 : SpanFeatureComponent (atomOwner ⟨1413,by decide⟩) 121 (⟨1989889,3276800,by decide,by decide⟩ : ℚ) (⟨6716737,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1413_0_0v (by simp) n1413_0_0t1
private theorem n1413_0_0j2 : SpanFeatureComponent (atomOwner ⟨1413,by decide⟩) 121 (⟨1989889,3276800,by decide,by decide⟩ : ℚ) (⟨6716737,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1413_0_0v (by simp) n1413_0_0t2
private theorem n1413_0_0j3 : SpanFeatureComponent (atomOwner ⟨1413,by decide⟩) 121 (⟨1989889,3276800,by decide,by decide⟩ : ℚ) (⟨6716737,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1413_0_0v (by simp) n1413_0_0t3
private theorem n1413_0_0j5 : SpanFeatureComponent (atomOwner ⟨1413,by decide⟩) 121 (⟨1989889,3276800,by decide,by decide⟩ : ℚ) (⟨6716737,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1413_0_0v (by simp) n1413_0_0t5
private theorem n1413_0_0j6 : SpanFeatureComponent (atomOwner ⟨1413,by decide⟩) 121 (⟨1989889,3276800,by decide,by decide⟩ : ℚ) (⟨6716737,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1413_0_0v (fun _ => activeSpan121) n1413_0_0t6
private theorem n1413_0_0j7 : SpanFeatureComponent (atomOwner ⟨1413,by decide⟩) 121 (⟨1989889,3276800,by decide,by decide⟩ : ℚ) (⟨6716737,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1413_0_0v (by simp) n1413_0_0t7
private theorem n1413_0_0j8 : SpanFeatureComponent (atomOwner ⟨1413,by decide⟩) 121 (⟨1989889,3276800,by decide,by decide⟩ : ℚ) (⟨6716737,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1413_0_0v (by simp) n1413_0_0t8
private theorem n1413_0_0j9 : SpanFeatureComponent (atomOwner ⟨1413,by decide⟩) 121 (⟨1989889,3276800,by decide,by decide⟩ : ℚ) (⟨6716737,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1413_0_0v (by simp) n1413_0_0t9
private theorem n1413_0_0j4 : SpanFeatureComponent (atomOwner ⟨1413,by decide⟩) 121 (⟨1989889,3276800,by decide,by decide⟩ : ℚ) (⟨6716737,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1413_valid endpointValue1414_valid endpointPass1413_4
private theorem n1413_0_0j10 : SpanFeatureComponent (atomOwner ⟨1413,by decide⟩) 121 (⟨1989889,3276800,by decide,by decide⟩ : ℚ) (⟨6716737,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1413_valid endpointValue1414_valid endpointPass1413_10
theorem atomReplay1413 : Numerics.SpanFeatureBounds (atomOwner ⟨1413,by decide⟩) (atomSpan ⟨1413,by decide⟩) (atomLeft ⟨1413,by decide⟩) (atomRight ⟨1413,by decide⟩) := by
  have hs : atomSpan ⟨1413,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1413,by decide⟩ = (⟨1989889,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1413,by decide⟩ = (⟨6716737,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1413_0_0j0
  · exact n1413_0_0j1
  · exact n1413_0_0j2
  · exact n1413_0_0j3
  · exact n1413_0_0j4
  · exact n1413_0_0j5
  · exact n1413_0_0j6
  · exact n1413_0_0j7
  · exact n1413_0_0j8
  · exact n1413_0_0j9
  · exact n1413_0_0j10
private theorem n1414_0_0j0 : SpanFeatureComponent (atomOwner ⟨1414,by decide⟩) 121 (⟨6716737,11059200,by decide,by decide⟩ : ℚ) (⟨53740801,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1414_0_0v (by simp) n1414_0_0t0
private theorem n1414_0_0j1 : SpanFeatureComponent (atomOwner ⟨1414,by decide⟩) 121 (⟨6716737,11059200,by decide,by decide⟩ : ℚ) (⟨53740801,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1414_0_0v (by simp) n1414_0_0t1
private theorem n1414_0_0j2 : SpanFeatureComponent (atomOwner ⟨1414,by decide⟩) 121 (⟨6716737,11059200,by decide,by decide⟩ : ℚ) (⟨53740801,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1414_0_0v (by simp) n1414_0_0t2
private theorem n1414_0_0j3 : SpanFeatureComponent (atomOwner ⟨1414,by decide⟩) 121 (⟨6716737,11059200,by decide,by decide⟩ : ℚ) (⟨53740801,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1414_0_0v (by simp) n1414_0_0t3
private theorem n1414_0_0j5 : SpanFeatureComponent (atomOwner ⟨1414,by decide⟩) 121 (⟨6716737,11059200,by decide,by decide⟩ : ℚ) (⟨53740801,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1414_0_0v (by simp) n1414_0_0t5
private theorem n1414_0_0j6 : SpanFeatureComponent (atomOwner ⟨1414,by decide⟩) 121 (⟨6716737,11059200,by decide,by decide⟩ : ℚ) (⟨53740801,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1414_0_0v (fun _ => activeSpan121) n1414_0_0t6
private theorem n1414_0_0j7 : SpanFeatureComponent (atomOwner ⟨1414,by decide⟩) 121 (⟨6716737,11059200,by decide,by decide⟩ : ℚ) (⟨53740801,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1414_0_0v (by simp) n1414_0_0t7
private theorem n1414_0_0j8 : SpanFeatureComponent (atomOwner ⟨1414,by decide⟩) 121 (⟨6716737,11059200,by decide,by decide⟩ : ℚ) (⟨53740801,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1414_0_0v (by simp) n1414_0_0t8
private theorem n1414_0_0j9 : SpanFeatureComponent (atomOwner ⟨1414,by decide⟩) 121 (⟨6716737,11059200,by decide,by decide⟩ : ℚ) (⟨53740801,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1414_0_0v (by simp) n1414_0_0t9
private theorem n1414_0_0j4 : SpanFeatureComponent (atomOwner ⟨1414,by decide⟩) 121 (⟨6716737,11059200,by decide,by decide⟩ : ℚ) (⟨53740801,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1414_valid endpointValue1415_valid endpointPass1414_4
private theorem n1414_0_0j10 : SpanFeatureComponent (atomOwner ⟨1414,by decide⟩) 121 (⟨6716737,11059200,by decide,by decide⟩ : ℚ) (⟨53740801,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1414_valid endpointValue1415_valid endpointPass1414_10
theorem atomReplay1414 : Numerics.SpanFeatureBounds (atomOwner ⟨1414,by decide⟩) (atomSpan ⟨1414,by decide⟩) (atomLeft ⟨1414,by decide⟩) (atomRight ⟨1414,by decide⟩) := by
  have hs : atomSpan ⟨1414,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1414,by decide⟩ = (⟨6716737,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1414,by decide⟩ = (⟨53740801,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1414_0_0j0
  · exact n1414_0_0j1
  · exact n1414_0_0j2
  · exact n1414_0_0j3
  · exact n1414_0_0j4
  · exact n1414_0_0j5
  · exact n1414_0_0j6
  · exact n1414_0_0j7
  · exact n1414_0_0j8
  · exact n1414_0_0j9
  · exact n1414_0_0j10
private theorem n1415_0_0j0 : SpanFeatureComponent (atomOwner ⟨1415,by decide⟩) 121 (⟨53740801,88473600,by decide,by decide⟩ : ℚ) (⟨243,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1415_0_0v (by simp) n1415_0_0t0
private theorem n1415_0_0j1 : SpanFeatureComponent (atomOwner ⟨1415,by decide⟩) 121 (⟨53740801,88473600,by decide,by decide⟩ : ℚ) (⟨243,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1415_0_0v (by simp) n1415_0_0t1
private theorem n1415_0_0j2 : SpanFeatureComponent (atomOwner ⟨1415,by decide⟩) 121 (⟨53740801,88473600,by decide,by decide⟩ : ℚ) (⟨243,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1415_0_0v (by simp) n1415_0_0t2
private theorem n1415_0_0j3 : SpanFeatureComponent (atomOwner ⟨1415,by decide⟩) 121 (⟨53740801,88473600,by decide,by decide⟩ : ℚ) (⟨243,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1415_0_0v (by simp) n1415_0_0t3
private theorem n1415_0_0j5 : SpanFeatureComponent (atomOwner ⟨1415,by decide⟩) 121 (⟨53740801,88473600,by decide,by decide⟩ : ℚ) (⟨243,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1415_0_0v (by simp) n1415_0_0t5
private theorem n1415_0_0j6 : SpanFeatureComponent (atomOwner ⟨1415,by decide⟩) 121 (⟨53740801,88473600,by decide,by decide⟩ : ℚ) (⟨243,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1415_0_0v (fun _ => activeSpan121) n1415_0_0t6
private theorem n1415_0_0j7 : SpanFeatureComponent (atomOwner ⟨1415,by decide⟩) 121 (⟨53740801,88473600,by decide,by decide⟩ : ℚ) (⟨243,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1415_0_0v (by simp) n1415_0_0t7
private theorem n1415_0_0j8 : SpanFeatureComponent (atomOwner ⟨1415,by decide⟩) 121 (⟨53740801,88473600,by decide,by decide⟩ : ℚ) (⟨243,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1415_0_0v (by simp) n1415_0_0t8
private theorem n1415_0_0j9 : SpanFeatureComponent (atomOwner ⟨1415,by decide⟩) 121 (⟨53740801,88473600,by decide,by decide⟩ : ℚ) (⟨243,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1415_0_0v (by simp) n1415_0_0t9
private theorem n1415_0_0j4 : SpanFeatureComponent (atomOwner ⟨1415,by decide⟩) 121 (⟨53740801,88473600,by decide,by decide⟩ : ℚ) (⟨243,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1415_valid endpointValue1416_valid endpointPass1415_4
private theorem n1415_0_0j10 : SpanFeatureComponent (atomOwner ⟨1415,by decide⟩) 121 (⟨53740801,88473600,by decide,by decide⟩ : ℚ) (⟨243,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1415_valid endpointValue1416_valid endpointPass1415_10
theorem atomReplay1415 : Numerics.SpanFeatureBounds (atomOwner ⟨1415,by decide⟩) (atomSpan ⟨1415,by decide⟩) (atomLeft ⟨1415,by decide⟩) (atomRight ⟨1415,by decide⟩) := by
  have hs : atomSpan ⟨1415,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1415,by decide⟩ = (⟨53740801,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1415,by decide⟩ = (⟨243,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1415_0_0j0
  · exact n1415_0_0j1
  · exact n1415_0_0j2
  · exact n1415_0_0j3
  · exact n1415_0_0j4
  · exact n1415_0_0j5
  · exact n1415_0_0j6
  · exact n1415_0_0j7
  · exact n1415_0_0j8
  · exact n1415_0_0j9
  · exact n1415_0_0j10
private theorem n1416_0_0j0 : SpanFeatureComponent (atomOwner ⟨1416,by decide⟩) 121 (⟨243,400,by decide,by decide⟩ : ℚ) (⟨53754623,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1416_0_0v (by simp) n1416_0_0t0
private theorem n1416_0_0j1 : SpanFeatureComponent (atomOwner ⟨1416,by decide⟩) 121 (⟨243,400,by decide,by decide⟩ : ℚ) (⟨53754623,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1416_0_0v (by simp) n1416_0_0t1
private theorem n1416_0_0j2 : SpanFeatureComponent (atomOwner ⟨1416,by decide⟩) 121 (⟨243,400,by decide,by decide⟩ : ℚ) (⟨53754623,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1416_0_0v (by simp) n1416_0_0t2
private theorem n1416_0_0j3 : SpanFeatureComponent (atomOwner ⟨1416,by decide⟩) 121 (⟨243,400,by decide,by decide⟩ : ℚ) (⟨53754623,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1416_0_0v (by simp) n1416_0_0t3
private theorem n1416_0_0j5 : SpanFeatureComponent (atomOwner ⟨1416,by decide⟩) 121 (⟨243,400,by decide,by decide⟩ : ℚ) (⟨53754623,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1416_0_0v (by simp) n1416_0_0t5
private theorem n1416_0_0j6 : SpanFeatureComponent (atomOwner ⟨1416,by decide⟩) 121 (⟨243,400,by decide,by decide⟩ : ℚ) (⟨53754623,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1416_0_0v (fun _ => activeSpan121) n1416_0_0t6
private theorem n1416_0_0j7 : SpanFeatureComponent (atomOwner ⟨1416,by decide⟩) 121 (⟨243,400,by decide,by decide⟩ : ℚ) (⟨53754623,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1416_0_0v (by simp) n1416_0_0t7
private theorem n1416_0_0j8 : SpanFeatureComponent (atomOwner ⟨1416,by decide⟩) 121 (⟨243,400,by decide,by decide⟩ : ℚ) (⟨53754623,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1416_0_0v (by simp) n1416_0_0t8
private theorem n1416_0_0j9 : SpanFeatureComponent (atomOwner ⟨1416,by decide⟩) 121 (⟨243,400,by decide,by decide⟩ : ℚ) (⟨53754623,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1416_0_0v (by simp) n1416_0_0t9
private theorem n1416_0_0j4 : SpanFeatureComponent (atomOwner ⟨1416,by decide⟩) 121 (⟨243,400,by decide,by decide⟩ : ℚ) (⟨53754623,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1416_valid endpointValue1417_valid endpointPass1416_4
private theorem n1416_0_0j10 : SpanFeatureComponent (atomOwner ⟨1416,by decide⟩) 121 (⟨243,400,by decide,by decide⟩ : ℚ) (⟨53754623,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1416_valid endpointValue1417_valid endpointPass1416_10
theorem atomReplay1416 : Numerics.SpanFeatureBounds (atomOwner ⟨1416,by decide⟩) (atomSpan ⟨1416,by decide⟩) (atomLeft ⟨1416,by decide⟩) (atomRight ⟨1416,by decide⟩) := by
  have hs : atomSpan ⟨1416,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1416,by decide⟩ = (⟨243,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1416,by decide⟩ = (⟨53754623,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1416_0_0j0
  · exact n1416_0_0j1
  · exact n1416_0_0j2
  · exact n1416_0_0j3
  · exact n1416_0_0j4
  · exact n1416_0_0j5
  · exact n1416_0_0j6
  · exact n1416_0_0j7
  · exact n1416_0_0j8
  · exact n1416_0_0j9
  · exact n1416_0_0j10
private theorem n1417_0_0j0 : SpanFeatureComponent (atomOwner ⟨1417,by decide⟩) 121 (⟨53754623,88473600,by decide,by decide⟩ : ℚ) (⟨6720191,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1417_0_0v (by simp) n1417_0_0t0
private theorem n1417_0_0j1 : SpanFeatureComponent (atomOwner ⟨1417,by decide⟩) 121 (⟨53754623,88473600,by decide,by decide⟩ : ℚ) (⟨6720191,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1417_0_0v (by simp) n1417_0_0t1
private theorem n1417_0_0j2 : SpanFeatureComponent (atomOwner ⟨1417,by decide⟩) 121 (⟨53754623,88473600,by decide,by decide⟩ : ℚ) (⟨6720191,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1417_0_0v (by simp) n1417_0_0t2
private theorem n1417_0_0j3 : SpanFeatureComponent (atomOwner ⟨1417,by decide⟩) 121 (⟨53754623,88473600,by decide,by decide⟩ : ℚ) (⟨6720191,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1417_0_0v (by simp) n1417_0_0t3
private theorem n1417_0_0j5 : SpanFeatureComponent (atomOwner ⟨1417,by decide⟩) 121 (⟨53754623,88473600,by decide,by decide⟩ : ℚ) (⟨6720191,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1417_0_0v (by simp) n1417_0_0t5
private theorem n1417_0_0j6 : SpanFeatureComponent (atomOwner ⟨1417,by decide⟩) 121 (⟨53754623,88473600,by decide,by decide⟩ : ℚ) (⟨6720191,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1417_0_0v (fun _ => activeSpan121) n1417_0_0t6
private theorem n1417_0_0j7 : SpanFeatureComponent (atomOwner ⟨1417,by decide⟩) 121 (⟨53754623,88473600,by decide,by decide⟩ : ℚ) (⟨6720191,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1417_0_0v (by simp) n1417_0_0t7
private theorem n1417_0_0j8 : SpanFeatureComponent (atomOwner ⟨1417,by decide⟩) 121 (⟨53754623,88473600,by decide,by decide⟩ : ℚ) (⟨6720191,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1417_0_0v (by simp) n1417_0_0t8
private theorem n1417_0_0j9 : SpanFeatureComponent (atomOwner ⟨1417,by decide⟩) 121 (⟨53754623,88473600,by decide,by decide⟩ : ℚ) (⟨6720191,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1417_0_0v (by simp) n1417_0_0t9
private theorem n1417_0_0j4 : SpanFeatureComponent (atomOwner ⟨1417,by decide⟩) 121 (⟨53754623,88473600,by decide,by decide⟩ : ℚ) (⟨6720191,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1417_valid endpointValue1418_valid endpointPass1417_4
private theorem n1417_0_0j10 : SpanFeatureComponent (atomOwner ⟨1417,by decide⟩) 121 (⟨53754623,88473600,by decide,by decide⟩ : ℚ) (⟨6720191,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1417_valid endpointValue1418_valid endpointPass1417_10
theorem atomReplay1417 : Numerics.SpanFeatureBounds (atomOwner ⟨1417,by decide⟩) (atomSpan ⟨1417,by decide⟩) (atomLeft ⟨1417,by decide⟩) (atomRight ⟨1417,by decide⟩) := by
  have hs : atomSpan ⟨1417,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1417,by decide⟩ = (⟨53754623,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1417,by decide⟩ = (⟨6720191,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1417_0_0j0
  · exact n1417_0_0j1
  · exact n1417_0_0j2
  · exact n1417_0_0j3
  · exact n1417_0_0j4
  · exact n1417_0_0j5
  · exact n1417_0_0j6
  · exact n1417_0_0j7
  · exact n1417_0_0j8
  · exact n1417_0_0j9
  · exact n1417_0_0j10
private theorem n1418_0_0j0 : SpanFeatureComponent (atomOwner ⟨1418,by decide⟩) 121 (⟨6720191,11059200,by decide,by decide⟩ : ℚ) (⟨1991423,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1418_0_0v (by simp) n1418_0_0t0
private theorem n1418_0_0j1 : SpanFeatureComponent (atomOwner ⟨1418,by decide⟩) 121 (⟨6720191,11059200,by decide,by decide⟩ : ℚ) (⟨1991423,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1418_0_0v (by simp) n1418_0_0t1
private theorem n1418_0_0j2 : SpanFeatureComponent (atomOwner ⟨1418,by decide⟩) 121 (⟨6720191,11059200,by decide,by decide⟩ : ℚ) (⟨1991423,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1418_0_0v (by simp) n1418_0_0t2
private theorem n1418_0_0j3 : SpanFeatureComponent (atomOwner ⟨1418,by decide⟩) 121 (⟨6720191,11059200,by decide,by decide⟩ : ℚ) (⟨1991423,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1418_0_0v (by simp) n1418_0_0t3
private theorem n1418_0_0j5 : SpanFeatureComponent (atomOwner ⟨1418,by decide⟩) 121 (⟨6720191,11059200,by decide,by decide⟩ : ℚ) (⟨1991423,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1418_0_0v (by simp) n1418_0_0t5
private theorem n1418_0_0j6 : SpanFeatureComponent (atomOwner ⟨1418,by decide⟩) 121 (⟨6720191,11059200,by decide,by decide⟩ : ℚ) (⟨1991423,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1418_0_0v (fun _ => activeSpan121) n1418_0_0t6
private theorem n1418_0_0j7 : SpanFeatureComponent (atomOwner ⟨1418,by decide⟩) 121 (⟨6720191,11059200,by decide,by decide⟩ : ℚ) (⟨1991423,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1418_0_0v (by simp) n1418_0_0t7
private theorem n1418_0_0j8 : SpanFeatureComponent (atomOwner ⟨1418,by decide⟩) 121 (⟨6720191,11059200,by decide,by decide⟩ : ℚ) (⟨1991423,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1418_0_0v (by simp) n1418_0_0t8
private theorem n1418_0_0j9 : SpanFeatureComponent (atomOwner ⟨1418,by decide⟩) 121 (⟨6720191,11059200,by decide,by decide⟩ : ℚ) (⟨1991423,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1418_0_0v (by simp) n1418_0_0t9
private theorem n1418_0_0j4 : SpanFeatureComponent (atomOwner ⟨1418,by decide⟩) 121 (⟨6720191,11059200,by decide,by decide⟩ : ℚ) (⟨1991423,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1418_valid endpointValue1419_valid endpointPass1418_4
private theorem n1418_0_0j10 : SpanFeatureComponent (atomOwner ⟨1418,by decide⟩) 121 (⟨6720191,11059200,by decide,by decide⟩ : ℚ) (⟨1991423,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1418_valid endpointValue1419_valid endpointPass1418_10
theorem atomReplay1418 : Numerics.SpanFeatureBounds (atomOwner ⟨1418,by decide⟩) (atomSpan ⟨1418,by decide⟩) (atomLeft ⟨1418,by decide⟩) (atomRight ⟨1418,by decide⟩) := by
  have hs : atomSpan ⟨1418,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1418,by decide⟩ = (⟨6720191,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1418,by decide⟩ = (⟨1991423,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1418_0_0j0
  · exact n1418_0_0j1
  · exact n1418_0_0j2
  · exact n1418_0_0j3
  · exact n1418_0_0j4
  · exact n1418_0_0j5
  · exact n1418_0_0j6
  · exact n1418_0_0j7
  · exact n1418_0_0j8
  · exact n1418_0_0j9
  · exact n1418_0_0j10
private theorem n1419_0_0j0 : SpanFeatureComponent (atomOwner ⟨1419,by decide⟩) 121 (⟨1991423,3276800,by decide,by decide⟩ : ℚ) (⟨840239,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1419_0_0v (by simp) n1419_0_0t0
private theorem n1419_0_0j1 : SpanFeatureComponent (atomOwner ⟨1419,by decide⟩) 121 (⟨1991423,3276800,by decide,by decide⟩ : ℚ) (⟨840239,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1419_0_0v (by simp) n1419_0_0t1
private theorem n1419_0_0j2 : SpanFeatureComponent (atomOwner ⟨1419,by decide⟩) 121 (⟨1991423,3276800,by decide,by decide⟩ : ℚ) (⟨840239,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1419_0_0v (by simp) n1419_0_0t2
private theorem n1419_0_0j3 : SpanFeatureComponent (atomOwner ⟨1419,by decide⟩) 121 (⟨1991423,3276800,by decide,by decide⟩ : ℚ) (⟨840239,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1419_0_0v (by simp) n1419_0_0t3
private theorem n1419_0_0j5 : SpanFeatureComponent (atomOwner ⟨1419,by decide⟩) 121 (⟨1991423,3276800,by decide,by decide⟩ : ℚ) (⟨840239,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1419_0_0v (by simp) n1419_0_0t5
private theorem n1419_0_0j6 : SpanFeatureComponent (atomOwner ⟨1419,by decide⟩) 121 (⟨1991423,3276800,by decide,by decide⟩ : ℚ) (⟨840239,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1419_0_0v (fun _ => activeSpan121) n1419_0_0t6
private theorem n1419_0_0j7 : SpanFeatureComponent (atomOwner ⟨1419,by decide⟩) 121 (⟨1991423,3276800,by decide,by decide⟩ : ℚ) (⟨840239,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1419_0_0v (by simp) n1419_0_0t7
private theorem n1419_0_0j8 : SpanFeatureComponent (atomOwner ⟨1419,by decide⟩) 121 (⟨1991423,3276800,by decide,by decide⟩ : ℚ) (⟨840239,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1419_0_0v (by simp) n1419_0_0t8
private theorem n1419_0_0j9 : SpanFeatureComponent (atomOwner ⟨1419,by decide⟩) 121 (⟨1991423,3276800,by decide,by decide⟩ : ℚ) (⟨840239,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1419_0_0v (by simp) n1419_0_0t9
private theorem n1419_0_0j4 : SpanFeatureComponent (atomOwner ⟨1419,by decide⟩) 121 (⟨1991423,3276800,by decide,by decide⟩ : ℚ) (⟨840239,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1419_valid endpointValue1420_valid endpointPass1419_4
private theorem n1419_0_0j10 : SpanFeatureComponent (atomOwner ⟨1419,by decide⟩) 121 (⟨1991423,3276800,by decide,by decide⟩ : ℚ) (⟨840239,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1419_valid endpointValue1420_valid endpointPass1419_10
theorem atomReplay1419 : Numerics.SpanFeatureBounds (atomOwner ⟨1419,by decide⟩) (atomSpan ⟨1419,by decide⟩) (atomLeft ⟨1419,by decide⟩) (atomRight ⟨1419,by decide⟩) := by
  have hs : atomSpan ⟨1419,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1419,by decide⟩ = (⟨1991423,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1419,by decide⟩ = (⟨840239,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1419_0_0j0
  · exact n1419_0_0j1
  · exact n1419_0_0j2
  · exact n1419_0_0j3
  · exact n1419_0_0j4
  · exact n1419_0_0j5
  · exact n1419_0_0j6
  · exact n1419_0_0j7
  · exact n1419_0_0j8
  · exact n1419_0_0j9
  · exact n1419_0_0j10
private theorem n1420_0_0j0 : SpanFeatureComponent (atomOwner ⟨1420,by decide⟩) 121 (⟨840239,1382400,by decide,by decide⟩ : ℚ) (⟨53782147,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1420_0_0v (by simp) n1420_0_0t0
private theorem n1420_0_0j1 : SpanFeatureComponent (atomOwner ⟨1420,by decide⟩) 121 (⟨840239,1382400,by decide,by decide⟩ : ℚ) (⟨53782147,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1420_0_0v (by simp) n1420_0_0t1
private theorem n1420_0_0j2 : SpanFeatureComponent (atomOwner ⟨1420,by decide⟩) 121 (⟨840239,1382400,by decide,by decide⟩ : ℚ) (⟨53782147,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1420_0_0v (by simp) n1420_0_0t2
private theorem n1420_0_0j3 : SpanFeatureComponent (atomOwner ⟨1420,by decide⟩) 121 (⟨840239,1382400,by decide,by decide⟩ : ℚ) (⟨53782147,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1420_0_0v (by simp) n1420_0_0t3
private theorem n1420_0_0j5 : SpanFeatureComponent (atomOwner ⟨1420,by decide⟩) 121 (⟨840239,1382400,by decide,by decide⟩ : ℚ) (⟨53782147,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1420_0_0v (by simp) n1420_0_0t5
private theorem n1420_0_0j6 : SpanFeatureComponent (atomOwner ⟨1420,by decide⟩) 121 (⟨840239,1382400,by decide,by decide⟩ : ℚ) (⟨53782147,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1420_0_0v (fun _ => activeSpan121) n1420_0_0t6
private theorem n1420_0_0j7 : SpanFeatureComponent (atomOwner ⟨1420,by decide⟩) 121 (⟨840239,1382400,by decide,by decide⟩ : ℚ) (⟨53782147,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1420_0_0v (by simp) n1420_0_0t7
private theorem n1420_0_0j8 : SpanFeatureComponent (atomOwner ⟨1420,by decide⟩) 121 (⟨840239,1382400,by decide,by decide⟩ : ℚ) (⟨53782147,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1420_0_0v (by simp) n1420_0_0t8
private theorem n1420_0_0j9 : SpanFeatureComponent (atomOwner ⟨1420,by decide⟩) 121 (⟨840239,1382400,by decide,by decide⟩ : ℚ) (⟨53782147,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1420_0_0v (by simp) n1420_0_0t9
private theorem n1420_0_0j4 : SpanFeatureComponent (atomOwner ⟨1420,by decide⟩) 121 (⟨840239,1382400,by decide,by decide⟩ : ℚ) (⟨53782147,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1420_valid endpointValue1421_valid endpointPass1420_4
private theorem n1420_0_0j10 : SpanFeatureComponent (atomOwner ⟨1420,by decide⟩) 121 (⟨840239,1382400,by decide,by decide⟩ : ℚ) (⟨53782147,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1420_valid endpointValue1421_valid endpointPass1420_10
theorem atomReplay1420 : Numerics.SpanFeatureBounds (atomOwner ⟨1420,by decide⟩) (atomSpan ⟨1420,by decide⟩) (atomLeft ⟨1420,by decide⟩) (atomRight ⟨1420,by decide⟩) := by
  have hs : atomSpan ⟨1420,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1420,by decide⟩ = (⟨840239,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1420,by decide⟩ = (⟨53782147,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1420_0_0j0
  · exact n1420_0_0j1
  · exact n1420_0_0j2
  · exact n1420_0_0j3
  · exact n1420_0_0j4
  · exact n1420_0_0j5
  · exact n1420_0_0j6
  · exact n1420_0_0j7
  · exact n1420_0_0j8
  · exact n1420_0_0j9
  · exact n1420_0_0j10
private theorem n1421_0_0j0 : SpanFeatureComponent (atomOwner ⟨1421,by decide⟩) 121 (⟨53782147,88473600,by decide,by decide⟩ : ℚ) (⟨249023,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1421_0_0v (by simp) n1421_0_0t0
private theorem n1421_0_0j1 : SpanFeatureComponent (atomOwner ⟨1421,by decide⟩) 121 (⟨53782147,88473600,by decide,by decide⟩ : ℚ) (⟨249023,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1421_0_0v (by simp) n1421_0_0t1
private theorem n1421_0_0j2 : SpanFeatureComponent (atomOwner ⟨1421,by decide⟩) 121 (⟨53782147,88473600,by decide,by decide⟩ : ℚ) (⟨249023,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1421_0_0v (by simp) n1421_0_0t2
private theorem n1421_0_0j3 : SpanFeatureComponent (atomOwner ⟨1421,by decide⟩) 121 (⟨53782147,88473600,by decide,by decide⟩ : ℚ) (⟨249023,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1421_0_0v (by simp) n1421_0_0t3
private theorem n1421_0_0j5 : SpanFeatureComponent (atomOwner ⟨1421,by decide⟩) 121 (⟨53782147,88473600,by decide,by decide⟩ : ℚ) (⟨249023,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1421_0_0v (by simp) n1421_0_0t5
private theorem n1421_0_0j6 : SpanFeatureComponent (atomOwner ⟨1421,by decide⟩) 121 (⟨53782147,88473600,by decide,by decide⟩ : ℚ) (⟨249023,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1421_0_0v (fun _ => activeSpan121) n1421_0_0t6
private theorem n1421_0_0j7 : SpanFeatureComponent (atomOwner ⟨1421,by decide⟩) 121 (⟨53782147,88473600,by decide,by decide⟩ : ℚ) (⟨249023,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1421_0_0v (by simp) n1421_0_0t7
private theorem n1421_0_0j8 : SpanFeatureComponent (atomOwner ⟨1421,by decide⟩) 121 (⟨53782147,88473600,by decide,by decide⟩ : ℚ) (⟨249023,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1421_0_0v (by simp) n1421_0_0t8
private theorem n1421_0_0j9 : SpanFeatureComponent (atomOwner ⟨1421,by decide⟩) 121 (⟨53782147,88473600,by decide,by decide⟩ : ℚ) (⟨249023,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1421_0_0v (by simp) n1421_0_0t9
private theorem n1421_0_0j4 : SpanFeatureComponent (atomOwner ⟨1421,by decide⟩) 121 (⟨53782147,88473600,by decide,by decide⟩ : ℚ) (⟨249023,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1421_valid endpointValue1422_valid endpointPass1421_4
private theorem n1421_0_0j10 : SpanFeatureComponent (atomOwner ⟨1421,by decide⟩) 121 (⟨53782147,88473600,by decide,by decide⟩ : ℚ) (⟨249023,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1421_valid endpointValue1422_valid endpointPass1421_10
theorem atomReplay1421 : Numerics.SpanFeatureBounds (atomOwner ⟨1421,by decide⟩) (atomSpan ⟨1421,by decide⟩) (atomLeft ⟨1421,by decide⟩) (atomRight ⟨1421,by decide⟩) := by
  have hs : atomSpan ⟨1421,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1421,by decide⟩ = (⟨53782147,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1421,by decide⟩ = (⟨249023,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1421_0_0j0
  · exact n1421_0_0j1
  · exact n1421_0_0j2
  · exact n1421_0_0j3
  · exact n1421_0_0j4
  · exact n1421_0_0j5
  · exact n1421_0_0j6
  · exact n1421_0_0j7
  · exact n1421_0_0j8
  · exact n1421_0_0j9
  · exact n1421_0_0j10
private theorem n1422_0_0j0 : SpanFeatureComponent (atomOwner ⟨1422,by decide⟩) 121 (⟨249023,409600,by decide,by decide⟩ : ℚ) (⟨53795753,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1422_0_0v (by simp) n1422_0_0t0
private theorem n1422_0_0j1 : SpanFeatureComponent (atomOwner ⟨1422,by decide⟩) 121 (⟨249023,409600,by decide,by decide⟩ : ℚ) (⟨53795753,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1422_0_0v (by simp) n1422_0_0t1
private theorem n1422_0_0j2 : SpanFeatureComponent (atomOwner ⟨1422,by decide⟩) 121 (⟨249023,409600,by decide,by decide⟩ : ℚ) (⟨53795753,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1422_0_0v (by simp) n1422_0_0t2
private theorem n1422_0_0j3 : SpanFeatureComponent (atomOwner ⟨1422,by decide⟩) 121 (⟨249023,409600,by decide,by decide⟩ : ℚ) (⟨53795753,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1422_0_0v (by simp) n1422_0_0t3
private theorem n1422_0_0j5 : SpanFeatureComponent (atomOwner ⟨1422,by decide⟩) 121 (⟨249023,409600,by decide,by decide⟩ : ℚ) (⟨53795753,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1422_0_0v (by simp) n1422_0_0t5
private theorem n1422_0_0j6 : SpanFeatureComponent (atomOwner ⟨1422,by decide⟩) 121 (⟨249023,409600,by decide,by decide⟩ : ℚ) (⟨53795753,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1422_0_0v (fun _ => activeSpan121) n1422_0_0t6
private theorem n1422_0_0j7 : SpanFeatureComponent (atomOwner ⟨1422,by decide⟩) 121 (⟨249023,409600,by decide,by decide⟩ : ℚ) (⟨53795753,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1422_0_0v (by simp) n1422_0_0t7
private theorem n1422_0_0j8 : SpanFeatureComponent (atomOwner ⟨1422,by decide⟩) 121 (⟨249023,409600,by decide,by decide⟩ : ℚ) (⟨53795753,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1422_0_0v (by simp) n1422_0_0t8
private theorem n1422_0_0j9 : SpanFeatureComponent (atomOwner ⟨1422,by decide⟩) 121 (⟨249023,409600,by decide,by decide⟩ : ℚ) (⟨53795753,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1422_0_0v (by simp) n1422_0_0t9
private theorem n1422_0_0j4 : SpanFeatureComponent (atomOwner ⟨1422,by decide⟩) 121 (⟨249023,409600,by decide,by decide⟩ : ℚ) (⟨53795753,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1422_valid endpointValue1423_valid endpointPass1422_4
private theorem n1422_0_0j10 : SpanFeatureComponent (atomOwner ⟨1422,by decide⟩) 121 (⟨249023,409600,by decide,by decide⟩ : ℚ) (⟨53795753,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1422_valid endpointValue1423_valid endpointPass1422_10
theorem atomReplay1422 : Numerics.SpanFeatureBounds (atomOwner ⟨1422,by decide⟩) (atomSpan ⟨1422,by decide⟩) (atomLeft ⟨1422,by decide⟩) (atomRight ⟨1422,by decide⟩) := by
  have hs : atomSpan ⟨1422,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1422,by decide⟩ = (⟨249023,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1422,by decide⟩ = (⟨53795753,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1422_0_0j0
  · exact n1422_0_0j1
  · exact n1422_0_0j2
  · exact n1422_0_0j3
  · exact n1422_0_0j4
  · exact n1422_0_0j5
  · exact n1422_0_0j6
  · exact n1422_0_0j7
  · exact n1422_0_0j8
  · exact n1422_0_0j9
  · exact n1422_0_0j10
private theorem n1423_0_0j0 : SpanFeatureComponent (atomOwner ⟨1423,by decide⟩) 121 (⟨53795753,88473600,by decide,by decide⟩ : ℚ) (⟨105083,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1423_0_0v (by simp) n1423_0_0t0
private theorem n1423_0_0j1 : SpanFeatureComponent (atomOwner ⟨1423,by decide⟩) 121 (⟨53795753,88473600,by decide,by decide⟩ : ℚ) (⟨105083,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1423_0_0v (by simp) n1423_0_0t1
private theorem n1423_0_0j2 : SpanFeatureComponent (atomOwner ⟨1423,by decide⟩) 121 (⟨53795753,88473600,by decide,by decide⟩ : ℚ) (⟨105083,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1423_0_0v (by simp) n1423_0_0t2
private theorem n1423_0_0j3 : SpanFeatureComponent (atomOwner ⟨1423,by decide⟩) 121 (⟨53795753,88473600,by decide,by decide⟩ : ℚ) (⟨105083,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1423_0_0v (by simp) n1423_0_0t3
private theorem n1423_0_0j5 : SpanFeatureComponent (atomOwner ⟨1423,by decide⟩) 121 (⟨53795753,88473600,by decide,by decide⟩ : ℚ) (⟨105083,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1423_0_0v (by simp) n1423_0_0t5
private theorem n1423_0_0j6 : SpanFeatureComponent (atomOwner ⟨1423,by decide⟩) 121 (⟨53795753,88473600,by decide,by decide⟩ : ℚ) (⟨105083,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1423_0_0v (fun _ => activeSpan121) n1423_0_0t6
private theorem n1423_0_0j7 : SpanFeatureComponent (atomOwner ⟨1423,by decide⟩) 121 (⟨53795753,88473600,by decide,by decide⟩ : ℚ) (⟨105083,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1423_0_0v (by simp) n1423_0_0t7
private theorem n1423_0_0j8 : SpanFeatureComponent (atomOwner ⟨1423,by decide⟩) 121 (⟨53795753,88473600,by decide,by decide⟩ : ℚ) (⟨105083,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1423_0_0v (by simp) n1423_0_0t8
private theorem n1423_0_0j9 : SpanFeatureComponent (atomOwner ⟨1423,by decide⟩) 121 (⟨53795753,88473600,by decide,by decide⟩ : ℚ) (⟨105083,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1423_0_0v (by simp) n1423_0_0t9
private theorem n1423_0_0j4 : SpanFeatureComponent (atomOwner ⟨1423,by decide⟩) 121 (⟨53795753,88473600,by decide,by decide⟩ : ℚ) (⟨105083,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1423_valid endpointValue1424_valid endpointPass1423_4
private theorem n1423_0_0j10 : SpanFeatureComponent (atomOwner ⟨1423,by decide⟩) 121 (⟨53795753,88473600,by decide,by decide⟩ : ℚ) (⟨105083,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1423_valid endpointValue1424_valid endpointPass1423_10
theorem atomReplay1423 : Numerics.SpanFeatureBounds (atomOwner ⟨1423,by decide⟩) (atomSpan ⟨1423,by decide⟩) (atomLeft ⟨1423,by decide⟩) (atomRight ⟨1423,by decide⟩) := by
  have hs : atomSpan ⟨1423,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1423,by decide⟩ = (⟨53795753,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1423,by decide⟩ = (⟨105083,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1423_0_0j0
  · exact n1423_0_0j1
  · exact n1423_0_0j2
  · exact n1423_0_0j3
  · exact n1423_0_0j4
  · exact n1423_0_0j5
  · exact n1423_0_0j6
  · exact n1423_0_0j7
  · exact n1423_0_0j8
  · exact n1423_0_0j9
  · exact n1423_0_0j10
private theorem n1424_0_0j0 : SpanFeatureComponent (atomOwner ⟨1424,by decide⟩) 121 (⟨105083,172800,by decide,by decide⟩ : ℚ) (⟨1992933,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1424_0_0v (by simp) n1424_0_0t0
private theorem n1424_0_0j1 : SpanFeatureComponent (atomOwner ⟨1424,by decide⟩) 121 (⟨105083,172800,by decide,by decide⟩ : ℚ) (⟨1992933,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1424_0_0v (by simp) n1424_0_0t1
private theorem n1424_0_0j2 : SpanFeatureComponent (atomOwner ⟨1424,by decide⟩) 121 (⟨105083,172800,by decide,by decide⟩ : ℚ) (⟨1992933,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1424_0_0v (by simp) n1424_0_0t2
private theorem n1424_0_0j3 : SpanFeatureComponent (atomOwner ⟨1424,by decide⟩) 121 (⟨105083,172800,by decide,by decide⟩ : ℚ) (⟨1992933,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1424_0_0v (by simp) n1424_0_0t3
private theorem n1424_0_0j5 : SpanFeatureComponent (atomOwner ⟨1424,by decide⟩) 121 (⟨105083,172800,by decide,by decide⟩ : ℚ) (⟨1992933,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1424_0_0v (by simp) n1424_0_0t5
private theorem n1424_0_0j6 : SpanFeatureComponent (atomOwner ⟨1424,by decide⟩) 121 (⟨105083,172800,by decide,by decide⟩ : ℚ) (⟨1992933,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1424_0_0v (fun _ => activeSpan121) n1424_0_0t6
private theorem n1424_0_0j7 : SpanFeatureComponent (atomOwner ⟨1424,by decide⟩) 121 (⟨105083,172800,by decide,by decide⟩ : ℚ) (⟨1992933,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1424_0_0v (by simp) n1424_0_0t7
private theorem n1424_0_0j8 : SpanFeatureComponent (atomOwner ⟨1424,by decide⟩) 121 (⟨105083,172800,by decide,by decide⟩ : ℚ) (⟨1992933,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1424_0_0v (by simp) n1424_0_0t8
private theorem n1424_0_0j9 : SpanFeatureComponent (atomOwner ⟨1424,by decide⟩) 121 (⟨105083,172800,by decide,by decide⟩ : ℚ) (⟨1992933,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1424_0_0v (by simp) n1424_0_0t9
private theorem n1424_0_0j4 : SpanFeatureComponent (atomOwner ⟨1424,by decide⟩) 121 (⟨105083,172800,by decide,by decide⟩ : ℚ) (⟨1992933,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1424_valid endpointValue1425_valid endpointPass1424_4
private theorem n1424_0_0j10 : SpanFeatureComponent (atomOwner ⟨1424,by decide⟩) 121 (⟨105083,172800,by decide,by decide⟩ : ℚ) (⟨1992933,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1424_valid endpointValue1425_valid endpointPass1424_10
theorem atomReplay1424 : Numerics.SpanFeatureBounds (atomOwner ⟨1424,by decide⟩) (atomSpan ⟨1424,by decide⟩) (atomLeft ⟨1424,by decide⟩) (atomRight ⟨1424,by decide⟩) := by
  have hs : atomSpan ⟨1424,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1424,by decide⟩ = (⟨105083,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1424,by decide⟩ = (⟨1992933,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1424_0_0j0
  · exact n1424_0_0j1
  · exact n1424_0_0j2
  · exact n1424_0_0j3
  · exact n1424_0_0j4
  · exact n1424_0_0j5
  · exact n1424_0_0j6
  · exact n1424_0_0j7
  · exact n1424_0_0j8
  · exact n1424_0_0j9
  · exact n1424_0_0j10
private theorem n1425_0_0j0 : SpanFeatureComponent (atomOwner ⟨1425,by decide⟩) 121 (⟨1992933,3276800,by decide,by decide⟩ : ℚ) (⟨6726979,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1425_0_0v (by simp) n1425_0_0t0
private theorem n1425_0_0j1 : SpanFeatureComponent (atomOwner ⟨1425,by decide⟩) 121 (⟨1992933,3276800,by decide,by decide⟩ : ℚ) (⟨6726979,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1425_0_0v (by simp) n1425_0_0t1
private theorem n1425_0_0j2 : SpanFeatureComponent (atomOwner ⟨1425,by decide⟩) 121 (⟨1992933,3276800,by decide,by decide⟩ : ℚ) (⟨6726979,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1425_0_0v (by simp) n1425_0_0t2
private theorem n1425_0_0j3 : SpanFeatureComponent (atomOwner ⟨1425,by decide⟩) 121 (⟨1992933,3276800,by decide,by decide⟩ : ℚ) (⟨6726979,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1425_0_0v (by simp) n1425_0_0t3
private theorem n1425_0_0j5 : SpanFeatureComponent (atomOwner ⟨1425,by decide⟩) 121 (⟨1992933,3276800,by decide,by decide⟩ : ℚ) (⟨6726979,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1425_0_0v (by simp) n1425_0_0t5
private theorem n1425_0_0j6 : SpanFeatureComponent (atomOwner ⟨1425,by decide⟩) 121 (⟨1992933,3276800,by decide,by decide⟩ : ℚ) (⟨6726979,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1425_0_0v (fun _ => activeSpan121) n1425_0_0t6
private theorem n1425_0_0j7 : SpanFeatureComponent (atomOwner ⟨1425,by decide⟩) 121 (⟨1992933,3276800,by decide,by decide⟩ : ℚ) (⟨6726979,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1425_0_0v (by simp) n1425_0_0t7
private theorem n1425_0_0j8 : SpanFeatureComponent (atomOwner ⟨1425,by decide⟩) 121 (⟨1992933,3276800,by decide,by decide⟩ : ℚ) (⟨6726979,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1425_0_0v (by simp) n1425_0_0t8
private theorem n1425_0_0j9 : SpanFeatureComponent (atomOwner ⟨1425,by decide⟩) 121 (⟨1992933,3276800,by decide,by decide⟩ : ℚ) (⟨6726979,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1425_0_0v (by simp) n1425_0_0t9
private theorem n1425_0_0j4 : SpanFeatureComponent (atomOwner ⟨1425,by decide⟩) 121 (⟨1992933,3276800,by decide,by decide⟩ : ℚ) (⟨6726979,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1425_valid endpointValue1426_valid endpointPass1425_4
private theorem n1425_0_0j10 : SpanFeatureComponent (atomOwner ⟨1425,by decide⟩) 121 (⟨1992933,3276800,by decide,by decide⟩ : ℚ) (⟨6726979,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1425_valid endpointValue1426_valid endpointPass1425_10
theorem atomReplay1425 : Numerics.SpanFeatureBounds (atomOwner ⟨1425,by decide⟩) (atomSpan ⟨1425,by decide⟩) (atomLeft ⟨1425,by decide⟩) (atomRight ⟨1425,by decide⟩) := by
  have hs : atomSpan ⟨1425,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1425,by decide⟩ = (⟨1992933,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1425,by decide⟩ = (⟨6726979,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1425_0_0j0
  · exact n1425_0_0j1
  · exact n1425_0_0j2
  · exact n1425_0_0j3
  · exact n1425_0_0j4
  · exact n1425_0_0j5
  · exact n1425_0_0j6
  · exact n1425_0_0j7
  · exact n1425_0_0j8
  · exact n1425_0_0j9
  · exact n1425_0_0j10
private theorem n1426_0_0j0 : SpanFeatureComponent (atomOwner ⟨1426,by decide⟩) 121 (⟨6726979,11059200,by decide,by decide⟩ : ℚ) (⟨53822413,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1426_0_0v (by simp) n1426_0_0t0
private theorem n1426_0_0j1 : SpanFeatureComponent (atomOwner ⟨1426,by decide⟩) 121 (⟨6726979,11059200,by decide,by decide⟩ : ℚ) (⟨53822413,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1426_0_0v (by simp) n1426_0_0t1
private theorem n1426_0_0j2 : SpanFeatureComponent (atomOwner ⟨1426,by decide⟩) 121 (⟨6726979,11059200,by decide,by decide⟩ : ℚ) (⟨53822413,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1426_0_0v (by simp) n1426_0_0t2
private theorem n1426_0_0j3 : SpanFeatureComponent (atomOwner ⟨1426,by decide⟩) 121 (⟨6726979,11059200,by decide,by decide⟩ : ℚ) (⟨53822413,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1426_0_0v (by simp) n1426_0_0t3
private theorem n1426_0_0j5 : SpanFeatureComponent (atomOwner ⟨1426,by decide⟩) 121 (⟨6726979,11059200,by decide,by decide⟩ : ℚ) (⟨53822413,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1426_0_0v (by simp) n1426_0_0t5
private theorem n1426_0_0j6 : SpanFeatureComponent (atomOwner ⟨1426,by decide⟩) 121 (⟨6726979,11059200,by decide,by decide⟩ : ℚ) (⟨53822413,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1426_0_0v (fun _ => activeSpan121) n1426_0_0t6
private theorem n1426_0_0j7 : SpanFeatureComponent (atomOwner ⟨1426,by decide⟩) 121 (⟨6726979,11059200,by decide,by decide⟩ : ℚ) (⟨53822413,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1426_0_0v (by simp) n1426_0_0t7
private theorem n1426_0_0j8 : SpanFeatureComponent (atomOwner ⟨1426,by decide⟩) 121 (⟨6726979,11059200,by decide,by decide⟩ : ℚ) (⟨53822413,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1426_0_0v (by simp) n1426_0_0t8
private theorem n1426_0_0j9 : SpanFeatureComponent (atomOwner ⟨1426,by decide⟩) 121 (⟨6726979,11059200,by decide,by decide⟩ : ℚ) (⟨53822413,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1426_0_0v (by simp) n1426_0_0t9
private theorem n1426_0_0j4 : SpanFeatureComponent (atomOwner ⟨1426,by decide⟩) 121 (⟨6726979,11059200,by decide,by decide⟩ : ℚ) (⟨53822413,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1426_valid endpointValue1427_valid endpointPass1426_4
private theorem n1426_0_0j10 : SpanFeatureComponent (atomOwner ⟨1426,by decide⟩) 121 (⟨6726979,11059200,by decide,by decide⟩ : ℚ) (⟨53822413,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1426_valid endpointValue1427_valid endpointPass1426_10
theorem atomReplay1426 : Numerics.SpanFeatureBounds (atomOwner ⟨1426,by decide⟩) (atomSpan ⟨1426,by decide⟩) (atomLeft ⟨1426,by decide⟩) (atomRight ⟨1426,by decide⟩) := by
  have hs : atomSpan ⟨1426,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1426,by decide⟩ = (⟨6726979,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1426,by decide⟩ = (⟨53822413,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1426_0_0j0
  · exact n1426_0_0j1
  · exact n1426_0_0j2
  · exact n1426_0_0j3
  · exact n1426_0_0j4
  · exact n1426_0_0j5
  · exact n1426_0_0j6
  · exact n1426_0_0j7
  · exact n1426_0_0j8
  · exact n1426_0_0j9
  · exact n1426_0_0j10
private theorem n1427_0_0j0 : SpanFeatureComponent (atomOwner ⟨1427,by decide⟩) 121 (⟨53822413,88473600,by decide,by decide⟩ : ℚ) (⟨31151,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1427_0_0v (by simp) n1427_0_0t0
private theorem n1427_0_0j1 : SpanFeatureComponent (atomOwner ⟨1427,by decide⟩) 121 (⟨53822413,88473600,by decide,by decide⟩ : ℚ) (⟨31151,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1427_0_0v (by simp) n1427_0_0t1
private theorem n1427_0_0j2 : SpanFeatureComponent (atomOwner ⟨1427,by decide⟩) 121 (⟨53822413,88473600,by decide,by decide⟩ : ℚ) (⟨31151,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1427_0_0v (by simp) n1427_0_0t2
private theorem n1427_0_0j3 : SpanFeatureComponent (atomOwner ⟨1427,by decide⟩) 121 (⟨53822413,88473600,by decide,by decide⟩ : ℚ) (⟨31151,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1427_0_0v (by simp) n1427_0_0t3
private theorem n1427_0_0j5 : SpanFeatureComponent (atomOwner ⟨1427,by decide⟩) 121 (⟨53822413,88473600,by decide,by decide⟩ : ℚ) (⟨31151,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1427_0_0v (by simp) n1427_0_0t5
private theorem n1427_0_0j6 : SpanFeatureComponent (atomOwner ⟨1427,by decide⟩) 121 (⟨53822413,88473600,by decide,by decide⟩ : ℚ) (⟨31151,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1427_0_0v (fun _ => activeSpan121) n1427_0_0t6
private theorem n1427_0_0j7 : SpanFeatureComponent (atomOwner ⟨1427,by decide⟩) 121 (⟨53822413,88473600,by decide,by decide⟩ : ℚ) (⟨31151,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1427_0_0v (by simp) n1427_0_0t7
private theorem n1427_0_0j8 : SpanFeatureComponent (atomOwner ⟨1427,by decide⟩) 121 (⟨53822413,88473600,by decide,by decide⟩ : ℚ) (⟨31151,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1427_0_0v (by simp) n1427_0_0t8
private theorem n1427_0_0j9 : SpanFeatureComponent (atomOwner ⟨1427,by decide⟩) 121 (⟨53822413,88473600,by decide,by decide⟩ : ℚ) (⟨31151,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1427_0_0v (by simp) n1427_0_0t9
private theorem n1427_0_0j4 : SpanFeatureComponent (atomOwner ⟨1427,by decide⟩) 121 (⟨53822413,88473600,by decide,by decide⟩ : ℚ) (⟨31151,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1427_valid endpointValue1428_valid endpointPass1427_4
private theorem n1427_0_0j10 : SpanFeatureComponent (atomOwner ⟨1427,by decide⟩) 121 (⟨53822413,88473600,by decide,by decide⟩ : ℚ) (⟨31151,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1427_valid endpointValue1428_valid endpointPass1427_10
theorem atomReplay1427 : Numerics.SpanFeatureBounds (atomOwner ⟨1427,by decide⟩) (atomSpan ⟨1427,by decide⟩) (atomLeft ⟨1427,by decide⟩) (atomRight ⟨1427,by decide⟩) := by
  have hs : atomSpan ⟨1427,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1427,by decide⟩ = (⟨53822413,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1427,by decide⟩ = (⟨31151,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1427_0_0j0
  · exact n1427_0_0j1
  · exact n1427_0_0j2
  · exact n1427_0_0j3
  · exact n1427_0_0j4
  · exact n1427_0_0j5
  · exact n1427_0_0j6
  · exact n1427_0_0j7
  · exact n1427_0_0j8
  · exact n1427_0_0j9
  · exact n1427_0_0j10
private theorem n1428_0_0j0 : SpanFeatureComponent (atomOwner ⟨1428,by decide⟩) 121 (⟨31151,51200,by decide,by decide⟩ : ℚ) (⟨53835371,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1428_0_0v (by simp) n1428_0_0t0
private theorem n1428_0_0j1 : SpanFeatureComponent (atomOwner ⟨1428,by decide⟩) 121 (⟨31151,51200,by decide,by decide⟩ : ℚ) (⟨53835371,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1428_0_0v (by simp) n1428_0_0t1
private theorem n1428_0_0j2 : SpanFeatureComponent (atomOwner ⟨1428,by decide⟩) 121 (⟨31151,51200,by decide,by decide⟩ : ℚ) (⟨53835371,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1428_0_0v (by simp) n1428_0_0t2
private theorem n1428_0_0j3 : SpanFeatureComponent (atomOwner ⟨1428,by decide⟩) 121 (⟨31151,51200,by decide,by decide⟩ : ℚ) (⟨53835371,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1428_0_0v (by simp) n1428_0_0t3
private theorem n1428_0_0j5 : SpanFeatureComponent (atomOwner ⟨1428,by decide⟩) 121 (⟨31151,51200,by decide,by decide⟩ : ℚ) (⟨53835371,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1428_0_0v (by simp) n1428_0_0t5
private theorem n1428_0_0j6 : SpanFeatureComponent (atomOwner ⟨1428,by decide⟩) 121 (⟨31151,51200,by decide,by decide⟩ : ℚ) (⟨53835371,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1428_0_0v (fun _ => activeSpan121) n1428_0_0t6
private theorem n1428_0_0j7 : SpanFeatureComponent (atomOwner ⟨1428,by decide⟩) 121 (⟨31151,51200,by decide,by decide⟩ : ℚ) (⟨53835371,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1428_0_0v (by simp) n1428_0_0t7
private theorem n1428_0_0j8 : SpanFeatureComponent (atomOwner ⟨1428,by decide⟩) 121 (⟨31151,51200,by decide,by decide⟩ : ℚ) (⟨53835371,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1428_0_0v (by simp) n1428_0_0t8
private theorem n1428_0_0j9 : SpanFeatureComponent (atomOwner ⟨1428,by decide⟩) 121 (⟨31151,51200,by decide,by decide⟩ : ℚ) (⟨53835371,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1428_0_0v (by simp) n1428_0_0t9
private theorem n1428_0_0j4 : SpanFeatureComponent (atomOwner ⟨1428,by decide⟩) 121 (⟨31151,51200,by decide,by decide⟩ : ℚ) (⟨53835371,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1428_valid endpointValue1429_valid endpointPass1428_4
private theorem n1428_0_0j10 : SpanFeatureComponent (atomOwner ⟨1428,by decide⟩) 121 (⟨31151,51200,by decide,by decide⟩ : ℚ) (⟨53835371,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1428_valid endpointValue1429_valid endpointPass1428_10
theorem atomReplay1428 : Numerics.SpanFeatureBounds (atomOwner ⟨1428,by decide⟩) (atomSpan ⟨1428,by decide⟩) (atomLeft ⟨1428,by decide⟩) (atomRight ⟨1428,by decide⟩) := by
  have hs : atomSpan ⟨1428,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1428,by decide⟩ = (⟨31151,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1428,by decide⟩ = (⟨53835371,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1428_0_0j0
  · exact n1428_0_0j1
  · exact n1428_0_0j2
  · exact n1428_0_0j3
  · exact n1428_0_0j4
  · exact n1428_0_0j5
  · exact n1428_0_0j6
  · exact n1428_0_0j7
  · exact n1428_0_0j8
  · exact n1428_0_0j9
  · exact n1428_0_0j10
private theorem n1429_0_0j0 : SpanFeatureComponent (atomOwner ⟨1429,by decide⟩) 121 (⟨53835371,88473600,by decide,by decide⟩ : ℚ) (⟨6730217,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1429_0_0v (by simp) n1429_0_0t0
private theorem n1429_0_0j1 : SpanFeatureComponent (atomOwner ⟨1429,by decide⟩) 121 (⟨53835371,88473600,by decide,by decide⟩ : ℚ) (⟨6730217,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1429_0_0v (by simp) n1429_0_0t1
private theorem n1429_0_0j2 : SpanFeatureComponent (atomOwner ⟨1429,by decide⟩) 121 (⟨53835371,88473600,by decide,by decide⟩ : ℚ) (⟨6730217,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1429_0_0v (by simp) n1429_0_0t2
private theorem n1429_0_0j3 : SpanFeatureComponent (atomOwner ⟨1429,by decide⟩) 121 (⟨53835371,88473600,by decide,by decide⟩ : ℚ) (⟨6730217,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1429_0_0v (by simp) n1429_0_0t3
private theorem n1429_0_0j5 : SpanFeatureComponent (atomOwner ⟨1429,by decide⟩) 121 (⟨53835371,88473600,by decide,by decide⟩ : ℚ) (⟨6730217,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1429_0_0v (by simp) n1429_0_0t5
private theorem n1429_0_0j6 : SpanFeatureComponent (atomOwner ⟨1429,by decide⟩) 121 (⟨53835371,88473600,by decide,by decide⟩ : ℚ) (⟨6730217,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1429_0_0v (fun _ => activeSpan121) n1429_0_0t6
private theorem n1429_0_0j7 : SpanFeatureComponent (atomOwner ⟨1429,by decide⟩) 121 (⟨53835371,88473600,by decide,by decide⟩ : ℚ) (⟨6730217,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1429_0_0v (by simp) n1429_0_0t7
private theorem n1429_0_0j8 : SpanFeatureComponent (atomOwner ⟨1429,by decide⟩) 121 (⟨53835371,88473600,by decide,by decide⟩ : ℚ) (⟨6730217,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1429_0_0v (by simp) n1429_0_0t8
private theorem n1429_0_0j9 : SpanFeatureComponent (atomOwner ⟨1429,by decide⟩) 121 (⟨53835371,88473600,by decide,by decide⟩ : ℚ) (⟨6730217,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1429_0_0v (by simp) n1429_0_0t9
private theorem n1429_0_0j4 : SpanFeatureComponent (atomOwner ⟨1429,by decide⟩) 121 (⟨53835371,88473600,by decide,by decide⟩ : ℚ) (⟨6730217,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1429_valid endpointValue1430_valid endpointPass1429_4
private theorem n1429_0_0j10 : SpanFeatureComponent (atomOwner ⟨1429,by decide⟩) 121 (⟨53835371,88473600,by decide,by decide⟩ : ℚ) (⟨6730217,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1429_valid endpointValue1430_valid endpointPass1429_10
theorem atomReplay1429 : Numerics.SpanFeatureBounds (atomOwner ⟨1429,by decide⟩) (atomSpan ⟨1429,by decide⟩) (atomLeft ⟨1429,by decide⟩) (atomRight ⟨1429,by decide⟩) := by
  have hs : atomSpan ⟨1429,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1429,by decide⟩ = (⟨53835371,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1429,by decide⟩ = (⟨6730217,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1429_0_0j0
  · exact n1429_0_0j1
  · exact n1429_0_0j2
  · exact n1429_0_0j3
  · exact n1429_0_0j4
  · exact n1429_0_0j5
  · exact n1429_0_0j6
  · exact n1429_0_0j7
  · exact n1429_0_0j8
  · exact n1429_0_0j9
  · exact n1429_0_0j10
private theorem n1430_0_0j0 : SpanFeatureComponent (atomOwner ⟨1430,by decide⟩) 121 (⟨6730217,11059200,by decide,by decide⟩ : ℚ) (⟨1994371,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1430_0_0v (by simp) n1430_0_0t0
private theorem n1430_0_0j1 : SpanFeatureComponent (atomOwner ⟨1430,by decide⟩) 121 (⟨6730217,11059200,by decide,by decide⟩ : ℚ) (⟨1994371,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1430_0_0v (by simp) n1430_0_0t1
private theorem n1430_0_0j2 : SpanFeatureComponent (atomOwner ⟨1430,by decide⟩) 121 (⟨6730217,11059200,by decide,by decide⟩ : ℚ) (⟨1994371,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1430_0_0v (by simp) n1430_0_0t2
private theorem n1430_0_0j3 : SpanFeatureComponent (atomOwner ⟨1430,by decide⟩) 121 (⟨6730217,11059200,by decide,by decide⟩ : ℚ) (⟨1994371,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1430_0_0v (by simp) n1430_0_0t3
private theorem n1430_0_0j5 : SpanFeatureComponent (atomOwner ⟨1430,by decide⟩) 121 (⟨6730217,11059200,by decide,by decide⟩ : ℚ) (⟨1994371,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1430_0_0v (by simp) n1430_0_0t5
private theorem n1430_0_0j6 : SpanFeatureComponent (atomOwner ⟨1430,by decide⟩) 121 (⟨6730217,11059200,by decide,by decide⟩ : ℚ) (⟨1994371,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1430_0_0v (fun _ => activeSpan121) n1430_0_0t6
private theorem n1430_0_0j7 : SpanFeatureComponent (atomOwner ⟨1430,by decide⟩) 121 (⟨6730217,11059200,by decide,by decide⟩ : ℚ) (⟨1994371,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1430_0_0v (by simp) n1430_0_0t7
private theorem n1430_0_0j8 : SpanFeatureComponent (atomOwner ⟨1430,by decide⟩) 121 (⟨6730217,11059200,by decide,by decide⟩ : ℚ) (⟨1994371,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1430_0_0v (by simp) n1430_0_0t8
private theorem n1430_0_0j9 : SpanFeatureComponent (atomOwner ⟨1430,by decide⟩) 121 (⟨6730217,11059200,by decide,by decide⟩ : ℚ) (⟨1994371,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1430_0_0v (by simp) n1430_0_0t9
private theorem n1430_0_0j4 : SpanFeatureComponent (atomOwner ⟨1430,by decide⟩) 121 (⟨6730217,11059200,by decide,by decide⟩ : ℚ) (⟨1994371,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1430_valid endpointValue1431_valid endpointPass1430_4
private theorem n1430_0_0j10 : SpanFeatureComponent (atomOwner ⟨1430,by decide⟩) 121 (⟨6730217,11059200,by decide,by decide⟩ : ℚ) (⟨1994371,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1430_valid endpointValue1431_valid endpointPass1430_10
theorem atomReplay1430 : Numerics.SpanFeatureBounds (atomOwner ⟨1430,by decide⟩) (atomSpan ⟨1430,by decide⟩) (atomLeft ⟨1430,by decide⟩) (atomRight ⟨1430,by decide⟩) := by
  have hs : atomSpan ⟨1430,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1430,by decide⟩ = (⟨6730217,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1430,by decide⟩ = (⟨1994371,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1430_0_0j0
  · exact n1430_0_0j1
  · exact n1430_0_0j2
  · exact n1430_0_0j3
  · exact n1430_0_0j4
  · exact n1430_0_0j5
  · exact n1430_0_0j6
  · exact n1430_0_0j7
  · exact n1430_0_0j8
  · exact n1430_0_0j9
  · exact n1430_0_0j10
private theorem n1431_0_0j0 : SpanFeatureComponent (atomOwner ⟨1431,by decide⟩) 121 (⟨1994371,3276800,by decide,by decide⟩ : ℚ) (⟨3287,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1431_0_0v (by simp) n1431_0_0t0
private theorem n1431_0_0j1 : SpanFeatureComponent (atomOwner ⟨1431,by decide⟩) 121 (⟨1994371,3276800,by decide,by decide⟩ : ℚ) (⟨3287,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1431_0_0v (by simp) n1431_0_0t1
private theorem n1431_0_0j2 : SpanFeatureComponent (atomOwner ⟨1431,by decide⟩) 121 (⟨1994371,3276800,by decide,by decide⟩ : ℚ) (⟨3287,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1431_0_0v (by simp) n1431_0_0t2
private theorem n1431_0_0j3 : SpanFeatureComponent (atomOwner ⟨1431,by decide⟩) 121 (⟨1994371,3276800,by decide,by decide⟩ : ℚ) (⟨3287,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1431_0_0v (by simp) n1431_0_0t3
private theorem n1431_0_0j5 : SpanFeatureComponent (atomOwner ⟨1431,by decide⟩) 121 (⟨1994371,3276800,by decide,by decide⟩ : ℚ) (⟨3287,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1431_0_0v (by simp) n1431_0_0t5
private theorem n1431_0_0j6 : SpanFeatureComponent (atomOwner ⟨1431,by decide⟩) 121 (⟨1994371,3276800,by decide,by decide⟩ : ℚ) (⟨3287,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1431_0_0v (fun _ => activeSpan121) n1431_0_0t6
private theorem n1431_0_0j7 : SpanFeatureComponent (atomOwner ⟨1431,by decide⟩) 121 (⟨1994371,3276800,by decide,by decide⟩ : ℚ) (⟨3287,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1431_0_0v (by simp) n1431_0_0t7
private theorem n1431_0_0j8 : SpanFeatureComponent (atomOwner ⟨1431,by decide⟩) 121 (⟨1994371,3276800,by decide,by decide⟩ : ℚ) (⟨3287,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1431_0_0v (by simp) n1431_0_0t8
private theorem n1431_0_0j9 : SpanFeatureComponent (atomOwner ⟨1431,by decide⟩) 121 (⟨1994371,3276800,by decide,by decide⟩ : ℚ) (⟨3287,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1431_0_0v (by simp) n1431_0_0t9
private theorem n1431_0_0j4 : SpanFeatureComponent (atomOwner ⟨1431,by decide⟩) 121 (⟨1994371,3276800,by decide,by decide⟩ : ℚ) (⟨3287,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1431_valid endpointValue1432_valid endpointPass1431_4
private theorem n1431_0_0j10 : SpanFeatureComponent (atomOwner ⟨1431,by decide⟩) 121 (⟨1994371,3276800,by decide,by decide⟩ : ℚ) (⟨3287,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1431_valid endpointValue1432_valid endpointPass1431_10
theorem atomReplay1431 : Numerics.SpanFeatureBounds (atomOwner ⟨1431,by decide⟩) (atomSpan ⟨1431,by decide⟩) (atomLeft ⟨1431,by decide⟩) (atomRight ⟨1431,by decide⟩) := by
  have hs : atomSpan ⟨1431,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1431,by decide⟩ = (⟨1994371,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1431,by decide⟩ = (⟨3287,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1431_0_0j0
  · exact n1431_0_0j1
  · exact n1431_0_0j2
  · exact n1431_0_0j3
  · exact n1431_0_0j4
  · exact n1431_0_0j5
  · exact n1431_0_0j6
  · exact n1431_0_0j7
  · exact n1431_0_0j8
  · exact n1431_0_0j9
  · exact n1431_0_0j10
private theorem n1432_0_0j0 : SpanFeatureComponent (atomOwner ⟨1432,by decide⟩) 121 (⟨3287,5400,by decide,by decide⟩ : ℚ) (⟨53860303,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1432_0_0v (by simp) n1432_0_0t0
private theorem n1432_0_0j1 : SpanFeatureComponent (atomOwner ⟨1432,by decide⟩) 121 (⟨3287,5400,by decide,by decide⟩ : ℚ) (⟨53860303,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1432_0_0v (by simp) n1432_0_0t1
private theorem n1432_0_0j2 : SpanFeatureComponent (atomOwner ⟨1432,by decide⟩) 121 (⟨3287,5400,by decide,by decide⟩ : ℚ) (⟨53860303,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1432_0_0v (by simp) n1432_0_0t2
private theorem n1432_0_0j3 : SpanFeatureComponent (atomOwner ⟨1432,by decide⟩) 121 (⟨3287,5400,by decide,by decide⟩ : ℚ) (⟨53860303,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1432_0_0v (by simp) n1432_0_0t3
private theorem n1432_0_0j5 : SpanFeatureComponent (atomOwner ⟨1432,by decide⟩) 121 (⟨3287,5400,by decide,by decide⟩ : ℚ) (⟨53860303,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1432_0_0v (by simp) n1432_0_0t5
private theorem n1432_0_0j6 : SpanFeatureComponent (atomOwner ⟨1432,by decide⟩) 121 (⟨3287,5400,by decide,by decide⟩ : ℚ) (⟨53860303,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1432_0_0v (fun _ => activeSpan121) n1432_0_0t6
private theorem n1432_0_0j7 : SpanFeatureComponent (atomOwner ⟨1432,by decide⟩) 121 (⟨3287,5400,by decide,by decide⟩ : ℚ) (⟨53860303,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1432_0_0v (by simp) n1432_0_0t7
private theorem n1432_0_0j8 : SpanFeatureComponent (atomOwner ⟨1432,by decide⟩) 121 (⟨3287,5400,by decide,by decide⟩ : ℚ) (⟨53860303,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1432_0_0v (by simp) n1432_0_0t8
private theorem n1432_0_0j9 : SpanFeatureComponent (atomOwner ⟨1432,by decide⟩) 121 (⟨3287,5400,by decide,by decide⟩ : ℚ) (⟨53860303,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1432_0_0v (by simp) n1432_0_0t9
private theorem n1432_0_0j4 : SpanFeatureComponent (atomOwner ⟨1432,by decide⟩) 121 (⟨3287,5400,by decide,by decide⟩ : ℚ) (⟨53860303,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1432_valid endpointValue1433_valid endpointPass1432_4
private theorem n1432_0_0j10 : SpanFeatureComponent (atomOwner ⟨1432,by decide⟩) 121 (⟨3287,5400,by decide,by decide⟩ : ℚ) (⟨53860303,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1432_valid endpointValue1433_valid endpointPass1432_10
theorem atomReplay1432 : Numerics.SpanFeatureBounds (atomOwner ⟨1432,by decide⟩) (atomSpan ⟨1432,by decide⟩) (atomLeft ⟨1432,by decide⟩) (atomRight ⟨1432,by decide⟩) := by
  have hs : atomSpan ⟨1432,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1432,by decide⟩ = (⟨3287,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1432,by decide⟩ = (⟨53860303,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1432_0_0j0
  · exact n1432_0_0j1
  · exact n1432_0_0j2
  · exact n1432_0_0j3
  · exact n1432_0_0j4
  · exact n1432_0_0j5
  · exact n1432_0_0j6
  · exact n1432_0_0j7
  · exact n1432_0_0j8
  · exact n1432_0_0j9
  · exact n1432_0_0j10
private theorem n1433_0_0j0 : SpanFeatureComponent (atomOwner ⟨1433,by decide⟩) 121 (⟨53860303,88473600,by decide,by decide⟩ : ℚ) (⟨249381,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1433_0_0v (by simp) n1433_0_0t0
private theorem n1433_0_0j1 : SpanFeatureComponent (atomOwner ⟨1433,by decide⟩) 121 (⟨53860303,88473600,by decide,by decide⟩ : ℚ) (⟨249381,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1433_0_0v (by simp) n1433_0_0t1
private theorem n1433_0_0j2 : SpanFeatureComponent (atomOwner ⟨1433,by decide⟩) 121 (⟨53860303,88473600,by decide,by decide⟩ : ℚ) (⟨249381,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1433_0_0v (by simp) n1433_0_0t2
private theorem n1433_0_0j3 : SpanFeatureComponent (atomOwner ⟨1433,by decide⟩) 121 (⟨53860303,88473600,by decide,by decide⟩ : ℚ) (⟨249381,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1433_0_0v (by simp) n1433_0_0t3
private theorem n1433_0_0j5 : SpanFeatureComponent (atomOwner ⟨1433,by decide⟩) 121 (⟨53860303,88473600,by decide,by decide⟩ : ℚ) (⟨249381,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1433_0_0v (by simp) n1433_0_0t5
private theorem n1433_0_0j6 : SpanFeatureComponent (atomOwner ⟨1433,by decide⟩) 121 (⟨53860303,88473600,by decide,by decide⟩ : ℚ) (⟨249381,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1433_0_0v (fun _ => activeSpan121) n1433_0_0t6
private theorem n1433_0_0j7 : SpanFeatureComponent (atomOwner ⟨1433,by decide⟩) 121 (⟨53860303,88473600,by decide,by decide⟩ : ℚ) (⟨249381,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1433_0_0v (by simp) n1433_0_0t7
private theorem n1433_0_0j8 : SpanFeatureComponent (atomOwner ⟨1433,by decide⟩) 121 (⟨53860303,88473600,by decide,by decide⟩ : ℚ) (⟨249381,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1433_0_0v (by simp) n1433_0_0t8
private theorem n1433_0_0j9 : SpanFeatureComponent (atomOwner ⟨1433,by decide⟩) 121 (⟨53860303,88473600,by decide,by decide⟩ : ℚ) (⟨249381,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1433_0_0v (by simp) n1433_0_0t9
private theorem n1433_0_0j4 : SpanFeatureComponent (atomOwner ⟨1433,by decide⟩) 121 (⟨53860303,88473600,by decide,by decide⟩ : ℚ) (⟨249381,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1433_valid endpointValue1434_valid endpointPass1433_4
private theorem n1433_0_0j10 : SpanFeatureComponent (atomOwner ⟨1433,by decide⟩) 121 (⟨53860303,88473600,by decide,by decide⟩ : ℚ) (⟨249381,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1433_valid endpointValue1434_valid endpointPass1433_10
theorem atomReplay1433 : Numerics.SpanFeatureBounds (atomOwner ⟨1433,by decide⟩) (atomSpan ⟨1433,by decide⟩) (atomLeft ⟨1433,by decide⟩) (atomRight ⟨1433,by decide⟩) := by
  have hs : atomSpan ⟨1433,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1433,by decide⟩ = (⟨53860303,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1433,by decide⟩ = (⟨249381,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1433_0_0j0
  · exact n1433_0_0j1
  · exact n1433_0_0j2
  · exact n1433_0_0j3
  · exact n1433_0_0j4
  · exact n1433_0_0j5
  · exact n1433_0_0j6
  · exact n1433_0_0j7
  · exact n1433_0_0j8
  · exact n1433_0_0j9
  · exact n1433_0_0j10
private theorem n1434_0_0j0 : SpanFeatureComponent (atomOwner ⟨1434,by decide⟩) 121 (⟨249381,409600,by decide,by decide⟩ : ℚ) (⟨53872181,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1434_0_0v (by simp) n1434_0_0t0
private theorem n1434_0_0j1 : SpanFeatureComponent (atomOwner ⟨1434,by decide⟩) 121 (⟨249381,409600,by decide,by decide⟩ : ℚ) (⟨53872181,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1434_0_0v (by simp) n1434_0_0t1
private theorem n1434_0_0j2 : SpanFeatureComponent (atomOwner ⟨1434,by decide⟩) 121 (⟨249381,409600,by decide,by decide⟩ : ℚ) (⟨53872181,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1434_0_0v (by simp) n1434_0_0t2
private theorem n1434_0_0j3 : SpanFeatureComponent (atomOwner ⟨1434,by decide⟩) 121 (⟨249381,409600,by decide,by decide⟩ : ℚ) (⟨53872181,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1434_0_0v (by simp) n1434_0_0t3
private theorem n1434_0_0j5 : SpanFeatureComponent (atomOwner ⟨1434,by decide⟩) 121 (⟨249381,409600,by decide,by decide⟩ : ℚ) (⟨53872181,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1434_0_0v (by simp) n1434_0_0t5
private theorem n1434_0_0j6 : SpanFeatureComponent (atomOwner ⟨1434,by decide⟩) 121 (⟨249381,409600,by decide,by decide⟩ : ℚ) (⟨53872181,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1434_0_0v (fun _ => activeSpan121) n1434_0_0t6
private theorem n1434_0_0j7 : SpanFeatureComponent (atomOwner ⟨1434,by decide⟩) 121 (⟨249381,409600,by decide,by decide⟩ : ℚ) (⟨53872181,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1434_0_0v (by simp) n1434_0_0t7
private theorem n1434_0_0j8 : SpanFeatureComponent (atomOwner ⟨1434,by decide⟩) 121 (⟨249381,409600,by decide,by decide⟩ : ℚ) (⟨53872181,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1434_0_0v (by simp) n1434_0_0t8
private theorem n1434_0_0j9 : SpanFeatureComponent (atomOwner ⟨1434,by decide⟩) 121 (⟨249381,409600,by decide,by decide⟩ : ℚ) (⟨53872181,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1434_0_0v (by simp) n1434_0_0t9
private theorem n1434_0_0j4 : SpanFeatureComponent (atomOwner ⟨1434,by decide⟩) 121 (⟨249381,409600,by decide,by decide⟩ : ℚ) (⟨53872181,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1434_valid endpointValue1435_valid endpointPass1434_4
private theorem n1434_0_0j10 : SpanFeatureComponent (atomOwner ⟨1434,by decide⟩) 121 (⟨249381,409600,by decide,by decide⟩ : ℚ) (⟨53872181,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1434_valid endpointValue1435_valid endpointPass1434_10
theorem atomReplay1434 : Numerics.SpanFeatureBounds (atomOwner ⟨1434,by decide⟩) (atomSpan ⟨1434,by decide⟩) (atomLeft ⟨1434,by decide⟩) (atomRight ⟨1434,by decide⟩) := by
  have hs : atomSpan ⟨1434,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1434,by decide⟩ = (⟨249381,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1434,by decide⟩ = (⟨53872181,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1434_0_0j0
  · exact n1434_0_0j1
  · exact n1434_0_0j2
  · exact n1434_0_0j3
  · exact n1434_0_0j4
  · exact n1434_0_0j5
  · exact n1434_0_0j6
  · exact n1434_0_0j7
  · exact n1434_0_0j8
  · exact n1434_0_0j9
  · exact n1434_0_0j10
private theorem n1435_0_0j0 : SpanFeatureComponent (atomOwner ⟨1435,by decide⟩) 121 (⟨53872181,88473600,by decide,by decide⟩ : ℚ) (⟨841843,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1435_0_0v (by simp) n1435_0_0t0
private theorem n1435_0_0j1 : SpanFeatureComponent (atomOwner ⟨1435,by decide⟩) 121 (⟨53872181,88473600,by decide,by decide⟩ : ℚ) (⟨841843,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1435_0_0v (by simp) n1435_0_0t1
private theorem n1435_0_0j2 : SpanFeatureComponent (atomOwner ⟨1435,by decide⟩) 121 (⟨53872181,88473600,by decide,by decide⟩ : ℚ) (⟨841843,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1435_0_0v (by simp) n1435_0_0t2
private theorem n1435_0_0j3 : SpanFeatureComponent (atomOwner ⟨1435,by decide⟩) 121 (⟨53872181,88473600,by decide,by decide⟩ : ℚ) (⟨841843,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1435_0_0v (by simp) n1435_0_0t3
private theorem n1435_0_0j5 : SpanFeatureComponent (atomOwner ⟨1435,by decide⟩) 121 (⟨53872181,88473600,by decide,by decide⟩ : ℚ) (⟨841843,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1435_0_0v (by simp) n1435_0_0t5
private theorem n1435_0_0j6 : SpanFeatureComponent (atomOwner ⟨1435,by decide⟩) 121 (⟨53872181,88473600,by decide,by decide⟩ : ℚ) (⟨841843,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1435_0_0v (fun _ => activeSpan121) n1435_0_0t6
private theorem n1435_0_0j7 : SpanFeatureComponent (atomOwner ⟨1435,by decide⟩) 121 (⟨53872181,88473600,by decide,by decide⟩ : ℚ) (⟨841843,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1435_0_0v (by simp) n1435_0_0t7
private theorem n1435_0_0j8 : SpanFeatureComponent (atomOwner ⟨1435,by decide⟩) 121 (⟨53872181,88473600,by decide,by decide⟩ : ℚ) (⟨841843,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1435_0_0v (by simp) n1435_0_0t8
private theorem n1435_0_0j9 : SpanFeatureComponent (atomOwner ⟨1435,by decide⟩) 121 (⟨53872181,88473600,by decide,by decide⟩ : ℚ) (⟨841843,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1435_0_0v (by simp) n1435_0_0t9
private theorem n1435_0_0j4 : SpanFeatureComponent (atomOwner ⟨1435,by decide⟩) 121 (⟨53872181,88473600,by decide,by decide⟩ : ℚ) (⟨841843,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1435_valid endpointValue1436_valid endpointPass1435_4
private theorem n1435_0_0j10 : SpanFeatureComponent (atomOwner ⟨1435,by decide⟩) 121 (⟨53872181,88473600,by decide,by decide⟩ : ℚ) (⟨841843,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1435_valid endpointValue1436_valid endpointPass1435_10
theorem atomReplay1435 : Numerics.SpanFeatureBounds (atomOwner ⟨1435,by decide⟩) (atomSpan ⟨1435,by decide⟩) (atomLeft ⟨1435,by decide⟩) (atomRight ⟨1435,by decide⟩) := by
  have hs : atomSpan ⟨1435,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1435,by decide⟩ = (⟨53872181,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1435,by decide⟩ = (⟨841843,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1435_0_0j0
  · exact n1435_0_0j1
  · exact n1435_0_0j2
  · exact n1435_0_0j3
  · exact n1435_0_0j4
  · exact n1435_0_0j5
  · exact n1435_0_0j6
  · exact n1435_0_0j7
  · exact n1435_0_0j8
  · exact n1435_0_0j9
  · exact n1435_0_0j10
private theorem n1436_0_0j0 : SpanFeatureComponent (atomOwner ⟨1436,by decide⟩) 121 (⟨841843,1382400,by decide,by decide⟩ : ℚ) (⟨1995689,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1436_0_0v (by simp) n1436_0_0t0
private theorem n1436_0_0j1 : SpanFeatureComponent (atomOwner ⟨1436,by decide⟩) 121 (⟨841843,1382400,by decide,by decide⟩ : ℚ) (⟨1995689,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1436_0_0v (by simp) n1436_0_0t1
private theorem n1436_0_0j2 : SpanFeatureComponent (atomOwner ⟨1436,by decide⟩) 121 (⟨841843,1382400,by decide,by decide⟩ : ℚ) (⟨1995689,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1436_0_0v (by simp) n1436_0_0t2
private theorem n1436_0_0j3 : SpanFeatureComponent (atomOwner ⟨1436,by decide⟩) 121 (⟨841843,1382400,by decide,by decide⟩ : ℚ) (⟨1995689,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1436_0_0v (by simp) n1436_0_0t3
private theorem n1436_0_0j5 : SpanFeatureComponent (atomOwner ⟨1436,by decide⟩) 121 (⟨841843,1382400,by decide,by decide⟩ : ℚ) (⟨1995689,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1436_0_0v (by simp) n1436_0_0t5
private theorem n1436_0_0j6 : SpanFeatureComponent (atomOwner ⟨1436,by decide⟩) 121 (⟨841843,1382400,by decide,by decide⟩ : ℚ) (⟨1995689,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1436_0_0v (fun _ => activeSpan121) n1436_0_0t6
private theorem n1436_0_0j7 : SpanFeatureComponent (atomOwner ⟨1436,by decide⟩) 121 (⟨841843,1382400,by decide,by decide⟩ : ℚ) (⟨1995689,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1436_0_0v (by simp) n1436_0_0t7
private theorem n1436_0_0j8 : SpanFeatureComponent (atomOwner ⟨1436,by decide⟩) 121 (⟨841843,1382400,by decide,by decide⟩ : ℚ) (⟨1995689,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1436_0_0v (by simp) n1436_0_0t8
private theorem n1436_0_0j9 : SpanFeatureComponent (atomOwner ⟨1436,by decide⟩) 121 (⟨841843,1382400,by decide,by decide⟩ : ℚ) (⟨1995689,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1436_0_0v (by simp) n1436_0_0t9
private theorem n1436_0_0j4 : SpanFeatureComponent (atomOwner ⟨1436,by decide⟩) 121 (⟨841843,1382400,by decide,by decide⟩ : ℚ) (⟨1995689,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1436_valid endpointValue1437_valid endpointPass1436_4
private theorem n1436_0_0j10 : SpanFeatureComponent (atomOwner ⟨1436,by decide⟩) 121 (⟨841843,1382400,by decide,by decide⟩ : ℚ) (⟨1995689,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1436_valid endpointValue1437_valid endpointPass1436_10
theorem atomReplay1436 : Numerics.SpanFeatureBounds (atomOwner ⟨1436,by decide⟩) (atomSpan ⟨1436,by decide⟩) (atomLeft ⟨1436,by decide⟩) (atomRight ⟨1436,by decide⟩) := by
  have hs : atomSpan ⟨1436,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1436,by decide⟩ = (⟨841843,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1436,by decide⟩ = (⟨1995689,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1436_0_0j0
  · exact n1436_0_0j1
  · exact n1436_0_0j2
  · exact n1436_0_0j3
  · exact n1436_0_0j4
  · exact n1436_0_0j5
  · exact n1436_0_0j6
  · exact n1436_0_0j7
  · exact n1436_0_0j8
  · exact n1436_0_0j9
  · exact n1436_0_0j10
private theorem n1437_0_0j0 : SpanFeatureComponent (atomOwner ⟨1437,by decide⟩) 121 (⟨1995689,3276800,by decide,by decide⟩ : ℚ) (⟨6736141,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1437_0_0v (by simp) n1437_0_0t0
private theorem n1437_0_0j1 : SpanFeatureComponent (atomOwner ⟨1437,by decide⟩) 121 (⟨1995689,3276800,by decide,by decide⟩ : ℚ) (⟨6736141,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1437_0_0v (by simp) n1437_0_0t1
private theorem n1437_0_0j2 : SpanFeatureComponent (atomOwner ⟨1437,by decide⟩) 121 (⟨1995689,3276800,by decide,by decide⟩ : ℚ) (⟨6736141,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1437_0_0v (by simp) n1437_0_0t2
private theorem n1437_0_0j3 : SpanFeatureComponent (atomOwner ⟨1437,by decide⟩) 121 (⟨1995689,3276800,by decide,by decide⟩ : ℚ) (⟨6736141,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1437_0_0v (by simp) n1437_0_0t3
private theorem n1437_0_0j5 : SpanFeatureComponent (atomOwner ⟨1437,by decide⟩) 121 (⟨1995689,3276800,by decide,by decide⟩ : ℚ) (⟨6736141,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1437_0_0v (by simp) n1437_0_0t5
private theorem n1437_0_0j6 : SpanFeatureComponent (atomOwner ⟨1437,by decide⟩) 121 (⟨1995689,3276800,by decide,by decide⟩ : ℚ) (⟨6736141,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1437_0_0v (fun _ => activeSpan121) n1437_0_0t6
private theorem n1437_0_0j7 : SpanFeatureComponent (atomOwner ⟨1437,by decide⟩) 121 (⟨1995689,3276800,by decide,by decide⟩ : ℚ) (⟨6736141,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1437_0_0v (by simp) n1437_0_0t7
private theorem n1437_0_0j8 : SpanFeatureComponent (atomOwner ⟨1437,by decide⟩) 121 (⟨1995689,3276800,by decide,by decide⟩ : ℚ) (⟨6736141,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1437_0_0v (by simp) n1437_0_0t8
private theorem n1437_0_0j9 : SpanFeatureComponent (atomOwner ⟨1437,by decide⟩) 121 (⟨1995689,3276800,by decide,by decide⟩ : ℚ) (⟨6736141,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1437_0_0v (by simp) n1437_0_0t9
private theorem n1437_0_0j4 : SpanFeatureComponent (atomOwner ⟨1437,by decide⟩) 121 (⟨1995689,3276800,by decide,by decide⟩ : ℚ) (⟨6736141,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1437_valid endpointValue1438_valid endpointPass1437_4
private theorem n1437_0_0j10 : SpanFeatureComponent (atomOwner ⟨1437,by decide⟩) 121 (⟨1995689,3276800,by decide,by decide⟩ : ℚ) (⟨6736141,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1437_valid endpointValue1438_valid endpointPass1437_10
theorem atomReplay1437 : Numerics.SpanFeatureBounds (atomOwner ⟨1437,by decide⟩) (atomSpan ⟨1437,by decide⟩) (atomLeft ⟨1437,by decide⟩) (atomRight ⟨1437,by decide⟩) := by
  have hs : atomSpan ⟨1437,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1437,by decide⟩ = (⟨1995689,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1437,by decide⟩ = (⟨6736141,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1437_0_0j0
  · exact n1437_0_0j1
  · exact n1437_0_0j2
  · exact n1437_0_0j3
  · exact n1437_0_0j4
  · exact n1437_0_0j5
  · exact n1437_0_0j6
  · exact n1437_0_0j7
  · exact n1437_0_0j8
  · exact n1437_0_0j9
  · exact n1437_0_0j10
private theorem n1438_0_0j0 : SpanFeatureComponent (atomOwner ⟨1438,by decide⟩) 121 (⟨6736141,11059200,by decide,by decide⟩ : ℚ) (⟨53894521,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1438_0_0v (by simp) n1438_0_0t0
private theorem n1438_0_0j1 : SpanFeatureComponent (atomOwner ⟨1438,by decide⟩) 121 (⟨6736141,11059200,by decide,by decide⟩ : ℚ) (⟨53894521,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1438_0_0v (by simp) n1438_0_0t1
private theorem n1438_0_0j2 : SpanFeatureComponent (atomOwner ⟨1438,by decide⟩) 121 (⟨6736141,11059200,by decide,by decide⟩ : ℚ) (⟨53894521,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1438_0_0v (by simp) n1438_0_0t2
private theorem n1438_0_0j3 : SpanFeatureComponent (atomOwner ⟨1438,by decide⟩) 121 (⟨6736141,11059200,by decide,by decide⟩ : ℚ) (⟨53894521,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1438_0_0v (by simp) n1438_0_0t3
private theorem n1438_0_0j5 : SpanFeatureComponent (atomOwner ⟨1438,by decide⟩) 121 (⟨6736141,11059200,by decide,by decide⟩ : ℚ) (⟨53894521,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1438_0_0v (by simp) n1438_0_0t5
private theorem n1438_0_0j6 : SpanFeatureComponent (atomOwner ⟨1438,by decide⟩) 121 (⟨6736141,11059200,by decide,by decide⟩ : ℚ) (⟨53894521,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1438_0_0v (fun _ => activeSpan121) n1438_0_0t6
private theorem n1438_0_0j7 : SpanFeatureComponent (atomOwner ⟨1438,by decide⟩) 121 (⟨6736141,11059200,by decide,by decide⟩ : ℚ) (⟨53894521,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1438_0_0v (by simp) n1438_0_0t7
private theorem n1438_0_0j8 : SpanFeatureComponent (atomOwner ⟨1438,by decide⟩) 121 (⟨6736141,11059200,by decide,by decide⟩ : ℚ) (⟨53894521,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1438_0_0v (by simp) n1438_0_0t8
private theorem n1438_0_0j9 : SpanFeatureComponent (atomOwner ⟨1438,by decide⟩) 121 (⟨6736141,11059200,by decide,by decide⟩ : ℚ) (⟨53894521,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1438_0_0v (by simp) n1438_0_0t9
private theorem n1438_0_0j4 : SpanFeatureComponent (atomOwner ⟨1438,by decide⟩) 121 (⟨6736141,11059200,by decide,by decide⟩ : ℚ) (⟨53894521,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1438_valid endpointValue1439_valid endpointPass1438_4
private theorem n1438_0_0j10 : SpanFeatureComponent (atomOwner ⟨1438,by decide⟩) 121 (⟨6736141,11059200,by decide,by decide⟩ : ℚ) (⟨53894521,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1438_valid endpointValue1439_valid endpointPass1438_10
theorem atomReplay1438 : Numerics.SpanFeatureBounds (atomOwner ⟨1438,by decide⟩) (atomSpan ⟨1438,by decide⟩) (atomLeft ⟨1438,by decide⟩) (atomRight ⟨1438,by decide⟩) := by
  have hs : atomSpan ⟨1438,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1438,by decide⟩ = (⟨6736141,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1438,by decide⟩ = (⟨53894521,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1438_0_0j0
  · exact n1438_0_0j1
  · exact n1438_0_0j2
  · exact n1438_0_0j3
  · exact n1438_0_0j4
  · exact n1438_0_0j5
  · exact n1438_0_0j6
  · exact n1438_0_0j7
  · exact n1438_0_0j8
  · exact n1438_0_0j9
  · exact n1438_0_0j10
private theorem n1439_0_0j0 : SpanFeatureComponent (atomOwner ⟨1439,by decide⟩) 121 (⟨53894521,88473600,by decide,by decide⟩ : ℚ) (⟨3899,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1439_0_0v (by simp) n1439_0_0t0
private theorem n1439_0_0j1 : SpanFeatureComponent (atomOwner ⟨1439,by decide⟩) 121 (⟨53894521,88473600,by decide,by decide⟩ : ℚ) (⟨3899,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1439_0_0v (by simp) n1439_0_0t1
private theorem n1439_0_0j2 : SpanFeatureComponent (atomOwner ⟨1439,by decide⟩) 121 (⟨53894521,88473600,by decide,by decide⟩ : ℚ) (⟨3899,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1439_0_0v (by simp) n1439_0_0t2
private theorem n1439_0_0j3 : SpanFeatureComponent (atomOwner ⟨1439,by decide⟩) 121 (⟨53894521,88473600,by decide,by decide⟩ : ℚ) (⟨3899,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1439_0_0v (by simp) n1439_0_0t3
private theorem n1439_0_0j5 : SpanFeatureComponent (atomOwner ⟨1439,by decide⟩) 121 (⟨53894521,88473600,by decide,by decide⟩ : ℚ) (⟨3899,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1439_0_0v (by simp) n1439_0_0t5
private theorem n1439_0_0j6 : SpanFeatureComponent (atomOwner ⟨1439,by decide⟩) 121 (⟨53894521,88473600,by decide,by decide⟩ : ℚ) (⟨3899,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1439_0_0v (fun _ => activeSpan121) n1439_0_0t6
private theorem n1439_0_0j7 : SpanFeatureComponent (atomOwner ⟨1439,by decide⟩) 121 (⟨53894521,88473600,by decide,by decide⟩ : ℚ) (⟨3899,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1439_0_0v (by simp) n1439_0_0t7
private theorem n1439_0_0j8 : SpanFeatureComponent (atomOwner ⟨1439,by decide⟩) 121 (⟨53894521,88473600,by decide,by decide⟩ : ℚ) (⟨3899,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1439_0_0v (by simp) n1439_0_0t8
private theorem n1439_0_0j9 : SpanFeatureComponent (atomOwner ⟨1439,by decide⟩) 121 (⟨53894521,88473600,by decide,by decide⟩ : ℚ) (⟨3899,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1439_0_0v (by simp) n1439_0_0t9
private theorem n1439_0_0j4 : SpanFeatureComponent (atomOwner ⟨1439,by decide⟩) 121 (⟨53894521,88473600,by decide,by decide⟩ : ℚ) (⟨3899,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1439_valid endpointValue1440_valid endpointPass1439_4
private theorem n1439_0_0j10 : SpanFeatureComponent (atomOwner ⟨1439,by decide⟩) 121 (⟨53894521,88473600,by decide,by decide⟩ : ℚ) (⟨3899,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1439_valid endpointValue1440_valid endpointPass1439_10
theorem atomReplay1439 : Numerics.SpanFeatureBounds (atomOwner ⟨1439,by decide⟩) (atomSpan ⟨1439,by decide⟩) (atomLeft ⟨1439,by decide⟩) (atomRight ⟨1439,by decide⟩) := by
  have hs : atomSpan ⟨1439,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1439,by decide⟩ = (⟨53894521,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1439,by decide⟩ = (⟨3899,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1439_0_0j0
  · exact n1439_0_0j1
  · exact n1439_0_0j2
  · exact n1439_0_0j3
  · exact n1439_0_0j4
  · exact n1439_0_0j5
  · exact n1439_0_0j6
  · exact n1439_0_0j7
  · exact n1439_0_0j8
  · exact n1439_0_0j9
  · exact n1439_0_0j10

theorem replayPart44 : CoversIndices AtomReplayed 1408 1440 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1408 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1408
  · intro h
    exact atomReplay1409
  · intro h
    exact atomReplay1410
  · intro h
    exact atomReplay1411
  · intro h
    exact atomReplay1412
  · intro h
    exact atomReplay1413
  · intro h
    exact atomReplay1414
  · intro h
    exact atomReplay1415
  · intro h
    exact atomReplay1416
  · intro h
    exact atomReplay1417
  · intro h
    exact atomReplay1418
  · intro h
    exact atomReplay1419
  · intro h
    exact atomReplay1420
  · intro h
    exact atomReplay1421
  · intro h
    exact atomReplay1422
  · intro h
    exact atomReplay1423
  · intro h
    exact atomReplay1424
  · intro h
    exact atomReplay1425
  · intro h
    exact atomReplay1426
  · intro h
    exact atomReplay1427
  · intro h
    exact atomReplay1428
  · intro h
    exact atomReplay1429
  · intro h
    exact atomReplay1430
  · intro h
    exact atomReplay1431
  · intro h
    exact atomReplay1432
  · intro h
    exact atomReplay1433
  · intro h
    exact atomReplay1434
  · intro h
    exact atomReplay1435
  · intro h
    exact atomReplay1436
  · intro h
    exact atomReplay1437
  · intro h
    exact atomReplay1438
  · intro h
    exact atomReplay1439
end Frankl.CertificateFeature
