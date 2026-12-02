import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part327
import Frankl.CertificateFeatureReplay.Part325
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10464_0_0j0 : SpanFeatureComponent (atomOwner ⟨10464,by decide⟩) 137 (⟨3595939,5242880,by decide,by decide⟩ : ℚ) (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10464_0_0v (by simp) n10464_0_0t0
private theorem n10464_0_0j1 : SpanFeatureComponent (atomOwner ⟨10464,by decide⟩) 137 (⟨3595939,5242880,by decide,by decide⟩ : ℚ) (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10464_0_0v (by simp) n10464_0_0t1
private theorem n10464_0_0j2 : SpanFeatureComponent (atomOwner ⟨10464,by decide⟩) 137 (⟨3595939,5242880,by decide,by decide⟩ : ℚ) (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10464_0_0v (by simp) n10464_0_0t2
private theorem n10464_0_0j3 : SpanFeatureComponent (atomOwner ⟨10464,by decide⟩) 137 (⟨3595939,5242880,by decide,by decide⟩ : ℚ) (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10464_0_0v (by simp) n10464_0_0t3
private theorem n10464_0_0j5 : SpanFeatureComponent (atomOwner ⟨10464,by decide⟩) 137 (⟨3595939,5242880,by decide,by decide⟩ : ℚ) (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10464_0_0v (by simp) n10464_0_0t5
private theorem n10464_0_0j6 : SpanFeatureComponent (atomOwner ⟨10464,by decide⟩) 137 (⟨3595939,5242880,by decide,by decide⟩ : ℚ) (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10464_0_0v (fun _ => activeSpan137) n10464_0_0t6
private theorem n10464_0_0j7 : SpanFeatureComponent (atomOwner ⟨10464,by decide⟩) 137 (⟨3595939,5242880,by decide,by decide⟩ : ℚ) (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10464_0_0v (by simp) n10464_0_0t7
private theorem n10464_0_0j8 : SpanFeatureComponent (atomOwner ⟨10464,by decide⟩) 137 (⟨3595939,5242880,by decide,by decide⟩ : ℚ) (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10464_0_0v (by simp) n10464_0_0t8
private theorem n10464_0_0j9 : SpanFeatureComponent (atomOwner ⟨10464,by decide⟩) 137 (⟨3595939,5242880,by decide,by decide⟩ : ℚ) (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10464_0_0v (by simp) n10464_0_0t9
private theorem n10464_0_0j4 : SpanFeatureComponent (atomOwner ⟨10464,by decide⟩) 137 (⟨3595939,5242880,by decide,by decide⟩ : ℚ) (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10464_valid endpointValue10465_valid endpointPass10464_4
private theorem n10464_0_0j10 : SpanFeatureComponent (atomOwner ⟨10464,by decide⟩) 137 (⟨3595939,5242880,by decide,by decide⟩ : ℚ) (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10464_valid endpointValue10465_valid endpointPass10464_10
theorem atomReplay10464 : Numerics.SpanFeatureBounds (atomOwner ⟨10464,by decide⟩) (atomSpan ⟨10464,by decide⟩) (atomLeft ⟨10464,by decide⟩) (atomRight ⟨10464,by decide⟩) := by
  have hs : atomSpan ⟨10464,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10464,by decide⟩ = (⟨3595939,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10464,by decide⟩ = (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10464_0_0j0
  · exact n10464_0_0j1
  · exact n10464_0_0j2
  · exact n10464_0_0j3
  · exact n10464_0_0j4
  · exact n10464_0_0j5
  · exact n10464_0_0j6
  · exact n10464_0_0j7
  · exact n10464_0_0j8
  · exact n10464_0_0j9
  · exact n10464_0_0j10
private theorem n10465_0_0j0 : SpanFeatureComponent (atomOwner ⟨10465,by decide⟩) 137 (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10465_0_0v (by simp) n10465_0_0t0
private theorem n10465_0_0j1 : SpanFeatureComponent (atomOwner ⟨10465,by decide⟩) 137 (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10465_0_0v (by simp) n10465_0_0t1
private theorem n10465_0_0j2 : SpanFeatureComponent (atomOwner ⟨10465,by decide⟩) 137 (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10465_0_0v (by simp) n10465_0_0t2
private theorem n10465_0_0j3 : SpanFeatureComponent (atomOwner ⟨10465,by decide⟩) 137 (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10465_0_0v (by simp) n10465_0_0t3
private theorem n10465_0_0j5 : SpanFeatureComponent (atomOwner ⟨10465,by decide⟩) 137 (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10465_0_0v (by simp) n10465_0_0t5
private theorem n10465_0_0j6 : SpanFeatureComponent (atomOwner ⟨10465,by decide⟩) 137 (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10465_0_0v (fun _ => activeSpan137) n10465_0_0t6
private theorem n10465_0_0j7 : SpanFeatureComponent (atomOwner ⟨10465,by decide⟩) 137 (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10465_0_0v (by simp) n10465_0_0t7
private theorem n10465_0_0j8 : SpanFeatureComponent (atomOwner ⟨10465,by decide⟩) 137 (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10465_0_0v (by simp) n10465_0_0t8
private theorem n10465_0_0j9 : SpanFeatureComponent (atomOwner ⟨10465,by decide⟩) 137 (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10465_0_0v (by simp) n10465_0_0t9
private theorem n10465_0_0j4 : SpanFeatureComponent (atomOwner ⟨10465,by decide⟩) 137 (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10465_valid endpointValue10466_valid endpointPass10465_4
private theorem n10465_0_0j10 : SpanFeatureComponent (atomOwner ⟨10465,by decide⟩) 137 (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10465_valid endpointValue10466_valid endpointPass10465_10
theorem atomReplay10465 : Numerics.SpanFeatureBounds (atomOwner ⟨10465,by decide⟩) (atomSpan ⟨10465,by decide⟩) (atomLeft ⟨10465,by decide⟩) (atomRight ⟨10465,by decide⟩) := by
  have hs : atomSpan ⟨10465,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10465,by decide⟩ = (⟨31069258667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10465,by decide⟩ = (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10465_0_0j0
  · exact n10465_0_0j1
  · exact n10465_0_0j2
  · exact n10465_0_0j3
  · exact n10465_0_0j4
  · exact n10465_0_0j5
  · exact n10465_0_0j6
  · exact n10465_0_0j7
  · exact n10465_0_0j8
  · exact n10465_0_0j9
  · exact n10465_0_0j10
private theorem n10466_0_0j0 : SpanFeatureComponent (atomOwner ⟨10466,by decide⟩) 137 (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10466_0_0v (by simp) n10466_0_0t0
private theorem n10466_0_0j1 : SpanFeatureComponent (atomOwner ⟨10466,by decide⟩) 137 (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10466_0_0v (by simp) n10466_0_0t1
private theorem n10466_0_0j2 : SpanFeatureComponent (atomOwner ⟨10466,by decide⟩) 137 (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10466_0_0v (by simp) n10466_0_0t2
private theorem n10466_0_0j3 : SpanFeatureComponent (atomOwner ⟨10466,by decide⟩) 137 (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10466_0_0v (by simp) n10466_0_0t3
private theorem n10466_0_0j5 : SpanFeatureComponent (atomOwner ⟨10466,by decide⟩) 137 (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10466_0_0v (by simp) n10466_0_0t5
private theorem n10466_0_0j6 : SpanFeatureComponent (atomOwner ⟨10466,by decide⟩) 137 (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10466_0_0v (fun _ => activeSpan137) n10466_0_0t6
private theorem n10466_0_0j7 : SpanFeatureComponent (atomOwner ⟨10466,by decide⟩) 137 (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10466_0_0v (by simp) n10466_0_0t7
private theorem n10466_0_0j8 : SpanFeatureComponent (atomOwner ⟨10466,by decide⟩) 137 (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10466_0_0v (by simp) n10466_0_0t8
private theorem n10466_0_0j9 : SpanFeatureComponent (atomOwner ⟨10466,by decide⟩) 137 (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10466_0_0v (by simp) n10466_0_0t9
private theorem n10466_0_0j4 : SpanFeatureComponent (atomOwner ⟨10466,by decide⟩) 137 (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10466_valid endpointValue10467_valid endpointPass10466_4
private theorem n10466_0_0j10 : SpanFeatureComponent (atomOwner ⟨10466,by decide⟩) 137 (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10466_valid endpointValue10467_valid endpointPass10466_10
theorem atomReplay10466 : Numerics.SpanFeatureBounds (atomOwner ⟨10466,by decide⟩) (atomSpan ⟨10466,by decide⟩) (atomLeft ⟨10466,by decide⟩) (atomRight ⟨10466,by decide⟩) := by
  have hs : atomSpan ⟨10466,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10466,by decide⟩ = (⟨3883700681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10466,by decide⟩ = (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10466_0_0j0
  · exact n10466_0_0j1
  · exact n10466_0_0j2
  · exact n10466_0_0j3
  · exact n10466_0_0j4
  · exact n10466_0_0j5
  · exact n10466_0_0j6
  · exact n10466_0_0j7
  · exact n10466_0_0j8
  · exact n10466_0_0j9
  · exact n10466_0_0j10
private theorem n10467_0_0j0 : SpanFeatureComponent (atomOwner ⟨10467,by decide⟩) 137 (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) (⟨7585523,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10467_0_0v (by simp) n10467_0_0t0
private theorem n10467_0_0j1 : SpanFeatureComponent (atomOwner ⟨10467,by decide⟩) 137 (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) (⟨7585523,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10467_0_0v (by simp) n10467_0_0t1
private theorem n10467_0_0j2 : SpanFeatureComponent (atomOwner ⟨10467,by decide⟩) 137 (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) (⟨7585523,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10467_0_0v (by simp) n10467_0_0t2
private theorem n10467_0_0j3 : SpanFeatureComponent (atomOwner ⟨10467,by decide⟩) 137 (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) (⟨7585523,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10467_0_0v (by simp) n10467_0_0t3
private theorem n10467_0_0j5 : SpanFeatureComponent (atomOwner ⟨10467,by decide⟩) 137 (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) (⟨7585523,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10467_0_0v (by simp) n10467_0_0t5
private theorem n10467_0_0j6 : SpanFeatureComponent (atomOwner ⟨10467,by decide⟩) 137 (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) (⟨7585523,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10467_0_0v (fun _ => activeSpan137) n10467_0_0t6
private theorem n10467_0_0j7 : SpanFeatureComponent (atomOwner ⟨10467,by decide⟩) 137 (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) (⟨7585523,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10467_0_0v (by simp) n10467_0_0t7
private theorem n10467_0_0j8 : SpanFeatureComponent (atomOwner ⟨10467,by decide⟩) 137 (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) (⟨7585523,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10467_0_0v (by simp) n10467_0_0t8
private theorem n10467_0_0j9 : SpanFeatureComponent (atomOwner ⟨10467,by decide⟩) 137 (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) (⟨7585523,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10467_0_0v (by simp) n10467_0_0t9
private theorem n10467_0_0j4 : SpanFeatureComponent (atomOwner ⟨10467,by decide⟩) 137 (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) (⟨7585523,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10467_valid endpointValue10468_valid endpointPass10467_4
private theorem n10467_0_0j10 : SpanFeatureComponent (atomOwner ⟨10467,by decide⟩) 137 (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) (⟨7585523,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10467_valid endpointValue10468_valid endpointPass10467_10
theorem atomReplay10467 : Numerics.SpanFeatureBounds (atomOwner ⟨10467,by decide⟩) (atomSpan ⟨10467,by decide⟩) (atomLeft ⟨10467,by decide⟩) (atomRight ⟨10467,by decide⟩) := by
  have hs : atomSpan ⟨10467,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10467,by decide⟩ = (⟨1150739011,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10467,by decide⟩ = (⟨7585523,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10467_0_0j0
  · exact n10467_0_0j1
  · exact n10467_0_0j2
  · exact n10467_0_0j3
  · exact n10467_0_0j4
  · exact n10467_0_0j5
  · exact n10467_0_0j6
  · exact n10467_0_0j7
  · exact n10467_0_0j8
  · exact n10467_0_0j9
  · exact n10467_0_0j10
private theorem n10468_0_0j0 : SpanFeatureComponent (atomOwner ⟨10468,by decide⟩) 137 (⟨7585523,11059200,by decide,by decide⟩ : ℚ) (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10468_0_0v (by simp) n10468_0_0t0
private theorem n10468_0_0j1 : SpanFeatureComponent (atomOwner ⟨10468,by decide⟩) 137 (⟨7585523,11059200,by decide,by decide⟩ : ℚ) (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10468_0_0v (by simp) n10468_0_0t1
private theorem n10468_0_0j2 : SpanFeatureComponent (atomOwner ⟨10468,by decide⟩) 137 (⟨7585523,11059200,by decide,by decide⟩ : ℚ) (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10468_0_0v (by simp) n10468_0_0t2
private theorem n10468_0_0j3 : SpanFeatureComponent (atomOwner ⟨10468,by decide⟩) 137 (⟨7585523,11059200,by decide,by decide⟩ : ℚ) (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10468_0_0v (by simp) n10468_0_0t3
private theorem n10468_0_0j5 : SpanFeatureComponent (atomOwner ⟨10468,by decide⟩) 137 (⟨7585523,11059200,by decide,by decide⟩ : ℚ) (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10468_0_0v (by simp) n10468_0_0t5
private theorem n10468_0_0j6 : SpanFeatureComponent (atomOwner ⟨10468,by decide⟩) 137 (⟨7585523,11059200,by decide,by decide⟩ : ℚ) (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10468_0_0v (fun _ => activeSpan137) n10468_0_0t6
private theorem n10468_0_0j7 : SpanFeatureComponent (atomOwner ⟨10468,by decide⟩) 137 (⟨7585523,11059200,by decide,by decide⟩ : ℚ) (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10468_0_0v (by simp) n10468_0_0t7
private theorem n10468_0_0j8 : SpanFeatureComponent (atomOwner ⟨10468,by decide⟩) 137 (⟨7585523,11059200,by decide,by decide⟩ : ℚ) (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10468_0_0v (by simp) n10468_0_0t8
private theorem n10468_0_0j9 : SpanFeatureComponent (atomOwner ⟨10468,by decide⟩) 137 (⟨7585523,11059200,by decide,by decide⟩ : ℚ) (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10468_0_0v (by simp) n10468_0_0t9
private theorem n10468_0_0j4 : SpanFeatureComponent (atomOwner ⟨10468,by decide⟩) 137 (⟨7585523,11059200,by decide,by decide⟩ : ℚ) (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10468_valid endpointValue10469_valid endpointPass10468_4
private theorem n10468_0_0j10 : SpanFeatureComponent (atomOwner ⟨10468,by decide⟩) 137 (⟨7585523,11059200,by decide,by decide⟩ : ℚ) (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10468_valid endpointValue10469_valid endpointPass10468_10
theorem atomReplay10468 : Numerics.SpanFeatureBounds (atomOwner ⟨10468,by decide⟩) (atomSpan ⟨10468,by decide⟩) (atomLeft ⟨10468,by decide⟩) (atomRight ⟨10468,by decide⟩) := by
  have hs : atomSpan ⟨10468,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10468,by decide⟩ = (⟨7585523,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10468,by decide⟩ = (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10468_0_0j0
  · exact n10468_0_0j1
  · exact n10468_0_0j2
  · exact n10468_0_0j3
  · exact n10468_0_0j4
  · exact n10468_0_0j5
  · exact n10468_0_0j6
  · exact n10468_0_0j7
  · exact n10468_0_0j8
  · exact n10468_0_0j9
  · exact n10468_0_0j10
private theorem n10469_0_0j0 : SpanFeatureComponent (atomOwner ⟨10469,by decide⟩) 137 (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) (⟨143847237,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10469_0_0v (by simp) n10469_0_0t0
private theorem n10469_0_0j1 : SpanFeatureComponent (atomOwner ⟨10469,by decide⟩) 137 (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) (⟨143847237,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10469_0_0v (by simp) n10469_0_0t1
private theorem n10469_0_0j2 : SpanFeatureComponent (atomOwner ⟨10469,by decide⟩) 137 (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) (⟨143847237,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10469_0_0v (by simp) n10469_0_0t2
private theorem n10469_0_0j3 : SpanFeatureComponent (atomOwner ⟨10469,by decide⟩) 137 (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) (⟨143847237,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10469_0_0v (by simp) n10469_0_0t3
private theorem n10469_0_0j5 : SpanFeatureComponent (atomOwner ⟨10469,by decide⟩) 137 (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) (⟨143847237,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10469_0_0v (by simp) n10469_0_0t5
private theorem n10469_0_0j6 : SpanFeatureComponent (atomOwner ⟨10469,by decide⟩) 137 (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) (⟨143847237,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10469_0_0v (fun _ => activeSpan137) n10469_0_0t6
private theorem n10469_0_0j7 : SpanFeatureComponent (atomOwner ⟨10469,by decide⟩) 137 (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) (⟨143847237,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10469_0_0v (by simp) n10469_0_0t7
private theorem n10469_0_0j8 : SpanFeatureComponent (atomOwner ⟨10469,by decide⟩) 137 (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) (⟨143847237,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10469_0_0v (by simp) n10469_0_0t8
private theorem n10469_0_0j9 : SpanFeatureComponent (atomOwner ⟨10469,by decide⟩) 137 (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) (⟨143847237,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10469_0_0v (by simp) n10469_0_0t9
private theorem n10469_0_0j4 : SpanFeatureComponent (atomOwner ⟨10469,by decide⟩) 137 (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) (⟨143847237,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10469_valid endpointValue10470_valid endpointPass10469_4
private theorem n10469_0_0j10 : SpanFeatureComponent (atomOwner ⟨10469,by decide⟩) 137 (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) (⟨143847237,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10469_valid endpointValue10470_valid endpointPass10469_10
theorem atomReplay10469 : Numerics.SpanFeatureBounds (atomOwner ⟨10469,by decide⟩) (atomSpan ⟨10469,by decide⟩) (atomLeft ⟨10469,by decide⟩) (atomRight ⟨10469,by decide⟩) := by
  have hs : atomSpan ⟨10469,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10469,by decide⟩ = (⟨1242826087,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10469,by decide⟩ = (⟨143847237,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10469_0_0j0
  · exact n10469_0_0j1
  · exact n10469_0_0j2
  · exact n10469_0_0j3
  · exact n10469_0_0j4
  · exact n10469_0_0j5
  · exact n10469_0_0j6
  · exact n10469_0_0j7
  · exact n10469_0_0j8
  · exact n10469_0_0j9
  · exact n10469_0_0j10
private theorem n10470_0_0j0 : SpanFeatureComponent (atomOwner ⟨10470,by decide⟩) 137 (⟨143847237,209715200,by decide,by decide⟩ : ℚ) (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10470_0_0v (by simp) n10470_0_0t0
private theorem n10470_0_0j1 : SpanFeatureComponent (atomOwner ⟨10470,by decide⟩) 137 (⟨143847237,209715200,by decide,by decide⟩ : ℚ) (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10470_0_0v (by simp) n10470_0_0t1
private theorem n10470_0_0j2 : SpanFeatureComponent (atomOwner ⟨10470,by decide⟩) 137 (⟨143847237,209715200,by decide,by decide⟩ : ℚ) (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10470_0_0v (by simp) n10470_0_0t2
private theorem n10470_0_0j3 : SpanFeatureComponent (atomOwner ⟨10470,by decide⟩) 137 (⟨143847237,209715200,by decide,by decide⟩ : ℚ) (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10470_0_0v (by simp) n10470_0_0t3
private theorem n10470_0_0j5 : SpanFeatureComponent (atomOwner ⟨10470,by decide⟩) 137 (⟨143847237,209715200,by decide,by decide⟩ : ℚ) (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10470_0_0v (by simp) n10470_0_0t5
private theorem n10470_0_0j6 : SpanFeatureComponent (atomOwner ⟨10470,by decide⟩) 137 (⟨143847237,209715200,by decide,by decide⟩ : ℚ) (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10470_0_0v (fun _ => activeSpan137) n10470_0_0t6
private theorem n10470_0_0j7 : SpanFeatureComponent (atomOwner ⟨10470,by decide⟩) 137 (⟨143847237,209715200,by decide,by decide⟩ : ℚ) (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10470_0_0v (by simp) n10470_0_0t7
private theorem n10470_0_0j8 : SpanFeatureComponent (atomOwner ⟨10470,by decide⟩) 137 (⟨143847237,209715200,by decide,by decide⟩ : ℚ) (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10470_0_0v (by simp) n10470_0_0t8
private theorem n10470_0_0j9 : SpanFeatureComponent (atomOwner ⟨10470,by decide⟩) 137 (⟨143847237,209715200,by decide,by decide⟩ : ℚ) (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10470_0_0v (by simp) n10470_0_0t9
private theorem n10470_0_0j4 : SpanFeatureComponent (atomOwner ⟨10470,by decide⟩) 137 (⟨143847237,209715200,by decide,by decide⟩ : ℚ) (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10470_valid endpointValue10471_valid endpointPass10470_4
private theorem n10470_0_0j10 : SpanFeatureComponent (atomOwner ⟨10470,by decide⟩) 137 (⟨143847237,209715200,by decide,by decide⟩ : ℚ) (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10470_valid endpointValue10471_valid endpointPass10470_10
theorem atomReplay10470 : Numerics.SpanFeatureBounds (atomOwner ⟨10470,by decide⟩) (atomSpan ⟨10470,by decide⟩) (atomLeft ⟨10470,by decide⟩) (atomRight ⟨10470,by decide⟩) := by
  have hs : atomSpan ⟨10470,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10470,by decide⟩ = (⟨143847237,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10470,by decide⟩ = (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10470_0_0j0
  · exact n10470_0_0j1
  · exact n10470_0_0j2
  · exact n10470_0_0j3
  · exact n10470_0_0j4
  · exact n10470_0_0j5
  · exact n10470_0_0j6
  · exact n10470_0_0j7
  · exact n10470_0_0j8
  · exact n10470_0_0j9
  · exact n10470_0_0j10
private theorem n10471_0_0j0 : SpanFeatureComponent (atomOwner ⟨10471,by decide⟩) 137 (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) (⟨485495443,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10471_0_0v (by simp) n10471_0_0t0
private theorem n10471_0_0j1 : SpanFeatureComponent (atomOwner ⟨10471,by decide⟩) 137 (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) (⟨485495443,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10471_0_0v (by simp) n10471_0_0t1
private theorem n10471_0_0j2 : SpanFeatureComponent (atomOwner ⟨10471,by decide⟩) 137 (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) (⟨485495443,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10471_0_0v (by simp) n10471_0_0t2
private theorem n10471_0_0j3 : SpanFeatureComponent (atomOwner ⟨10471,by decide⟩) 137 (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) (⟨485495443,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10471_0_0v (by simp) n10471_0_0t3
private theorem n10471_0_0j5 : SpanFeatureComponent (atomOwner ⟨10471,by decide⟩) 137 (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) (⟨485495443,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10471_0_0v (by simp) n10471_0_0t5
private theorem n10471_0_0j6 : SpanFeatureComponent (atomOwner ⟨10471,by decide⟩) 137 (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) (⟨485495443,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10471_0_0v (fun _ => activeSpan137) n10471_0_0t6
private theorem n10471_0_0j7 : SpanFeatureComponent (atomOwner ⟨10471,by decide⟩) 137 (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) (⟨485495443,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10471_0_0v (by simp) n10471_0_0t7
private theorem n10471_0_0j8 : SpanFeatureComponent (atomOwner ⟨10471,by decide⟩) 137 (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) (⟨485495443,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10471_0_0v (by simp) n10471_0_0t8
private theorem n10471_0_0j9 : SpanFeatureComponent (atomOwner ⟨10471,by decide⟩) 137 (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) (⟨485495443,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10471_0_0v (by simp) n10471_0_0t9
private theorem n10471_0_0j4 : SpanFeatureComponent (atomOwner ⟨10471,by decide⟩) 137 (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) (⟨485495443,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10471_valid endpointValue10472_valid endpointPass10471_4
private theorem n10471_0_0j10 : SpanFeatureComponent (atomOwner ⟨10471,by decide⟩) 137 (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) (⟨485495443,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10471_valid endpointValue10472_valid endpointPass10471_10
theorem atomReplay10471 : Numerics.SpanFeatureBounds (atomOwner ⟨10471,by decide⟩) (atomSpan ⟨10471,by decide⟩) (atomLeft ⟨10471,by decide⟩) (atomRight ⟨10471,by decide⟩) := by
  have hs : atomSpan ⟨10471,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10471,by decide⟩ = (⟨31071355253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10471,by decide⟩ = (⟨485495443,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10471_0_0j0
  · exact n10471_0_0j1
  · exact n10471_0_0j2
  · exact n10471_0_0j3
  · exact n10471_0_0j4
  · exact n10471_0_0j5
  · exact n10471_0_0j6
  · exact n10471_0_0j7
  · exact n10471_0_0j8
  · exact n10471_0_0j9
  · exact n10471_0_0j10
private theorem n10472_0_0j0 : SpanFeatureComponent (atomOwner ⟨10472,by decide⟩) 137 (⟨485495443,707788800,by decide,by decide⟩ : ℚ) (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10472_0_0v (by simp) n10472_0_0t0
private theorem n10472_0_0j1 : SpanFeatureComponent (atomOwner ⟨10472,by decide⟩) 137 (⟨485495443,707788800,by decide,by decide⟩ : ℚ) (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10472_0_0v (by simp) n10472_0_0t1
private theorem n10472_0_0j2 : SpanFeatureComponent (atomOwner ⟨10472,by decide⟩) 137 (⟨485495443,707788800,by decide,by decide⟩ : ℚ) (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10472_0_0v (by simp) n10472_0_0t2
private theorem n10472_0_0j3 : SpanFeatureComponent (atomOwner ⟨10472,by decide⟩) 137 (⟨485495443,707788800,by decide,by decide⟩ : ℚ) (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10472_0_0v (by simp) n10472_0_0t3
private theorem n10472_0_0j5 : SpanFeatureComponent (atomOwner ⟨10472,by decide⟩) 137 (⟨485495443,707788800,by decide,by decide⟩ : ℚ) (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10472_0_0v (by simp) n10472_0_0t5
private theorem n10472_0_0j6 : SpanFeatureComponent (atomOwner ⟨10472,by decide⟩) 137 (⟨485495443,707788800,by decide,by decide⟩ : ℚ) (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10472_0_0v (fun _ => activeSpan137) n10472_0_0t6
private theorem n10472_0_0j7 : SpanFeatureComponent (atomOwner ⟨10472,by decide⟩) 137 (⟨485495443,707788800,by decide,by decide⟩ : ℚ) (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10472_0_0v (by simp) n10472_0_0t7
private theorem n10472_0_0j8 : SpanFeatureComponent (atomOwner ⟨10472,by decide⟩) 137 (⟨485495443,707788800,by decide,by decide⟩ : ℚ) (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10472_0_0v (by simp) n10472_0_0t8
private theorem n10472_0_0j9 : SpanFeatureComponent (atomOwner ⟨10472,by decide⟩) 137 (⟨485495443,707788800,by decide,by decide⟩ : ℚ) (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10472_0_0v (by simp) n10472_0_0t9
private theorem n10472_0_0j4 : SpanFeatureComponent (atomOwner ⟨10472,by decide⟩) 137 (⟨485495443,707788800,by decide,by decide⟩ : ℚ) (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10472_valid endpointValue10473_valid endpointPass10472_4
private theorem n10472_0_0j10 : SpanFeatureComponent (atomOwner ⟨10472,by decide⟩) 137 (⟨485495443,707788800,by decide,by decide⟩ : ℚ) (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10472_valid endpointValue10473_valid endpointPass10472_10
theorem atomReplay10472 : Numerics.SpanFeatureBounds (atomOwner ⟨10472,by decide⟩) (atomSpan ⟨10472,by decide⟩) (atomLeft ⟨10472,by decide⟩) (atomRight ⟨10472,by decide⟩) := by
  have hs : atomSpan ⟨10472,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10472,by decide⟩ = (⟨485495443,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10472,by decide⟩ = (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10472_0_0j0
  · exact n10472_0_0j1
  · exact n10472_0_0j2
  · exact n10472_0_0j3
  · exact n10472_0_0j4
  · exact n10472_0_0j5
  · exact n10472_0_0j6
  · exact n10472_0_0j7
  · exact n10472_0_0j8
  · exact n10472_0_0j9
  · exact n10472_0_0j10
private theorem n10473_0_0j0 : SpanFeatureComponent (atomOwner ⟨10473,by decide⟩) 137 (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10473_0_0v (by simp) n10473_0_0t0
private theorem n10473_0_0j1 : SpanFeatureComponent (atomOwner ⟨10473,by decide⟩) 137 (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10473_0_0v (by simp) n10473_0_0t1
private theorem n10473_0_0j2 : SpanFeatureComponent (atomOwner ⟨10473,by decide⟩) 137 (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10473_0_0v (by simp) n10473_0_0t2
private theorem n10473_0_0j3 : SpanFeatureComponent (atomOwner ⟨10473,by decide⟩) 137 (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10473_0_0v (by simp) n10473_0_0t3
private theorem n10473_0_0j5 : SpanFeatureComponent (atomOwner ⟨10473,by decide⟩) 137 (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10473_0_0v (by simp) n10473_0_0t5
private theorem n10473_0_0j6 : SpanFeatureComponent (atomOwner ⟨10473,by decide⟩) 137 (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10473_0_0v (fun _ => activeSpan137) n10473_0_0t6
private theorem n10473_0_0j7 : SpanFeatureComponent (atomOwner ⟨10473,by decide⟩) 137 (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10473_0_0v (by simp) n10473_0_0t7
private theorem n10473_0_0j8 : SpanFeatureComponent (atomOwner ⟨10473,by decide⟩) 137 (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10473_0_0v (by simp) n10473_0_0t8
private theorem n10473_0_0j9 : SpanFeatureComponent (atomOwner ⟨10473,by decide⟩) 137 (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10473_0_0v (by simp) n10473_0_0t9
private theorem n10473_0_0j4 : SpanFeatureComponent (atomOwner ⟨10473,by decide⟩) 137 (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10473_valid endpointValue10474_valid endpointPass10473_4
private theorem n10473_0_0j10 : SpanFeatureComponent (atomOwner ⟨10473,by decide⟩) 137 (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10473_valid endpointValue10474_valid endpointPass10473_10
theorem atomReplay10473 : Numerics.SpanFeatureBounds (atomOwner ⟨10473,by decide⟩) (atomSpan ⟨10473,by decide⟩) (atomLeft ⟨10473,by decide⟩) (atomRight ⟨10473,by decide⟩) := by
  have hs : atomSpan ⟨10473,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10473,by decide⟩ = (⟨1150817129,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10473,by decide⟩ = (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10473_0_0j0
  · exact n10473_0_0j1
  · exact n10473_0_0j2
  · exact n10473_0_0j3
  · exact n10473_0_0j4
  · exact n10473_0_0j5
  · exact n10473_0_0j6
  · exact n10473_0_0j7
  · exact n10473_0_0j8
  · exact n10473_0_0j9
  · exact n10473_0_0j10
private theorem n10474_0_0j0 : SpanFeatureComponent (atomOwner ⟨10474,by decide⟩) 137 (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10474_0_0v (by simp) n10474_0_0t0
private theorem n10474_0_0j1 : SpanFeatureComponent (atomOwner ⟨10474,by decide⟩) 137 (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10474_0_0v (by simp) n10474_0_0t1
private theorem n10474_0_0j2 : SpanFeatureComponent (atomOwner ⟨10474,by decide⟩) 137 (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10474_0_0v (by simp) n10474_0_0t2
private theorem n10474_0_0j3 : SpanFeatureComponent (atomOwner ⟨10474,by decide⟩) 137 (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10474_0_0v (by simp) n10474_0_0t3
private theorem n10474_0_0j5 : SpanFeatureComponent (atomOwner ⟨10474,by decide⟩) 137 (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10474_0_0v (by simp) n10474_0_0t5
private theorem n10474_0_0j6 : SpanFeatureComponent (atomOwner ⟨10474,by decide⟩) 137 (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10474_0_0v (fun _ => activeSpan137) n10474_0_0t6
private theorem n10474_0_0j7 : SpanFeatureComponent (atomOwner ⟨10474,by decide⟩) 137 (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10474_0_0v (by simp) n10474_0_0t7
private theorem n10474_0_0j8 : SpanFeatureComponent (atomOwner ⟨10474,by decide⟩) 137 (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10474_0_0v (by simp) n10474_0_0t8
private theorem n10474_0_0j9 : SpanFeatureComponent (atomOwner ⟨10474,by decide⟩) 137 (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10474_0_0v (by simp) n10474_0_0t9
private theorem n10474_0_0j4 : SpanFeatureComponent (atomOwner ⟨10474,by decide⟩) 137 (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10474_valid endpointValue10475_valid endpointPass10474_4
private theorem n10474_0_0j10 : SpanFeatureComponent (atomOwner ⟨10474,by decide⟩) 137 (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10474_valid endpointValue10475_valid endpointPass10474_10
theorem atomReplay10474 : Numerics.SpanFeatureBounds (atomOwner ⟨10474,by decide⟩) (atomSpan ⟨10474,by decide⟩) (atomLeft ⟨10474,by decide⟩) (atomRight ⟨10474,by decide⟩) := by
  have hs : atomSpan ⟨10474,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10474,by decide⟩ = (⟨776810441,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10474,by decide⟩ = (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10474_0_0j0
  · exact n10474_0_0j1
  · exact n10474_0_0j2
  · exact n10474_0_0j3
  · exact n10474_0_0j4
  · exact n10474_0_0j5
  · exact n10474_0_0j6
  · exact n10474_0_0j7
  · exact n10474_0_0j8
  · exact n10474_0_0j9
  · exact n10474_0_0j10
private theorem n10475_0_0j0 : SpanFeatureComponent (atomOwner ⟨10475,by decide⟩) 137 (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) (⟨2247767,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10475_0_0v (by simp) n10475_0_0t0
private theorem n10475_0_0j1 : SpanFeatureComponent (atomOwner ⟨10475,by decide⟩) 137 (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) (⟨2247767,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10475_0_0v (by simp) n10475_0_0t1
private theorem n10475_0_0j2 : SpanFeatureComponent (atomOwner ⟨10475,by decide⟩) 137 (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) (⟨2247767,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10475_0_0v (by simp) n10475_0_0t2
private theorem n10475_0_0j3 : SpanFeatureComponent (atomOwner ⟨10475,by decide⟩) 137 (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) (⟨2247767,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10475_0_0v (by simp) n10475_0_0t3
private theorem n10475_0_0j5 : SpanFeatureComponent (atomOwner ⟨10475,by decide⟩) 137 (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) (⟨2247767,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10475_0_0v (by simp) n10475_0_0t5
private theorem n10475_0_0j6 : SpanFeatureComponent (atomOwner ⟨10475,by decide⟩) 137 (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) (⟨2247767,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10475_0_0v (fun _ => activeSpan137) n10475_0_0t6
private theorem n10475_0_0j7 : SpanFeatureComponent (atomOwner ⟨10475,by decide⟩) 137 (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) (⟨2247767,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10475_0_0v (by simp) n10475_0_0t7
private theorem n10475_0_0j8 : SpanFeatureComponent (atomOwner ⟨10475,by decide⟩) 137 (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) (⟨2247767,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10475_0_0v (by simp) n10475_0_0t8
private theorem n10475_0_0j9 : SpanFeatureComponent (atomOwner ⟨10475,by decide⟩) 137 (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) (⟨2247767,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10475_0_0v (by simp) n10475_0_0t9
private theorem n10475_0_0j4 : SpanFeatureComponent (atomOwner ⟨10475,by decide⟩) 137 (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) (⟨2247767,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10475_valid endpointValue10476_valid endpointPass10475_4
private theorem n10475_0_0j10 : SpanFeatureComponent (atomOwner ⟨10475,by decide⟩) 137 (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) (⟨2247767,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10475_valid endpointValue10476_valid endpointPass10475_10
theorem atomReplay10475 : Numerics.SpanFeatureBounds (atomOwner ⟨10475,by decide⟩) (atomSpan ⟨10475,by decide⟩) (atomLeft ⟨10475,by decide⟩) (atomRight ⟨10475,by decide⟩) := by
  have hs : atomSpan ⟨10475,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10475,by decide⟩ = (⟨31072773817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10475,by decide⟩ = (⟨2247767,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10475_0_0j0
  · exact n10475_0_0j1
  · exact n10475_0_0j2
  · exact n10475_0_0j3
  · exact n10475_0_0j4
  · exact n10475_0_0j5
  · exact n10475_0_0j6
  · exact n10475_0_0j7
  · exact n10475_0_0j8
  · exact n10475_0_0j9
  · exact n10475_0_0j10
private theorem n10476_0_0j0 : SpanFeatureComponent (atomOwner ⟨10476,by decide⟩) 137 (⟨2247767,3276800,by decide,by decide⟩ : ℚ) (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10476_0_0v (by simp) n10476_0_0t0
private theorem n10476_0_0j1 : SpanFeatureComponent (atomOwner ⟨10476,by decide⟩) 137 (⟨2247767,3276800,by decide,by decide⟩ : ℚ) (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10476_0_0v (by simp) n10476_0_0t1
private theorem n10476_0_0j2 : SpanFeatureComponent (atomOwner ⟨10476,by decide⟩) 137 (⟨2247767,3276800,by decide,by decide⟩ : ℚ) (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10476_0_0v (by simp) n10476_0_0t2
private theorem n10476_0_0j3 : SpanFeatureComponent (atomOwner ⟨10476,by decide⟩) 137 (⟨2247767,3276800,by decide,by decide⟩ : ℚ) (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10476_0_0v (by simp) n10476_0_0t3
private theorem n10476_0_0j5 : SpanFeatureComponent (atomOwner ⟨10476,by decide⟩) 137 (⟨2247767,3276800,by decide,by decide⟩ : ℚ) (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10476_0_0v (by simp) n10476_0_0t5
private theorem n10476_0_0j6 : SpanFeatureComponent (atomOwner ⟨10476,by decide⟩) 137 (⟨2247767,3276800,by decide,by decide⟩ : ℚ) (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10476_0_0v (fun _ => activeSpan137) n10476_0_0t6
private theorem n10476_0_0j7 : SpanFeatureComponent (atomOwner ⟨10476,by decide⟩) 137 (⟨2247767,3276800,by decide,by decide⟩ : ℚ) (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10476_0_0v (by simp) n10476_0_0t7
private theorem n10476_0_0j8 : SpanFeatureComponent (atomOwner ⟨10476,by decide⟩) 137 (⟨2247767,3276800,by decide,by decide⟩ : ℚ) (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10476_0_0v (by simp) n10476_0_0t8
private theorem n10476_0_0j9 : SpanFeatureComponent (atomOwner ⟨10476,by decide⟩) 137 (⟨2247767,3276800,by decide,by decide⟩ : ℚ) (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10476_0_0v (by simp) n10476_0_0t9
private theorem n10476_0_0j4 : SpanFeatureComponent (atomOwner ⟨10476,by decide⟩) 137 (⟨2247767,3276800,by decide,by decide⟩ : ℚ) (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10476_valid endpointValue10477_valid endpointPass10476_4
private theorem n10476_0_0j10 : SpanFeatureComponent (atomOwner ⟨10476,by decide⟩) 137 (⟨2247767,3276800,by decide,by decide⟩ : ℚ) (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10476_valid endpointValue10477_valid endpointPass10476_10
theorem atomReplay10476 : Numerics.SpanFeatureBounds (atomOwner ⟨10476,by decide⟩) (atomSpan ⟨10476,by decide⟩) (atomLeft ⟨10476,by decide⟩) (atomRight ⟨10476,by decide⟩) := by
  have hs : atomSpan ⟨10476,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10476,by decide⟩ = (⟨2247767,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10476,by decide⟩ = (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10476_0_0j0
  · exact n10476_0_0j1
  · exact n10476_0_0j2
  · exact n10476_0_0j3
  · exact n10476_0_0j4
  · exact n10476_0_0j5
  · exact n10476_0_0j6
  · exact n10476_0_0j7
  · exact n10476_0_0j8
  · exact n10476_0_0j9
  · exact n10476_0_0j10
private theorem n10477_0_0j0 : SpanFeatureComponent (atomOwner ⟨10477,by decide⟩) 137 (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10477_0_0v (by simp) n10477_0_0t0
private theorem n10477_0_0j1 : SpanFeatureComponent (atomOwner ⟨10477,by decide⟩) 137 (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10477_0_0v (by simp) n10477_0_0t1
private theorem n10477_0_0j2 : SpanFeatureComponent (atomOwner ⟨10477,by decide⟩) 137 (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10477_0_0v (by simp) n10477_0_0t2
private theorem n10477_0_0j3 : SpanFeatureComponent (atomOwner ⟨10477,by decide⟩) 137 (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10477_0_0v (by simp) n10477_0_0t3
private theorem n10477_0_0j5 : SpanFeatureComponent (atomOwner ⟨10477,by decide⟩) 137 (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10477_0_0v (by simp) n10477_0_0t5
private theorem n10477_0_0j6 : SpanFeatureComponent (atomOwner ⟨10477,by decide⟩) 137 (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10477_0_0v (fun _ => activeSpan137) n10477_0_0t6
private theorem n10477_0_0j7 : SpanFeatureComponent (atomOwner ⟨10477,by decide⟩) 137 (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10477_0_0v (by simp) n10477_0_0t7
private theorem n10477_0_0j8 : SpanFeatureComponent (atomOwner ⟨10477,by decide⟩) 137 (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10477_0_0v (by simp) n10477_0_0t8
private theorem n10477_0_0j9 : SpanFeatureComponent (atomOwner ⟨10477,by decide⟩) 137 (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10477_0_0v (by simp) n10477_0_0t9
private theorem n10477_0_0j4 : SpanFeatureComponent (atomOwner ⟨10477,by decide⟩) 137 (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10477_valid endpointValue10478_valid endpointPass10477_4
private theorem n10477_0_0j10 : SpanFeatureComponent (atomOwner ⟨10477,by decide⟩) 137 (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10477_valid endpointValue10478_valid endpointPass10477_10
theorem atomReplay10477 : Numerics.SpanFeatureBounds (atomOwner ⟨10477,by decide⟩) (atomSpan ⟨10477,by decide⟩) (atomLeft ⟨10477,by decide⟩) (atomRight ⟨10477,by decide⟩) := by
  have hs : atomSpan ⟨10477,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10477,by decide⟩ = (⟨31073489207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10477,by decide⟩ = (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10477_0_0j0
  · exact n10477_0_0j1
  · exact n10477_0_0j2
  · exact n10477_0_0j3
  · exact n10477_0_0j4
  · exact n10477_0_0j5
  · exact n10477_0_0j6
  · exact n10477_0_0j7
  · exact n10477_0_0j8
  · exact n10477_0_0j9
  · exact n10477_0_0j10
private theorem n10478_0_0j0 : SpanFeatureComponent (atomOwner ⟨10478,by decide⟩) 137 (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) (⟨230179323,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10478_0_0v (by simp) n10478_0_0t0
private theorem n10478_0_0j1 : SpanFeatureComponent (atomOwner ⟨10478,by decide⟩) 137 (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) (⟨230179323,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10478_0_0v (by simp) n10478_0_0t1
private theorem n10478_0_0j2 : SpanFeatureComponent (atomOwner ⟨10478,by decide⟩) 137 (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) (⟨230179323,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10478_0_0v (by simp) n10478_0_0t2
private theorem n10478_0_0j3 : SpanFeatureComponent (atomOwner ⟨10478,by decide⟩) 137 (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) (⟨230179323,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10478_0_0v (by simp) n10478_0_0t3
private theorem n10478_0_0j5 : SpanFeatureComponent (atomOwner ⟨10478,by decide⟩) 137 (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) (⟨230179323,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10478_0_0v (by simp) n10478_0_0t5
private theorem n10478_0_0j6 : SpanFeatureComponent (atomOwner ⟨10478,by decide⟩) 137 (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) (⟨230179323,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10478_0_0v (fun _ => activeSpan137) n10478_0_0t6
private theorem n10478_0_0j7 : SpanFeatureComponent (atomOwner ⟨10478,by decide⟩) 137 (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) (⟨230179323,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10478_0_0v (by simp) n10478_0_0t7
private theorem n10478_0_0j8 : SpanFeatureComponent (atomOwner ⟨10478,by decide⟩) 137 (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) (⟨230179323,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10478_0_0v (by simp) n10478_0_0t8
private theorem n10478_0_0j9 : SpanFeatureComponent (atomOwner ⟨10478,by decide⟩) 137 (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) (⟨230179323,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10478_0_0v (by simp) n10478_0_0t9
private theorem n10478_0_0j4 : SpanFeatureComponent (atomOwner ⟨10478,by decide⟩) 137 (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) (⟨230179323,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10478_valid endpointValue10479_valid endpointPass10478_4
private theorem n10478_0_0j10 : SpanFeatureComponent (atomOwner ⟨10478,by decide⟩) 137 (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) (⟨230179323,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10478_valid endpointValue10479_valid endpointPass10478_10
theorem atomReplay10478 : Numerics.SpanFeatureBounds (atomOwner ⟨10478,by decide⟩) (atomSpan ⟨10478,by decide⟩) (atomLeft ⟨10478,by decide⟩) (atomRight ⟨10478,by decide⟩) := by
  have hs : atomSpan ⟨10478,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10478,by decide⟩ = (⟨3884231051,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10478,by decide⟩ = (⟨230179323,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10478_0_0j0
  · exact n10478_0_0j1
  · exact n10478_0_0j2
  · exact n10478_0_0j3
  · exact n10478_0_0j4
  · exact n10478_0_0j5
  · exact n10478_0_0j6
  · exact n10478_0_0j7
  · exact n10478_0_0j8
  · exact n10478_0_0j9
  · exact n10478_0_0j10
private theorem n10479_0_0j0 : SpanFeatureComponent (atomOwner ⟨10479,by decide⟩) 137 (⟨230179323,335544320,by decide,by decide⟩ : ℚ) (⟨485540153,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10479_0_0v (by simp) n10479_0_0t0
private theorem n10479_0_0j1 : SpanFeatureComponent (atomOwner ⟨10479,by decide⟩) 137 (⟨230179323,335544320,by decide,by decide⟩ : ℚ) (⟨485540153,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10479_0_0v (by simp) n10479_0_0t1
private theorem n10479_0_0j2 : SpanFeatureComponent (atomOwner ⟨10479,by decide⟩) 137 (⟨230179323,335544320,by decide,by decide⟩ : ℚ) (⟨485540153,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10479_0_0v (by simp) n10479_0_0t2
private theorem n10479_0_0j3 : SpanFeatureComponent (atomOwner ⟨10479,by decide⟩) 137 (⟨230179323,335544320,by decide,by decide⟩ : ℚ) (⟨485540153,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10479_0_0v (by simp) n10479_0_0t3
private theorem n10479_0_0j5 : SpanFeatureComponent (atomOwner ⟨10479,by decide⟩) 137 (⟨230179323,335544320,by decide,by decide⟩ : ℚ) (⟨485540153,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10479_0_0v (by simp) n10479_0_0t5
private theorem n10479_0_0j6 : SpanFeatureComponent (atomOwner ⟨10479,by decide⟩) 137 (⟨230179323,335544320,by decide,by decide⟩ : ℚ) (⟨485540153,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10479_0_0v (fun _ => activeSpan137) n10479_0_0t6
private theorem n10479_0_0j7 : SpanFeatureComponent (atomOwner ⟨10479,by decide⟩) 137 (⟨230179323,335544320,by decide,by decide⟩ : ℚ) (⟨485540153,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10479_0_0v (by simp) n10479_0_0t7
private theorem n10479_0_0j8 : SpanFeatureComponent (atomOwner ⟨10479,by decide⟩) 137 (⟨230179323,335544320,by decide,by decide⟩ : ℚ) (⟨485540153,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10479_0_0v (by simp) n10479_0_0t8
private theorem n10479_0_0j9 : SpanFeatureComponent (atomOwner ⟨10479,by decide⟩) 137 (⟨230179323,335544320,by decide,by decide⟩ : ℚ) (⟨485540153,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10479_0_0v (by simp) n10479_0_0t9
private theorem n10479_0_0j4 : SpanFeatureComponent (atomOwner ⟨10479,by decide⟩) 137 (⟨230179323,335544320,by decide,by decide⟩ : ℚ) (⟨485540153,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10479_valid endpointValue10480_valid endpointPass10479_4
private theorem n10479_0_0j10 : SpanFeatureComponent (atomOwner ⟨10479,by decide⟩) 137 (⟨230179323,335544320,by decide,by decide⟩ : ℚ) (⟨485540153,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10479_valid endpointValue10480_valid endpointPass10479_10
theorem atomReplay10479 : Numerics.SpanFeatureBounds (atomOwner ⟨10479,by decide⟩) (atomSpan ⟨10479,by decide⟩) (atomLeft ⟨10479,by decide⟩) (atomRight ⟨10479,by decide⟩) := by
  have hs : atomSpan ⟨10479,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10479,by decide⟩ = (⟨230179323,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10479,by decide⟩ = (⟨485540153,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10479_0_0j0
  · exact n10479_0_0j1
  · exact n10479_0_0j2
  · exact n10479_0_0j3
  · exact n10479_0_0j4
  · exact n10479_0_0j5
  · exact n10479_0_0j6
  · exact n10479_0_0j7
  · exact n10479_0_0j8
  · exact n10479_0_0j9
  · exact n10479_0_0j10
private theorem n10480_0_0j0 : SpanFeatureComponent (atomOwner ⟨10480,by decide⟩) 137 (⟨485540153,707788800,by decide,by decide⟩ : ℚ) (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10480_0_0v (by simp) n10480_0_0t0
private theorem n10480_0_0j1 : SpanFeatureComponent (atomOwner ⟨10480,by decide⟩) 137 (⟨485540153,707788800,by decide,by decide⟩ : ℚ) (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10480_0_0v (by simp) n10480_0_0t1
private theorem n10480_0_0j2 : SpanFeatureComponent (atomOwner ⟨10480,by decide⟩) 137 (⟨485540153,707788800,by decide,by decide⟩ : ℚ) (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10480_0_0v (by simp) n10480_0_0t2
private theorem n10480_0_0j3 : SpanFeatureComponent (atomOwner ⟨10480,by decide⟩) 137 (⟨485540153,707788800,by decide,by decide⟩ : ℚ) (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10480_0_0v (by simp) n10480_0_0t3
private theorem n10480_0_0j5 : SpanFeatureComponent (atomOwner ⟨10480,by decide⟩) 137 (⟨485540153,707788800,by decide,by decide⟩ : ℚ) (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10480_0_0v (by simp) n10480_0_0t5
private theorem n10480_0_0j6 : SpanFeatureComponent (atomOwner ⟨10480,by decide⟩) 137 (⟨485540153,707788800,by decide,by decide⟩ : ℚ) (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10480_0_0v (fun _ => activeSpan137) n10480_0_0t6
private theorem n10480_0_0j7 : SpanFeatureComponent (atomOwner ⟨10480,by decide⟩) 137 (⟨485540153,707788800,by decide,by decide⟩ : ℚ) (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10480_0_0v (by simp) n10480_0_0t7
private theorem n10480_0_0j8 : SpanFeatureComponent (atomOwner ⟨10480,by decide⟩) 137 (⟨485540153,707788800,by decide,by decide⟩ : ℚ) (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10480_0_0v (by simp) n10480_0_0t8
private theorem n10480_0_0j9 : SpanFeatureComponent (atomOwner ⟨10480,by decide⟩) 137 (⟨485540153,707788800,by decide,by decide⟩ : ℚ) (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10480_0_0v (by simp) n10480_0_0t9
private theorem n10480_0_0j4 : SpanFeatureComponent (atomOwner ⟨10480,by decide⟩) 137 (⟨485540153,707788800,by decide,by decide⟩ : ℚ) (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10480_valid endpointValue10481_valid endpointPass10480_4
private theorem n10480_0_0j10 : SpanFeatureComponent (atomOwner ⟨10480,by decide⟩) 137 (⟨485540153,707788800,by decide,by decide⟩ : ℚ) (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10480_valid endpointValue10481_valid endpointPass10480_10
theorem atomReplay10480 : Numerics.SpanFeatureBounds (atomOwner ⟨10480,by decide⟩) (atomSpan ⟨10480,by decide⟩) (atomLeft ⟨10480,by decide⟩) (atomRight ⟨10480,by decide⟩) := by
  have hs : atomSpan ⟨10480,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10480,by decide⟩ = (⟨485540153,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10480,by decide⟩ = (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10480_0_0j0
  · exact n10480_0_0j1
  · exact n10480_0_0j2
  · exact n10480_0_0j3
  · exact n10480_0_0j4
  · exact n10480_0_0j5
  · exact n10480_0_0j6
  · exact n10480_0_0j7
  · exact n10480_0_0j8
  · exact n10480_0_0j9
  · exact n10480_0_0j10
private theorem n10481_0_0j0 : SpanFeatureComponent (atomOwner ⟨10481,by decide⟩) 137 (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) (⟨143867107,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10481_0_0v (by simp) n10481_0_0t0
private theorem n10481_0_0j1 : SpanFeatureComponent (atomOwner ⟨10481,by decide⟩) 137 (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) (⟨143867107,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10481_0_0v (by simp) n10481_0_0t1
private theorem n10481_0_0j2 : SpanFeatureComponent (atomOwner ⟨10481,by decide⟩) 137 (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) (⟨143867107,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10481_0_0v (by simp) n10481_0_0t2
private theorem n10481_0_0j3 : SpanFeatureComponent (atomOwner ⟨10481,by decide⟩) 137 (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) (⟨143867107,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10481_0_0v (by simp) n10481_0_0t3
private theorem n10481_0_0j5 : SpanFeatureComponent (atomOwner ⟨10481,by decide⟩) 137 (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) (⟨143867107,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10481_0_0v (by simp) n10481_0_0t5
private theorem n10481_0_0j6 : SpanFeatureComponent (atomOwner ⟨10481,by decide⟩) 137 (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) (⟨143867107,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10481_0_0v (fun _ => activeSpan137) n10481_0_0t6
private theorem n10481_0_0j7 : SpanFeatureComponent (atomOwner ⟨10481,by decide⟩) 137 (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) (⟨143867107,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10481_0_0v (by simp) n10481_0_0t7
private theorem n10481_0_0j8 : SpanFeatureComponent (atomOwner ⟨10481,by decide⟩) 137 (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) (⟨143867107,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10481_0_0v (by simp) n10481_0_0t8
private theorem n10481_0_0j9 : SpanFeatureComponent (atomOwner ⟨10481,by decide⟩) 137 (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) (⟨143867107,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10481_0_0v (by simp) n10481_0_0t9
private theorem n10481_0_0j4 : SpanFeatureComponent (atomOwner ⟨10481,by decide⟩) 137 (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) (⟨143867107,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10481_valid endpointValue10482_valid endpointPass10481_4
private theorem n10481_0_0j10 : SpanFeatureComponent (atomOwner ⟨10481,by decide⟩) 137 (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) (⟨143867107,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10481_valid endpointValue10482_valid endpointPass10481_10
theorem atomReplay10481 : Numerics.SpanFeatureBounds (atomOwner ⟨10481,by decide⟩) (atomSpan ⟨10481,by decide⟩) (atomLeft ⟨10481,by decide⟩) (atomRight ⟨10481,by decide⟩) := by
  have hs : atomSpan ⟨10481,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10481,by decide⟩ = (⟨31074931963,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10481,by decide⟩ = (⟨143867107,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10481_0_0j0
  · exact n10481_0_0j1
  · exact n10481_0_0j2
  · exact n10481_0_0j3
  · exact n10481_0_0j4
  · exact n10481_0_0j5
  · exact n10481_0_0j6
  · exact n10481_0_0j7
  · exact n10481_0_0j8
  · exact n10481_0_0j9
  · exact n10481_0_0j10
private theorem n10482_0_0j0 : SpanFeatureComponent (atomOwner ⟨10482,by decide⟩) 137 (⟨143867107,209715200,by decide,by decide⟩ : ℚ) (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10482_0_0v (by simp) n10482_0_0t0
private theorem n10482_0_0j1 : SpanFeatureComponent (atomOwner ⟨10482,by decide⟩) 137 (⟨143867107,209715200,by decide,by decide⟩ : ℚ) (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10482_0_0v (by simp) n10482_0_0t1
private theorem n10482_0_0j2 : SpanFeatureComponent (atomOwner ⟨10482,by decide⟩) 137 (⟨143867107,209715200,by decide,by decide⟩ : ℚ) (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10482_0_0v (by simp) n10482_0_0t2
private theorem n10482_0_0j3 : SpanFeatureComponent (atomOwner ⟨10482,by decide⟩) 137 (⟨143867107,209715200,by decide,by decide⟩ : ℚ) (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10482_0_0v (by simp) n10482_0_0t3
private theorem n10482_0_0j5 : SpanFeatureComponent (atomOwner ⟨10482,by decide⟩) 137 (⟨143867107,209715200,by decide,by decide⟩ : ℚ) (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10482_0_0v (by simp) n10482_0_0t5
private theorem n10482_0_0j6 : SpanFeatureComponent (atomOwner ⟨10482,by decide⟩) 137 (⟨143867107,209715200,by decide,by decide⟩ : ℚ) (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10482_0_0v (fun _ => activeSpan137) n10482_0_0t6
private theorem n10482_0_0j7 : SpanFeatureComponent (atomOwner ⟨10482,by decide⟩) 137 (⟨143867107,209715200,by decide,by decide⟩ : ℚ) (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10482_0_0v (by simp) n10482_0_0t7
private theorem n10482_0_0j8 : SpanFeatureComponent (atomOwner ⟨10482,by decide⟩) 137 (⟨143867107,209715200,by decide,by decide⟩ : ℚ) (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10482_0_0v (by simp) n10482_0_0t8
private theorem n10482_0_0j9 : SpanFeatureComponent (atomOwner ⟨10482,by decide⟩) 137 (⟨143867107,209715200,by decide,by decide⟩ : ℚ) (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10482_0_0v (by simp) n10482_0_0t9
private theorem n10482_0_0j4 : SpanFeatureComponent (atomOwner ⟨10482,by decide⟩) 137 (⟨143867107,209715200,by decide,by decide⟩ : ℚ) (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10482_valid endpointValue10483_valid endpointPass10482_4
private theorem n10482_0_0j10 : SpanFeatureComponent (atomOwner ⟨10482,by decide⟩) 137 (⟨143867107,209715200,by decide,by decide⟩ : ℚ) (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10482_valid endpointValue10483_valid endpointPass10482_10
theorem atomReplay10482 : Numerics.SpanFeatureBounds (atomOwner ⟨10482,by decide⟩) (atomSpan ⟨10482,by decide⟩) (atomLeft ⟨10482,by decide⟩) (atomRight ⟨10482,by decide⟩) := by
  have hs : atomSpan ⟨10482,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10482,by decide⟩ = (⟨143867107,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10482,by decide⟩ = (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10482_0_0j0
  · exact n10482_0_0j1
  · exact n10482_0_0j2
  · exact n10482_0_0j3
  · exact n10482_0_0j4
  · exact n10482_0_0j5
  · exact n10482_0_0j6
  · exact n10482_0_0j7
  · exact n10482_0_0j8
  · exact n10482_0_0j9
  · exact n10482_0_0j10
private theorem n10483_0_0j0 : SpanFeatureComponent (atomOwner ⟨10483,by decide⟩) 137 (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) (⟨189673,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10483_0_0v (by simp) n10483_0_0t0
private theorem n10483_0_0j1 : SpanFeatureComponent (atomOwner ⟨10483,by decide⟩) 137 (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) (⟨189673,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10483_0_0v (by simp) n10483_0_0t1
private theorem n10483_0_0j2 : SpanFeatureComponent (atomOwner ⟨10483,by decide⟩) 137 (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) (⟨189673,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10483_0_0v (by simp) n10483_0_0t2
private theorem n10483_0_0j3 : SpanFeatureComponent (atomOwner ⟨10483,by decide⟩) 137 (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) (⟨189673,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10483_0_0v (by simp) n10483_0_0t3
private theorem n10483_0_0j5 : SpanFeatureComponent (atomOwner ⟨10483,by decide⟩) 137 (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) (⟨189673,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10483_0_0v (by simp) n10483_0_0t5
private theorem n10483_0_0j6 : SpanFeatureComponent (atomOwner ⟨10483,by decide⟩) 137 (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) (⟨189673,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10483_0_0v (fun _ => activeSpan137) n10483_0_0t6
private theorem n10483_0_0j7 : SpanFeatureComponent (atomOwner ⟨10483,by decide⟩) 137 (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) (⟨189673,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10483_0_0v (by simp) n10483_0_0t7
private theorem n10483_0_0j8 : SpanFeatureComponent (atomOwner ⟨10483,by decide⟩) 137 (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) (⟨189673,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10483_0_0v (by simp) n10483_0_0t8
private theorem n10483_0_0j9 : SpanFeatureComponent (atomOwner ⟨10483,by decide⟩) 137 (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) (⟨189673,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10483_0_0v (by simp) n10483_0_0t9
private theorem n10483_0_0j4 : SpanFeatureComponent (atomOwner ⟨10483,by decide⟩) 137 (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) (⟨189673,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10483_valid endpointValue10484_valid endpointPass10483_4
private theorem n10483_0_0j10 : SpanFeatureComponent (atomOwner ⟨10483,by decide⟩) 137 (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) (⟨189673,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10483_valid endpointValue10484_valid endpointPass10483_10
theorem atomReplay10483 : Numerics.SpanFeatureBounds (atomOwner ⟨10483,by decide⟩) (atomSpan ⟨10483,by decide⟩) (atomLeft ⟨10483,by decide⟩) (atomRight ⟨10483,by decide⟩) := by
  have hs : atomSpan ⟨10483,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10483,by decide⟩ = (⟨31075659233,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10483,by decide⟩ = (⟨189673,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10483_0_0j0
  · exact n10483_0_0j1
  · exact n10483_0_0j2
  · exact n10483_0_0j3
  · exact n10483_0_0j4
  · exact n10483_0_0j5
  · exact n10483_0_0j6
  · exact n10483_0_0j7
  · exact n10483_0_0j8
  · exact n10483_0_0j9
  · exact n10483_0_0j10
private theorem n10484_0_0j0 : SpanFeatureComponent (atomOwner ⟨10484,by decide⟩) 137 (⟨189673,276480,by decide,by decide⟩ : ℚ) (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10484_0_0v (by simp) n10484_0_0t0
private theorem n10484_0_0j1 : SpanFeatureComponent (atomOwner ⟨10484,by decide⟩) 137 (⟨189673,276480,by decide,by decide⟩ : ℚ) (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10484_0_0v (by simp) n10484_0_0t1
private theorem n10484_0_0j2 : SpanFeatureComponent (atomOwner ⟨10484,by decide⟩) 137 (⟨189673,276480,by decide,by decide⟩ : ℚ) (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10484_0_0v (by simp) n10484_0_0t2
private theorem n10484_0_0j3 : SpanFeatureComponent (atomOwner ⟨10484,by decide⟩) 137 (⟨189673,276480,by decide,by decide⟩ : ℚ) (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10484_0_0v (by simp) n10484_0_0t3
private theorem n10484_0_0j5 : SpanFeatureComponent (atomOwner ⟨10484,by decide⟩) 137 (⟨189673,276480,by decide,by decide⟩ : ℚ) (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10484_0_0v (by simp) n10484_0_0t5
private theorem n10484_0_0j6 : SpanFeatureComponent (atomOwner ⟨10484,by decide⟩) 137 (⟨189673,276480,by decide,by decide⟩ : ℚ) (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10484_0_0v (fun _ => activeSpan137) n10484_0_0t6
private theorem n10484_0_0j7 : SpanFeatureComponent (atomOwner ⟨10484,by decide⟩) 137 (⟨189673,276480,by decide,by decide⟩ : ℚ) (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10484_0_0v (by simp) n10484_0_0t7
private theorem n10484_0_0j8 : SpanFeatureComponent (atomOwner ⟨10484,by decide⟩) 137 (⟨189673,276480,by decide,by decide⟩ : ℚ) (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10484_0_0v (by simp) n10484_0_0t8
private theorem n10484_0_0j9 : SpanFeatureComponent (atomOwner ⟨10484,by decide⟩) 137 (⟨189673,276480,by decide,by decide⟩ : ℚ) (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10484_0_0v (by simp) n10484_0_0t9
private theorem n10484_0_0j4 : SpanFeatureComponent (atomOwner ⟨10484,by decide⟩) 137 (⟨189673,276480,by decide,by decide⟩ : ℚ) (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10484_valid endpointValue10485_valid endpointPass10484_4
private theorem n10484_0_0j10 : SpanFeatureComponent (atomOwner ⟨10484,by decide⟩) 137 (⟨189673,276480,by decide,by decide⟩ : ℚ) (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10484_valid endpointValue10485_valid endpointPass10484_10
theorem atomReplay10484 : Numerics.SpanFeatureBounds (atomOwner ⟨10484,by decide⟩) (atomSpan ⟨10484,by decide⟩) (atomLeft ⟨10484,by decide⟩) (atomRight ⟨10484,by decide⟩) := by
  have hs : atomSpan ⟨10484,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10484,by decide⟩ = (⟨189673,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10484,by decide⟩ = (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10484_0_0j0
  · exact n10484_0_0j1
  · exact n10484_0_0j2
  · exact n10484_0_0j3
  · exact n10484_0_0j4
  · exact n10484_0_0j5
  · exact n10484_0_0j6
  · exact n10484_0_0j7
  · exact n10484_0_0j8
  · exact n10484_0_0j9
  · exact n10484_0_0j10
private theorem n10485_0_0j0 : SpanFeatureComponent (atomOwner ⟨10485,by decide⟩) 137 (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10485_0_0v (by simp) n10485_0_0t0
private theorem n10485_0_0j1 : SpanFeatureComponent (atomOwner ⟨10485,by decide⟩) 137 (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10485_0_0v (by simp) n10485_0_0t1
private theorem n10485_0_0j2 : SpanFeatureComponent (atomOwner ⟨10485,by decide⟩) 137 (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10485_0_0v (by simp) n10485_0_0t2
private theorem n10485_0_0j3 : SpanFeatureComponent (atomOwner ⟨10485,by decide⟩) 137 (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10485_0_0v (by simp) n10485_0_0t3
private theorem n10485_0_0j5 : SpanFeatureComponent (atomOwner ⟨10485,by decide⟩) 137 (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10485_0_0v (by simp) n10485_0_0t5
private theorem n10485_0_0j6 : SpanFeatureComponent (atomOwner ⟨10485,by decide⟩) 137 (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10485_0_0v (fun _ => activeSpan137) n10485_0_0t6
private theorem n10485_0_0j7 : SpanFeatureComponent (atomOwner ⟨10485,by decide⟩) 137 (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10485_0_0v (by simp) n10485_0_0t7
private theorem n10485_0_0j8 : SpanFeatureComponent (atomOwner ⟨10485,by decide⟩) 137 (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10485_0_0v (by simp) n10485_0_0t8
private theorem n10485_0_0j9 : SpanFeatureComponent (atomOwner ⟨10485,by decide⟩) 137 (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10485_0_0v (by simp) n10485_0_0t9
private theorem n10485_0_0j4 : SpanFeatureComponent (atomOwner ⟨10485,by decide⟩) 137 (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10485_valid endpointValue10486_valid endpointPass10485_4
private theorem n10485_0_0j10 : SpanFeatureComponent (atomOwner ⟨10485,by decide⟩) 137 (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10485_valid endpointValue10486_valid endpointPass10485_10
theorem atomReplay10485 : Numerics.SpanFeatureBounds (atomOwner ⟨10485,by decide⟩) (atomSpan ⟨10485,by decide⟩) (atomLeft ⟨10485,by decide⟩) (atomRight ⟨10485,by decide⟩) := by
  have hs : atomSpan ⟨10485,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10485,by decide⟩ = (⟨1150977421,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10485,by decide⟩ = (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10485_0_0j0
  · exact n10485_0_0j1
  · exact n10485_0_0j2
  · exact n10485_0_0j3
  · exact n10485_0_0j4
  · exact n10485_0_0j5
  · exact n10485_0_0j6
  · exact n10485_0_0j7
  · exact n10485_0_0j8
  · exact n10485_0_0j9
  · exact n10485_0_0j10
private theorem n10486_0_0j0 : SpanFeatureComponent (atomOwner ⟨10486,by decide⟩) 137 (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10486_0_0v (by simp) n10486_0_0t0
private theorem n10486_0_0j1 : SpanFeatureComponent (atomOwner ⟨10486,by decide⟩) 137 (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10486_0_0v (by simp) n10486_0_0t1
private theorem n10486_0_0j2 : SpanFeatureComponent (atomOwner ⟨10486,by decide⟩) 137 (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10486_0_0v (by simp) n10486_0_0t2
private theorem n10486_0_0j3 : SpanFeatureComponent (atomOwner ⟨10486,by decide⟩) 137 (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10486_0_0v (by simp) n10486_0_0t3
private theorem n10486_0_0j5 : SpanFeatureComponent (atomOwner ⟨10486,by decide⟩) 137 (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10486_0_0v (by simp) n10486_0_0t5
private theorem n10486_0_0j6 : SpanFeatureComponent (atomOwner ⟨10486,by decide⟩) 137 (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10486_0_0v (fun _ => activeSpan137) n10486_0_0t6
private theorem n10486_0_0j7 : SpanFeatureComponent (atomOwner ⟨10486,by decide⟩) 137 (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10486_0_0v (by simp) n10486_0_0t7
private theorem n10486_0_0j8 : SpanFeatureComponent (atomOwner ⟨10486,by decide⟩) 137 (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10486_0_0v (by simp) n10486_0_0t8
private theorem n10486_0_0j9 : SpanFeatureComponent (atomOwner ⟨10486,by decide⟩) 137 (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10486_0_0v (by simp) n10486_0_0t9
private theorem n10486_0_0j4 : SpanFeatureComponent (atomOwner ⟨10486,by decide⟩) 137 (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10486_valid endpointValue10487_valid endpointPass10486_4
private theorem n10486_0_0j10 : SpanFeatureComponent (atomOwner ⟨10486,by decide⟩) 137 (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10486_valid endpointValue10487_valid endpointPass10486_10
theorem atomReplay10486 : Numerics.SpanFeatureBounds (atomOwner ⟨10486,by decide⟩) (atomSpan ⟨10486,by decide⟩) (atomLeft ⟨10486,by decide⟩) (atomRight ⟨10486,by decide⟩) := by
  have hs : atomSpan ⟨10486,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10486,by decide⟩ = (⟨3884594671,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10486,by decide⟩ = (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10486_0_0j0
  · exact n10486_0_0j1
  · exact n10486_0_0j2
  · exact n10486_0_0j3
  · exact n10486_0_0j4
  · exact n10486_0_0j5
  · exact n10486_0_0j6
  · exact n10486_0_0j7
  · exact n10486_0_0j8
  · exact n10486_0_0j9
  · exact n10486_0_0j10
private theorem n10487_0_0j0 : SpanFeatureComponent (atomOwner ⟨10487,by decide⟩) 137 (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) (⟨17984661,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10487_0_0v (by simp) n10487_0_0t0
private theorem n10487_0_0j1 : SpanFeatureComponent (atomOwner ⟨10487,by decide⟩) 137 (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) (⟨17984661,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10487_0_0v (by simp) n10487_0_0t1
private theorem n10487_0_0j2 : SpanFeatureComponent (atomOwner ⟨10487,by decide⟩) 137 (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) (⟨17984661,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10487_0_0v (by simp) n10487_0_0t2
private theorem n10487_0_0j3 : SpanFeatureComponent (atomOwner ⟨10487,by decide⟩) 137 (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) (⟨17984661,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10487_0_0v (by simp) n10487_0_0t3
private theorem n10487_0_0j5 : SpanFeatureComponent (atomOwner ⟨10487,by decide⟩) 137 (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) (⟨17984661,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10487_0_0v (by simp) n10487_0_0t5
private theorem n10487_0_0j6 : SpanFeatureComponent (atomOwner ⟨10487,by decide⟩) 137 (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) (⟨17984661,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10487_0_0v (fun _ => activeSpan137) n10487_0_0t6
private theorem n10487_0_0j7 : SpanFeatureComponent (atomOwner ⟨10487,by decide⟩) 137 (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) (⟨17984661,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10487_0_0v (by simp) n10487_0_0t7
private theorem n10487_0_0j8 : SpanFeatureComponent (atomOwner ⟨10487,by decide⟩) 137 (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) (⟨17984661,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10487_0_0v (by simp) n10487_0_0t8
private theorem n10487_0_0j9 : SpanFeatureComponent (atomOwner ⟨10487,by decide⟩) 137 (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) (⟨17984661,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10487_0_0v (by simp) n10487_0_0t9
private theorem n10487_0_0j4 : SpanFeatureComponent (atomOwner ⟨10487,by decide⟩) 137 (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) (⟨17984661,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10487_valid endpointValue10488_valid endpointPass10487_4
private theorem n10487_0_0j10 : SpanFeatureComponent (atomOwner ⟨10487,by decide⟩) 137 (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) (⟨17984661,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10487_valid endpointValue10488_valid endpointPass10487_10
theorem atomReplay10487 : Numerics.SpanFeatureBounds (atomOwner ⟨10487,by decide⟩) (atomSpan ⟨10487,by decide⟩) (atomLeft ⟨10487,by decide⟩) (atomRight ⟨10487,by decide⟩) := by
  have hs : atomSpan ⟨10487,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10487,by decide⟩ = (⟨31077125317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10487,by decide⟩ = (⟨17984661,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10487_0_0j0
  · exact n10487_0_0j1
  · exact n10487_0_0j2
  · exact n10487_0_0j3
  · exact n10487_0_0j4
  · exact n10487_0_0j5
  · exact n10487_0_0j6
  · exact n10487_0_0j7
  · exact n10487_0_0j8
  · exact n10487_0_0j9
  · exact n10487_0_0j10
private theorem n10488_0_0j0 : SpanFeatureComponent (atomOwner ⟨10488,by decide⟩) 137 (⟨17984661,26214400,by decide,by decide⟩ : ℚ) (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10488_0_0v (by simp) n10488_0_0t0
private theorem n10488_0_0j1 : SpanFeatureComponent (atomOwner ⟨10488,by decide⟩) 137 (⟨17984661,26214400,by decide,by decide⟩ : ℚ) (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10488_0_0v (by simp) n10488_0_0t1
private theorem n10488_0_0j2 : SpanFeatureComponent (atomOwner ⟨10488,by decide⟩) 137 (⟨17984661,26214400,by decide,by decide⟩ : ℚ) (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10488_0_0v (by simp) n10488_0_0t2
private theorem n10488_0_0j3 : SpanFeatureComponent (atomOwner ⟨10488,by decide⟩) 137 (⟨17984661,26214400,by decide,by decide⟩ : ℚ) (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10488_0_0v (by simp) n10488_0_0t3
private theorem n10488_0_0j5 : SpanFeatureComponent (atomOwner ⟨10488,by decide⟩) 137 (⟨17984661,26214400,by decide,by decide⟩ : ℚ) (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10488_0_0v (by simp) n10488_0_0t5
private theorem n10488_0_0j6 : SpanFeatureComponent (atomOwner ⟨10488,by decide⟩) 137 (⟨17984661,26214400,by decide,by decide⟩ : ℚ) (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10488_0_0v (fun _ => activeSpan137) n10488_0_0t6
private theorem n10488_0_0j7 : SpanFeatureComponent (atomOwner ⟨10488,by decide⟩) 137 (⟨17984661,26214400,by decide,by decide⟩ : ℚ) (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10488_0_0v (by simp) n10488_0_0t7
private theorem n10488_0_0j8 : SpanFeatureComponent (atomOwner ⟨10488,by decide⟩) 137 (⟨17984661,26214400,by decide,by decide⟩ : ℚ) (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10488_0_0v (by simp) n10488_0_0t8
private theorem n10488_0_0j9 : SpanFeatureComponent (atomOwner ⟨10488,by decide⟩) 137 (⟨17984661,26214400,by decide,by decide⟩ : ℚ) (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10488_0_0v (by simp) n10488_0_0t9
private theorem n10488_0_0j4 : SpanFeatureComponent (atomOwner ⟨10488,by decide⟩) 137 (⟨17984661,26214400,by decide,by decide⟩ : ℚ) (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10488_valid endpointValue10489_valid endpointPass10488_4
private theorem n10488_0_0j10 : SpanFeatureComponent (atomOwner ⟨10488,by decide⟩) 137 (⟨17984661,26214400,by decide,by decide⟩ : ℚ) (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10488_valid endpointValue10489_valid endpointPass10488_10
theorem atomReplay10488 : Numerics.SpanFeatureBounds (atomOwner ⟨10488,by decide⟩) (atomSpan ⟨10488,by decide⟩) (atomLeft ⟨10488,by decide⟩) (atomRight ⟨10488,by decide⟩) := by
  have hs : atomSpan ⟨10488,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10488,by decide⟩ = (⟨17984661,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10488,by decide⟩ = (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10488_0_0j0
  · exact n10488_0_0j1
  · exact n10488_0_0j2
  · exact n10488_0_0j3
  · exact n10488_0_0j4
  · exact n10488_0_0j5
  · exact n10488_0_0j6
  · exact n10488_0_0j7
  · exact n10488_0_0j8
  · exact n10488_0_0j9
  · exact n10488_0_0j10
private theorem n10489_0_0j0 : SpanFeatureComponent (atomOwner ⟨10489,by decide⟩) 137 (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10489_0_0v (by simp) n10489_0_0t0
private theorem n10489_0_0j1 : SpanFeatureComponent (atomOwner ⟨10489,by decide⟩) 137 (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10489_0_0v (by simp) n10489_0_0t1
private theorem n10489_0_0j2 : SpanFeatureComponent (atomOwner ⟨10489,by decide⟩) 137 (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10489_0_0v (by simp) n10489_0_0t2
private theorem n10489_0_0j3 : SpanFeatureComponent (atomOwner ⟨10489,by decide⟩) 137 (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10489_0_0v (by simp) n10489_0_0t3
private theorem n10489_0_0j5 : SpanFeatureComponent (atomOwner ⟨10489,by decide⟩) 137 (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10489_0_0v (by simp) n10489_0_0t5
private theorem n10489_0_0j6 : SpanFeatureComponent (atomOwner ⟨10489,by decide⟩) 137 (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10489_0_0v (fun _ => activeSpan137) n10489_0_0t6
private theorem n10489_0_0j7 : SpanFeatureComponent (atomOwner ⟨10489,by decide⟩) 137 (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10489_0_0v (by simp) n10489_0_0t7
private theorem n10489_0_0j8 : SpanFeatureComponent (atomOwner ⟨10489,by decide⟩) 137 (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10489_0_0v (by simp) n10489_0_0t8
private theorem n10489_0_0j9 : SpanFeatureComponent (atomOwner ⟨10489,by decide⟩) 137 (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10489_0_0v (by simp) n10489_0_0t9
private theorem n10489_0_0j4 : SpanFeatureComponent (atomOwner ⟨10489,by decide⟩) 137 (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10489_valid endpointValue10490_valid endpointPass10489_4
private theorem n10489_0_0j10 : SpanFeatureComponent (atomOwner ⟨10489,by decide⟩) 137 (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10489_valid endpointValue10490_valid endpointPass10489_10
theorem atomReplay10489 : Numerics.SpanFeatureBounds (atomOwner ⟨10489,by decide⟩) (atomSpan ⟨10489,by decide⟩) (atomLeft ⟨10489,by decide⟩) (atomRight ⟨10489,by decide⟩) := by
  have hs : atomSpan ⟨10489,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10489,by decide⟩ = (⟨6215572807,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10489,by decide⟩ = (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10489_0_0j0
  · exact n10489_0_0j1
  · exact n10489_0_0j2
  · exact n10489_0_0j3
  · exact n10489_0_0j4
  · exact n10489_0_0j5
  · exact n10489_0_0j6
  · exact n10489_0_0j7
  · exact n10489_0_0j8
  · exact n10489_0_0j9
  · exact n10489_0_0j10
private theorem n10490_0_0j0 : SpanFeatureComponent (atomOwner ⟨10490,by decide⟩) 137 (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10490_0_0v (by simp) n10490_0_0t0
private theorem n10490_0_0j1 : SpanFeatureComponent (atomOwner ⟨10490,by decide⟩) 137 (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10490_0_0v (by simp) n10490_0_0t1
private theorem n10490_0_0j2 : SpanFeatureComponent (atomOwner ⟨10490,by decide⟩) 137 (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10490_0_0v (by simp) n10490_0_0t2
private theorem n10490_0_0j3 : SpanFeatureComponent (atomOwner ⟨10490,by decide⟩) 137 (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10490_0_0v (by simp) n10490_0_0t3
private theorem n10490_0_0j5 : SpanFeatureComponent (atomOwner ⟨10490,by decide⟩) 137 (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10490_0_0v (by simp) n10490_0_0t5
private theorem n10490_0_0j6 : SpanFeatureComponent (atomOwner ⟨10490,by decide⟩) 137 (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10490_0_0v (fun _ => activeSpan137) n10490_0_0t6
private theorem n10490_0_0j7 : SpanFeatureComponent (atomOwner ⟨10490,by decide⟩) 137 (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10490_0_0v (by simp) n10490_0_0t7
private theorem n10490_0_0j8 : SpanFeatureComponent (atomOwner ⟨10490,by decide⟩) 137 (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10490_0_0v (by simp) n10490_0_0t8
private theorem n10490_0_0j9 : SpanFeatureComponent (atomOwner ⟨10490,by decide⟩) 137 (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10490_0_0v (by simp) n10490_0_0t9
private theorem n10490_0_0j4 : SpanFeatureComponent (atomOwner ⟨10490,by decide⟩) 137 (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10490_valid endpointValue10491_valid endpointPass10490_4
private theorem n10490_0_0j10 : SpanFeatureComponent (atomOwner ⟨10490,by decide⟩) 137 (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10490_valid endpointValue10491_valid endpointPass10490_10
theorem atomReplay10490 : Numerics.SpanFeatureBounds (atomOwner ⟨10490,by decide⟩) (atomSpan ⟨10490,by decide⟩) (atomLeft ⟨10490,by decide⟩) (atomRight ⟨10490,by decide⟩) := by
  have hs : atomSpan ⟨10490,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10490,by decide⟩ = (⟨3884779349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10490,by decide⟩ = (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10490_0_0j0
  · exact n10490_0_0j1
  · exact n10490_0_0j2
  · exact n10490_0_0j3
  · exact n10490_0_0j4
  · exact n10490_0_0j5
  · exact n10490_0_0j6
  · exact n10490_0_0j7
  · exact n10490_0_0j8
  · exact n10490_0_0j9
  · exact n10490_0_0j10
private theorem n10491_0_0j0 : SpanFeatureComponent (atomOwner ⟨10491,by decide⟩) 137 (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) (⟨60701131,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10491_0_0v (by simp) n10491_0_0t0
private theorem n10491_0_0j1 : SpanFeatureComponent (atomOwner ⟨10491,by decide⟩) 137 (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) (⟨60701131,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10491_0_0v (by simp) n10491_0_0t1
private theorem n10491_0_0j2 : SpanFeatureComponent (atomOwner ⟨10491,by decide⟩) 137 (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) (⟨60701131,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10491_0_0v (by simp) n10491_0_0t2
private theorem n10491_0_0j3 : SpanFeatureComponent (atomOwner ⟨10491,by decide⟩) 137 (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) (⟨60701131,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10491_0_0v (by simp) n10491_0_0t3
private theorem n10491_0_0j5 : SpanFeatureComponent (atomOwner ⟨10491,by decide⟩) 137 (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) (⟨60701131,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10491_0_0v (by simp) n10491_0_0t5
private theorem n10491_0_0j6 : SpanFeatureComponent (atomOwner ⟨10491,by decide⟩) 137 (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) (⟨60701131,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10491_0_0v (fun _ => activeSpan137) n10491_0_0t6
private theorem n10491_0_0j7 : SpanFeatureComponent (atomOwner ⟨10491,by decide⟩) 137 (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) (⟨60701131,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10491_0_0v (by simp) n10491_0_0t7
private theorem n10491_0_0j8 : SpanFeatureComponent (atomOwner ⟨10491,by decide⟩) 137 (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) (⟨60701131,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10491_0_0v (by simp) n10491_0_0t8
private theorem n10491_0_0j9 : SpanFeatureComponent (atomOwner ⟨10491,by decide⟩) 137 (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) (⟨60701131,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10491_0_0v (by simp) n10491_0_0t9
private theorem n10491_0_0j4 : SpanFeatureComponent (atomOwner ⟨10491,by decide⟩) 137 (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) (⟨60701131,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10491_valid endpointValue10492_valid endpointPass10491_4
private theorem n10491_0_0j10 : SpanFeatureComponent (atomOwner ⟨10491,by decide⟩) 137 (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) (⟨60701131,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10491_valid endpointValue10492_valid endpointPass10491_10
theorem atomReplay10491 : Numerics.SpanFeatureBounds (atomOwner ⟨10491,by decide⟩) (atomSpan ⟨10491,by decide⟩) (atomLeft ⟨10491,by decide⟩) (atomRight ⟨10491,by decide⟩) := by
  have hs : atomSpan ⟨10491,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10491,by decide⟩ = (⟨1151059499,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10491,by decide⟩ = (⟨60701131,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10491_0_0j0
  · exact n10491_0_0j1
  · exact n10491_0_0j2
  · exact n10491_0_0j3
  · exact n10491_0_0j4
  · exact n10491_0_0j5
  · exact n10491_0_0j6
  · exact n10491_0_0j7
  · exact n10491_0_0j8
  · exact n10491_0_0j9
  · exact n10491_0_0j10
private theorem n10492_0_0j0 : SpanFeatureComponent (atomOwner ⟨10492,by decide⟩) 137 (⟨60701131,88473600,by decide,by decide⟩ : ℚ) (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10492_0_0v (by simp) n10492_0_0t0
private theorem n10492_0_0j1 : SpanFeatureComponent (atomOwner ⟨10492,by decide⟩) 137 (⟨60701131,88473600,by decide,by decide⟩ : ℚ) (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10492_0_0v (by simp) n10492_0_0t1
private theorem n10492_0_0j2 : SpanFeatureComponent (atomOwner ⟨10492,by decide⟩) 137 (⟨60701131,88473600,by decide,by decide⟩ : ℚ) (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10492_0_0v (by simp) n10492_0_0t2
private theorem n10492_0_0j3 : SpanFeatureComponent (atomOwner ⟨10492,by decide⟩) 137 (⟨60701131,88473600,by decide,by decide⟩ : ℚ) (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10492_0_0v (by simp) n10492_0_0t3
private theorem n10492_0_0j5 : SpanFeatureComponent (atomOwner ⟨10492,by decide⟩) 137 (⟨60701131,88473600,by decide,by decide⟩ : ℚ) (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10492_0_0v (by simp) n10492_0_0t5
private theorem n10492_0_0j6 : SpanFeatureComponent (atomOwner ⟨10492,by decide⟩) 137 (⟨60701131,88473600,by decide,by decide⟩ : ℚ) (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10492_0_0v (fun _ => activeSpan137) n10492_0_0t6
private theorem n10492_0_0j7 : SpanFeatureComponent (atomOwner ⟨10492,by decide⟩) 137 (⟨60701131,88473600,by decide,by decide⟩ : ℚ) (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10492_0_0v (by simp) n10492_0_0t7
private theorem n10492_0_0j8 : SpanFeatureComponent (atomOwner ⟨10492,by decide⟩) 137 (⟨60701131,88473600,by decide,by decide⟩ : ℚ) (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10492_0_0v (by simp) n10492_0_0t8
private theorem n10492_0_0j9 : SpanFeatureComponent (atomOwner ⟨10492,by decide⟩) 137 (⟨60701131,88473600,by decide,by decide⟩ : ℚ) (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10492_0_0v (by simp) n10492_0_0t9
private theorem n10492_0_0j4 : SpanFeatureComponent (atomOwner ⟨10492,by decide⟩) 137 (⟨60701131,88473600,by decide,by decide⟩ : ℚ) (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10492_valid endpointValue10493_valid endpointPass10492_4
private theorem n10492_0_0j10 : SpanFeatureComponent (atomOwner ⟨10492,by decide⟩) 137 (⟨60701131,88473600,by decide,by decide⟩ : ℚ) (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10492_valid endpointValue10493_valid endpointPass10492_10
theorem atomReplay10492 : Numerics.SpanFeatureBounds (atomOwner ⟨10492,by decide⟩) (atomSpan ⟨10492,by decide⟩) (atomLeft ⟨10492,by decide⟩) (atomRight ⟨10492,by decide⟩) := by
  have hs : atomSpan ⟨10492,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10492,by decide⟩ = (⟨60701131,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10492,by decide⟩ = (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10492_0_0j0
  · exact n10492_0_0j1
  · exact n10492_0_0j2
  · exact n10492_0_0j3
  · exact n10492_0_0j4
  · exact n10492_0_0j5
  · exact n10492_0_0j6
  · exact n10492_0_0j7
  · exact n10492_0_0j8
  · exact n10492_0_0j9
  · exact n10492_0_0j10
private theorem n10493_0_0j0 : SpanFeatureComponent (atomOwner ⟨10493,by decide⟩) 137 (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) (⟨5755505,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10493_0_0v (by simp) n10493_0_0t0
private theorem n10493_0_0j1 : SpanFeatureComponent (atomOwner ⟨10493,by decide⟩) 137 (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) (⟨5755505,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10493_0_0v (by simp) n10493_0_0t1
private theorem n10493_0_0j2 : SpanFeatureComponent (atomOwner ⟨10493,by decide⟩) 137 (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) (⟨5755505,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10493_0_0v (by simp) n10493_0_0t2
private theorem n10493_0_0j3 : SpanFeatureComponent (atomOwner ⟨10493,by decide⟩) 137 (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) (⟨5755505,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10493_0_0v (by simp) n10493_0_0t3
private theorem n10493_0_0j5 : SpanFeatureComponent (atomOwner ⟨10493,by decide⟩) 137 (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) (⟨5755505,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10493_0_0v (by simp) n10493_0_0t5
private theorem n10493_0_0j6 : SpanFeatureComponent (atomOwner ⟨10493,by decide⟩) 137 (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) (⟨5755505,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10493_0_0v (fun _ => activeSpan137) n10493_0_0t6
private theorem n10493_0_0j7 : SpanFeatureComponent (atomOwner ⟨10493,by decide⟩) 137 (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) (⟨5755505,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10493_0_0v (by simp) n10493_0_0t7
private theorem n10493_0_0j8 : SpanFeatureComponent (atomOwner ⟨10493,by decide⟩) 137 (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) (⟨5755505,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10493_0_0v (by simp) n10493_0_0t8
private theorem n10493_0_0j9 : SpanFeatureComponent (atomOwner ⟨10493,by decide⟩) 137 (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) (⟨5755505,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10493_0_0v (by simp) n10493_0_0t9
private theorem n10493_0_0j4 : SpanFeatureComponent (atomOwner ⟨10493,by decide⟩) 137 (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) (⟨5755505,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10493_valid endpointValue10494_valid endpointPass10493_4
private theorem n10493_0_0j10 : SpanFeatureComponent (atomOwner ⟨10493,by decide⟩) 137 (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) (⟨5755505,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10493_valid endpointValue10494_valid endpointPass10493_10
theorem atomReplay10493 : Numerics.SpanFeatureBounds (atomOwner ⟨10493,by decide⟩) (atomSpan ⟨10493,by decide⟩) (atomLeft ⟨10493,by decide⟩) (atomRight ⟨10493,by decide⟩) := by
  have hs : atomSpan ⟨10493,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10493,by decide⟩ = (⟨31079352583,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10493,by decide⟩ = (⟨5755505,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10493_0_0j0
  · exact n10493_0_0j1
  · exact n10493_0_0j2
  · exact n10493_0_0j3
  · exact n10493_0_0j4
  · exact n10493_0_0j5
  · exact n10493_0_0j6
  · exact n10493_0_0j7
  · exact n10493_0_0j8
  · exact n10493_0_0j9
  · exact n10493_0_0j10
private theorem n10494_0_0j0 : SpanFeatureComponent (atomOwner ⟨10494,by decide⟩) 137 (⟨5755505,8388608,by decide,by decide⟩ : ℚ) (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10494_0_0v (by simp) n10494_0_0t0
private theorem n10494_0_0j1 : SpanFeatureComponent (atomOwner ⟨10494,by decide⟩) 137 (⟨5755505,8388608,by decide,by decide⟩ : ℚ) (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10494_0_0v (by simp) n10494_0_0t1
private theorem n10494_0_0j2 : SpanFeatureComponent (atomOwner ⟨10494,by decide⟩) 137 (⟨5755505,8388608,by decide,by decide⟩ : ℚ) (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10494_0_0v (by simp) n10494_0_0t2
private theorem n10494_0_0j3 : SpanFeatureComponent (atomOwner ⟨10494,by decide⟩) 137 (⟨5755505,8388608,by decide,by decide⟩ : ℚ) (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10494_0_0v (by simp) n10494_0_0t3
private theorem n10494_0_0j5 : SpanFeatureComponent (atomOwner ⟨10494,by decide⟩) 137 (⟨5755505,8388608,by decide,by decide⟩ : ℚ) (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10494_0_0v (by simp) n10494_0_0t5
private theorem n10494_0_0j6 : SpanFeatureComponent (atomOwner ⟨10494,by decide⟩) 137 (⟨5755505,8388608,by decide,by decide⟩ : ℚ) (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10494_0_0v (fun _ => activeSpan137) n10494_0_0t6
private theorem n10494_0_0j7 : SpanFeatureComponent (atomOwner ⟨10494,by decide⟩) 137 (⟨5755505,8388608,by decide,by decide⟩ : ℚ) (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10494_0_0v (by simp) n10494_0_0t7
private theorem n10494_0_0j8 : SpanFeatureComponent (atomOwner ⟨10494,by decide⟩) 137 (⟨5755505,8388608,by decide,by decide⟩ : ℚ) (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10494_0_0v (by simp) n10494_0_0t8
private theorem n10494_0_0j9 : SpanFeatureComponent (atomOwner ⟨10494,by decide⟩) 137 (⟨5755505,8388608,by decide,by decide⟩ : ℚ) (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10494_0_0v (by simp) n10494_0_0t9
private theorem n10494_0_0j4 : SpanFeatureComponent (atomOwner ⟨10494,by decide⟩) 137 (⟨5755505,8388608,by decide,by decide⟩ : ℚ) (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10494_valid endpointValue10495_valid endpointPass10494_4
private theorem n10494_0_0j10 : SpanFeatureComponent (atomOwner ⟨10494,by decide⟩) 137 (⟨5755505,8388608,by decide,by decide⟩ : ℚ) (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10494_valid endpointValue10495_valid endpointPass10494_10
theorem atomReplay10494 : Numerics.SpanFeatureBounds (atomOwner ⟨10494,by decide⟩) (atomSpan ⟨10494,by decide⟩) (atomLeft ⟨10494,by decide⟩) (atomRight ⟨10494,by decide⟩) := by
  have hs : atomSpan ⟨10494,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10494,by decide⟩ = (⟨5755505,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10494,by decide⟩ = (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10494_0_0j0
  · exact n10494_0_0j1
  · exact n10494_0_0j2
  · exact n10494_0_0j3
  · exact n10494_0_0j4
  · exact n10494_0_0j5
  · exact n10494_0_0j6
  · exact n10494_0_0j7
  · exact n10494_0_0j8
  · exact n10494_0_0j9
  · exact n10494_0_0j10
private theorem n10495_0_0j0 : SpanFeatureComponent (atomOwner ⟨10495,by decide⟩) 137 (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) (⟨485632477,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10495_0_0v (by simp) n10495_0_0t0
private theorem n10495_0_0j1 : SpanFeatureComponent (atomOwner ⟨10495,by decide⟩) 137 (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) (⟨485632477,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10495_0_0v (by simp) n10495_0_0t1
private theorem n10495_0_0j2 : SpanFeatureComponent (atomOwner ⟨10495,by decide⟩) 137 (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) (⟨485632477,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10495_0_0v (by simp) n10495_0_0t2
private theorem n10495_0_0j3 : SpanFeatureComponent (atomOwner ⟨10495,by decide⟩) 137 (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) (⟨485632477,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10495_0_0v (by simp) n10495_0_0t3
private theorem n10495_0_0j5 : SpanFeatureComponent (atomOwner ⟨10495,by decide⟩) 137 (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) (⟨485632477,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10495_0_0v (by simp) n10495_0_0t5
private theorem n10495_0_0j6 : SpanFeatureComponent (atomOwner ⟨10495,by decide⟩) 137 (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) (⟨485632477,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10495_0_0v (fun _ => activeSpan137) n10495_0_0t6
private theorem n10495_0_0j7 : SpanFeatureComponent (atomOwner ⟨10495,by decide⟩) 137 (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) (⟨485632477,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10495_0_0v (by simp) n10495_0_0t7
private theorem n10495_0_0j8 : SpanFeatureComponent (atomOwner ⟨10495,by decide⟩) 137 (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) (⟨485632477,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10495_0_0v (by simp) n10495_0_0t8
private theorem n10495_0_0j9 : SpanFeatureComponent (atomOwner ⟨10495,by decide⟩) 137 (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) (⟨485632477,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10495_0_0v (by simp) n10495_0_0t9
private theorem n10495_0_0j4 : SpanFeatureComponent (atomOwner ⟨10495,by decide⟩) 137 (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) (⟨485632477,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10495_valid endpointValue10496_valid endpointPass10495_4
private theorem n10495_0_0j10 : SpanFeatureComponent (atomOwner ⟨10495,by decide⟩) 137 (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) (⟨485632477,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10495_valid endpointValue10496_valid endpointPass10495_10
theorem atomReplay10495 : Numerics.SpanFeatureBounds (atomOwner ⟨10495,by decide⟩) (atomSpan ⟨10495,by decide⟩) (atomLeft ⟨10495,by decide⟩) (atomRight ⟨10495,by decide⟩) := by
  have hs : atomSpan ⟨10495,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10495,by decide⟩ = (⟨31080102317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10495,by decide⟩ = (⟨485632477,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10495_0_0j0
  · exact n10495_0_0j1
  · exact n10495_0_0j2
  · exact n10495_0_0j3
  · exact n10495_0_0j4
  · exact n10495_0_0j5
  · exact n10495_0_0j6
  · exact n10495_0_0j7
  · exact n10495_0_0j8
  · exact n10495_0_0j9
  · exact n10495_0_0j10

theorem replayPart327 : CoversIndices AtomReplayed 10464 10496 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10464 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10464
  · intro h
    exact atomReplay10465
  · intro h
    exact atomReplay10466
  · intro h
    exact atomReplay10467
  · intro h
    exact atomReplay10468
  · intro h
    exact atomReplay10469
  · intro h
    exact atomReplay10470
  · intro h
    exact atomReplay10471
  · intro h
    exact atomReplay10472
  · intro h
    exact atomReplay10473
  · intro h
    exact atomReplay10474
  · intro h
    exact atomReplay10475
  · intro h
    exact atomReplay10476
  · intro h
    exact atomReplay10477
  · intro h
    exact atomReplay10478
  · intro h
    exact atomReplay10479
  · intro h
    exact atomReplay10480
  · intro h
    exact atomReplay10481
  · intro h
    exact atomReplay10482
  · intro h
    exact atomReplay10483
  · intro h
    exact atomReplay10484
  · intro h
    exact atomReplay10485
  · intro h
    exact atomReplay10486
  · intro h
    exact atomReplay10487
  · intro h
    exact atomReplay10488
  · intro h
    exact atomReplay10489
  · intro h
    exact atomReplay10490
  · intro h
    exact atomReplay10491
  · intro h
    exact atomReplay10492
  · intro h
    exact atomReplay10493
  · intro h
    exact atomReplay10494
  · intro h
    exact atomReplay10495
end Frankl.CertificateFeature
