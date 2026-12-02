import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part406
import Frankl.CertificateFeatureReplay.Part404
import Frankl.CertificateActiveSets.Part037
import Frankl.CertificateActiveSets.Part038
import Frankl.CertificateActiveSets.Part039
import Frankl.CertificateActiveSets.Part040
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part020
import Frankl.CertificateDerivativeRegions.Part021
import Frankl.CertificateDerivativeRegions.Part022
import Frankl.CertificateDerivativeRegions.Part039
import Frankl.CertificateDerivativeRegions.Part040
import Frankl.CertificateDerivativeRegions.Part041
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12992_0_0j0 : SpanFeatureComponent (atomOwner ⟨12992,by decide⟩) 151 (⟨1021,1350,by decide,by decide⟩ : ℚ) (⟨303,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12992_0_0v (by simp) n12992_0_0t0
private theorem n12992_0_0j1 : SpanFeatureComponent (atomOwner ⟨12992,by decide⟩) 151 (⟨1021,1350,by decide,by decide⟩ : ℚ) (⟨303,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12992_0_0v (by simp) n12992_0_0t1
private theorem n12992_0_0j2 : SpanFeatureComponent (atomOwner ⟨12992,by decide⟩) 151 (⟨1021,1350,by decide,by decide⟩ : ℚ) (⟨303,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12992_0_0v (by simp) n12992_0_0t2
private theorem n12992_0_0j3 : SpanFeatureComponent (atomOwner ⟨12992,by decide⟩) 151 (⟨1021,1350,by decide,by decide⟩ : ℚ) (⟨303,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12992_0_0v (by simp) n12992_0_0t3
private theorem n12992_0_0j6 : SpanFeatureComponent (atomOwner ⟨12992,by decide⟩) 151 (⟨1021,1350,by decide,by decide⟩ : ℚ) (⟨303,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes151) n12992_0_0v (fun _ => activeSpan151) n12992_0_0t6
private theorem n12992_0_0j7 : SpanFeatureComponent (atomOwner ⟨12992,by decide⟩) 151 (⟨1021,1350,by decide,by decide⟩ : ℚ) (⟨303,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12992_0_0v (by simp) n12992_0_0t7
private theorem n12992_0_0j8 : SpanFeatureComponent (atomOwner ⟨12992,by decide⟩) 151 (⟨1021,1350,by decide,by decide⟩ : ℚ) (⟨303,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12992_0_0v (by simp) n12992_0_0t8
private theorem n12992_0_0j9 : SpanFeatureComponent (atomOwner ⟨12992,by decide⟩) 151 (⟨1021,1350,by decide,by decide⟩ : ℚ) (⟨303,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12992_0_0v (by simp) n12992_0_0t9
private theorem n12992_1_0j5 : SpanFeatureComponent (atomOwner ⟨12992,by decide⟩) 151 (⟨1021,1350,by decide,by decide⟩ : ℚ) (⟨130789,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12992_1_0v (by simp) n12992_1_0t5
private theorem n12992_1_1j5 : SpanFeatureComponent (atomOwner ⟨12992,by decide⟩) 151 (⟨130789,172800,by decide,by decide⟩ : ℚ) (⟨303,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12992_1_1v (by simp) n12992_1_1t5
private theorem n12992_0_0j5 : SpanFeatureComponent (atomOwner ⟨12992,by decide⟩) 151 (⟨1021,1350,by decide,by decide⟩ : ℚ) (⟨303,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12992_1_0j5 n12992_1_1j5
private theorem n12992_0_0j4 : SpanFeatureComponent (atomOwner ⟨12992,by decide⟩) 151 (⟨1021,1350,by decide,by decide⟩ : ℚ) (⟨303,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion166.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12992_valid endpointValue12993_valid endpointPass12992_4
private theorem n12992_0_0j10 : SpanFeatureComponent (atomOwner ⟨12992,by decide⟩) 151 (⟨1021,1350,by decide,by decide⟩ : ℚ) (⟨303,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion319.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12992_valid endpointValue12993_valid endpointPass12992_10
theorem atomReplay12992 : Numerics.SpanFeatureBounds (atomOwner ⟨12992,by decide⟩) (atomSpan ⟨12992,by decide⟩) (atomLeft ⟨12992,by decide⟩) (atomRight ⟨12992,by decide⟩) := by
  have hs : atomSpan ⟨12992,by decide⟩ = 151 := by decide +kernel
  have hl : atomLeft ⟨12992,by decide⟩ = (⟨1021,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12992,by decide⟩ = (⟨303,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12992_0_0j0
  · exact n12992_0_0j1
  · exact n12992_0_0j2
  · exact n12992_0_0j3
  · exact n12992_0_0j4
  · exact n12992_0_0j5
  · exact n12992_0_0j6
  · exact n12992_0_0j7
  · exact n12992_0_0j8
  · exact n12992_0_0j9
  · exact n12992_0_0j10
private theorem n12993_0_0j0 : SpanFeatureComponent (atomOwner ⟨12993,by decide⟩) 151 (⟨303,400,by decide,by decide⟩ : ℚ) (⟨4097,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12993_0_0v (by simp) n12993_0_0t0
private theorem n12993_0_0j1 : SpanFeatureComponent (atomOwner ⟨12993,by decide⟩) 151 (⟨303,400,by decide,by decide⟩ : ℚ) (⟨4097,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12993_0_0v (by simp) n12993_0_0t1
private theorem n12993_0_0j2 : SpanFeatureComponent (atomOwner ⟨12993,by decide⟩) 151 (⟨303,400,by decide,by decide⟩ : ℚ) (⟨4097,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12993_0_0v (by simp) n12993_0_0t2
private theorem n12993_0_0j3 : SpanFeatureComponent (atomOwner ⟨12993,by decide⟩) 151 (⟨303,400,by decide,by decide⟩ : ℚ) (⟨4097,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12993_0_0v (by simp) n12993_0_0t3
private theorem n12993_0_0j6 : SpanFeatureComponent (atomOwner ⟨12993,by decide⟩) 151 (⟨303,400,by decide,by decide⟩ : ℚ) (⟨4097,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes151) n12993_0_0v (fun _ => activeSpan151) n12993_0_0t6
private theorem n12993_0_0j7 : SpanFeatureComponent (atomOwner ⟨12993,by decide⟩) 151 (⟨303,400,by decide,by decide⟩ : ℚ) (⟨4097,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12993_0_0v (by simp) n12993_0_0t7
private theorem n12993_0_0j8 : SpanFeatureComponent (atomOwner ⟨12993,by decide⟩) 151 (⟨303,400,by decide,by decide⟩ : ℚ) (⟨4097,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12993_0_0v (by simp) n12993_0_0t8
private theorem n12993_0_0j9 : SpanFeatureComponent (atomOwner ⟨12993,by decide⟩) 151 (⟨303,400,by decide,by decide⟩ : ℚ) (⟨4097,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12993_0_0v (by simp) n12993_0_0t9
private theorem n12993_1_0j5 : SpanFeatureComponent (atomOwner ⟨12993,by decide⟩) 151 (⟨303,400,by decide,by decide⟩ : ℚ) (⟨131003,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12993_1_0v (by simp) n12993_1_0t5
private theorem n12993_1_1j5 : SpanFeatureComponent (atomOwner ⟨12993,by decide⟩) 151 (⟨131003,172800,by decide,by decide⟩ : ℚ) (⟨4097,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12993_1_1v (by simp) n12993_1_1t5
private theorem n12993_0_0j5 : SpanFeatureComponent (atomOwner ⟨12993,by decide⟩) 151 (⟨303,400,by decide,by decide⟩ : ℚ) (⟨4097,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12993_1_0j5 n12993_1_1j5
private theorem n12993_0_0j4 : SpanFeatureComponent (atomOwner ⟨12993,by decide⟩) 151 (⟨303,400,by decide,by decide⟩ : ℚ) (⟨4097,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion166.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12993_valid endpointValue12994_valid endpointPass12993_4
private theorem n12993_0_0j10 : SpanFeatureComponent (atomOwner ⟨12993,by decide⟩) 151 (⟨303,400,by decide,by decide⟩ : ℚ) (⟨4097,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion319.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12993_valid endpointValue12994_valid endpointPass12993_10
theorem atomReplay12993 : Numerics.SpanFeatureBounds (atomOwner ⟨12993,by decide⟩) (atomSpan ⟨12993,by decide⟩) (atomLeft ⟨12993,by decide⟩) (atomRight ⟨12993,by decide⟩) := by
  have hs : atomSpan ⟨12993,by decide⟩ = 151 := by decide +kernel
  have hl : atomLeft ⟨12993,by decide⟩ = (⟨303,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12993,by decide⟩ = (⟨4097,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12993_0_0j0
  · exact n12993_0_0j1
  · exact n12993_0_0j2
  · exact n12993_0_0j3
  · exact n12993_0_0j4
  · exact n12993_0_0j5
  · exact n12993_0_0j6
  · exact n12993_0_0j7
  · exact n12993_0_0j8
  · exact n12993_0_0j9
  · exact n12993_0_0j10
private theorem n12994_0_0j0 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4097,5400,by decide,by decide⟩ : ℚ) (⟨19,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12994_0_0v (by simp) n12994_0_0t0
private theorem n12994_0_0j1 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4097,5400,by decide,by decide⟩ : ℚ) (⟨19,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12994_0_0v (by simp) n12994_0_0t1
private theorem n12994_0_0j2 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4097,5400,by decide,by decide⟩ : ℚ) (⟨19,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12994_0_0v (by simp) n12994_0_0t2
private theorem n12994_0_0j3 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4097,5400,by decide,by decide⟩ : ℚ) (⟨19,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12994_0_0v (by simp) n12994_0_0t3
private theorem n12994_0_0j6 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4097,5400,by decide,by decide⟩ : ℚ) (⟨19,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes151) n12994_0_0v (fun _ => activeSpan151) n12994_0_0t6
private theorem n12994_0_0j7 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4097,5400,by decide,by decide⟩ : ℚ) (⟨19,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12994_0_0v (by simp) n12994_0_0t7
private theorem n12994_0_0j8 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4097,5400,by decide,by decide⟩ : ℚ) (⟨19,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12994_0_0v (by simp) n12994_0_0t8
private theorem n12994_0_0j9 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4097,5400,by decide,by decide⟩ : ℚ) (⟨19,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12994_0_0v (by simp) n12994_0_0t9
private theorem n12994_2_0j5 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4097,5400,by decide,by decide⟩ : ℚ) (⟨4859,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12994_2_0v (by simp) n12994_2_0t5
private theorem n12994_2_1j5 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4859,6400,by decide,by decide⟩ : ℚ) (⟨2051,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12994_2_1v (by simp) n12994_2_1t5
private theorem n12994_1_0j5 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4097,5400,by decide,by decide⟩ : ℚ) (⟨2051,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12994_2_0j5 n12994_2_1j5
private theorem n12994_1_1j5 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨2051,2700,by decide,by decide⟩ : ℚ) (⟨19,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12994_1_1v (by simp) n12994_1_1t5
private theorem n12994_0_0j5 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4097,5400,by decide,by decide⟩ : ℚ) (⟨19,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12994_1_0j5 n12994_1_1j5
private theorem n12994_0_0j4 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4097,5400,by decide,by decide⟩ : ℚ) (⟨19,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion166.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12994_valid endpointValue12995_valid endpointPass12994_4
private theorem n12994_0_0j10 : SpanFeatureComponent (atomOwner ⟨12994,by decide⟩) 151 (⟨4097,5400,by decide,by decide⟩ : ℚ) (⟨19,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion319.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12994_valid endpointValue12995_valid endpointPass12994_10
theorem atomReplay12994 : Numerics.SpanFeatureBounds (atomOwner ⟨12994,by decide⟩) (atomSpan ⟨12994,by decide⟩) (atomLeft ⟨12994,by decide⟩) (atomRight ⟨12994,by decide⟩) := by
  have hs : atomSpan ⟨12994,by decide⟩ = 151 := by decide +kernel
  have hl : atomLeft ⟨12994,by decide⟩ = (⟨4097,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12994,by decide⟩ = (⟨19,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12994_0_0j0
  · exact n12994_0_0j1
  · exact n12994_0_0j2
  · exact n12994_0_0j3
  · exact n12994_0_0j4
  · exact n12994_0_0j5
  · exact n12994_0_0j6
  · exact n12994_0_0j7
  · exact n12994_0_0j8
  · exact n12994_0_0j9
  · exact n12994_0_0j10
private theorem n12995_0_0j0 : SpanFeatureComponent (atomOwner ⟨12995,by decide⟩) 152 (⟨19,25,by decide,by decide⟩ : ℚ) (⟨4111,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12995_0_0v (by simp) n12995_0_0t0
private theorem n12995_0_0j1 : SpanFeatureComponent (atomOwner ⟨12995,by decide⟩) 152 (⟨19,25,by decide,by decide⟩ : ℚ) (⟨4111,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12995_0_0v (by simp) n12995_0_0t1
private theorem n12995_0_0j2 : SpanFeatureComponent (atomOwner ⟨12995,by decide⟩) 152 (⟨19,25,by decide,by decide⟩ : ℚ) (⟨4111,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12995_0_0v (by simp) n12995_0_0t2
private theorem n12995_0_0j3 : SpanFeatureComponent (atomOwner ⟨12995,by decide⟩) 152 (⟨19,25,by decide,by decide⟩ : ℚ) (⟨4111,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12995_0_0v (by simp) n12995_0_0t3
private theorem n12995_0_0j6 : SpanFeatureComponent (atomOwner ⟨12995,by decide⟩) 152 (⟨19,25,by decide,by decide⟩ : ℚ) (⟨4111,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes152) n12995_0_0v (fun _ => activeSpan152) n12995_0_0t6
private theorem n12995_0_0j7 : SpanFeatureComponent (atomOwner ⟨12995,by decide⟩) 152 (⟨19,25,by decide,by decide⟩ : ℚ) (⟨4111,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12995_0_0v (by simp) n12995_0_0t7
private theorem n12995_0_0j8 : SpanFeatureComponent (atomOwner ⟨12995,by decide⟩) 152 (⟨19,25,by decide,by decide⟩ : ℚ) (⟨4111,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12995_0_0v (by simp) n12995_0_0t8
private theorem n12995_0_0j9 : SpanFeatureComponent (atomOwner ⟨12995,by decide⟩) 152 (⟨19,25,by decide,by decide⟩ : ℚ) (⟨4111,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12995_0_0v (by simp) n12995_0_0t9
private theorem n12995_1_0j5 : SpanFeatureComponent (atomOwner ⟨12995,by decide⟩) 152 (⟨19,25,by decide,by decide⟩ : ℚ) (⟨2053,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12995_1_0v (by simp) n12995_1_0t5
private theorem n12995_1_1j5 : SpanFeatureComponent (atomOwner ⟨12995,by decide⟩) 152 (⟨2053,2700,by decide,by decide⟩ : ℚ) (⟨4111,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12995_1_1v (by simp) n12995_1_1t5
private theorem n12995_0_0j5 : SpanFeatureComponent (atomOwner ⟨12995,by decide⟩) 152 (⟨19,25,by decide,by decide⟩ : ℚ) (⟨4111,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12995_1_0j5 n12995_1_1j5
private theorem n12995_0_0j4 : SpanFeatureComponent (atomOwner ⟨12995,by decide⟩) 152 (⟨19,25,by decide,by decide⟩ : ℚ) (⟨4111,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion167.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12995_valid endpointValue12996_valid endpointPass12995_4
private theorem n12995_0_0j10 : SpanFeatureComponent (atomOwner ⟨12995,by decide⟩) 152 (⟨19,25,by decide,by decide⟩ : ℚ) (⟨4111,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion320.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12995_valid endpointValue12996_valid endpointPass12995_10
theorem atomReplay12995 : Numerics.SpanFeatureBounds (atomOwner ⟨12995,by decide⟩) (atomSpan ⟨12995,by decide⟩) (atomLeft ⟨12995,by decide⟩) (atomRight ⟨12995,by decide⟩) := by
  have hs : atomSpan ⟨12995,by decide⟩ = 152 := by decide +kernel
  have hl : atomLeft ⟨12995,by decide⟩ = (⟨19,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12995,by decide⟩ = (⟨4111,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12995_0_0j0
  · exact n12995_0_0j1
  · exact n12995_0_0j2
  · exact n12995_0_0j3
  · exact n12995_0_0j4
  · exact n12995_0_0j5
  · exact n12995_0_0j6
  · exact n12995_0_0j7
  · exact n12995_0_0j8
  · exact n12995_0_0j9
  · exact n12995_0_0j10
private theorem n12996_0_0j0 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨4111,5400,by decide,by decide⟩ : ℚ) (⟨1031,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12996_0_0v (by simp) n12996_0_0t0
private theorem n12996_0_0j1 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨4111,5400,by decide,by decide⟩ : ℚ) (⟨1031,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12996_0_0v (by simp) n12996_0_0t1
private theorem n12996_0_0j2 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨4111,5400,by decide,by decide⟩ : ℚ) (⟨1031,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12996_0_0v (by simp) n12996_0_0t2
private theorem n12996_0_0j3 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨4111,5400,by decide,by decide⟩ : ℚ) (⟨1031,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12996_0_0v (by simp) n12996_0_0t3
private theorem n12996_0_0j6 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨4111,5400,by decide,by decide⟩ : ℚ) (⟨1031,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes152) n12996_0_0v (fun _ => activeSpan152) n12996_0_0t6
private theorem n12996_0_0j7 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨4111,5400,by decide,by decide⟩ : ℚ) (⟨1031,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12996_0_0v (by simp) n12996_0_0t7
private theorem n12996_0_0j8 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨4111,5400,by decide,by decide⟩ : ℚ) (⟨1031,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12996_0_0v (by simp) n12996_0_0t8
private theorem n12996_0_0j9 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨4111,5400,by decide,by decide⟩ : ℚ) (⟨1031,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12996_0_0v (by simp) n12996_0_0t9
private theorem n12996_2_0j5 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨4111,5400,by decide,by decide⟩ : ℚ) (⟨131653,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12996_2_0v (by simp) n12996_2_0t5
private theorem n12996_2_1j5 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨131653,172800,by decide,by decide⟩ : ℚ) (⟨61,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12996_2_1v (by simp) n12996_2_1t5
private theorem n12996_1_0j5 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨4111,5400,by decide,by decide⟩ : ℚ) (⟨61,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12996_2_0j5 n12996_2_1j5
private theorem n12996_1_1j5 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨61,80,by decide,by decide⟩ : ℚ) (⟨1031,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12996_1_1v (by simp) n12996_1_1t5
private theorem n12996_0_0j5 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨4111,5400,by decide,by decide⟩ : ℚ) (⟨1031,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12996_1_0j5 n12996_1_1j5
private theorem n12996_0_0j4 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨4111,5400,by decide,by decide⟩ : ℚ) (⟨1031,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion167.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12996_valid endpointValue12997_valid endpointPass12996_4
private theorem n12996_0_0j10 : SpanFeatureComponent (atomOwner ⟨12996,by decide⟩) 152 (⟨4111,5400,by decide,by decide⟩ : ℚ) (⟨1031,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion320.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12996_valid endpointValue12997_valid endpointPass12996_10
theorem atomReplay12996 : Numerics.SpanFeatureBounds (atomOwner ⟨12996,by decide⟩) (atomSpan ⟨12996,by decide⟩) (atomLeft ⟨12996,by decide⟩) (atomRight ⟨12996,by decide⟩) := by
  have hs : atomSpan ⟨12996,by decide⟩ = 152 := by decide +kernel
  have hl : atomLeft ⟨12996,by decide⟩ = (⟨4111,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12996,by decide⟩ = (⟨1031,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12996_0_0j0
  · exact n12996_0_0j1
  · exact n12996_0_0j2
  · exact n12996_0_0j3
  · exact n12996_0_0j4
  · exact n12996_0_0j5
  · exact n12996_0_0j6
  · exact n12996_0_0j7
  · exact n12996_0_0j8
  · exact n12996_0_0j9
  · exact n12996_0_0j10
private theorem n12997_0_0j0 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨1031,1350,by decide,by decide⟩ : ℚ) (⟨153,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12997_0_0v (by simp) n12997_0_0t0
private theorem n12997_0_0j1 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨1031,1350,by decide,by decide⟩ : ℚ) (⟨153,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12997_0_0v (by simp) n12997_0_0t1
private theorem n12997_0_0j2 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨1031,1350,by decide,by decide⟩ : ℚ) (⟨153,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12997_0_0v (by simp) n12997_0_0t2
private theorem n12997_0_0j3 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨1031,1350,by decide,by decide⟩ : ℚ) (⟨153,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12997_0_0v (by simp) n12997_0_0t3
private theorem n12997_0_0j6 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨1031,1350,by decide,by decide⟩ : ℚ) (⟨153,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes152) n12997_0_0v (fun _ => activeSpan152) n12997_0_0t6
private theorem n12997_0_0j7 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨1031,1350,by decide,by decide⟩ : ℚ) (⟨153,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12997_0_0v (by simp) n12997_0_0t7
private theorem n12997_0_0j8 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨1031,1350,by decide,by decide⟩ : ℚ) (⟨153,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12997_0_0v (by simp) n12997_0_0t8
private theorem n12997_0_0j9 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨1031,1350,by decide,by decide⟩ : ℚ) (⟨153,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12997_0_0v (by simp) n12997_0_0t9
private theorem n12997_2_0j5 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨1031,1350,by decide,by decide⟩ : ℚ) (⟨4891,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12997_2_0v (by simp) n12997_2_0t5
private theorem n12997_2_1j5 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨4891,6400,by decide,by decide⟩ : ℚ) (⟨4129,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12997_2_1v (by simp) n12997_2_1t5
private theorem n12997_1_0j5 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨1031,1350,by decide,by decide⟩ : ℚ) (⟨4129,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12997_2_0j5 n12997_2_1j5
private theorem n12997_1_1j5 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨4129,5400,by decide,by decide⟩ : ℚ) (⟨153,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12997_1_1v (by simp) n12997_1_1t5
private theorem n12997_0_0j5 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨1031,1350,by decide,by decide⟩ : ℚ) (⟨153,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12997_1_0j5 n12997_1_1j5
private theorem n12997_0_0j4 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨1031,1350,by decide,by decide⟩ : ℚ) (⟨153,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion167.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12997_valid endpointValue12998_valid endpointPass12997_4
private theorem n12997_0_0j10 : SpanFeatureComponent (atomOwner ⟨12997,by decide⟩) 152 (⟨1031,1350,by decide,by decide⟩ : ℚ) (⟨153,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion320.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12997_valid endpointValue12998_valid endpointPass12997_10
theorem atomReplay12997 : Numerics.SpanFeatureBounds (atomOwner ⟨12997,by decide⟩) (atomSpan ⟨12997,by decide⟩) (atomLeft ⟨12997,by decide⟩) (atomRight ⟨12997,by decide⟩) := by
  have hs : atomSpan ⟨12997,by decide⟩ = 152 := by decide +kernel
  have hl : atomLeft ⟨12997,by decide⟩ = (⟨1031,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12997,by decide⟩ = (⟨153,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12997_0_0j0
  · exact n12997_0_0j1
  · exact n12997_0_0j2
  · exact n12997_0_0j3
  · exact n12997_0_0j4
  · exact n12997_0_0j5
  · exact n12997_0_0j6
  · exact n12997_0_0j7
  · exact n12997_0_0j8
  · exact n12997_0_0j9
  · exact n12997_0_0j10
private theorem n12998_0_0j0 : SpanFeatureComponent (atomOwner ⟨12998,by decide⟩) 153 (⟨153,200,by decide,by decide⟩ : ℚ) (⟨2069,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12998_0_0v (by simp) n12998_0_0t0
private theorem n12998_0_0j1 : SpanFeatureComponent (atomOwner ⟨12998,by decide⟩) 153 (⟨153,200,by decide,by decide⟩ : ℚ) (⟨2069,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12998_0_0v (by simp) n12998_0_0t1
private theorem n12998_0_0j2 : SpanFeatureComponent (atomOwner ⟨12998,by decide⟩) 153 (⟨153,200,by decide,by decide⟩ : ℚ) (⟨2069,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12998_0_0v (by simp) n12998_0_0t2
private theorem n12998_0_0j3 : SpanFeatureComponent (atomOwner ⟨12998,by decide⟩) 153 (⟨153,200,by decide,by decide⟩ : ℚ) (⟨2069,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12998_0_0v (by simp) n12998_0_0t3
private theorem n12998_0_0j5 : SpanFeatureComponent (atomOwner ⟨12998,by decide⟩) 153 (⟨153,200,by decide,by decide⟩ : ℚ) (⟨2069,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12998_0_0v (by simp) n12998_0_0t5
private theorem n12998_0_0j6 : SpanFeatureComponent (atomOwner ⟨12998,by decide⟩) 153 (⟨153,200,by decide,by decide⟩ : ℚ) (⟨2069,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes153) n12998_0_0v (fun _ => activeSpan153) n12998_0_0t6
private theorem n12998_0_0j7 : SpanFeatureComponent (atomOwner ⟨12998,by decide⟩) 153 (⟨153,200,by decide,by decide⟩ : ℚ) (⟨2069,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12998_0_0v (by simp) n12998_0_0t7
private theorem n12998_0_0j8 : SpanFeatureComponent (atomOwner ⟨12998,by decide⟩) 153 (⟨153,200,by decide,by decide⟩ : ℚ) (⟨2069,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12998_0_0v (by simp) n12998_0_0t8
private theorem n12998_0_0j9 : SpanFeatureComponent (atomOwner ⟨12998,by decide⟩) 153 (⟨153,200,by decide,by decide⟩ : ℚ) (⟨2069,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12998_0_0v (by simp) n12998_0_0t9
private theorem n12998_0_0j4 : SpanFeatureComponent (atomOwner ⟨12998,by decide⟩) 153 (⟨153,200,by decide,by decide⟩ : ℚ) (⟨2069,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion168.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12998_valid endpointValue12999_valid endpointPass12998_4
private theorem n12998_0_0j10 : SpanFeatureComponent (atomOwner ⟨12998,by decide⟩) 153 (⟨153,200,by decide,by decide⟩ : ℚ) (⟨2069,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion321.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12998_valid endpointValue12999_valid endpointPass12998_10
theorem atomReplay12998 : Numerics.SpanFeatureBounds (atomOwner ⟨12998,by decide⟩) (atomSpan ⟨12998,by decide⟩) (atomLeft ⟨12998,by decide⟩) (atomRight ⟨12998,by decide⟩) := by
  have hs : atomSpan ⟨12998,by decide⟩ = 153 := by decide +kernel
  have hl : atomLeft ⟨12998,by decide⟩ = (⟨153,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12998,by decide⟩ = (⟨2069,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12998_0_0j0
  · exact n12998_0_0j1
  · exact n12998_0_0j2
  · exact n12998_0_0j3
  · exact n12998_0_0j4
  · exact n12998_0_0j5
  · exact n12998_0_0j6
  · exact n12998_0_0j7
  · exact n12998_0_0j8
  · exact n12998_0_0j9
  · exact n12998_0_0j10
private theorem n12999_0_0j0 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨2069,2700,by decide,by decide⟩ : ℚ) (⟨4151,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12999_0_0v (by simp) n12999_0_0t0
private theorem n12999_0_0j1 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨2069,2700,by decide,by decide⟩ : ℚ) (⟨4151,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12999_0_0v (by simp) n12999_0_0t1
private theorem n12999_0_0j2 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨2069,2700,by decide,by decide⟩ : ℚ) (⟨4151,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12999_0_0v (by simp) n12999_0_0t2
private theorem n12999_0_0j3 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨2069,2700,by decide,by decide⟩ : ℚ) (⟨4151,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12999_0_0v (by simp) n12999_0_0t3
private theorem n12999_0_0j6 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨2069,2700,by decide,by decide⟩ : ℚ) (⟨4151,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes153) n12999_0_0v (fun _ => activeSpan153) n12999_0_0t6
private theorem n12999_0_0j7 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨2069,2700,by decide,by decide⟩ : ℚ) (⟨4151,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12999_0_0v (by simp) n12999_0_0t7
private theorem n12999_0_0j8 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨2069,2700,by decide,by decide⟩ : ℚ) (⟨4151,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12999_0_0v (by simp) n12999_0_0t8
private theorem n12999_0_0j9 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨2069,2700,by decide,by decide⟩ : ℚ) (⟨4151,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12999_0_0v (by simp) n12999_0_0t9
private theorem n12999_2_0j5 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨2069,2700,by decide,by decide⟩ : ℚ) (⟨132517,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12999_2_0v (by simp) n12999_2_0t5
private theorem n12999_2_1j5 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨132517,172800,by decide,by decide⟩ : ℚ) (⟨307,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12999_2_1v (by simp) n12999_2_1t5
private theorem n12999_1_0j5 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨2069,2700,by decide,by decide⟩ : ℚ) (⟨307,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12999_2_0j5 n12999_2_1j5
private theorem n12999_1_1j5 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨307,400,by decide,by decide⟩ : ℚ) (⟨4151,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12999_1_1v (by simp) n12999_1_1t5
private theorem n12999_0_0j5 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨2069,2700,by decide,by decide⟩ : ℚ) (⟨4151,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n12999_1_0j5 n12999_1_1j5
private theorem n12999_0_0j4 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨2069,2700,by decide,by decide⟩ : ℚ) (⟨4151,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion168.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12999_valid endpointValue13000_valid endpointPass12999_4
private theorem n12999_0_0j10 : SpanFeatureComponent (atomOwner ⟨12999,by decide⟩) 153 (⟨2069,2700,by decide,by decide⟩ : ℚ) (⟨4151,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion321.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12999_valid endpointValue13000_valid endpointPass12999_10
theorem atomReplay12999 : Numerics.SpanFeatureBounds (atomOwner ⟨12999,by decide⟩) (atomSpan ⟨12999,by decide⟩) (atomLeft ⟨12999,by decide⟩) (atomRight ⟨12999,by decide⟩) := by
  have hs : atomSpan ⟨12999,by decide⟩ = 153 := by decide +kernel
  have hl : atomLeft ⟨12999,by decide⟩ = (⟨2069,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12999,by decide⟩ = (⟨4151,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12999_0_0j0
  · exact n12999_0_0j1
  · exact n12999_0_0j2
  · exact n12999_0_0j3
  · exact n12999_0_0j4
  · exact n12999_0_0j5
  · exact n12999_0_0j6
  · exact n12999_0_0j7
  · exact n12999_0_0j8
  · exact n12999_0_0j9
  · exact n12999_0_0j10
private theorem n13000_0_0j0 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨77,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13000_0_0v (by simp) n13000_0_0t0
private theorem n13000_0_0j1 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨77,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13000_0_0v (by simp) n13000_0_0t1
private theorem n13000_0_0j2 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨77,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13000_0_0v (by simp) n13000_0_0t2
private theorem n13000_0_0j3 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨77,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13000_0_0v (by simp) n13000_0_0t3
private theorem n13000_0_0j6 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨77,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes153) n13000_0_0v (fun _ => activeSpan153) n13000_0_0t6
private theorem n13000_0_0j7 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨77,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13000_0_0v (by simp) n13000_0_0t7
private theorem n13000_0_0j8 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨77,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13000_0_0v (by simp) n13000_0_0t8
private theorem n13000_0_0j9 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨77,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13000_0_0v (by simp) n13000_0_0t9
private theorem n13000_3_0j5 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨1063027,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13000_3_0v (by simp) n13000_3_0t5
private theorem n13000_3_1j5 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨1063027,1382400,by decide,by decide⟩ : ℚ) (⟨4923,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13000_3_1v (by simp) n13000_3_1t5
private theorem n13000_2_0j5 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨4923,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13000_3_0j5 n13000_3_1j5
private theorem n13000_2_1j5 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4923,6400,by decide,by decide⟩ : ℚ) (⟨1039,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13000_2_1v (by simp) n13000_2_1t5
private theorem n13000_1_0j5 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨1039,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13000_2_0j5 n13000_2_1j5
private theorem n13000_1_1j5 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨1039,1350,by decide,by decide⟩ : ℚ) (⟨77,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13000_1_1v (by simp) n13000_1_1t5
private theorem n13000_0_0j5 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨77,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13000_1_0j5 n13000_1_1j5
private theorem n13000_0_0j4 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨77,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion168.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13000_valid endpointValue13001_valid endpointPass13000_4
private theorem n13000_0_0j10 : SpanFeatureComponent (atomOwner ⟨13000,by decide⟩) 153 (⟨4151,5400,by decide,by decide⟩ : ℚ) (⟨77,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion321.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13000_valid endpointValue13001_valid endpointPass13000_10
theorem atomReplay13000 : Numerics.SpanFeatureBounds (atomOwner ⟨13000,by decide⟩) (atomSpan ⟨13000,by decide⟩) (atomLeft ⟨13000,by decide⟩) (atomRight ⟨13000,by decide⟩) := by
  have hs : atomSpan ⟨13000,by decide⟩ = 153 := by decide +kernel
  have hl : atomLeft ⟨13000,by decide⟩ = (⟨4151,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13000,by decide⟩ = (⟨77,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13000_0_0j0
  · exact n13000_0_0j1
  · exact n13000_0_0j2
  · exact n13000_0_0j3
  · exact n13000_0_0j4
  · exact n13000_0_0j5
  · exact n13000_0_0j6
  · exact n13000_0_0j7
  · exact n13000_0_0j8
  · exact n13000_0_0j9
  · exact n13000_0_0j10
private theorem n13001_0_0j0 : SpanFeatureComponent (atomOwner ⟨13001,by decide⟩) 154 (⟨77,100,by decide,by decide⟩ : ℚ) (⟨833,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13001_0_0v (by simp) n13001_0_0t0
private theorem n13001_0_0j1 : SpanFeatureComponent (atomOwner ⟨13001,by decide⟩) 154 (⟨77,100,by decide,by decide⟩ : ℚ) (⟨833,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13001_0_0v (by simp) n13001_0_0t1
private theorem n13001_0_0j2 : SpanFeatureComponent (atomOwner ⟨13001,by decide⟩) 154 (⟨77,100,by decide,by decide⟩ : ℚ) (⟨833,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13001_0_0v (by simp) n13001_0_0t2
private theorem n13001_0_0j3 : SpanFeatureComponent (atomOwner ⟨13001,by decide⟩) 154 (⟨77,100,by decide,by decide⟩ : ℚ) (⟨833,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13001_0_0v (by simp) n13001_0_0t3
private theorem n13001_0_0j6 : SpanFeatureComponent (atomOwner ⟨13001,by decide⟩) 154 (⟨77,100,by decide,by decide⟩ : ℚ) (⟨833,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes154) n13001_0_0v (fun _ => activeSpan154) n13001_0_0t6
private theorem n13001_0_0j7 : SpanFeatureComponent (atomOwner ⟨13001,by decide⟩) 154 (⟨77,100,by decide,by decide⟩ : ℚ) (⟨833,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13001_0_0v (by simp) n13001_0_0t7
private theorem n13001_0_0j8 : SpanFeatureComponent (atomOwner ⟨13001,by decide⟩) 154 (⟨77,100,by decide,by decide⟩ : ℚ) (⟨833,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13001_0_0v (by simp) n13001_0_0t8
private theorem n13001_0_0j9 : SpanFeatureComponent (atomOwner ⟨13001,by decide⟩) 154 (⟨77,100,by decide,by decide⟩ : ℚ) (⟨833,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13001_0_0v (by simp) n13001_0_0t9
private theorem n13001_1_0j5 : SpanFeatureComponent (atomOwner ⟨13001,by decide⟩) 154 (⟨77,100,by decide,by decide⟩ : ℚ) (⟨104,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13001_1_0v (by simp) n13001_1_0t5
private theorem n13001_1_1j5 : SpanFeatureComponent (atomOwner ⟨13001,by decide⟩) 154 (⟨104,135,by decide,by decide⟩ : ℚ) (⟨833,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13001_1_1v (by simp) n13001_1_1t5
private theorem n13001_0_0j5 : SpanFeatureComponent (atomOwner ⟨13001,by decide⟩) 154 (⟨77,100,by decide,by decide⟩ : ℚ) (⟨833,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13001_1_0j5 n13001_1_1j5
private theorem n13001_0_0j4 : SpanFeatureComponent (atomOwner ⟨13001,by decide⟩) 154 (⟨77,100,by decide,by decide⟩ : ℚ) (⟨833,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion169.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13001_valid endpointValue13002_valid endpointPass13001_4
private theorem n13001_0_0j10 : SpanFeatureComponent (atomOwner ⟨13001,by decide⟩) 154 (⟨77,100,by decide,by decide⟩ : ℚ) (⟨833,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion322.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13001_valid endpointValue13002_valid endpointPass13001_10
theorem atomReplay13001 : Numerics.SpanFeatureBounds (atomOwner ⟨13001,by decide⟩) (atomSpan ⟨13001,by decide⟩) (atomLeft ⟨13001,by decide⟩) (atomRight ⟨13001,by decide⟩) := by
  have hs : atomSpan ⟨13001,by decide⟩ = 154 := by decide +kernel
  have hl : atomLeft ⟨13001,by decide⟩ = (⟨77,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13001,by decide⟩ = (⟨833,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13001_0_0j0
  · exact n13001_0_0j1
  · exact n13001_0_0j2
  · exact n13001_0_0j3
  · exact n13001_0_0j4
  · exact n13001_0_0j5
  · exact n13001_0_0j6
  · exact n13001_0_0j7
  · exact n13001_0_0j8
  · exact n13001_0_0j9
  · exact n13001_0_0j10
private theorem n13002_0_0j0 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨2089,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13002_0_0v (by simp) n13002_0_0t0
private theorem n13002_0_0j1 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨2089,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13002_0_0v (by simp) n13002_0_0t1
private theorem n13002_0_0j2 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨2089,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13002_0_0v (by simp) n13002_0_0t2
private theorem n13002_0_0j3 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨2089,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13002_0_0v (by simp) n13002_0_0t3
private theorem n13002_0_0j6 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨2089,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes154) n13002_0_0v (fun _ => activeSpan154) n13002_0_0t6
private theorem n13002_0_0j7 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨2089,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13002_0_0v (by simp) n13002_0_0t7
private theorem n13002_0_0j8 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨2089,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13002_0_0v (by simp) n13002_0_0t8
private theorem n13002_0_0j9 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨2089,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13002_0_0v (by simp) n13002_0_0t9
private theorem n13002_3_0j5 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨7901,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13002_3_0v (by simp) n13002_3_0t5
private theorem n13002_3_1j5 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨7901,10240,by decide,by decide⟩ : ℚ) (⟨133381,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13002_3_1v (by simp) n13002_3_1t5
private theorem n13002_2_0j5 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨133381,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13002_3_0j5 n13002_3_1j5
private theorem n13002_2_1j5 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨133381,172800,by decide,by decide⟩ : ℚ) (⟨309,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13002_2_1v (by simp) n13002_2_1t5
private theorem n13002_1_0j5 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨309,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13002_2_0j5 n13002_2_1j5
private theorem n13002_1_1j5 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨309,400,by decide,by decide⟩ : ℚ) (⟨2089,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13002_1_1v (by simp) n13002_1_1t5
private theorem n13002_0_0j5 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨2089,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13002_1_0j5 n13002_1_1j5
private theorem n13002_0_0j4 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨2089,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion169.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13002_valid endpointValue13003_valid endpointPass13002_4
private theorem n13002_0_0j10 : SpanFeatureComponent (atomOwner ⟨13002,by decide⟩) 154 (⟨833,1080,by decide,by decide⟩ : ℚ) (⟨2089,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion322.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13002_valid endpointValue13003_valid endpointPass13002_10
theorem atomReplay13002 : Numerics.SpanFeatureBounds (atomOwner ⟨13002,by decide⟩) (atomSpan ⟨13002,by decide⟩) (atomLeft ⟨13002,by decide⟩) (atomRight ⟨13002,by decide⟩) := by
  have hs : atomSpan ⟨13002,by decide⟩ = 154 := by decide +kernel
  have hl : atomLeft ⟨13002,by decide⟩ = (⟨833,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13002,by decide⟩ = (⟨2089,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13002_0_0j0
  · exact n13002_0_0j1
  · exact n13002_0_0j2
  · exact n13002_0_0j3
  · exact n13002_0_0j4
  · exact n13002_0_0j5
  · exact n13002_0_0j6
  · exact n13002_0_0j7
  · exact n13002_0_0j8
  · exact n13002_0_0j9
  · exact n13002_0_0j10
private theorem n13003_0_0j0 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨2089,2700,by decide,by decide⟩ : ℚ) (⟨31,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13003_0_0v (by simp) n13003_0_0t0
private theorem n13003_0_0j1 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨2089,2700,by decide,by decide⟩ : ℚ) (⟨31,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13003_0_0v (by simp) n13003_0_0t1
private theorem n13003_0_0j2 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨2089,2700,by decide,by decide⟩ : ℚ) (⟨31,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13003_0_0v (by simp) n13003_0_0t2
private theorem n13003_0_0j3 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨2089,2700,by decide,by decide⟩ : ℚ) (⟨31,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13003_0_0v (by simp) n13003_0_0t3
private theorem n13003_0_0j6 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨2089,2700,by decide,by decide⟩ : ℚ) (⟨31,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes154) n13003_0_0v (fun _ => activeSpan154) n13003_0_0t6
private theorem n13003_0_0j7 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨2089,2700,by decide,by decide⟩ : ℚ) (⟨31,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13003_0_0v (by simp) n13003_0_0t7
private theorem n13003_0_0j8 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨2089,2700,by decide,by decide⟩ : ℚ) (⟨31,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13003_0_0v (by simp) n13003_0_0t8
private theorem n13003_0_0j9 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨2089,2700,by decide,by decide⟩ : ℚ) (⟨31,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13003_0_0v (by simp) n13003_0_0t9
private theorem n13003_2_0j5 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨2089,2700,by decide,by decide⟩ : ℚ) (⟨991,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13003_2_0v (by simp) n13003_2_0t5
private theorem n13003_2_1j5 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨991,1280,by decide,by decide⟩ : ℚ) (⟨4183,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13003_2_1v (by simp) n13003_2_1t5
private theorem n13003_1_0j5 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨2089,2700,by decide,by decide⟩ : ℚ) (⟨4183,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13003_2_0j5 n13003_2_1j5
private theorem n13003_1_1j5 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨4183,5400,by decide,by decide⟩ : ℚ) (⟨31,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13003_1_1v (by simp) n13003_1_1t5
private theorem n13003_0_0j5 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨2089,2700,by decide,by decide⟩ : ℚ) (⟨31,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13003_1_0j5 n13003_1_1j5
private theorem n13003_0_0j4 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨2089,2700,by decide,by decide⟩ : ℚ) (⟨31,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion169.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13003_valid endpointValue13004_valid endpointPass13003_4
private theorem n13003_0_0j10 : SpanFeatureComponent (atomOwner ⟨13003,by decide⟩) 154 (⟨2089,2700,by decide,by decide⟩ : ℚ) (⟨31,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion322.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13003_valid endpointValue13004_valid endpointPass13003_10
theorem atomReplay13003 : Numerics.SpanFeatureBounds (atomOwner ⟨13003,by decide⟩) (atomSpan ⟨13003,by decide⟩) (atomLeft ⟨13003,by decide⟩) (atomRight ⟨13003,by decide⟩) := by
  have hs : atomSpan ⟨13003,by decide⟩ = 154 := by decide +kernel
  have hl : atomLeft ⟨13003,by decide⟩ = (⟨2089,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13003,by decide⟩ = (⟨31,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13003_0_0j0
  · exact n13003_0_0j1
  · exact n13003_0_0j2
  · exact n13003_0_0j3
  · exact n13003_0_0j4
  · exact n13003_0_0j5
  · exact n13003_0_0j6
  · exact n13003_0_0j7
  · exact n13003_0_0j8
  · exact n13003_0_0j9
  · exact n13003_0_0j10
private theorem n13004_0_0j0 : SpanFeatureComponent (atomOwner ⟨13004,by decide⟩) 155 (⟨31,40,by decide,by decide⟩ : ℚ) (⟨524,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13004_0_0v (by simp) n13004_0_0t0
private theorem n13004_0_0j1 : SpanFeatureComponent (atomOwner ⟨13004,by decide⟩) 155 (⟨31,40,by decide,by decide⟩ : ℚ) (⟨524,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13004_0_0v (by simp) n13004_0_0t1
private theorem n13004_0_0j2 : SpanFeatureComponent (atomOwner ⟨13004,by decide⟩) 155 (⟨31,40,by decide,by decide⟩ : ℚ) (⟨524,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13004_0_0v (by simp) n13004_0_0t2
private theorem n13004_0_0j3 : SpanFeatureComponent (atomOwner ⟨13004,by decide⟩) 155 (⟨31,40,by decide,by decide⟩ : ℚ) (⟨524,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13004_0_0v (by simp) n13004_0_0t3
private theorem n13004_0_0j5 : SpanFeatureComponent (atomOwner ⟨13004,by decide⟩) 155 (⟨31,40,by decide,by decide⟩ : ℚ) (⟨524,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13004_0_0v (by simp) n13004_0_0t5
private theorem n13004_0_0j6 : SpanFeatureComponent (atomOwner ⟨13004,by decide⟩) 155 (⟨31,40,by decide,by decide⟩ : ℚ) (⟨524,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes155) n13004_0_0v (fun _ => activeSpan155) n13004_0_0t6
private theorem n13004_0_0j7 : SpanFeatureComponent (atomOwner ⟨13004,by decide⟩) 155 (⟨31,40,by decide,by decide⟩ : ℚ) (⟨524,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13004_0_0v (by simp) n13004_0_0t7
private theorem n13004_0_0j8 : SpanFeatureComponent (atomOwner ⟨13004,by decide⟩) 155 (⟨31,40,by decide,by decide⟩ : ℚ) (⟨524,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13004_0_0v (by simp) n13004_0_0t8
private theorem n13004_0_0j9 : SpanFeatureComponent (atomOwner ⟨13004,by decide⟩) 155 (⟨31,40,by decide,by decide⟩ : ℚ) (⟨524,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13004_0_0v (by simp) n13004_0_0t9
private theorem n13004_0_0j4 : SpanFeatureComponent (atomOwner ⟨13004,by decide⟩) 155 (⟨31,40,by decide,by decide⟩ : ℚ) (⟨524,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion170.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13004_valid endpointValue13005_valid endpointPass13004_4
private theorem n13004_0_0j10 : SpanFeatureComponent (atomOwner ⟨13004,by decide⟩) 155 (⟨31,40,by decide,by decide⟩ : ℚ) (⟨524,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion323.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13004_valid endpointValue13005_valid endpointPass13004_10
theorem atomReplay13004 : Numerics.SpanFeatureBounds (atomOwner ⟨13004,by decide⟩) (atomSpan ⟨13004,by decide⟩) (atomLeft ⟨13004,by decide⟩) (atomRight ⟨13004,by decide⟩) := by
  have hs : atomSpan ⟨13004,by decide⟩ = 155 := by decide +kernel
  have hl : atomLeft ⟨13004,by decide⟩ = (⟨31,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13004,by decide⟩ = (⟨524,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13004_0_0j0
  · exact n13004_0_0j1
  · exact n13004_0_0j2
  · exact n13004_0_0j3
  · exact n13004_0_0j4
  · exact n13004_0_0j5
  · exact n13004_0_0j6
  · exact n13004_0_0j7
  · exact n13004_0_0j8
  · exact n13004_0_0j9
  · exact n13004_0_0j10
private theorem n13005_0_0j0 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨524,675,by decide,by decide⟩ : ℚ) (⟨841,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13005_0_0v (by simp) n13005_0_0t0
private theorem n13005_0_0j1 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨524,675,by decide,by decide⟩ : ℚ) (⟨841,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13005_0_0v (by simp) n13005_0_0t1
private theorem n13005_0_0j2 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨524,675,by decide,by decide⟩ : ℚ) (⟨841,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13005_0_0v (by simp) n13005_0_0t2
private theorem n13005_0_0j3 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨524,675,by decide,by decide⟩ : ℚ) (⟨841,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13005_0_0v (by simp) n13005_0_0t3
private theorem n13005_0_0j6 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨524,675,by decide,by decide⟩ : ℚ) (⟨841,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes155) n13005_0_0v (fun _ => activeSpan155) n13005_0_0t6
private theorem n13005_0_0j7 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨524,675,by decide,by decide⟩ : ℚ) (⟨841,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13005_0_0v (by simp) n13005_0_0t7
private theorem n13005_0_0j8 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨524,675,by decide,by decide⟩ : ℚ) (⟨841,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13005_0_0v (by simp) n13005_0_0t8
private theorem n13005_0_0j9 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨524,675,by decide,by decide⟩ : ℚ) (⟨841,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13005_0_0v (by simp) n13005_0_0t9
private theorem n13005_2_0j5 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨524,675,by decide,by decide⟩ : ℚ) (⟨26849,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13005_2_0v (by simp) n13005_2_0t5
private theorem n13005_2_1j5 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨26849,34560,by decide,by decide⟩ : ℚ) (⟨311,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13005_2_1v (by simp) n13005_2_1t5
private theorem n13005_1_0j5 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨524,675,by decide,by decide⟩ : ℚ) (⟨311,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13005_2_0j5 n13005_2_1j5
private theorem n13005_1_1j5 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨311,400,by decide,by decide⟩ : ℚ) (⟨841,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13005_1_1v (by simp) n13005_1_1t5
private theorem n13005_0_0j5 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨524,675,by decide,by decide⟩ : ℚ) (⟨841,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13005_1_0j5 n13005_1_1j5
private theorem n13005_0_0j4 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨524,675,by decide,by decide⟩ : ℚ) (⟨841,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion170.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13005_valid endpointValue13006_valid endpointPass13005_4
private theorem n13005_0_0j10 : SpanFeatureComponent (atomOwner ⟨13005,by decide⟩) 155 (⟨524,675,by decide,by decide⟩ : ℚ) (⟨841,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion323.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13005_valid endpointValue13006_valid endpointPass13005_10
theorem atomReplay13005 : Numerics.SpanFeatureBounds (atomOwner ⟨13005,by decide⟩) (atomSpan ⟨13005,by decide⟩) (atomLeft ⟨13005,by decide⟩) (atomRight ⟨13005,by decide⟩) := by
  have hs : atomSpan ⟨13005,by decide⟩ = 155 := by decide +kernel
  have hl : atomLeft ⟨13005,by decide⟩ = (⟨524,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13005,by decide⟩ = (⟨841,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13005_0_0j0
  · exact n13005_0_0j1
  · exact n13005_0_0j2
  · exact n13005_0_0j3
  · exact n13005_0_0j4
  · exact n13005_0_0j5
  · exact n13005_0_0j6
  · exact n13005_0_0j7
  · exact n13005_0_0j8
  · exact n13005_0_0j9
  · exact n13005_0_0j10
private theorem n13006_0_0j0 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨841,1080,by decide,by decide⟩ : ℚ) (⟨39,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13006_0_0v (by simp) n13006_0_0t0
private theorem n13006_0_0j1 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨841,1080,by decide,by decide⟩ : ℚ) (⟨39,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13006_0_0v (by simp) n13006_0_0t1
private theorem n13006_0_0j2 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨841,1080,by decide,by decide⟩ : ℚ) (⟨39,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13006_0_0v (by simp) n13006_0_0t2
private theorem n13006_0_0j3 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨841,1080,by decide,by decide⟩ : ℚ) (⟨39,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13006_0_0v (by simp) n13006_0_0t3
private theorem n13006_0_0j6 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨841,1080,by decide,by decide⟩ : ℚ) (⟨39,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes155) n13006_0_0v (fun _ => activeSpan155) n13006_0_0t6
private theorem n13006_0_0j7 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨841,1080,by decide,by decide⟩ : ℚ) (⟨39,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13006_0_0v (by simp) n13006_0_0t7
private theorem n13006_0_0j8 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨841,1080,by decide,by decide⟩ : ℚ) (⟨39,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13006_0_0v (by simp) n13006_0_0t8
private theorem n13006_0_0j9 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨841,1080,by decide,by decide⟩ : ℚ) (⟨39,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13006_0_0v (by simp) n13006_0_0t9
private theorem n13006_2_0j5 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨841,1080,by decide,by decide⟩ : ℚ) (⟨4987,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13006_2_0v (by simp) n13006_2_0t5
private theorem n13006_2_1j5 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨4987,6400,by decide,by decide⟩ : ℚ) (⟨421,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13006_2_1v (by simp) n13006_2_1t5
private theorem n13006_1_0j5 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨841,1080,by decide,by decide⟩ : ℚ) (⟨421,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13006_2_0j5 n13006_2_1j5
private theorem n13006_1_1j5 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨421,540,by decide,by decide⟩ : ℚ) (⟨39,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13006_1_1v (by simp) n13006_1_1t5
private theorem n13006_0_0j5 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨841,1080,by decide,by decide⟩ : ℚ) (⟨39,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13006_1_0j5 n13006_1_1j5
private theorem n13006_0_0j4 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨841,1080,by decide,by decide⟩ : ℚ) (⟨39,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion170.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13006_valid endpointValue13007_valid endpointPass13006_4
private theorem n13006_0_0j10 : SpanFeatureComponent (atomOwner ⟨13006,by decide⟩) 155 (⟨841,1080,by decide,by decide⟩ : ℚ) (⟨39,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion323.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13006_valid endpointValue13007_valid endpointPass13006_10
theorem atomReplay13006 : Numerics.SpanFeatureBounds (atomOwner ⟨13006,by decide⟩) (atomSpan ⟨13006,by decide⟩) (atomLeft ⟨13006,by decide⟩) (atomRight ⟨13006,by decide⟩) := by
  have hs : atomSpan ⟨13006,by decide⟩ = 155 := by decide +kernel
  have hl : atomLeft ⟨13006,by decide⟩ = (⟨841,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13006,by decide⟩ = (⟨39,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13006_0_0j0
  · exact n13006_0_0j1
  · exact n13006_0_0j2
  · exact n13006_0_0j3
  · exact n13006_0_0j4
  · exact n13006_0_0j5
  · exact n13006_0_0j6
  · exact n13006_0_0j7
  · exact n13006_0_0j8
  · exact n13006_0_0j9
  · exact n13006_0_0j10
private theorem n13007_0_0j0 : SpanFeatureComponent (atomOwner ⟨13007,by decide⟩) 156 (⟨39,50,by decide,by decide⟩ : ℚ) (⟨4219,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13007_0_0v (by simp) n13007_0_0t0
private theorem n13007_0_0j1 : SpanFeatureComponent (atomOwner ⟨13007,by decide⟩) 156 (⟨39,50,by decide,by decide⟩ : ℚ) (⟨4219,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13007_0_0v (by simp) n13007_0_0t1
private theorem n13007_0_0j2 : SpanFeatureComponent (atomOwner ⟨13007,by decide⟩) 156 (⟨39,50,by decide,by decide⟩ : ℚ) (⟨4219,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13007_0_0v (by simp) n13007_0_0t2
private theorem n13007_0_0j3 : SpanFeatureComponent (atomOwner ⟨13007,by decide⟩) 156 (⟨39,50,by decide,by decide⟩ : ℚ) (⟨4219,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13007_0_0v (by simp) n13007_0_0t3
private theorem n13007_0_0j6 : SpanFeatureComponent (atomOwner ⟨13007,by decide⟩) 156 (⟨39,50,by decide,by decide⟩ : ℚ) (⟨4219,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes156) n13007_0_0v (fun _ => activeSpan156) n13007_0_0t6
private theorem n13007_0_0j7 : SpanFeatureComponent (atomOwner ⟨13007,by decide⟩) 156 (⟨39,50,by decide,by decide⟩ : ℚ) (⟨4219,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13007_0_0v (by simp) n13007_0_0t7
private theorem n13007_0_0j8 : SpanFeatureComponent (atomOwner ⟨13007,by decide⟩) 156 (⟨39,50,by decide,by decide⟩ : ℚ) (⟨4219,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13007_0_0v (by simp) n13007_0_0t8
private theorem n13007_0_0j9 : SpanFeatureComponent (atomOwner ⟨13007,by decide⟩) 156 (⟨39,50,by decide,by decide⟩ : ℚ) (⟨4219,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13007_0_0v (by simp) n13007_0_0t9
private theorem n13007_1_0j5 : SpanFeatureComponent (atomOwner ⟨13007,by decide⟩) 156 (⟨39,50,by decide,by decide⟩ : ℚ) (⟨2107,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13007_1_0v (by simp) n13007_1_0t5
private theorem n13007_1_1j5 : SpanFeatureComponent (atomOwner ⟨13007,by decide⟩) 156 (⟨2107,2700,by decide,by decide⟩ : ℚ) (⟨4219,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13007_1_1v (by simp) n13007_1_1t5
private theorem n13007_0_0j5 : SpanFeatureComponent (atomOwner ⟨13007,by decide⟩) 156 (⟨39,50,by decide,by decide⟩ : ℚ) (⟨4219,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13007_1_0j5 n13007_1_1j5
private theorem n13007_0_0j4 : SpanFeatureComponent (atomOwner ⟨13007,by decide⟩) 156 (⟨39,50,by decide,by decide⟩ : ℚ) (⟨4219,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion171.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13007_valid endpointValue13008_valid endpointPass13007_4
private theorem n13007_0_0j10 : SpanFeatureComponent (atomOwner ⟨13007,by decide⟩) 156 (⟨39,50,by decide,by decide⟩ : ℚ) (⟨4219,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion324.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13007_valid endpointValue13008_valid endpointPass13007_10
theorem atomReplay13007 : Numerics.SpanFeatureBounds (atomOwner ⟨13007,by decide⟩) (atomSpan ⟨13007,by decide⟩) (atomLeft ⟨13007,by decide⟩) (atomRight ⟨13007,by decide⟩) := by
  have hs : atomSpan ⟨13007,by decide⟩ = 156 := by decide +kernel
  have hl : atomLeft ⟨13007,by decide⟩ = (⟨39,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13007,by decide⟩ = (⟨4219,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13007_0_0j0
  · exact n13007_0_0j1
  · exact n13007_0_0j2
  · exact n13007_0_0j3
  · exact n13007_0_0j4
  · exact n13007_0_0j5
  · exact n13007_0_0j6
  · exact n13007_0_0j7
  · exact n13007_0_0j8
  · exact n13007_0_0j9
  · exact n13007_0_0j10
private theorem n13008_0_0j0 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨4219,5400,by decide,by decide⟩ : ℚ) (⟨529,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13008_0_0v (by simp) n13008_0_0t0
private theorem n13008_0_0j1 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨4219,5400,by decide,by decide⟩ : ℚ) (⟨529,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13008_0_0v (by simp) n13008_0_0t1
private theorem n13008_0_0j2 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨4219,5400,by decide,by decide⟩ : ℚ) (⟨529,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13008_0_0v (by simp) n13008_0_0t2
private theorem n13008_0_0j3 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨4219,5400,by decide,by decide⟩ : ℚ) (⟨529,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13008_0_0v (by simp) n13008_0_0t3
private theorem n13008_0_0j6 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨4219,5400,by decide,by decide⟩ : ℚ) (⟨529,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes156) n13008_0_0v (fun _ => activeSpan156) n13008_0_0t6
private theorem n13008_0_0j7 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨4219,5400,by decide,by decide⟩ : ℚ) (⟨529,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13008_0_0v (by simp) n13008_0_0t7
private theorem n13008_0_0j8 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨4219,5400,by decide,by decide⟩ : ℚ) (⟨529,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13008_0_0v (by simp) n13008_0_0t8
private theorem n13008_0_0j9 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨4219,5400,by decide,by decide⟩ : ℚ) (⟨529,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13008_0_0v (by simp) n13008_0_0t9
private theorem n13008_2_0j5 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨4219,5400,by decide,by decide⟩ : ℚ) (⟨135109,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13008_2_0v (by simp) n13008_2_0t5
private theorem n13008_2_1j5 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨135109,172800,by decide,by decide⟩ : ℚ) (⟨313,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13008_2_1v (by simp) n13008_2_1t5
private theorem n13008_1_0j5 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨4219,5400,by decide,by decide⟩ : ℚ) (⟨313,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13008_2_0j5 n13008_2_1j5
private theorem n13008_1_1j5 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨313,400,by decide,by decide⟩ : ℚ) (⟨529,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13008_1_1v (by simp) n13008_1_1t5
private theorem n13008_0_0j5 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨4219,5400,by decide,by decide⟩ : ℚ) (⟨529,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13008_1_0j5 n13008_1_1j5
private theorem n13008_0_0j4 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨4219,5400,by decide,by decide⟩ : ℚ) (⟨529,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion171.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13008_valid endpointValue13009_valid endpointPass13008_4
private theorem n13008_0_0j10 : SpanFeatureComponent (atomOwner ⟨13008,by decide⟩) 156 (⟨4219,5400,by decide,by decide⟩ : ℚ) (⟨529,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion324.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13008_valid endpointValue13009_valid endpointPass13008_10
theorem atomReplay13008 : Numerics.SpanFeatureBounds (atomOwner ⟨13008,by decide⟩) (atomSpan ⟨13008,by decide⟩) (atomLeft ⟨13008,by decide⟩) (atomRight ⟨13008,by decide⟩) := by
  have hs : atomSpan ⟨13008,by decide⟩ = 156 := by decide +kernel
  have hl : atomLeft ⟨13008,by decide⟩ = (⟨4219,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13008,by decide⟩ = (⟨529,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13008_0_0j0
  · exact n13008_0_0j1
  · exact n13008_0_0j2
  · exact n13008_0_0j3
  · exact n13008_0_0j4
  · exact n13008_0_0j5
  · exact n13008_0_0j6
  · exact n13008_0_0j7
  · exact n13008_0_0j8
  · exact n13008_0_0j9
  · exact n13008_0_0j10
private theorem n13009_0_0j0 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨529,675,by decide,by decide⟩ : ℚ) (⟨157,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13009_0_0v (by simp) n13009_0_0t0
private theorem n13009_0_0j1 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨529,675,by decide,by decide⟩ : ℚ) (⟨157,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13009_0_0v (by simp) n13009_0_0t1
private theorem n13009_0_0j2 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨529,675,by decide,by decide⟩ : ℚ) (⟨157,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13009_0_0v (by simp) n13009_0_0t2
private theorem n13009_0_0j3 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨529,675,by decide,by decide⟩ : ℚ) (⟨157,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13009_0_0v (by simp) n13009_0_0t3
private theorem n13009_0_0j6 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨529,675,by decide,by decide⟩ : ℚ) (⟨157,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes156) n13009_0_0v (fun _ => activeSpan156) n13009_0_0t6
private theorem n13009_0_0j7 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨529,675,by decide,by decide⟩ : ℚ) (⟨157,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13009_0_0v (by simp) n13009_0_0t7
private theorem n13009_0_0j8 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨529,675,by decide,by decide⟩ : ℚ) (⟨157,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13009_0_0v (by simp) n13009_0_0t8
private theorem n13009_0_0j9 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨529,675,by decide,by decide⟩ : ℚ) (⟨157,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13009_0_0v (by simp) n13009_0_0t9
private theorem n13009_2_0j5 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨529,675,by decide,by decide⟩ : ℚ) (⟨5019,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13009_2_0v (by simp) n13009_2_0t5
private theorem n13009_2_1j5 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨5019,6400,by decide,by decide⟩ : ℚ) (⟨4237,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13009_2_1v (by simp) n13009_2_1t5
private theorem n13009_1_0j5 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨529,675,by decide,by decide⟩ : ℚ) (⟨4237,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13009_2_0j5 n13009_2_1j5
private theorem n13009_1_1j5 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨4237,5400,by decide,by decide⟩ : ℚ) (⟨157,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13009_1_1v (by simp) n13009_1_1t5
private theorem n13009_0_0j5 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨529,675,by decide,by decide⟩ : ℚ) (⟨157,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13009_1_0j5 n13009_1_1j5
private theorem n13009_0_0j4 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨529,675,by decide,by decide⟩ : ℚ) (⟨157,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion171.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13009_valid endpointValue13010_valid endpointPass13009_4
private theorem n13009_0_0j10 : SpanFeatureComponent (atomOwner ⟨13009,by decide⟩) 156 (⟨529,675,by decide,by decide⟩ : ℚ) (⟨157,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion324.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13009_valid endpointValue13010_valid endpointPass13009_10
theorem atomReplay13009 : Numerics.SpanFeatureBounds (atomOwner ⟨13009,by decide⟩) (atomSpan ⟨13009,by decide⟩) (atomLeft ⟨13009,by decide⟩) (atomRight ⟨13009,by decide⟩) := by
  have hs : atomSpan ⟨13009,by decide⟩ = 156 := by decide +kernel
  have hl : atomLeft ⟨13009,by decide⟩ = (⟨529,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13009,by decide⟩ = (⟨157,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13009_0_0j0
  · exact n13009_0_0j1
  · exact n13009_0_0j2
  · exact n13009_0_0j3
  · exact n13009_0_0j4
  · exact n13009_0_0j5
  · exact n13009_0_0j6
  · exact n13009_0_0j7
  · exact n13009_0_0j8
  · exact n13009_0_0j9
  · exact n13009_0_0j10
private theorem n13010_0_0j0 : SpanFeatureComponent (atomOwner ⟨13010,by decide⟩) 157 (⟨157,200,by decide,by decide⟩ : ℚ) (⟨2123,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13010_0_0v (by simp) n13010_0_0t0
private theorem n13010_0_0j1 : SpanFeatureComponent (atomOwner ⟨13010,by decide⟩) 157 (⟨157,200,by decide,by decide⟩ : ℚ) (⟨2123,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13010_0_0v (by simp) n13010_0_0t1
private theorem n13010_0_0j2 : SpanFeatureComponent (atomOwner ⟨13010,by decide⟩) 157 (⟨157,200,by decide,by decide⟩ : ℚ) (⟨2123,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13010_0_0v (by simp) n13010_0_0t2
private theorem n13010_0_0j3 : SpanFeatureComponent (atomOwner ⟨13010,by decide⟩) 157 (⟨157,200,by decide,by decide⟩ : ℚ) (⟨2123,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13010_0_0v (by simp) n13010_0_0t3
private theorem n13010_0_0j5 : SpanFeatureComponent (atomOwner ⟨13010,by decide⟩) 157 (⟨157,200,by decide,by decide⟩ : ℚ) (⟨2123,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13010_0_0v (by simp) n13010_0_0t5
private theorem n13010_0_0j6 : SpanFeatureComponent (atomOwner ⟨13010,by decide⟩) 157 (⟨157,200,by decide,by decide⟩ : ℚ) (⟨2123,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes157) n13010_0_0v (fun _ => activeSpan157) n13010_0_0t6
private theorem n13010_0_0j7 : SpanFeatureComponent (atomOwner ⟨13010,by decide⟩) 157 (⟨157,200,by decide,by decide⟩ : ℚ) (⟨2123,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13010_0_0v (by simp) n13010_0_0t7
private theorem n13010_0_0j8 : SpanFeatureComponent (atomOwner ⟨13010,by decide⟩) 157 (⟨157,200,by decide,by decide⟩ : ℚ) (⟨2123,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13010_0_0v (by simp) n13010_0_0t8
private theorem n13010_0_0j9 : SpanFeatureComponent (atomOwner ⟨13010,by decide⟩) 157 (⟨157,200,by decide,by decide⟩ : ℚ) (⟨2123,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13010_0_0v (by simp) n13010_0_0t9
private theorem n13010_0_0j4 : SpanFeatureComponent (atomOwner ⟨13010,by decide⟩) 157 (⟨157,200,by decide,by decide⟩ : ℚ) (⟨2123,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion172.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13010_valid endpointValue13011_valid endpointPass13010_4
private theorem n13010_0_0j10 : SpanFeatureComponent (atomOwner ⟨13010,by decide⟩) 157 (⟨157,200,by decide,by decide⟩ : ℚ) (⟨2123,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion325.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13010_valid endpointValue13011_valid endpointPass13010_10
theorem atomReplay13010 : Numerics.SpanFeatureBounds (atomOwner ⟨13010,by decide⟩) (atomSpan ⟨13010,by decide⟩) (atomLeft ⟨13010,by decide⟩) (atomRight ⟨13010,by decide⟩) := by
  have hs : atomSpan ⟨13010,by decide⟩ = 157 := by decide +kernel
  have hl : atomLeft ⟨13010,by decide⟩ = (⟨157,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13010,by decide⟩ = (⟨2123,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13010_0_0j0
  · exact n13010_0_0j1
  · exact n13010_0_0j2
  · exact n13010_0_0j3
  · exact n13010_0_0j4
  · exact n13010_0_0j5
  · exact n13010_0_0j6
  · exact n13010_0_0j7
  · exact n13010_0_0j8
  · exact n13010_0_0j9
  · exact n13010_0_0j10
private theorem n13011_0_0j0 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨79,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13011_0_0v (by simp) n13011_0_0t0
private theorem n13011_0_0j1 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨79,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13011_0_0v (by simp) n13011_0_0t1
private theorem n13011_0_0j2 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨79,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13011_0_0v (by simp) n13011_0_0t2
private theorem n13011_0_0j3 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨79,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13011_0_0v (by simp) n13011_0_0t3
private theorem n13011_0_0j6 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨79,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes157) n13011_0_0v (fun _ => activeSpan157) n13011_0_0t6
private theorem n13011_0_0j7 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨79,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13011_0_0v (by simp) n13011_0_0t7
private theorem n13011_0_0j8 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨79,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13011_0_0v (by simp) n13011_0_0t8
private theorem n13011_0_0j9 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨79,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13011_0_0v (by simp) n13011_0_0t9
private theorem n13011_3_0j5 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨135973,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13011_3_0v (by simp) n13011_3_0t5
private theorem n13011_3_1j5 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨135973,172800,by decide,by decide⟩ : ℚ) (⟨63,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13011_3_1v (by simp) n13011_3_1t5
private theorem n13011_2_0j5 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨63,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13011_3_0j5 n13011_3_1j5
private theorem n13011_2_1j5 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨63,80,by decide,by decide⟩ : ℚ) (⟨4259,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13011_2_1v (by simp) n13011_2_1t5
private theorem n13011_1_0j5 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨4259,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13011_2_0j5 n13011_2_1j5
private theorem n13011_1_1j5 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨4259,5400,by decide,by decide⟩ : ℚ) (⟨79,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13011_1_1v (by simp) n13011_1_1t5
private theorem n13011_0_0j5 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨79,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13011_1_0j5 n13011_1_1j5
private theorem n13011_0_0j4 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨79,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion172.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13011_valid endpointValue13012_valid endpointPass13011_4
private theorem n13011_0_0j10 : SpanFeatureComponent (atomOwner ⟨13011,by decide⟩) 157 (⟨2123,2700,by decide,by decide⟩ : ℚ) (⟨79,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion325.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13011_valid endpointValue13012_valid endpointPass13011_10
theorem atomReplay13011 : Numerics.SpanFeatureBounds (atomOwner ⟨13011,by decide⟩) (atomSpan ⟨13011,by decide⟩) (atomLeft ⟨13011,by decide⟩) (atomRight ⟨13011,by decide⟩) := by
  have hs : atomSpan ⟨13011,by decide⟩ = 157 := by decide +kernel
  have hl : atomLeft ⟨13011,by decide⟩ = (⟨2123,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13011,by decide⟩ = (⟨79,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13011_0_0j0
  · exact n13011_0_0j1
  · exact n13011_0_0j2
  · exact n13011_0_0j3
  · exact n13011_0_0j4
  · exact n13011_0_0j5
  · exact n13011_0_0j6
  · exact n13011_0_0j7
  · exact n13011_0_0j8
  · exact n13011_0_0j9
  · exact n13011_0_0j10
private theorem n13012_0_0j0 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨79,100,by decide,by decide⟩ : ℚ) (⟨2143,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13012_0_0v (by simp) n13012_0_0t0
private theorem n13012_0_0j1 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨79,100,by decide,by decide⟩ : ℚ) (⟨2143,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13012_0_0v (by simp) n13012_0_0t1
private theorem n13012_0_0j2 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨79,100,by decide,by decide⟩ : ℚ) (⟨2143,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13012_0_0v (by simp) n13012_0_0t2
private theorem n13012_0_0j3 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨79,100,by decide,by decide⟩ : ℚ) (⟨2143,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13012_0_0v (by simp) n13012_0_0t3
private theorem n13012_0_0j6 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨79,100,by decide,by decide⟩ : ℚ) (⟨2143,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes158) n13012_0_0v (fun _ => activeSpan158) n13012_0_0t6
private theorem n13012_0_0j7 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨79,100,by decide,by decide⟩ : ℚ) (⟨2143,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13012_0_0v (by simp) n13012_0_0t7
private theorem n13012_0_0j8 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨79,100,by decide,by decide⟩ : ℚ) (⟨2143,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13012_0_0v (by simp) n13012_0_0t8
private theorem n13012_0_0j9 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨79,100,by decide,by decide⟩ : ℚ) (⟨2143,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13012_0_0v (by simp) n13012_0_0t9
private theorem n13012_2_0j5 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨79,100,by decide,by decide⟩ : ℚ) (⟨1067,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13012_2_0v (by simp) n13012_2_0t5
private theorem n13012_2_1j5 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨1067,1350,by decide,by decide⟩ : ℚ) (⟨4273,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13012_2_1v (by simp) n13012_2_1t5
private theorem n13012_1_0j5 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨79,100,by decide,by decide⟩ : ℚ) (⟨4273,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13012_2_0j5 n13012_2_1j5
private theorem n13012_1_1j5 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨4273,5400,by decide,by decide⟩ : ℚ) (⟨2143,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13012_1_1v (by simp) n13012_1_1t5
private theorem n13012_0_0j5 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨79,100,by decide,by decide⟩ : ℚ) (⟨2143,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13012_1_0j5 n13012_1_1j5
private theorem n13012_0_0j4 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨79,100,by decide,by decide⟩ : ℚ) (⟨2143,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion173.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13012_valid endpointValue13013_valid endpointPass13012_4
private theorem n13012_0_0j10 : SpanFeatureComponent (atomOwner ⟨13012,by decide⟩) 158 (⟨79,100,by decide,by decide⟩ : ℚ) (⟨2143,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion326.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13012_valid endpointValue13013_valid endpointPass13012_10
theorem atomReplay13012 : Numerics.SpanFeatureBounds (atomOwner ⟨13012,by decide⟩) (atomSpan ⟨13012,by decide⟩) (atomLeft ⟨13012,by decide⟩) (atomRight ⟨13012,by decide⟩) := by
  have hs : atomSpan ⟨13012,by decide⟩ = 158 := by decide +kernel
  have hl : atomLeft ⟨13012,by decide⟩ = (⟨79,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13012,by decide⟩ = (⟨2143,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13012_0_0j0
  · exact n13012_0_0j1
  · exact n13012_0_0j2
  · exact n13012_0_0j3
  · exact n13012_0_0j4
  · exact n13012_0_0j5
  · exact n13012_0_0j6
  · exact n13012_0_0j7
  · exact n13012_0_0j8
  · exact n13012_0_0j9
  · exact n13012_0_0j10
private theorem n13013_0_0j0 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨2143,2700,by decide,by decide⟩ : ℚ) (⟨159,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13013_0_0v (by simp) n13013_0_0t0
private theorem n13013_0_0j1 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨2143,2700,by decide,by decide⟩ : ℚ) (⟨159,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13013_0_0v (by simp) n13013_0_0t1
private theorem n13013_0_0j2 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨2143,2700,by decide,by decide⟩ : ℚ) (⟨159,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13013_0_0v (by simp) n13013_0_0t2
private theorem n13013_0_0j3 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨2143,2700,by decide,by decide⟩ : ℚ) (⟨159,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13013_0_0v (by simp) n13013_0_0t3
private theorem n13013_0_0j6 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨2143,2700,by decide,by decide⟩ : ℚ) (⟨159,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes158) n13013_0_0v (fun _ => activeSpan158) n13013_0_0t6
private theorem n13013_0_0j7 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨2143,2700,by decide,by decide⟩ : ℚ) (⟨159,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13013_0_0v (by simp) n13013_0_0t7
private theorem n13013_0_0j8 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨2143,2700,by decide,by decide⟩ : ℚ) (⟨159,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13013_0_0v (by simp) n13013_0_0t8
private theorem n13013_0_0j9 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨2143,2700,by decide,by decide⟩ : ℚ) (⟨159,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13013_0_0v (by simp) n13013_0_0t9
private theorem n13013_2_0j5 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨2143,2700,by decide,by decide⟩ : ℚ) (⟨5083,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13013_2_0v (by simp) n13013_2_0t5
private theorem n13013_2_1j5 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨5083,6400,by decide,by decide⟩ : ℚ) (⟨4291,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13013_2_1v (by simp) n13013_2_1t5
private theorem n13013_1_0j5 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨2143,2700,by decide,by decide⟩ : ℚ) (⟨4291,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13013_2_0j5 n13013_2_1j5
private theorem n13013_1_1j5 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨4291,5400,by decide,by decide⟩ : ℚ) (⟨159,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13013_1_1v (by simp) n13013_1_1t5
private theorem n13013_0_0j5 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨2143,2700,by decide,by decide⟩ : ℚ) (⟨159,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13013_1_0j5 n13013_1_1j5
private theorem n13013_0_0j4 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨2143,2700,by decide,by decide⟩ : ℚ) (⟨159,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion173.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13013_valid endpointValue13014_valid endpointPass13013_4
private theorem n13013_0_0j10 : SpanFeatureComponent (atomOwner ⟨13013,by decide⟩) 158 (⟨2143,2700,by decide,by decide⟩ : ℚ) (⟨159,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion326.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13013_valid endpointValue13014_valid endpointPass13013_10
theorem atomReplay13013 : Numerics.SpanFeatureBounds (atomOwner ⟨13013,by decide⟩) (atomSpan ⟨13013,by decide⟩) (atomLeft ⟨13013,by decide⟩) (atomRight ⟨13013,by decide⟩) := by
  have hs : atomSpan ⟨13013,by decide⟩ = 158 := by decide +kernel
  have hl : atomLeft ⟨13013,by decide⟩ = (⟨2143,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13013,by decide⟩ = (⟨159,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13013_0_0j0
  · exact n13013_0_0j1
  · exact n13013_0_0j2
  · exact n13013_0_0j3
  · exact n13013_0_0j4
  · exact n13013_0_0j5
  · exact n13013_0_0j6
  · exact n13013_0_0j7
  · exact n13013_0_0j8
  · exact n13013_0_0j9
  · exact n13013_0_0j10
private theorem n13014_0_0j0 : SpanFeatureComponent (atomOwner ⟨13014,by decide⟩) 159 (⟨159,200,by decide,by decide⟩ : ℚ) (⟨43,54,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13014_0_0v (by simp) n13014_0_0t0
private theorem n13014_0_0j1 : SpanFeatureComponent (atomOwner ⟨13014,by decide⟩) 159 (⟨159,200,by decide,by decide⟩ : ℚ) (⟨43,54,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13014_0_0v (by simp) n13014_0_0t1
private theorem n13014_0_0j2 : SpanFeatureComponent (atomOwner ⟨13014,by decide⟩) 159 (⟨159,200,by decide,by decide⟩ : ℚ) (⟨43,54,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13014_0_0v (by simp) n13014_0_0t2
private theorem n13014_0_0j3 : SpanFeatureComponent (atomOwner ⟨13014,by decide⟩) 159 (⟨159,200,by decide,by decide⟩ : ℚ) (⟨43,54,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13014_0_0v (by simp) n13014_0_0t3
private theorem n13014_0_0j5 : SpanFeatureComponent (atomOwner ⟨13014,by decide⟩) 159 (⟨159,200,by decide,by decide⟩ : ℚ) (⟨43,54,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13014_0_0v (by simp) n13014_0_0t5
private theorem n13014_0_0j6 : SpanFeatureComponent (atomOwner ⟨13014,by decide⟩) 159 (⟨159,200,by decide,by decide⟩ : ℚ) (⟨43,54,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes159) n13014_0_0v (fun _ => activeSpan159) n13014_0_0t6
private theorem n13014_0_0j7 : SpanFeatureComponent (atomOwner ⟨13014,by decide⟩) 159 (⟨159,200,by decide,by decide⟩ : ℚ) (⟨43,54,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13014_0_0v (by simp) n13014_0_0t7
private theorem n13014_0_0j8 : SpanFeatureComponent (atomOwner ⟨13014,by decide⟩) 159 (⟨159,200,by decide,by decide⟩ : ℚ) (⟨43,54,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13014_0_0v (by simp) n13014_0_0t8
private theorem n13014_0_0j9 : SpanFeatureComponent (atomOwner ⟨13014,by decide⟩) 159 (⟨159,200,by decide,by decide⟩ : ℚ) (⟨43,54,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13014_0_0v (by simp) n13014_0_0t9
private theorem n13014_0_0j4 : SpanFeatureComponent (atomOwner ⟨13014,by decide⟩) 159 (⟨159,200,by decide,by decide⟩ : ℚ) (⟨43,54,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion174.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13014_valid endpointValue13015_valid endpointPass13014_4
private theorem n13014_0_0j10 : SpanFeatureComponent (atomOwner ⟨13014,by decide⟩) 159 (⟨159,200,by decide,by decide⟩ : ℚ) (⟨43,54,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion327.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13014_valid endpointValue13015_valid endpointPass13014_10
theorem atomReplay13014 : Numerics.SpanFeatureBounds (atomOwner ⟨13014,by decide⟩) (atomSpan ⟨13014,by decide⟩) (atomLeft ⟨13014,by decide⟩) (atomRight ⟨13014,by decide⟩) := by
  have hs : atomSpan ⟨13014,by decide⟩ = 159 := by decide +kernel
  have hl : atomLeft ⟨13014,by decide⟩ = (⟨159,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13014,by decide⟩ = (⟨43,54,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13014_0_0j0
  · exact n13014_0_0j1
  · exact n13014_0_0j2
  · exact n13014_0_0j3
  · exact n13014_0_0j4
  · exact n13014_0_0j5
  · exact n13014_0_0j6
  · exact n13014_0_0j7
  · exact n13014_0_0j8
  · exact n13014_0_0j9
  · exact n13014_0_0j10
private theorem n13015_0_0j0 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨4,5,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13015_0_0v (by simp) n13015_0_0t0
private theorem n13015_0_0j1 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨4,5,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13015_0_0v (by simp) n13015_0_0t1
private theorem n13015_0_0j2 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨4,5,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13015_0_0v (by simp) n13015_0_0t2
private theorem n13015_0_0j3 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨4,5,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13015_0_0v (by simp) n13015_0_0t3
private theorem n13015_0_0j6 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨4,5,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes159) n13015_0_0v (fun _ => activeSpan159) n13015_0_0t6
private theorem n13015_0_0j7 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨4,5,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13015_0_0v (by simp) n13015_0_0t7
private theorem n13015_0_0j8 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨4,5,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13015_0_0v (by simp) n13015_0_0t8
private theorem n13015_0_0j9 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨4,5,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13015_0_0v (by simp) n13015_0_0t9
private theorem n13015_4_0j5 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨8157,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13015_4_0v (by simp) n13015_4_0t5
private theorem n13015_4_1j5 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨8157,10240,by decide,by decide⟩ : ℚ) (⟨137701,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13015_4_1v (by simp) n13015_4_1t5
private theorem n13015_3_0j5 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨137701,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13015_4_0j5 n13015_4_1j5
private theorem n13015_3_1j5 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨137701,172800,by decide,by decide⟩ : ℚ) (⟨319,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13015_3_1v (by simp) n13015_3_1t5
private theorem n13015_2_0j5 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨319,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13015_3_0j5 n13015_3_1j5
private theorem n13015_2_1j5 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨319,400,by decide,by decide⟩ : ℚ) (⟨4313,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13015_2_1v (by simp) n13015_2_1t5
private theorem n13015_1_0j5 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨4313,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13015_2_0j5 n13015_2_1j5
private theorem n13015_1_1j5 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨4313,5400,by decide,by decide⟩ : ℚ) (⟨4,5,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13015_1_1v (by simp) n13015_1_1t5
private theorem n13015_0_0j5 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨4,5,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13015_1_0j5 n13015_1_1j5
private theorem n13015_0_0j4 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨4,5,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion174.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13015_valid endpointValue13016_valid endpointPass13015_4
private theorem n13015_0_0j10 : SpanFeatureComponent (atomOwner ⟨13015,by decide⟩) 159 (⟨43,54,by decide,by decide⟩ : ℚ) (⟨4,5,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion327.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13015_valid endpointValue13016_valid endpointPass13015_10
theorem atomReplay13015 : Numerics.SpanFeatureBounds (atomOwner ⟨13015,by decide⟩) (atomSpan ⟨13015,by decide⟩) (atomLeft ⟨13015,by decide⟩) (atomRight ⟨13015,by decide⟩) := by
  have hs : atomSpan ⟨13015,by decide⟩ = 159 := by decide +kernel
  have hl : atomLeft ⟨13015,by decide⟩ = (⟨43,54,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13015,by decide⟩ = (⟨4,5,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13015_0_0j0
  · exact n13015_0_0j1
  · exact n13015_0_0j2
  · exact n13015_0_0j3
  · exact n13015_0_0j4
  · exact n13015_0_0j5
  · exact n13015_0_0j6
  · exact n13015_0_0j7
  · exact n13015_0_0j8
  · exact n13015_0_0j9
  · exact n13015_0_0j10
private theorem n13016_0_0j0 : SpanFeatureComponent (atomOwner ⟨13016,by decide⟩) 160 (⟨4,5,by decide,by decide⟩ : ℚ) (⟨217,270,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13016_0_0v (by simp) n13016_0_0t0
private theorem n13016_0_0j1 : SpanFeatureComponent (atomOwner ⟨13016,by decide⟩) 160 (⟨4,5,by decide,by decide⟩ : ℚ) (⟨217,270,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13016_0_0v (by simp) n13016_0_0t1
private theorem n13016_0_0j2 : SpanFeatureComponent (atomOwner ⟨13016,by decide⟩) 160 (⟨4,5,by decide,by decide⟩ : ℚ) (⟨217,270,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13016_0_0v (by simp) n13016_0_0t2
private theorem n13016_0_0j3 : SpanFeatureComponent (atomOwner ⟨13016,by decide⟩) 160 (⟨4,5,by decide,by decide⟩ : ℚ) (⟨217,270,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13016_0_0v (by simp) n13016_0_0t3
private theorem n13016_0_0j6 : SpanFeatureComponent (atomOwner ⟨13016,by decide⟩) 160 (⟨4,5,by decide,by decide⟩ : ℚ) (⟨217,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes160) n13016_0_0v (fun _ => activeSpan160) n13016_0_0t6
private theorem n13016_0_0j7 : SpanFeatureComponent (atomOwner ⟨13016,by decide⟩) 160 (⟨4,5,by decide,by decide⟩ : ℚ) (⟨217,270,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13016_0_0v (by simp) n13016_0_0t7
private theorem n13016_0_0j8 : SpanFeatureComponent (atomOwner ⟨13016,by decide⟩) 160 (⟨4,5,by decide,by decide⟩ : ℚ) (⟨217,270,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13016_0_0v (by simp) n13016_0_0t8
private theorem n13016_0_0j9 : SpanFeatureComponent (atomOwner ⟨13016,by decide⟩) 160 (⟨4,5,by decide,by decide⟩ : ℚ) (⟨217,270,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13016_0_0v (by simp) n13016_0_0t9
private theorem n13016_1_0j5 : SpanFeatureComponent (atomOwner ⟨13016,by decide⟩) 160 (⟨4,5,by decide,by decide⟩ : ℚ) (⟨4327,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13016_1_0v (by simp) n13016_1_0t5
private theorem n13016_1_1j5 : SpanFeatureComponent (atomOwner ⟨13016,by decide⟩) 160 (⟨4327,5400,by decide,by decide⟩ : ℚ) (⟨217,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13016_1_1v (by simp) n13016_1_1t5
private theorem n13016_0_0j5 : SpanFeatureComponent (atomOwner ⟨13016,by decide⟩) 160 (⟨4,5,by decide,by decide⟩ : ℚ) (⟨217,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13016_1_0j5 n13016_1_1j5
private theorem n13016_0_0j4 : SpanFeatureComponent (atomOwner ⟨13016,by decide⟩) 160 (⟨4,5,by decide,by decide⟩ : ℚ) (⟨217,270,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion175.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13016_valid endpointValue13017_valid endpointPass13016_4
private theorem n13016_0_0j10 : SpanFeatureComponent (atomOwner ⟨13016,by decide⟩) 160 (⟨4,5,by decide,by decide⟩ : ℚ) (⟨217,270,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion328.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13016_valid endpointValue13017_valid endpointPass13016_10
theorem atomReplay13016 : Numerics.SpanFeatureBounds (atomOwner ⟨13016,by decide⟩) (atomSpan ⟨13016,by decide⟩) (atomLeft ⟨13016,by decide⟩) (atomRight ⟨13016,by decide⟩) := by
  have hs : atomSpan ⟨13016,by decide⟩ = 160 := by decide +kernel
  have hl : atomLeft ⟨13016,by decide⟩ = (⟨4,5,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13016,by decide⟩ = (⟨217,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13016_0_0j0
  · exact n13016_0_0j1
  · exact n13016_0_0j2
  · exact n13016_0_0j3
  · exact n13016_0_0j4
  · exact n13016_0_0j5
  · exact n13016_0_0j6
  · exact n13016_0_0j7
  · exact n13016_0_0j8
  · exact n13016_0_0j9
  · exact n13016_0_0j10
private theorem n13017_0_0j0 : SpanFeatureComponent (atomOwner ⟨13017,by decide⟩) 160 (⟨217,270,by decide,by decide⟩ : ℚ) (⟨161,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13017_0_0v (by simp) n13017_0_0t0
private theorem n13017_0_0j1 : SpanFeatureComponent (atomOwner ⟨13017,by decide⟩) 160 (⟨217,270,by decide,by decide⟩ : ℚ) (⟨161,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13017_0_0v (by simp) n13017_0_0t1
private theorem n13017_0_0j2 : SpanFeatureComponent (atomOwner ⟨13017,by decide⟩) 160 (⟨217,270,by decide,by decide⟩ : ℚ) (⟨161,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13017_0_0v (by simp) n13017_0_0t2
private theorem n13017_0_0j3 : SpanFeatureComponent (atomOwner ⟨13017,by decide⟩) 160 (⟨217,270,by decide,by decide⟩ : ℚ) (⟨161,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13017_0_0v (by simp) n13017_0_0t3
private theorem n13017_0_0j5 : SpanFeatureComponent (atomOwner ⟨13017,by decide⟩) 160 (⟨217,270,by decide,by decide⟩ : ℚ) (⟨161,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13017_0_0v (by simp) n13017_0_0t5
private theorem n13017_0_0j6 : SpanFeatureComponent (atomOwner ⟨13017,by decide⟩) 160 (⟨217,270,by decide,by decide⟩ : ℚ) (⟨161,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes160) n13017_0_0v (fun _ => activeSpan160) n13017_0_0t6
private theorem n13017_0_0j7 : SpanFeatureComponent (atomOwner ⟨13017,by decide⟩) 160 (⟨217,270,by decide,by decide⟩ : ℚ) (⟨161,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13017_0_0v (by simp) n13017_0_0t7
private theorem n13017_0_0j8 : SpanFeatureComponent (atomOwner ⟨13017,by decide⟩) 160 (⟨217,270,by decide,by decide⟩ : ℚ) (⟨161,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13017_0_0v (by simp) n13017_0_0t8
private theorem n13017_0_0j9 : SpanFeatureComponent (atomOwner ⟨13017,by decide⟩) 160 (⟨217,270,by decide,by decide⟩ : ℚ) (⟨161,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13017_0_0v (by simp) n13017_0_0t9
private theorem n13017_0_0j4 : SpanFeatureComponent (atomOwner ⟨13017,by decide⟩) 160 (⟨217,270,by decide,by decide⟩ : ℚ) (⟨161,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion175.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13017_valid endpointValue13018_valid endpointPass13017_4
private theorem n13017_0_0j10 : SpanFeatureComponent (atomOwner ⟨13017,by decide⟩) 160 (⟨217,270,by decide,by decide⟩ : ℚ) (⟨161,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion328.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13017_valid endpointValue13018_valid endpointPass13017_10
theorem atomReplay13017 : Numerics.SpanFeatureBounds (atomOwner ⟨13017,by decide⟩) (atomSpan ⟨13017,by decide⟩) (atomLeft ⟨13017,by decide⟩) (atomRight ⟨13017,by decide⟩) := by
  have hs : atomSpan ⟨13017,by decide⟩ = 160 := by decide +kernel
  have hl : atomLeft ⟨13017,by decide⟩ = (⟨217,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13017,by decide⟩ = (⟨161,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13017_0_0j0
  · exact n13017_0_0j1
  · exact n13017_0_0j2
  · exact n13017_0_0j3
  · exact n13017_0_0j4
  · exact n13017_0_0j5
  · exact n13017_0_0j6
  · exact n13017_0_0j7
  · exact n13017_0_0j8
  · exact n13017_0_0j9
  · exact n13017_0_0j10
private theorem n13018_0_0j0 : SpanFeatureComponent (atomOwner ⟨13018,by decide⟩) 161 (⟨161,200,by decide,by decide⟩ : ℚ) (⟨2177,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13018_0_0v (by simp) n13018_0_0t0
private theorem n13018_0_0j1 : SpanFeatureComponent (atomOwner ⟨13018,by decide⟩) 161 (⟨161,200,by decide,by decide⟩ : ℚ) (⟨2177,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13018_0_0v (by simp) n13018_0_0t1
private theorem n13018_0_0j2 : SpanFeatureComponent (atomOwner ⟨13018,by decide⟩) 161 (⟨161,200,by decide,by decide⟩ : ℚ) (⟨2177,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13018_0_0v (by simp) n13018_0_0t2
private theorem n13018_0_0j3 : SpanFeatureComponent (atomOwner ⟨13018,by decide⟩) 161 (⟨161,200,by decide,by decide⟩ : ℚ) (⟨2177,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13018_0_0v (by simp) n13018_0_0t3
private theorem n13018_0_0j5 : SpanFeatureComponent (atomOwner ⟨13018,by decide⟩) 161 (⟨161,200,by decide,by decide⟩ : ℚ) (⟨2177,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13018_0_0v (by simp) n13018_0_0t5
private theorem n13018_0_0j6 : SpanFeatureComponent (atomOwner ⟨13018,by decide⟩) 161 (⟨161,200,by decide,by decide⟩ : ℚ) (⟨2177,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes161) n13018_0_0v (fun _ => activeSpan161) n13018_0_0t6
private theorem n13018_0_0j7 : SpanFeatureComponent (atomOwner ⟨13018,by decide⟩) 161 (⟨161,200,by decide,by decide⟩ : ℚ) (⟨2177,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13018_0_0v (by simp) n13018_0_0t7
private theorem n13018_0_0j8 : SpanFeatureComponent (atomOwner ⟨13018,by decide⟩) 161 (⟨161,200,by decide,by decide⟩ : ℚ) (⟨2177,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13018_0_0v (by simp) n13018_0_0t8
private theorem n13018_0_0j9 : SpanFeatureComponent (atomOwner ⟨13018,by decide⟩) 161 (⟨161,200,by decide,by decide⟩ : ℚ) (⟨2177,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13018_0_0v (by simp) n13018_0_0t9
private theorem n13018_0_0j4 : SpanFeatureComponent (atomOwner ⟨13018,by decide⟩) 161 (⟨161,200,by decide,by decide⟩ : ℚ) (⟨2177,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion176.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13018_valid endpointValue13019_valid endpointPass13018_4
private theorem n13018_0_0j10 : SpanFeatureComponent (atomOwner ⟨13018,by decide⟩) 161 (⟨161,200,by decide,by decide⟩ : ℚ) (⟨2177,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion329.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13018_valid endpointValue13019_valid endpointPass13018_10
theorem atomReplay13018 : Numerics.SpanFeatureBounds (atomOwner ⟨13018,by decide⟩) (atomSpan ⟨13018,by decide⟩) (atomLeft ⟨13018,by decide⟩) (atomRight ⟨13018,by decide⟩) := by
  have hs : atomSpan ⟨13018,by decide⟩ = 161 := by decide +kernel
  have hl : atomLeft ⟨13018,by decide⟩ = (⟨161,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13018,by decide⟩ = (⟨2177,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13018_0_0j0
  · exact n13018_0_0j1
  · exact n13018_0_0j2
  · exact n13018_0_0j3
  · exact n13018_0_0j4
  · exact n13018_0_0j5
  · exact n13018_0_0j6
  · exact n13018_0_0j7
  · exact n13018_0_0j8
  · exact n13018_0_0j9
  · exact n13018_0_0j10
private theorem n13019_0_0j0 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨2177,2700,by decide,by decide⟩ : ℚ) (⟨81,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13019_0_0v (by simp) n13019_0_0t0
private theorem n13019_0_0j1 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨2177,2700,by decide,by decide⟩ : ℚ) (⟨81,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13019_0_0v (by simp) n13019_0_0t1
private theorem n13019_0_0j2 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨2177,2700,by decide,by decide⟩ : ℚ) (⟨81,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13019_0_0v (by simp) n13019_0_0t2
private theorem n13019_0_0j3 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨2177,2700,by decide,by decide⟩ : ℚ) (⟨81,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13019_0_0v (by simp) n13019_0_0t3
private theorem n13019_0_0j6 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨2177,2700,by decide,by decide⟩ : ℚ) (⟨81,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes161) n13019_0_0v (fun _ => activeSpan161) n13019_0_0t6
private theorem n13019_0_0j7 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨2177,2700,by decide,by decide⟩ : ℚ) (⟨81,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13019_0_0v (by simp) n13019_0_0t7
private theorem n13019_0_0j8 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨2177,2700,by decide,by decide⟩ : ℚ) (⟨81,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13019_0_0v (by simp) n13019_0_0t8
private theorem n13019_0_0j9 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨2177,2700,by decide,by decide⟩ : ℚ) (⟨81,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13019_0_0v (by simp) n13019_0_0t9
private theorem n13019_2_0j5 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨2177,2700,by decide,by decide⟩ : ℚ) (⟨323,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13019_2_0v (by simp) n13019_2_0t5
private theorem n13019_2_1j5 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨323,400,by decide,by decide⟩ : ℚ) (⟨4367,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13019_2_1v (by simp) n13019_2_1t5
private theorem n13019_1_0j5 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨2177,2700,by decide,by decide⟩ : ℚ) (⟨4367,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13019_2_0j5 n13019_2_1j5
private theorem n13019_1_1j5 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨4367,5400,by decide,by decide⟩ : ℚ) (⟨81,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13019_1_1v (by simp) n13019_1_1t5
private theorem n13019_0_0j5 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨2177,2700,by decide,by decide⟩ : ℚ) (⟨81,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13019_1_0j5 n13019_1_1j5
private theorem n13019_0_0j4 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨2177,2700,by decide,by decide⟩ : ℚ) (⟨81,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion176.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13019_valid endpointValue13020_valid endpointPass13019_4
private theorem n13019_0_0j10 : SpanFeatureComponent (atomOwner ⟨13019,by decide⟩) 161 (⟨2177,2700,by decide,by decide⟩ : ℚ) (⟨81,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion329.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13019_valid endpointValue13020_valid endpointPass13019_10
theorem atomReplay13019 : Numerics.SpanFeatureBounds (atomOwner ⟨13019,by decide⟩) (atomSpan ⟨13019,by decide⟩) (atomLeft ⟨13019,by decide⟩) (atomRight ⟨13019,by decide⟩) := by
  have hs : atomSpan ⟨13019,by decide⟩ = 161 := by decide +kernel
  have hl : atomLeft ⟨13019,by decide⟩ = (⟨2177,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13019,by decide⟩ = (⟨81,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13019_0_0j0
  · exact n13019_0_0j1
  · exact n13019_0_0j2
  · exact n13019_0_0j3
  · exact n13019_0_0j4
  · exact n13019_0_0j5
  · exact n13019_0_0j6
  · exact n13019_0_0j7
  · exact n13019_0_0j8
  · exact n13019_0_0j9
  · exact n13019_0_0j10
private theorem n13020_0_0j0 : SpanFeatureComponent (atomOwner ⟨13020,by decide⟩) 162 (⟨81,100,by decide,by decide⟩ : ℚ) (⟨2197,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13020_0_0v (by simp) n13020_0_0t0
private theorem n13020_0_0j1 : SpanFeatureComponent (atomOwner ⟨13020,by decide⟩) 162 (⟨81,100,by decide,by decide⟩ : ℚ) (⟨2197,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13020_0_0v (by simp) n13020_0_0t1
private theorem n13020_0_0j2 : SpanFeatureComponent (atomOwner ⟨13020,by decide⟩) 162 (⟨81,100,by decide,by decide⟩ : ℚ) (⟨2197,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13020_0_0v (by simp) n13020_0_0t2
private theorem n13020_0_0j3 : SpanFeatureComponent (atomOwner ⟨13020,by decide⟩) 162 (⟨81,100,by decide,by decide⟩ : ℚ) (⟨2197,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13020_0_0v (by simp) n13020_0_0t3
private theorem n13020_0_0j6 : SpanFeatureComponent (atomOwner ⟨13020,by decide⟩) 162 (⟨81,100,by decide,by decide⟩ : ℚ) (⟨2197,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes162) n13020_0_0v (fun _ => activeSpan162) n13020_0_0t6
private theorem n13020_0_0j7 : SpanFeatureComponent (atomOwner ⟨13020,by decide⟩) 162 (⟨81,100,by decide,by decide⟩ : ℚ) (⟨2197,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13020_0_0v (by simp) n13020_0_0t7
private theorem n13020_0_0j8 : SpanFeatureComponent (atomOwner ⟨13020,by decide⟩) 162 (⟨81,100,by decide,by decide⟩ : ℚ) (⟨2197,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13020_0_0v (by simp) n13020_0_0t8
private theorem n13020_0_0j9 : SpanFeatureComponent (atomOwner ⟨13020,by decide⟩) 162 (⟨81,100,by decide,by decide⟩ : ℚ) (⟨2197,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13020_0_0v (by simp) n13020_0_0t9
private theorem n13020_1_0j5 : SpanFeatureComponent (atomOwner ⟨13020,by decide⟩) 162 (⟨81,100,by decide,by decide⟩ : ℚ) (⟨4381,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13020_1_0v (by simp) n13020_1_0t5
private theorem n13020_1_1j5 : SpanFeatureComponent (atomOwner ⟨13020,by decide⟩) 162 (⟨4381,5400,by decide,by decide⟩ : ℚ) (⟨2197,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13020_1_1v (by simp) n13020_1_1t5
private theorem n13020_0_0j5 : SpanFeatureComponent (atomOwner ⟨13020,by decide⟩) 162 (⟨81,100,by decide,by decide⟩ : ℚ) (⟨2197,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13020_1_0j5 n13020_1_1j5
private theorem n13020_0_0j4 : SpanFeatureComponent (atomOwner ⟨13020,by decide⟩) 162 (⟨81,100,by decide,by decide⟩ : ℚ) (⟨2197,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion177.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13020_valid endpointValue13021_valid endpointPass13020_4
private theorem n13020_0_0j10 : SpanFeatureComponent (atomOwner ⟨13020,by decide⟩) 162 (⟨81,100,by decide,by decide⟩ : ℚ) (⟨2197,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion330.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13020_valid endpointValue13021_valid endpointPass13020_10
theorem atomReplay13020 : Numerics.SpanFeatureBounds (atomOwner ⟨13020,by decide⟩) (atomSpan ⟨13020,by decide⟩) (atomLeft ⟨13020,by decide⟩) (atomRight ⟨13020,by decide⟩) := by
  have hs : atomSpan ⟨13020,by decide⟩ = 162 := by decide +kernel
  have hl : atomLeft ⟨13020,by decide⟩ = (⟨81,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13020,by decide⟩ = (⟨2197,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13020_0_0j0
  · exact n13020_0_0j1
  · exact n13020_0_0j2
  · exact n13020_0_0j3
  · exact n13020_0_0j4
  · exact n13020_0_0j5
  · exact n13020_0_0j6
  · exact n13020_0_0j7
  · exact n13020_0_0j8
  · exact n13020_0_0j9
  · exact n13020_0_0j10
private theorem n13021_0_0j0 : SpanFeatureComponent (atomOwner ⟨13021,by decide⟩) 162 (⟨2197,2700,by decide,by decide⟩ : ℚ) (⟨163,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13021_0_0v (by simp) n13021_0_0t0
private theorem n13021_0_0j1 : SpanFeatureComponent (atomOwner ⟨13021,by decide⟩) 162 (⟨2197,2700,by decide,by decide⟩ : ℚ) (⟨163,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13021_0_0v (by simp) n13021_0_0t1
private theorem n13021_0_0j2 : SpanFeatureComponent (atomOwner ⟨13021,by decide⟩) 162 (⟨2197,2700,by decide,by decide⟩ : ℚ) (⟨163,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13021_0_0v (by simp) n13021_0_0t2
private theorem n13021_0_0j3 : SpanFeatureComponent (atomOwner ⟨13021,by decide⟩) 162 (⟨2197,2700,by decide,by decide⟩ : ℚ) (⟨163,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13021_0_0v (by simp) n13021_0_0t3
private theorem n13021_0_0j6 : SpanFeatureComponent (atomOwner ⟨13021,by decide⟩) 162 (⟨2197,2700,by decide,by decide⟩ : ℚ) (⟨163,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes162) n13021_0_0v (fun _ => activeSpan162) n13021_0_0t6
private theorem n13021_0_0j7 : SpanFeatureComponent (atomOwner ⟨13021,by decide⟩) 162 (⟨2197,2700,by decide,by decide⟩ : ℚ) (⟨163,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13021_0_0v (by simp) n13021_0_0t7
private theorem n13021_0_0j8 : SpanFeatureComponent (atomOwner ⟨13021,by decide⟩) 162 (⟨2197,2700,by decide,by decide⟩ : ℚ) (⟨163,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13021_0_0v (by simp) n13021_0_0t8
private theorem n13021_0_0j9 : SpanFeatureComponent (atomOwner ⟨13021,by decide⟩) 162 (⟨2197,2700,by decide,by decide⟩ : ℚ) (⟨163,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13021_0_0v (by simp) n13021_0_0t9
private theorem n13021_1_0j5 : SpanFeatureComponent (atomOwner ⟨13021,by decide⟩) 162 (⟨2197,2700,by decide,by decide⟩ : ℚ) (⟨4399,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13021_1_0v (by simp) n13021_1_0t5
private theorem n13021_1_1j5 : SpanFeatureComponent (atomOwner ⟨13021,by decide⟩) 162 (⟨4399,5400,by decide,by decide⟩ : ℚ) (⟨163,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13021_1_1v (by simp) n13021_1_1t5
private theorem n13021_0_0j5 : SpanFeatureComponent (atomOwner ⟨13021,by decide⟩) 162 (⟨2197,2700,by decide,by decide⟩ : ℚ) (⟨163,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13021_1_0j5 n13021_1_1j5
private theorem n13021_0_0j4 : SpanFeatureComponent (atomOwner ⟨13021,by decide⟩) 162 (⟨2197,2700,by decide,by decide⟩ : ℚ) (⟨163,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion177.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13021_valid endpointValue13022_valid endpointPass13021_4
private theorem n13021_0_0j10 : SpanFeatureComponent (atomOwner ⟨13021,by decide⟩) 162 (⟨2197,2700,by decide,by decide⟩ : ℚ) (⟨163,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion330.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13021_valid endpointValue13022_valid endpointPass13021_10
theorem atomReplay13021 : Numerics.SpanFeatureBounds (atomOwner ⟨13021,by decide⟩) (atomSpan ⟨13021,by decide⟩) (atomLeft ⟨13021,by decide⟩) (atomRight ⟨13021,by decide⟩) := by
  have hs : atomSpan ⟨13021,by decide⟩ = 162 := by decide +kernel
  have hl : atomLeft ⟨13021,by decide⟩ = (⟨2197,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13021,by decide⟩ = (⟨163,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13021_0_0j0
  · exact n13021_0_0j1
  · exact n13021_0_0j2
  · exact n13021_0_0j3
  · exact n13021_0_0j4
  · exact n13021_0_0j5
  · exact n13021_0_0j6
  · exact n13021_0_0j7
  · exact n13021_0_0j8
  · exact n13021_0_0j9
  · exact n13021_0_0j10
private theorem n13022_0_0j0 : SpanFeatureComponent (atomOwner ⟨13022,by decide⟩) 163 (⟨163,200,by decide,by decide⟩ : ℚ) (⟨551,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13022_0_0v (by simp) n13022_0_0t0
private theorem n13022_0_0j1 : SpanFeatureComponent (atomOwner ⟨13022,by decide⟩) 163 (⟨163,200,by decide,by decide⟩ : ℚ) (⟨551,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13022_0_0v (by simp) n13022_0_0t1
private theorem n13022_0_0j2 : SpanFeatureComponent (atomOwner ⟨13022,by decide⟩) 163 (⟨163,200,by decide,by decide⟩ : ℚ) (⟨551,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13022_0_0v (by simp) n13022_0_0t2
private theorem n13022_0_0j3 : SpanFeatureComponent (atomOwner ⟨13022,by decide⟩) 163 (⟨163,200,by decide,by decide⟩ : ℚ) (⟨551,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13022_0_0v (by simp) n13022_0_0t3
private theorem n13022_0_0j5 : SpanFeatureComponent (atomOwner ⟨13022,by decide⟩) 163 (⟨163,200,by decide,by decide⟩ : ℚ) (⟨551,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13022_0_0v (by simp) n13022_0_0t5
private theorem n13022_0_0j6 : SpanFeatureComponent (atomOwner ⟨13022,by decide⟩) 163 (⟨163,200,by decide,by decide⟩ : ℚ) (⟨551,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes163) n13022_0_0v (fun _ => activeSpan163) n13022_0_0t6
private theorem n13022_0_0j7 : SpanFeatureComponent (atomOwner ⟨13022,by decide⟩) 163 (⟨163,200,by decide,by decide⟩ : ℚ) (⟨551,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13022_0_0v (by simp) n13022_0_0t7
private theorem n13022_0_0j8 : SpanFeatureComponent (atomOwner ⟨13022,by decide⟩) 163 (⟨163,200,by decide,by decide⟩ : ℚ) (⟨551,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13022_0_0v (by simp) n13022_0_0t8
private theorem n13022_0_0j9 : SpanFeatureComponent (atomOwner ⟨13022,by decide⟩) 163 (⟨163,200,by decide,by decide⟩ : ℚ) (⟨551,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13022_0_0v (by simp) n13022_0_0t9
private theorem n13022_0_0j4 : SpanFeatureComponent (atomOwner ⟨13022,by decide⟩) 163 (⟨163,200,by decide,by decide⟩ : ℚ) (⟨551,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion178.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13022_valid endpointValue13023_valid endpointPass13022_4
private theorem n13022_0_0j10 : SpanFeatureComponent (atomOwner ⟨13022,by decide⟩) 163 (⟨163,200,by decide,by decide⟩ : ℚ) (⟨551,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion331.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13022_valid endpointValue13023_valid endpointPass13022_10
theorem atomReplay13022 : Numerics.SpanFeatureBounds (atomOwner ⟨13022,by decide⟩) (atomSpan ⟨13022,by decide⟩) (atomLeft ⟨13022,by decide⟩) (atomRight ⟨13022,by decide⟩) := by
  have hs : atomSpan ⟨13022,by decide⟩ = 163 := by decide +kernel
  have hl : atomLeft ⟨13022,by decide⟩ = (⟨163,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13022,by decide⟩ = (⟨551,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13022_0_0j0
  · exact n13022_0_0j1
  · exact n13022_0_0j2
  · exact n13022_0_0j3
  · exact n13022_0_0j4
  · exact n13022_0_0j5
  · exact n13022_0_0j6
  · exact n13022_0_0j7
  · exact n13022_0_0j8
  · exact n13022_0_0j9
  · exact n13022_0_0j10
private theorem n13023_0_0j0 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨551,675,by decide,by decide⟩ : ℚ) (⟨41,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13023_0_0v (by simp) n13023_0_0t0
private theorem n13023_0_0j1 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨551,675,by decide,by decide⟩ : ℚ) (⟨41,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13023_0_0v (by simp) n13023_0_0t1
private theorem n13023_0_0j2 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨551,675,by decide,by decide⟩ : ℚ) (⟨41,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13023_0_0v (by simp) n13023_0_0t2
private theorem n13023_0_0j3 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨551,675,by decide,by decide⟩ : ℚ) (⟨41,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13023_0_0v (by simp) n13023_0_0t3
private theorem n13023_0_0j6 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨551,675,by decide,by decide⟩ : ℚ) (⟨41,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes163) n13023_0_0v (fun _ => activeSpan163) n13023_0_0t6
private theorem n13023_0_0j7 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨551,675,by decide,by decide⟩ : ℚ) (⟨41,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13023_0_0v (by simp) n13023_0_0t7
private theorem n13023_0_0j8 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨551,675,by decide,by decide⟩ : ℚ) (⟨41,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13023_0_0v (by simp) n13023_0_0t8
private theorem n13023_0_0j9 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨551,675,by decide,by decide⟩ : ℚ) (⟨41,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13023_0_0v (by simp) n13023_0_0t9
private theorem n13023_2_0j5 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨551,675,by decide,by decide⟩ : ℚ) (⟨327,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13023_2_0v (by simp) n13023_2_0t5
private theorem n13023_2_1j5 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨327,400,by decide,by decide⟩ : ℚ) (⟨4421,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13023_2_1v (by simp) n13023_2_1t5
private theorem n13023_1_0j5 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨551,675,by decide,by decide⟩ : ℚ) (⟨4421,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13023_2_0j5 n13023_2_1j5
private theorem n13023_1_1j5 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨4421,5400,by decide,by decide⟩ : ℚ) (⟨41,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13023_1_1v (by simp) n13023_1_1t5
private theorem n13023_0_0j5 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨551,675,by decide,by decide⟩ : ℚ) (⟨41,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13023_1_0j5 n13023_1_1j5
private theorem n13023_0_0j4 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨551,675,by decide,by decide⟩ : ℚ) (⟨41,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion178.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13023_valid endpointValue13024_valid endpointPass13023_4
private theorem n13023_0_0j10 : SpanFeatureComponent (atomOwner ⟨13023,by decide⟩) 163 (⟨551,675,by decide,by decide⟩ : ℚ) (⟨41,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion331.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13023_valid endpointValue13024_valid endpointPass13023_10
theorem atomReplay13023 : Numerics.SpanFeatureBounds (atomOwner ⟨13023,by decide⟩) (atomSpan ⟨13023,by decide⟩) (atomLeft ⟨13023,by decide⟩) (atomRight ⟨13023,by decide⟩) := by
  have hs : atomSpan ⟨13023,by decide⟩ = 163 := by decide +kernel
  have hl : atomLeft ⟨13023,by decide⟩ = (⟨551,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13023,by decide⟩ = (⟨41,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13023_0_0j0
  · exact n13023_0_0j1
  · exact n13023_0_0j2
  · exact n13023_0_0j3
  · exact n13023_0_0j4
  · exact n13023_0_0j5
  · exact n13023_0_0j6
  · exact n13023_0_0j7
  · exact n13023_0_0j8
  · exact n13023_0_0j9
  · exact n13023_0_0j10

theorem replayPart406 : CoversIndices AtomReplayed 12992 13024 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12992 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12992
  · intro h
    exact atomReplay12993
  · intro h
    exact atomReplay12994
  · intro h
    exact atomReplay12995
  · intro h
    exact atomReplay12996
  · intro h
    exact atomReplay12997
  · intro h
    exact atomReplay12998
  · intro h
    exact atomReplay12999
  · intro h
    exact atomReplay13000
  · intro h
    exact atomReplay13001
  · intro h
    exact atomReplay13002
  · intro h
    exact atomReplay13003
  · intro h
    exact atomReplay13004
  · intro h
    exact atomReplay13005
  · intro h
    exact atomReplay13006
  · intro h
    exact atomReplay13007
  · intro h
    exact atomReplay13008
  · intro h
    exact atomReplay13009
  · intro h
    exact atomReplay13010
  · intro h
    exact atomReplay13011
  · intro h
    exact atomReplay13012
  · intro h
    exact atomReplay13013
  · intro h
    exact atomReplay13014
  · intro h
    exact atomReplay13015
  · intro h
    exact atomReplay13016
  · intro h
    exact atomReplay13017
  · intro h
    exact atomReplay13018
  · intro h
    exact atomReplay13019
  · intro h
    exact atomReplay13020
  · intro h
    exact atomReplay13021
  · intro h
    exact atomReplay13022
  · intro h
    exact atomReplay13023
end Frankl.CertificateFeature
