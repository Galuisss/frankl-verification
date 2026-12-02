import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part023
import Frankl.CertificateFeatureReplay.Part021
import Frankl.CertificateActiveSets.Part006
import Frankl.CertificateActiveSets.Part007
import Frankl.CertificateActiveSets.Part008
import Frankl.CertificateActiveSets.Part009
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part004
import Frankl.CertificateDerivativeRegions.Part005
import Frankl.CertificateDerivativeRegions.Part031
import Frankl.CertificateDerivativeRegions.Part032
import Frankl.CertificateDerivativeRegions.Part033
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n736_0_0j0 : SpanFeatureComponent (atomOwner ⟨736,by decide⟩) 26 (⟨361,2700,by decide,by decide⟩ : ℚ) (⟨27,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n736_0_0v (by simp) n736_0_0t0
private theorem n736_0_0j1 : SpanFeatureComponent (atomOwner ⟨736,by decide⟩) 26 (⟨361,2700,by decide,by decide⟩ : ℚ) (⟨27,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n736_0_0v (by simp) n736_0_0t1
private theorem n736_0_0j2 : SpanFeatureComponent (atomOwner ⟨736,by decide⟩) 26 (⟨361,2700,by decide,by decide⟩ : ℚ) (⟨27,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n736_0_0v (by simp) n736_0_0t2
private theorem n736_0_0j3 : SpanFeatureComponent (atomOwner ⟨736,by decide⟩) 26 (⟨361,2700,by decide,by decide⟩ : ℚ) (⟨27,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n736_0_0v (by simp) n736_0_0t3
private theorem n736_0_0j5 : SpanFeatureComponent (atomOwner ⟨736,by decide⟩) 26 (⟨361,2700,by decide,by decide⟩ : ℚ) (⟨27,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n736_0_0v (by simp) n736_0_0t5
private theorem n736_0_0j6 : SpanFeatureComponent (atomOwner ⟨736,by decide⟩) 26 (⟨361,2700,by decide,by decide⟩ : ℚ) (⟨27,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes26) n736_0_0v (fun _ => activeSpan26) n736_0_0t6
private theorem n736_0_0j7 : SpanFeatureComponent (atomOwner ⟨736,by decide⟩) 26 (⟨361,2700,by decide,by decide⟩ : ℚ) (⟨27,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n736_0_0v (by simp) n736_0_0t7
private theorem n736_0_0j8 : SpanFeatureComponent (atomOwner ⟨736,by decide⟩) 26 (⟨361,2700,by decide,by decide⟩ : ℚ) (⟨27,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n736_0_0v (by simp) n736_0_0t8
private theorem n736_0_0j9 : SpanFeatureComponent (atomOwner ⟨736,by decide⟩) 26 (⟨361,2700,by decide,by decide⟩ : ℚ) (⟨27,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n736_0_0v (by simp) n736_0_0t9
private theorem n736_0_0j4 : SpanFeatureComponent (atomOwner ⟨736,by decide⟩) 26 (⟨361,2700,by decide,by decide⟩ : ℚ) (⟨27,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion33.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue736_valid endpointValue737_valid endpointPass736_4
private theorem n736_0_0j10 : SpanFeatureComponent (atomOwner ⟨736,by decide⟩) 26 (⟨361,2700,by decide,by decide⟩ : ℚ) (⟨27,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion254.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue736_valid endpointValue737_valid endpointPass736_10
theorem atomReplay736 : Numerics.SpanFeatureBounds (atomOwner ⟨736,by decide⟩) (atomSpan ⟨736,by decide⟩) (atomLeft ⟨736,by decide⟩) (atomRight ⟨736,by decide⟩) := by
  have hs : atomSpan ⟨736,by decide⟩ = 26 := by decide +kernel
  have hl : atomLeft ⟨736,by decide⟩ = (⟨361,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨736,by decide⟩ = (⟨27,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n736_0_0j0
  · exact n736_0_0j1
  · exact n736_0_0j2
  · exact n736_0_0j3
  · exact n736_0_0j4
  · exact n736_0_0j5
  · exact n736_0_0j6
  · exact n736_0_0j7
  · exact n736_0_0j8
  · exact n736_0_0j9
  · exact n736_0_0j10
private theorem n737_0_0j0 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨27,200,by decide,by decide⟩ : ℚ) (⟨92,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n737_0_0v (by simp) n737_0_0t0
private theorem n737_0_0j1 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨27,200,by decide,by decide⟩ : ℚ) (⟨92,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n737_0_0v (by simp) n737_0_0t1
private theorem n737_0_0j2 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨27,200,by decide,by decide⟩ : ℚ) (⟨92,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n737_0_0v (by simp) n737_0_0t2
private theorem n737_0_0j3 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨27,200,by decide,by decide⟩ : ℚ) (⟨92,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n737_0_0v (by simp) n737_0_0t3
private theorem n737_0_0j6 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨27,200,by decide,by decide⟩ : ℚ) (⟨92,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes27) n737_0_0v (fun _ => activeSpan27) n737_0_0t6
private theorem n737_0_0j7 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨27,200,by decide,by decide⟩ : ℚ) (⟨92,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n737_0_0v (by simp) n737_0_0t7
private theorem n737_0_0j8 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨27,200,by decide,by decide⟩ : ℚ) (⟨92,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n737_0_0v (by simp) n737_0_0t8
private theorem n737_0_0j9 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨27,200,by decide,by decide⟩ : ℚ) (⟨92,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n737_0_0v (by simp) n737_0_0t9
private theorem n737_1_0j5 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨27,200,by decide,by decide⟩ : ℚ) (⟨731,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n737_1_0v (by simp) n737_1_0t5
private theorem n737_2_2j5 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨731,5400,by decide,by decide⟩ : ℚ) (⟨869,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n737_2_2v (by simp) n737_2_2t5
private theorem n737_2_3j5 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨869,6400,by decide,by decide⟩ : ℚ) (⟨92,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n737_2_3v (by simp) n737_2_3t5
private theorem n737_1_1j5 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨731,5400,by decide,by decide⟩ : ℚ) (⟨92,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n737_2_2j5 n737_2_3j5
private theorem n737_0_0j5 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨27,200,by decide,by decide⟩ : ℚ) (⟨92,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n737_1_0j5 n737_1_1j5
private theorem n737_0_0j4 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨27,200,by decide,by decide⟩ : ℚ) (⟨92,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion34.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue737_valid endpointValue738_valid endpointPass737_4
private theorem n737_0_0j10 : SpanFeatureComponent (atomOwner ⟨737,by decide⟩) 27 (⟨27,200,by decide,by decide⟩ : ℚ) (⟨92,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion255.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue737_valid endpointValue738_valid endpointPass737_10
theorem atomReplay737 : Numerics.SpanFeatureBounds (atomOwner ⟨737,by decide⟩) (atomSpan ⟨737,by decide⟩) (atomLeft ⟨737,by decide⟩) (atomRight ⟨737,by decide⟩) := by
  have hs : atomSpan ⟨737,by decide⟩ = 27 := by decide +kernel
  have hl : atomLeft ⟨737,by decide⟩ = (⟨27,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨737,by decide⟩ = (⟨92,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n737_0_0j0
  · exact n737_0_0j1
  · exact n737_0_0j2
  · exact n737_0_0j3
  · exact n737_0_0j4
  · exact n737_0_0j5
  · exact n737_0_0j6
  · exact n737_0_0j7
  · exact n737_0_0j8
  · exact n737_0_0j9
  · exact n737_0_0j10
private theorem n738_0_0j0 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨92,675,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n738_0_0v (by simp) n738_0_0t0
private theorem n738_0_0j1 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨92,675,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n738_0_0v (by simp) n738_0_0t1
private theorem n738_0_0j2 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨92,675,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n738_0_0v (by simp) n738_0_0t2
private theorem n738_0_0j3 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨92,675,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n738_0_0v (by simp) n738_0_0t3
private theorem n738_0_0j7 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨92,675,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n738_0_0v (by simp) n738_0_0t7
private theorem n738_0_0j8 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨92,675,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n738_0_0v (by simp) n738_0_0t8
private theorem n738_0_0j9 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨92,675,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n738_0_0v (by simp) n738_0_0t9
private theorem n738_1_0j5 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨92,675,by decide,by decide⟩ : ℚ) (⟨11,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n738_1_0v (by simp) n738_1_0t5
private theorem n738_1_0j6 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨92,675,by decide,by decide⟩ : ℚ) (⟨11,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes27) n738_1_0v (fun _ => activeSpan27) n738_1_0t6
private theorem n738_1_1j6 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨11,80,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes27) n738_1_1v (fun _ => activeSpan27) n738_1_1t6
private theorem n738_2_2j5 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨11,80,by decide,by decide⟩ : ℚ) (⟨23867,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n738_2_2v (by simp) n738_2_2t5
private theorem n738_2_3j5 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨23867,172800,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n738_2_3v (by simp) n738_2_3t5
private theorem n738_1_1j5 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨11,80,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n738_2_2j5 n738_2_3j5
private theorem n738_0_0j5 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨92,675,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n738_1_0j5 n738_1_1j5
private theorem n738_0_0j6 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨92,675,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n738_1_0j6 n738_1_1j6
private theorem n738_0_0j4 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨92,675,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion34.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue738_valid endpointValue739_valid endpointPass738_4
private theorem n738_0_0j10 : SpanFeatureComponent (atomOwner ⟨738,by decide⟩) 27 (⟨92,675,by decide,by decide⟩ : ℚ) (⟨749,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion255.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue738_valid endpointValue739_valid endpointPass738_10
theorem atomReplay738 : Numerics.SpanFeatureBounds (atomOwner ⟨738,by decide⟩) (atomSpan ⟨738,by decide⟩) (atomLeft ⟨738,by decide⟩) (atomRight ⟨738,by decide⟩) := by
  have hs : atomSpan ⟨738,by decide⟩ = 27 := by decide +kernel
  have hl : atomLeft ⟨738,by decide⟩ = (⟨92,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨738,by decide⟩ = (⟨749,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n738_0_0j0
  · exact n738_0_0j1
  · exact n738_0_0j2
  · exact n738_0_0j3
  · exact n738_0_0j4
  · exact n738_0_0j5
  · exact n738_0_0j6
  · exact n738_0_0j7
  · exact n738_0_0j8
  · exact n738_0_0j9
  · exact n738_0_0j10
private theorem n739_0_0j0 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨749,5400,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n739_0_0v (by simp) n739_0_0t0
private theorem n739_0_0j1 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨749,5400,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n739_0_0v (by simp) n739_0_0t1
private theorem n739_0_0j2 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨749,5400,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n739_0_0v (by simp) n739_0_0t2
private theorem n739_0_0j3 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨749,5400,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n739_0_0v (by simp) n739_0_0t3
private theorem n739_0_0j7 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨749,5400,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n739_0_0v (by simp) n739_0_0t7
private theorem n739_0_0j8 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨749,5400,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n739_0_0v (by simp) n739_0_0t8
private theorem n739_0_0j9 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨749,5400,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n739_0_0v (by simp) n739_0_0t9
private theorem n739_1_0j5 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨749,5400,by decide,by decide⟩ : ℚ) (⟨377,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n739_1_0v (by simp) n739_1_0t5
private theorem n739_1_0j6 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨749,5400,by decide,by decide⟩ : ℚ) (⟨377,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes27) n739_1_0v (fun _ => activeSpan27) n739_1_0t6
private theorem n739_1_1j6 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨377,2700,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes27) n739_1_1v (fun _ => activeSpan27) n739_1_1t6
private theorem n739_2_2j5 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨377,2700,by decide,by decide⟩ : ℚ) (⟨967,6912,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n739_2_2v (by simp) n739_2_2t5
private theorem n739_2_3j5 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨967,6912,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n739_2_3v (by simp) n739_2_3t5
private theorem n739_1_1j5 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨377,2700,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n739_2_2j5 n739_2_3j5
private theorem n739_0_0j5 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨749,5400,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n739_1_0j5 n739_1_1j5
private theorem n739_0_0j6 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨749,5400,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n739_1_0j6 n739_1_1j6
private theorem n739_0_0j4 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨749,5400,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion34.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue739_valid endpointValue740_valid endpointPass739_4
private theorem n739_0_0j10 : SpanFeatureComponent (atomOwner ⟨739,by decide⟩) 27 (⟨749,5400,by decide,by decide⟩ : ℚ) (⟨7,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion255.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue739_valid endpointValue740_valid endpointPass739_10
theorem atomReplay739 : Numerics.SpanFeatureBounds (atomOwner ⟨739,by decide⟩) (atomSpan ⟨739,by decide⟩) (atomLeft ⟨739,by decide⟩) (atomRight ⟨739,by decide⟩) := by
  have hs : atomSpan ⟨739,by decide⟩ = 27 := by decide +kernel
  have hl : atomLeft ⟨739,by decide⟩ = (⟨749,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨739,by decide⟩ = (⟨7,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n739_0_0j0
  · exact n739_0_0j1
  · exact n739_0_0j2
  · exact n739_0_0j3
  · exact n739_0_0j4
  · exact n739_0_0j5
  · exact n739_0_0j6
  · exact n739_0_0j7
  · exact n739_0_0j8
  · exact n739_0_0j9
  · exact n739_0_0j10
private theorem n740_0_0j0 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨7,50,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n740_0_0v (by simp) n740_0_0t0
private theorem n740_0_0j1 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨7,50,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n740_0_0v (by simp) n740_0_0t1
private theorem n740_0_0j2 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨7,50,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n740_0_0v (by simp) n740_0_0t2
private theorem n740_0_0j3 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨7,50,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n740_0_0v (by simp) n740_0_0t3
private theorem n740_0_0j7 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨7,50,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n740_0_0v (by simp) n740_0_0t7
private theorem n740_0_0j8 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨7,50,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n740_0_0v (by simp) n740_0_0t8
private theorem n740_0_0j9 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨7,50,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n740_0_0v (by simp) n740_0_0t9
private theorem n740_1_0j5 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨7,50,by decide,by decide⟩ : ℚ) (⟨379,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n740_1_0v (by simp) n740_1_0t5
private theorem n740_1_0j6 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨7,50,by decide,by decide⟩ : ℚ) (⟨379,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes28) n740_1_0v (fun _ => activeSpan28) n740_1_0t6
private theorem n740_1_1j6 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨379,2700,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes28) n740_1_1v (fun _ => activeSpan28) n740_1_1t6
private theorem n740_2_2j5 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨379,2700,by decide,by decide⟩ : ℚ) (⟨901,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n740_2_2v (by simp) n740_2_2t5
private theorem n740_2_3j5 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨901,6400,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n740_2_3v (by simp) n740_2_3t5
private theorem n740_1_1j5 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨379,2700,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n740_2_2j5 n740_2_3j5
private theorem n740_0_0j5 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨7,50,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n740_1_0j5 n740_1_1j5
private theorem n740_0_0j6 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨7,50,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n740_1_0j6 n740_1_1j6
private theorem n740_0_0j4 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨7,50,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion35.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue740_valid endpointValue741_valid endpointPass740_4
private theorem n740_0_0j10 : SpanFeatureComponent (atomOwner ⟨740,by decide⟩) 28 (⟨7,50,by decide,by decide⟩ : ℚ) (⟨763,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion256.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue740_valid endpointValue741_valid endpointPass740_10
theorem atomReplay740 : Numerics.SpanFeatureBounds (atomOwner ⟨740,by decide⟩) (atomSpan ⟨740,by decide⟩) (atomLeft ⟨740,by decide⟩) (atomRight ⟨740,by decide⟩) := by
  have hs : atomSpan ⟨740,by decide⟩ = 28 := by decide +kernel
  have hl : atomLeft ⟨740,by decide⟩ = (⟨7,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨740,by decide⟩ = (⟨763,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n740_0_0j0
  · exact n740_0_0j1
  · exact n740_0_0j2
  · exact n740_0_0j3
  · exact n740_0_0j4
  · exact n740_0_0j5
  · exact n740_0_0j6
  · exact n740_0_0j7
  · exact n740_0_0j8
  · exact n740_0_0j9
  · exact n740_0_0j10
private theorem n741_0_0j0 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨763,5400,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n741_0_0v (by simp) n741_0_0t0
private theorem n741_0_0j1 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨763,5400,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n741_0_0v (by simp) n741_0_0t1
private theorem n741_0_0j2 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨763,5400,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n741_0_0v (by simp) n741_0_0t2
private theorem n741_0_0j3 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨763,5400,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n741_0_0v (by simp) n741_0_0t3
private theorem n741_0_0j7 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨763,5400,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n741_0_0v (by simp) n741_0_0t7
private theorem n741_0_0j8 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨763,5400,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n741_0_0v (by simp) n741_0_0t8
private theorem n741_0_0j9 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨763,5400,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n741_0_0v (by simp) n741_0_0t9
private theorem n741_1_0j5 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨763,5400,by decide,by decide⟩ : ℚ) (⟨57,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n741_1_0v (by simp) n741_1_0t5
private theorem n741_1_0j6 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨763,5400,by decide,by decide⟩ : ℚ) (⟨57,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes28) n741_1_0v (fun _ => activeSpan28) n741_1_0t6
private theorem n741_1_1j6 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨57,400,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes28) n741_1_1v (fun _ => activeSpan28) n741_1_1t6
private theorem n741_2_2j5 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨57,400,by decide,by decide⟩ : ℚ) (⟨24731,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n741_2_2v (by simp) n741_2_2t5
private theorem n741_2_3j5 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨24731,172800,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n741_2_3v (by simp) n741_2_3t5
private theorem n741_1_1j5 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨57,400,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n741_2_2j5 n741_2_3j5
private theorem n741_0_0j5 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨763,5400,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n741_1_0j5 n741_1_1j5
private theorem n741_0_0j6 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨763,5400,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n741_1_0j6 n741_1_1j6
private theorem n741_0_0j4 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨763,5400,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion35.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue741_valid endpointValue742_valid endpointPass741_4
private theorem n741_0_0j10 : SpanFeatureComponent (atomOwner ⟨741,by decide⟩) 28 (⟨763,5400,by decide,by decide⟩ : ℚ) (⟨97,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion256.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue741_valid endpointValue742_valid endpointPass741_10
theorem atomReplay741 : Numerics.SpanFeatureBounds (atomOwner ⟨741,by decide⟩) (atomSpan ⟨741,by decide⟩) (atomLeft ⟨741,by decide⟩) (atomRight ⟨741,by decide⟩) := by
  have hs : atomSpan ⟨741,by decide⟩ = 28 := by decide +kernel
  have hl : atomLeft ⟨741,by decide⟩ = (⟨763,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨741,by decide⟩ = (⟨97,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n741_0_0j0
  · exact n741_0_0j1
  · exact n741_0_0j2
  · exact n741_0_0j3
  · exact n741_0_0j4
  · exact n741_0_0j5
  · exact n741_0_0j6
  · exact n741_0_0j7
  · exact n741_0_0j8
  · exact n741_0_0j9
  · exact n741_0_0j10
private theorem n742_0_0j0 : SpanFeatureComponent (atomOwner ⟨742,by decide⟩) 28 (⟨97,675,by decide,by decide⟩ : ℚ) (⟨29,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n742_0_0v (by simp) n742_0_0t0
private theorem n742_0_0j1 : SpanFeatureComponent (atomOwner ⟨742,by decide⟩) 28 (⟨97,675,by decide,by decide⟩ : ℚ) (⟨29,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n742_0_0v (by simp) n742_0_0t1
private theorem n742_0_0j2 : SpanFeatureComponent (atomOwner ⟨742,by decide⟩) 28 (⟨97,675,by decide,by decide⟩ : ℚ) (⟨29,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n742_0_0v (by simp) n742_0_0t2
private theorem n742_0_0j3 : SpanFeatureComponent (atomOwner ⟨742,by decide⟩) 28 (⟨97,675,by decide,by decide⟩ : ℚ) (⟨29,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n742_0_0v (by simp) n742_0_0t3
private theorem n742_0_0j5 : SpanFeatureComponent (atomOwner ⟨742,by decide⟩) 28 (⟨97,675,by decide,by decide⟩ : ℚ) (⟨29,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n742_0_0v (by simp) n742_0_0t5
private theorem n742_0_0j6 : SpanFeatureComponent (atomOwner ⟨742,by decide⟩) 28 (⟨97,675,by decide,by decide⟩ : ℚ) (⟨29,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes28) n742_0_0v (fun _ => activeSpan28) n742_0_0t6
private theorem n742_0_0j7 : SpanFeatureComponent (atomOwner ⟨742,by decide⟩) 28 (⟨97,675,by decide,by decide⟩ : ℚ) (⟨29,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n742_0_0v (by simp) n742_0_0t7
private theorem n742_0_0j8 : SpanFeatureComponent (atomOwner ⟨742,by decide⟩) 28 (⟨97,675,by decide,by decide⟩ : ℚ) (⟨29,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n742_0_0v (by simp) n742_0_0t8
private theorem n742_0_0j9 : SpanFeatureComponent (atomOwner ⟨742,by decide⟩) 28 (⟨97,675,by decide,by decide⟩ : ℚ) (⟨29,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n742_0_0v (by simp) n742_0_0t9
private theorem n742_0_0j4 : SpanFeatureComponent (atomOwner ⟨742,by decide⟩) 28 (⟨97,675,by decide,by decide⟩ : ℚ) (⟨29,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion35.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue742_valid endpointValue743_valid endpointPass742_4
private theorem n742_0_0j10 : SpanFeatureComponent (atomOwner ⟨742,by decide⟩) 28 (⟨97,675,by decide,by decide⟩ : ℚ) (⟨29,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion256.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue742_valid endpointValue743_valid endpointPass742_10
theorem atomReplay742 : Numerics.SpanFeatureBounds (atomOwner ⟨742,by decide⟩) (atomSpan ⟨742,by decide⟩) (atomLeft ⟨742,by decide⟩) (atomRight ⟨742,by decide⟩) := by
  have hs : atomSpan ⟨742,by decide⟩ = 28 := by decide +kernel
  have hl : atomLeft ⟨742,by decide⟩ = (⟨97,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨742,by decide⟩ = (⟨29,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n742_0_0j0
  · exact n742_0_0j1
  · exact n742_0_0j2
  · exact n742_0_0j3
  · exact n742_0_0j4
  · exact n742_0_0j5
  · exact n742_0_0j6
  · exact n742_0_0j7
  · exact n742_0_0j8
  · exact n742_0_0j9
  · exact n742_0_0j10
private theorem n743_0_0j0 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨29,200,by decide,by decide⟩ : ℚ) (⟨79,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n743_0_0v (by simp) n743_0_0t0
private theorem n743_0_0j1 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨29,200,by decide,by decide⟩ : ℚ) (⟨79,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n743_0_0v (by simp) n743_0_0t1
private theorem n743_0_0j2 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨29,200,by decide,by decide⟩ : ℚ) (⟨79,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n743_0_0v (by simp) n743_0_0t2
private theorem n743_0_0j3 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨29,200,by decide,by decide⟩ : ℚ) (⟨79,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n743_0_0v (by simp) n743_0_0t3
private theorem n743_0_0j6 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨29,200,by decide,by decide⟩ : ℚ) (⟨79,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes29) n743_0_0v (fun _ => activeSpan29) n743_0_0t6
private theorem n743_0_0j7 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨29,200,by decide,by decide⟩ : ℚ) (⟨79,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n743_0_0v (by simp) n743_0_0t7
private theorem n743_0_0j8 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨29,200,by decide,by decide⟩ : ℚ) (⟨79,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n743_0_0v (by simp) n743_0_0t8
private theorem n743_0_0j9 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨29,200,by decide,by decide⟩ : ℚ) (⟨79,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n743_0_0v (by simp) n743_0_0t9
private theorem n743_1_0j5 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨29,200,by decide,by decide⟩ : ℚ) (⟨157,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n743_1_0v (by simp) n743_1_0t5
private theorem n743_2_2j5 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨157,1080,by decide,by decide⟩ : ℚ) (⟨933,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n743_2_2v (by simp) n743_2_2t5
private theorem n743_2_3j5 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨933,6400,by decide,by decide⟩ : ℚ) (⟨79,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n743_2_3v (by simp) n743_2_3t5
private theorem n743_1_1j5 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨157,1080,by decide,by decide⟩ : ℚ) (⟨79,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n743_2_2j5 n743_2_3j5
private theorem n743_0_0j5 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨29,200,by decide,by decide⟩ : ℚ) (⟨79,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n743_1_0j5 n743_1_1j5
private theorem n743_0_0j4 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨29,200,by decide,by decide⟩ : ℚ) (⟨79,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion36.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue743_valid endpointValue744_valid endpointPass743_4
private theorem n743_0_0j10 : SpanFeatureComponent (atomOwner ⟨743,by decide⟩) 29 (⟨29,200,by decide,by decide⟩ : ℚ) (⟨79,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion257.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue743_valid endpointValue744_valid endpointPass743_10
theorem atomReplay743 : Numerics.SpanFeatureBounds (atomOwner ⟨743,by decide⟩) (atomSpan ⟨743,by decide⟩) (atomLeft ⟨743,by decide⟩) (atomRight ⟨743,by decide⟩) := by
  have hs : atomSpan ⟨743,by decide⟩ = 29 := by decide +kernel
  have hl : atomLeft ⟨743,by decide⟩ = (⟨29,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨743,by decide⟩ = (⟨79,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n743_0_0j0
  · exact n743_0_0j1
  · exact n743_0_0j2
  · exact n743_0_0j3
  · exact n743_0_0j4
  · exact n743_0_0j5
  · exact n743_0_0j6
  · exact n743_0_0j7
  · exact n743_0_0j8
  · exact n743_0_0j9
  · exact n743_0_0j10
private theorem n744_0_0j0 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨79,540,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n744_0_0v (by simp) n744_0_0t0
private theorem n744_0_0j1 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨79,540,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n744_0_0v (by simp) n744_0_0t1
private theorem n744_0_0j2 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨79,540,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n744_0_0v (by simp) n744_0_0t2
private theorem n744_0_0j3 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨79,540,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n744_0_0v (by simp) n744_0_0t3
private theorem n744_0_0j7 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨79,540,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n744_0_0v (by simp) n744_0_0t7
private theorem n744_0_0j8 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨79,540,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n744_0_0v (by simp) n744_0_0t8
private theorem n744_0_0j9 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨79,540,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n744_0_0v (by simp) n744_0_0t9
private theorem n744_1_0j5 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨79,540,by decide,by decide⟩ : ℚ) (⟨59,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n744_1_0v (by simp) n744_1_0t5
private theorem n744_1_0j6 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨79,540,by decide,by decide⟩ : ℚ) (⟨59,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes29) n744_1_0v (fun _ => activeSpan29) n744_1_0t6
private theorem n744_1_1j6 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨59,400,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes29) n744_1_1v (fun _ => activeSpan29) n744_1_1t6
private theorem n744_2_2j5 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨59,400,by decide,by decide⟩ : ℚ) (⟨5119,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n744_2_2v (by simp) n744_2_2t5
private theorem n744_2_3j5 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨5119,34560,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n744_2_3v (by simp) n744_2_3t5
private theorem n744_1_1j5 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨59,400,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n744_2_2j5 n744_2_3j5
private theorem n744_0_0j5 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨79,540,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n744_1_0j5 n744_1_1j5
private theorem n744_0_0j6 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨79,540,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n744_1_0j6 n744_1_1j6
private theorem n744_0_0j4 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨79,540,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion36.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue744_valid endpointValue745_valid endpointPass744_4
private theorem n744_0_0j10 : SpanFeatureComponent (atomOwner ⟨744,by decide⟩) 29 (⟨79,540,by decide,by decide⟩ : ℚ) (⟨803,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion257.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue744_valid endpointValue745_valid endpointPass744_10
theorem atomReplay744 : Numerics.SpanFeatureBounds (atomOwner ⟨744,by decide⟩) (atomSpan ⟨744,by decide⟩) (atomLeft ⟨744,by decide⟩) (atomRight ⟨744,by decide⟩) := by
  have hs : atomSpan ⟨744,by decide⟩ = 29 := by decide +kernel
  have hl : atomLeft ⟨744,by decide⟩ = (⟨79,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨744,by decide⟩ = (⟨803,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n744_0_0j0
  · exact n744_0_0j1
  · exact n744_0_0j2
  · exact n744_0_0j3
  · exact n744_0_0j4
  · exact n744_0_0j5
  · exact n744_0_0j6
  · exact n744_0_0j7
  · exact n744_0_0j8
  · exact n744_0_0j9
  · exact n744_0_0j10
private theorem n745_0_0j0 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨803,5400,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n745_0_0v (by simp) n745_0_0t0
private theorem n745_0_0j1 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨803,5400,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n745_0_0v (by simp) n745_0_0t1
private theorem n745_0_0j2 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨803,5400,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n745_0_0v (by simp) n745_0_0t2
private theorem n745_0_0j3 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨803,5400,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n745_0_0v (by simp) n745_0_0t3
private theorem n745_0_0j7 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨803,5400,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n745_0_0v (by simp) n745_0_0t7
private theorem n745_0_0j8 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨803,5400,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n745_0_0v (by simp) n745_0_0t8
private theorem n745_0_0j9 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨803,5400,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n745_0_0v (by simp) n745_0_0t9
private theorem n745_1_0j5 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨803,5400,by decide,by decide⟩ : ℚ) (⟨101,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n745_1_0v (by simp) n745_1_0t5
private theorem n745_1_0j6 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨803,5400,by decide,by decide⟩ : ℚ) (⟨101,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes29) n745_1_0v (fun _ => activeSpan29) n745_1_0t6
private theorem n745_1_1j6 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨101,675,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes29) n745_1_1v (fun _ => activeSpan29) n745_1_1t6
private theorem n745_2_2j5 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨101,675,by decide,by decide⟩ : ℚ) (⟨25903,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n745_2_2v (by simp) n745_2_2t5
private theorem n745_2_3j5 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨25903,172800,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n745_2_3v (by simp) n745_2_3t5
private theorem n745_1_1j5 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨101,675,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n745_2_2j5 n745_2_3j5
private theorem n745_0_0j5 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨803,5400,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n745_1_0j5 n745_1_1j5
private theorem n745_0_0j6 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨803,5400,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n745_1_0j6 n745_1_1j6
private theorem n745_0_0j4 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨803,5400,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion36.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue745_valid endpointValue746_valid endpointPass745_4
private theorem n745_0_0j10 : SpanFeatureComponent (atomOwner ⟨745,by decide⟩) 29 (⟨803,5400,by decide,by decide⟩ : ℚ) (⟨3,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion257.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue745_valid endpointValue746_valid endpointPass745_10
theorem atomReplay745 : Numerics.SpanFeatureBounds (atomOwner ⟨745,by decide⟩) (atomSpan ⟨745,by decide⟩) (atomLeft ⟨745,by decide⟩) (atomRight ⟨745,by decide⟩) := by
  have hs : atomSpan ⟨745,by decide⟩ = 29 := by decide +kernel
  have hl : atomLeft ⟨745,by decide⟩ = (⟨803,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨745,by decide⟩ = (⟨3,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n745_0_0j0
  · exact n745_0_0j1
  · exact n745_0_0j2
  · exact n745_0_0j3
  · exact n745_0_0j4
  · exact n745_0_0j5
  · exact n745_0_0j6
  · exact n745_0_0j7
  · exact n745_0_0j8
  · exact n745_0_0j9
  · exact n745_0_0j10
private theorem n746_0_0j0 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨3,20,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n746_0_0v (by simp) n746_0_0t0
private theorem n746_0_0j1 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨3,20,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n746_0_0v (by simp) n746_0_0t1
private theorem n746_0_0j2 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨3,20,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n746_0_0v (by simp) n746_0_0t2
private theorem n746_0_0j3 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨3,20,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n746_0_0v (by simp) n746_0_0t3
private theorem n746_0_0j6 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨3,20,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes30) n746_0_0v (fun _ => activeSpan30) n746_0_0t6
private theorem n746_0_0j7 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨3,20,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n746_0_0v (by simp) n746_0_0t7
private theorem n746_0_0j8 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨3,20,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n746_0_0v (by simp) n746_0_0t8
private theorem n746_0_0j9 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨3,20,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n746_0_0v (by simp) n746_0_0t9
private theorem n746_1_0j5 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨3,20,by decide,by decide⟩ : ℚ) (⟨203,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n746_1_0v (by simp) n746_1_0t5
private theorem n746_2_2j5 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨203,1350,by decide,by decide⟩ : ℚ) (⟨193,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n746_2_2v (by simp) n746_2_2t5
private theorem n746_3_6j5 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨193,1280,by decide,by decide⟩ : ℚ) (⟨208781,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n746_3_6v (by simp) n746_3_6t5
private theorem n746_4_14j5 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨208781,1382400,by decide,by decide⟩ : ℚ) (⟨12383,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n746_4_14v (by simp) n746_4_14t5
private theorem n746_4_15j5 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨12383,81920,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n746_4_15v (by simp) n746_4_15t5
private theorem n746_3_7j5 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨208781,1382400,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n746_4_14j5 n746_4_15j5
private theorem n746_2_3j5 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨193,1280,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n746_3_6j5 n746_3_7j5
private theorem n746_1_1j5 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨203,1350,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n746_2_2j5 n746_2_3j5
private theorem n746_0_0j5 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨3,20,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n746_1_0j5 n746_1_1j5
private theorem n746_0_0j4 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨3,20,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion37.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue746_valid endpointValue747_valid endpointPass746_4
private theorem n746_0_0j10 : SpanFeatureComponent (atomOwner ⟨746,by decide⟩) 30 (⟨3,20,by decide,by decide⟩ : ℚ) (⟨817,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion258.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue746_valid endpointValue747_valid endpointPass746_10
theorem atomReplay746 : Numerics.SpanFeatureBounds (atomOwner ⟨746,by decide⟩) (atomSpan ⟨746,by decide⟩) (atomLeft ⟨746,by decide⟩) (atomRight ⟨746,by decide⟩) := by
  have hs : atomSpan ⟨746,by decide⟩ = 30 := by decide +kernel
  have hl : atomLeft ⟨746,by decide⟩ = (⟨3,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨746,by decide⟩ = (⟨817,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n746_0_0j0
  · exact n746_0_0j1
  · exact n746_0_0j2
  · exact n746_0_0j3
  · exact n746_0_0j4
  · exact n746_0_0j5
  · exact n746_0_0j6
  · exact n746_0_0j7
  · exact n746_0_0j8
  · exact n746_0_0j9
  · exact n746_0_0j10
private theorem n747_0_0j0 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨817,5400,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n747_0_0v (by simp) n747_0_0t0
private theorem n747_0_0j1 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨817,5400,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n747_0_0v (by simp) n747_0_0t1
private theorem n747_0_0j2 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨817,5400,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n747_0_0v (by simp) n747_0_0t2
private theorem n747_0_0j3 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨817,5400,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n747_0_0v (by simp) n747_0_0t3
private theorem n747_0_0j7 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨817,5400,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n747_0_0v (by simp) n747_0_0t7
private theorem n747_0_0j8 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨817,5400,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n747_0_0v (by simp) n747_0_0t8
private theorem n747_0_0j9 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨817,5400,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n747_0_0v (by simp) n747_0_0t9
private theorem n747_1_0j5 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨817,5400,by decide,by decide⟩ : ℚ) (⟨61,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n747_1_0v (by simp) n747_1_0t5
private theorem n747_1_0j6 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨817,5400,by decide,by decide⟩ : ℚ) (⟨61,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes30) n747_1_0v (fun _ => activeSpan30) n747_1_0t6
private theorem n747_1_1j6 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨61,400,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes30) n747_1_1v (fun _ => activeSpan30) n747_1_1t6
private theorem n747_2_2j5 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨61,400,by decide,by decide⟩ : ℚ) (⟨26459,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n747_2_2v (by simp) n747_2_2t5
private theorem n747_3_6j5 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨26459,172800,by decide,by decide⟩ : ℚ) (⟨1571,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n747_3_6v (by simp) n747_3_6t5
private theorem n747_3_7j5 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨1571,10240,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n747_3_7v (by simp) n747_3_7t5
private theorem n747_2_3j5 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨26459,172800,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n747_3_6j5 n747_3_7j5
private theorem n747_1_1j5 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨61,400,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n747_2_2j5 n747_2_3j5
private theorem n747_0_0j5 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨817,5400,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n747_1_0j5 n747_1_1j5
private theorem n747_0_0j6 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨817,5400,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n747_1_0j6 n747_1_1j6
private theorem n747_0_0j4 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨817,5400,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion37.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue747_valid endpointValue748_valid endpointPass747_4
private theorem n747_0_0j10 : SpanFeatureComponent (atomOwner ⟨747,by decide⟩) 30 (⟨817,5400,by decide,by decide⟩ : ℚ) (⟨83,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion258.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue747_valid endpointValue748_valid endpointPass747_10
theorem atomReplay747 : Numerics.SpanFeatureBounds (atomOwner ⟨747,by decide⟩) (atomSpan ⟨747,by decide⟩) (atomLeft ⟨747,by decide⟩) (atomRight ⟨747,by decide⟩) := by
  have hs : atomSpan ⟨747,by decide⟩ = 30 := by decide +kernel
  have hl : atomLeft ⟨747,by decide⟩ = (⟨817,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨747,by decide⟩ = (⟨83,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n747_0_0j0
  · exact n747_0_0j1
  · exact n747_0_0j2
  · exact n747_0_0j3
  · exact n747_0_0j4
  · exact n747_0_0j5
  · exact n747_0_0j6
  · exact n747_0_0j7
  · exact n747_0_0j8
  · exact n747_0_0j9
  · exact n747_0_0j10
private theorem n748_0_0j0 : SpanFeatureComponent (atomOwner ⟨748,by decide⟩) 30 (⟨83,540,by decide,by decide⟩ : ℚ) (⟨31,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n748_0_0v (by simp) n748_0_0t0
private theorem n748_0_0j1 : SpanFeatureComponent (atomOwner ⟨748,by decide⟩) 30 (⟨83,540,by decide,by decide⟩ : ℚ) (⟨31,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n748_0_0v (by simp) n748_0_0t1
private theorem n748_0_0j2 : SpanFeatureComponent (atomOwner ⟨748,by decide⟩) 30 (⟨83,540,by decide,by decide⟩ : ℚ) (⟨31,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n748_0_0v (by simp) n748_0_0t2
private theorem n748_0_0j3 : SpanFeatureComponent (atomOwner ⟨748,by decide⟩) 30 (⟨83,540,by decide,by decide⟩ : ℚ) (⟨31,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n748_0_0v (by simp) n748_0_0t3
private theorem n748_0_0j5 : SpanFeatureComponent (atomOwner ⟨748,by decide⟩) 30 (⟨83,540,by decide,by decide⟩ : ℚ) (⟨31,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n748_0_0v (by simp) n748_0_0t5
private theorem n748_0_0j6 : SpanFeatureComponent (atomOwner ⟨748,by decide⟩) 30 (⟨83,540,by decide,by decide⟩ : ℚ) (⟨31,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes30) n748_0_0v (fun _ => activeSpan30) n748_0_0t6
private theorem n748_0_0j7 : SpanFeatureComponent (atomOwner ⟨748,by decide⟩) 30 (⟨83,540,by decide,by decide⟩ : ℚ) (⟨31,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n748_0_0v (by simp) n748_0_0t7
private theorem n748_0_0j8 : SpanFeatureComponent (atomOwner ⟨748,by decide⟩) 30 (⟨83,540,by decide,by decide⟩ : ℚ) (⟨31,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n748_0_0v (by simp) n748_0_0t8
private theorem n748_0_0j9 : SpanFeatureComponent (atomOwner ⟨748,by decide⟩) 30 (⟨83,540,by decide,by decide⟩ : ℚ) (⟨31,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n748_0_0v (by simp) n748_0_0t9
private theorem n748_0_0j4 : SpanFeatureComponent (atomOwner ⟨748,by decide⟩) 30 (⟨83,540,by decide,by decide⟩ : ℚ) (⟨31,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion37.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue748_valid endpointValue749_valid endpointPass748_4
private theorem n748_0_0j10 : SpanFeatureComponent (atomOwner ⟨748,by decide⟩) 30 (⟨83,540,by decide,by decide⟩ : ℚ) (⟨31,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion258.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue748_valid endpointValue749_valid endpointPass748_10
theorem atomReplay748 : Numerics.SpanFeatureBounds (atomOwner ⟨748,by decide⟩) (atomSpan ⟨748,by decide⟩) (atomLeft ⟨748,by decide⟩) (atomRight ⟨748,by decide⟩) := by
  have hs : atomSpan ⟨748,by decide⟩ = 30 := by decide +kernel
  have hl : atomLeft ⟨748,by decide⟩ = (⟨83,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨748,by decide⟩ = (⟨31,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n748_0_0j0
  · exact n748_0_0j1
  · exact n748_0_0j2
  · exact n748_0_0j3
  · exact n748_0_0j4
  · exact n748_0_0j5
  · exact n748_0_0j6
  · exact n748_0_0j7
  · exact n748_0_0j8
  · exact n748_0_0j9
  · exact n748_0_0j10
private theorem n749_0_0j0 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨31,200,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n749_0_0v (by simp) n749_0_0t0
private theorem n749_0_0j1 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨31,200,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n749_0_0v (by simp) n749_0_0t1
private theorem n749_0_0j2 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨31,200,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n749_0_0v (by simp) n749_0_0t2
private theorem n749_0_0j3 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨31,200,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n749_0_0v (by simp) n749_0_0t3
private theorem n749_0_0j6 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨31,200,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes31) n749_0_0v (fun _ => activeSpan31) n749_0_0t6
private theorem n749_0_0j7 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨31,200,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n749_0_0v (by simp) n749_0_0t7
private theorem n749_0_0j8 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨31,200,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n749_0_0v (by simp) n749_0_0t8
private theorem n749_0_0j9 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨31,200,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n749_0_0v (by simp) n749_0_0t9
private theorem n749_1_0j5 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨31,200,by decide,by decide⟩ : ℚ) (⟨839,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n749_1_0v (by simp) n749_1_0t5
private theorem n749_2_2j5 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨839,5400,by decide,by decide⟩ : ℚ) (⟨997,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n749_2_2v (by simp) n749_2_2t5
private theorem n749_3_6j5 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨997,6400,by decide,by decide⟩ : ℚ) (⟨215693,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n749_3_6v (by simp) n749_3_6t5
private theorem n749_3_7j5 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨215693,1382400,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n749_3_7v (by simp) n749_3_7t5
private theorem n749_2_3j5 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨997,6400,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n749_3_6j5 n749_3_7j5
private theorem n749_1_1j5 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨839,5400,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n749_2_2j5 n749_2_3j5
private theorem n749_0_0j5 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨31,200,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n749_1_0j5 n749_1_1j5
private theorem n749_0_0j4 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨31,200,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion38.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue749_valid endpointValue750_valid endpointPass749_4
private theorem n749_0_0j10 : SpanFeatureComponent (atomOwner ⟨749,by decide⟩) 31 (⟨31,200,by decide,by decide⟩ : ℚ) (⟨211,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion259.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue749_valid endpointValue750_valid endpointPass749_10
theorem atomReplay749 : Numerics.SpanFeatureBounds (atomOwner ⟨749,by decide⟩) (atomSpan ⟨749,by decide⟩) (atomLeft ⟨749,by decide⟩) (atomRight ⟨749,by decide⟩) := by
  have hs : atomSpan ⟨749,by decide⟩ = 31 := by decide +kernel
  have hl : atomLeft ⟨749,by decide⟩ = (⟨31,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨749,by decide⟩ = (⟨211,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n749_0_0j0
  · exact n749_0_0j1
  · exact n749_0_0j2
  · exact n749_0_0j3
  · exact n749_0_0j4
  · exact n749_0_0j5
  · exact n749_0_0j6
  · exact n749_0_0j7
  · exact n749_0_0j8
  · exact n749_0_0j9
  · exact n749_0_0j10
private theorem n750_0_0j0 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨211,1350,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n750_0_0v (by simp) n750_0_0t0
private theorem n750_0_0j1 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨211,1350,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n750_0_0v (by simp) n750_0_0t1
private theorem n750_0_0j2 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨211,1350,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n750_0_0v (by simp) n750_0_0t2
private theorem n750_0_0j3 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨211,1350,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n750_0_0v (by simp) n750_0_0t3
private theorem n750_0_0j7 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨211,1350,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n750_0_0v (by simp) n750_0_0t7
private theorem n750_0_0j8 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨211,1350,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n750_0_0v (by simp) n750_0_0t8
private theorem n750_0_0j9 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨211,1350,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n750_0_0v (by simp) n750_0_0t9
private theorem n750_1_0j5 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨211,1350,by decide,by decide⟩ : ℚ) (⟨63,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n750_1_0v (by simp) n750_1_0t5
private theorem n750_1_0j6 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨211,1350,by decide,by decide⟩ : ℚ) (⟨63,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes31) n750_1_0v (fun _ => activeSpan31) n750_1_0t6
private theorem n750_1_1j6 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨63,400,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes31) n750_1_1v (fun _ => activeSpan31) n750_1_1t6
private theorem n750_2_2j5 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨63,400,by decide,by decide⟩ : ℚ) (⟨27323,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n750_2_2v (by simp) n750_2_2t5
private theorem n750_3_6j5 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨27323,172800,by decide,by decide⟩ : ℚ) (⟨8111,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n750_3_6v (by simp) n750_3_6t5
private theorem n750_3_7j5 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨8111,51200,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n750_3_7v (by simp) n750_3_7t5
private theorem n750_2_3j5 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨27323,172800,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n750_3_6j5 n750_3_7j5
private theorem n750_1_1j5 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨63,400,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n750_2_2j5 n750_2_3j5
private theorem n750_0_0j5 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨211,1350,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n750_1_0j5 n750_1_1j5
private theorem n750_0_0j6 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨211,1350,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n750_1_0j6 n750_1_1j6
private theorem n750_0_0j4 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨211,1350,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion38.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue750_valid endpointValue751_valid endpointPass750_4
private theorem n750_0_0j10 : SpanFeatureComponent (atomOwner ⟨750,by decide⟩) 31 (⟨211,1350,by decide,by decide⟩ : ℚ) (⟨857,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion259.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue750_valid endpointValue751_valid endpointPass750_10
theorem atomReplay750 : Numerics.SpanFeatureBounds (atomOwner ⟨750,by decide⟩) (atomSpan ⟨750,by decide⟩) (atomLeft ⟨750,by decide⟩) (atomRight ⟨750,by decide⟩) := by
  have hs : atomSpan ⟨750,by decide⟩ = 31 := by decide +kernel
  have hl : atomLeft ⟨750,by decide⟩ = (⟨211,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨750,by decide⟩ = (⟨857,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n750_0_0j0
  · exact n750_0_0j1
  · exact n750_0_0j2
  · exact n750_0_0j3
  · exact n750_0_0j4
  · exact n750_0_0j5
  · exact n750_0_0j6
  · exact n750_0_0j7
  · exact n750_0_0j8
  · exact n750_0_0j9
  · exact n750_0_0j10
private theorem n751_0_0j0 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨857,5400,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n751_0_0v (by simp) n751_0_0t0
private theorem n751_0_0j1 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨857,5400,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n751_0_0v (by simp) n751_0_0t1
private theorem n751_0_0j2 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨857,5400,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n751_0_0v (by simp) n751_0_0t2
private theorem n751_0_0j3 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨857,5400,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n751_0_0v (by simp) n751_0_0t3
private theorem n751_0_0j6 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨857,5400,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes31) n751_0_0v (fun _ => activeSpan31) n751_0_0t6
private theorem n751_0_0j7 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨857,5400,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n751_0_0v (by simp) n751_0_0t7
private theorem n751_0_0j8 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨857,5400,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n751_0_0v (by simp) n751_0_0t8
private theorem n751_0_0j9 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨857,5400,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n751_0_0v (by simp) n751_0_0t9
private theorem n751_1_0j5 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨857,5400,by decide,by decide⟩ : ℚ) (⟨431,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n751_1_0v (by simp) n751_1_0t5
private theorem n751_2_2j5 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨431,2700,by decide,by decide⟩ : ℚ) (⟨27631,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n751_2_2v (by simp) n751_2_2t5
private theorem n751_3_6j5 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨27631,172800,by decide,by decide⟩ : ℚ) (⟨221149,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n751_3_6v (by simp) n751_3_6t5
private theorem n751_3_7j5 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨221149,1382400,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n751_3_7v (by simp) n751_3_7t5
private theorem n751_2_3j5 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨27631,172800,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n751_3_6j5 n751_3_7j5
private theorem n751_1_1j5 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨431,2700,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n751_2_2j5 n751_2_3j5
private theorem n751_0_0j5 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨857,5400,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n751_1_0j5 n751_1_1j5
private theorem n751_0_0j4 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨857,5400,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion38.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue751_valid endpointValue752_valid endpointPass751_4
private theorem n751_0_0j10 : SpanFeatureComponent (atomOwner ⟨751,by decide⟩) 31 (⟨857,5400,by decide,by decide⟩ : ℚ) (⟨4,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion259.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue751_valid endpointValue752_valid endpointPass751_10
theorem atomReplay751 : Numerics.SpanFeatureBounds (atomOwner ⟨751,by decide⟩) (atomSpan ⟨751,by decide⟩) (atomLeft ⟨751,by decide⟩) (atomRight ⟨751,by decide⟩) := by
  have hs : atomSpan ⟨751,by decide⟩ = 31 := by decide +kernel
  have hl : atomLeft ⟨751,by decide⟩ = (⟨857,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨751,by decide⟩ = (⟨4,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n751_0_0j0
  · exact n751_0_0j1
  · exact n751_0_0j2
  · exact n751_0_0j3
  · exact n751_0_0j4
  · exact n751_0_0j5
  · exact n751_0_0j6
  · exact n751_0_0j7
  · exact n751_0_0j8
  · exact n751_0_0j9
  · exact n751_0_0j10
private theorem n752_0_0j0 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨4,25,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n752_0_0v (by simp) n752_0_0t0
private theorem n752_0_0j1 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨4,25,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n752_0_0v (by simp) n752_0_0t1
private theorem n752_0_0j2 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨4,25,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n752_0_0v (by simp) n752_0_0t2
private theorem n752_0_0j3 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨4,25,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n752_0_0v (by simp) n752_0_0t3
private theorem n752_0_0j7 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨4,25,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n752_0_0v (by simp) n752_0_0t7
private theorem n752_0_0j8 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨4,25,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n752_0_0v (by simp) n752_0_0t8
private theorem n752_0_0j9 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨4,25,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n752_0_0v (by simp) n752_0_0t9
private theorem n752_1_0j5 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨4,25,by decide,by decide⟩ : ℚ) (⟨433,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n752_1_0v (by simp) n752_1_0t5
private theorem n752_1_0j6 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨4,25,by decide,by decide⟩ : ℚ) (⟨433,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes32) n752_1_0v (fun _ => activeSpan32) n752_1_0t6
private theorem n752_1_1j6 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨433,2700,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes32) n752_1_1v (fun _ => activeSpan32) n752_1_1t6
private theorem n752_2_2j5 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨433,2700,by decide,by decide⟩ : ℚ) (⟨1029,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n752_2_2v (by simp) n752_2_2t5
private theorem n752_3_6j5 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨1029,6400,by decide,by decide⟩ : ℚ) (⟨44521,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n752_3_6v (by simp) n752_3_6t5
private theorem n752_3_7j5 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨44521,276480,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n752_3_7v (by simp) n752_3_7t5
private theorem n752_2_3j5 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨1029,6400,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n752_3_6j5 n752_3_7j5
private theorem n752_1_1j5 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨433,2700,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n752_2_2j5 n752_2_3j5
private theorem n752_0_0j5 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨4,25,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n752_1_0j5 n752_1_1j5
private theorem n752_0_0j6 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨4,25,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n752_1_0j6 n752_1_1j6
private theorem n752_0_0j4 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨4,25,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion39.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue752_valid endpointValue753_valid endpointPass752_4
private theorem n752_0_0j10 : SpanFeatureComponent (atomOwner ⟨752,by decide⟩) 32 (⟨4,25,by decide,by decide⟩ : ℚ) (⟨871,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion260.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue752_valid endpointValue753_valid endpointPass752_10
theorem atomReplay752 : Numerics.SpanFeatureBounds (atomOwner ⟨752,by decide⟩) (atomSpan ⟨752,by decide⟩) (atomLeft ⟨752,by decide⟩) (atomRight ⟨752,by decide⟩) := by
  have hs : atomSpan ⟨752,by decide⟩ = 32 := by decide +kernel
  have hl : atomLeft ⟨752,by decide⟩ = (⟨4,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨752,by decide⟩ = (⟨871,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n752_0_0j0
  · exact n752_0_0j1
  · exact n752_0_0j2
  · exact n752_0_0j3
  · exact n752_0_0j4
  · exact n752_0_0j5
  · exact n752_0_0j6
  · exact n752_0_0j7
  · exact n752_0_0j8
  · exact n752_0_0j9
  · exact n752_0_0j10
private theorem n753_0_0j0 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨871,5400,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n753_0_0v (by simp) n753_0_0t0
private theorem n753_0_0j1 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨871,5400,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n753_0_0v (by simp) n753_0_0t1
private theorem n753_0_0j2 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨871,5400,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n753_0_0v (by simp) n753_0_0t2
private theorem n753_0_0j3 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨871,5400,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n753_0_0v (by simp) n753_0_0t3
private theorem n753_0_0j7 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨871,5400,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n753_0_0v (by simp) n753_0_0t7
private theorem n753_0_0j8 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨871,5400,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n753_0_0v (by simp) n753_0_0t8
private theorem n753_0_0j9 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨871,5400,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n753_0_0v (by simp) n753_0_0t9
private theorem n753_1_0j5 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨871,5400,by decide,by decide⟩ : ℚ) (⟨13,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n753_1_0v (by simp) n753_1_0t5
private theorem n753_1_0j6 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨871,5400,by decide,by decide⟩ : ℚ) (⟨13,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes32) n753_1_0v (fun _ => activeSpan32) n753_1_0t6
private theorem n753_1_1j6 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨13,80,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes32) n753_1_1v (fun _ => activeSpan32) n753_1_1t6
private theorem n753_2_2j5 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨13,80,by decide,by decide⟩ : ℚ) (⟨28187,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n753_2_2v (by simp) n753_2_2t5
private theorem n753_3_6j5 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨28187,172800,by decide,by decide⟩ : ℚ) (⟨8367,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n753_3_6v (by simp) n753_3_6t5
private theorem n753_3_7j5 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨8367,51200,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n753_3_7v (by simp) n753_3_7t5
private theorem n753_2_3j5 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨28187,172800,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n753_3_6j5 n753_3_7j5
private theorem n753_1_1j5 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨13,80,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n753_2_2j5 n753_2_3j5
private theorem n753_0_0j5 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨871,5400,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n753_1_0j5 n753_1_1j5
private theorem n753_0_0j6 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨871,5400,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n753_1_0j6 n753_1_1j6
private theorem n753_0_0j4 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨871,5400,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion39.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue753_valid endpointValue754_valid endpointPass753_4
private theorem n753_0_0j10 : SpanFeatureComponent (atomOwner ⟨753,by decide⟩) 32 (⟨871,5400,by decide,by decide⟩ : ℚ) (⟨221,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion260.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue753_valid endpointValue754_valid endpointPass753_10
theorem atomReplay753 : Numerics.SpanFeatureBounds (atomOwner ⟨753,by decide⟩) (atomSpan ⟨753,by decide⟩) (atomLeft ⟨753,by decide⟩) (atomRight ⟨753,by decide⟩) := by
  have hs : atomSpan ⟨753,by decide⟩ = 32 := by decide +kernel
  have hl : atomLeft ⟨753,by decide⟩ = (⟨871,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨753,by decide⟩ = (⟨221,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n753_0_0j0
  · exact n753_0_0j1
  · exact n753_0_0j2
  · exact n753_0_0j3
  · exact n753_0_0j4
  · exact n753_0_0j5
  · exact n753_0_0j6
  · exact n753_0_0j7
  · exact n753_0_0j8
  · exact n753_0_0j9
  · exact n753_0_0j10
private theorem n754_0_0j0 : SpanFeatureComponent (atomOwner ⟨754,by decide⟩) 32 (⟨221,1350,by decide,by decide⟩ : ℚ) (⟨33,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n754_0_0v (by simp) n754_0_0t0
private theorem n754_0_0j1 : SpanFeatureComponent (atomOwner ⟨754,by decide⟩) 32 (⟨221,1350,by decide,by decide⟩ : ℚ) (⟨33,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n754_0_0v (by simp) n754_0_0t1
private theorem n754_0_0j2 : SpanFeatureComponent (atomOwner ⟨754,by decide⟩) 32 (⟨221,1350,by decide,by decide⟩ : ℚ) (⟨33,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n754_0_0v (by simp) n754_0_0t2
private theorem n754_0_0j3 : SpanFeatureComponent (atomOwner ⟨754,by decide⟩) 32 (⟨221,1350,by decide,by decide⟩ : ℚ) (⟨33,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n754_0_0v (by simp) n754_0_0t3
private theorem n754_0_0j5 : SpanFeatureComponent (atomOwner ⟨754,by decide⟩) 32 (⟨221,1350,by decide,by decide⟩ : ℚ) (⟨33,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n754_0_0v (by simp) n754_0_0t5
private theorem n754_0_0j6 : SpanFeatureComponent (atomOwner ⟨754,by decide⟩) 32 (⟨221,1350,by decide,by decide⟩ : ℚ) (⟨33,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes32) n754_0_0v (fun _ => activeSpan32) n754_0_0t6
private theorem n754_0_0j7 : SpanFeatureComponent (atomOwner ⟨754,by decide⟩) 32 (⟨221,1350,by decide,by decide⟩ : ℚ) (⟨33,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n754_0_0v (by simp) n754_0_0t7
private theorem n754_0_0j8 : SpanFeatureComponent (atomOwner ⟨754,by decide⟩) 32 (⟨221,1350,by decide,by decide⟩ : ℚ) (⟨33,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n754_0_0v (by simp) n754_0_0t8
private theorem n754_0_0j9 : SpanFeatureComponent (atomOwner ⟨754,by decide⟩) 32 (⟨221,1350,by decide,by decide⟩ : ℚ) (⟨33,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n754_0_0v (by simp) n754_0_0t9
private theorem n754_0_0j4 : SpanFeatureComponent (atomOwner ⟨754,by decide⟩) 32 (⟨221,1350,by decide,by decide⟩ : ℚ) (⟨33,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion39.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue754_valid endpointValue755_valid endpointPass754_4
private theorem n754_0_0j10 : SpanFeatureComponent (atomOwner ⟨754,by decide⟩) 32 (⟨221,1350,by decide,by decide⟩ : ℚ) (⟨33,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion260.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue754_valid endpointValue755_valid endpointPass754_10
theorem atomReplay754 : Numerics.SpanFeatureBounds (atomOwner ⟨754,by decide⟩) (atomSpan ⟨754,by decide⟩) (atomLeft ⟨754,by decide⟩) (atomRight ⟨754,by decide⟩) := by
  have hs : atomSpan ⟨754,by decide⟩ = 32 := by decide +kernel
  have hl : atomLeft ⟨754,by decide⟩ = (⟨221,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨754,by decide⟩ = (⟨33,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n754_0_0j0
  · exact n754_0_0j1
  · exact n754_0_0j2
  · exact n754_0_0j3
  · exact n754_0_0j4
  · exact n754_0_0j5
  · exact n754_0_0j6
  · exact n754_0_0j7
  · exact n754_0_0j8
  · exact n754_0_0j9
  · exact n754_0_0j10
private theorem n755_0_0j0 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨33,200,by decide,by decide⟩ : ℚ) (⟨449,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n755_0_0v (by simp) n755_0_0t0
private theorem n755_0_0j1 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨33,200,by decide,by decide⟩ : ℚ) (⟨449,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n755_0_0v (by simp) n755_0_0t1
private theorem n755_0_0j2 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨33,200,by decide,by decide⟩ : ℚ) (⟨449,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n755_0_0v (by simp) n755_0_0t2
private theorem n755_0_0j3 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨33,200,by decide,by decide⟩ : ℚ) (⟨449,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n755_0_0v (by simp) n755_0_0t3
private theorem n755_0_0j6 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨33,200,by decide,by decide⟩ : ℚ) (⟨449,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes33) n755_0_0v (fun _ => activeSpan33) n755_0_0t6
private theorem n755_0_0j7 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨33,200,by decide,by decide⟩ : ℚ) (⟨449,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n755_0_0v (by simp) n755_0_0t7
private theorem n755_0_0j8 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨33,200,by decide,by decide⟩ : ℚ) (⟨449,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n755_0_0v (by simp) n755_0_0t8
private theorem n755_0_0j9 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨33,200,by decide,by decide⟩ : ℚ) (⟨449,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n755_0_0v (by simp) n755_0_0t9
private theorem n755_1_0j5 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨33,200,by decide,by decide⟩ : ℚ) (⟨893,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n755_1_0v (by simp) n755_1_0t5
private theorem n755_2_2j5 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨893,5400,by decide,by decide⟩ : ℚ) (⟨1061,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n755_2_2v (by simp) n755_2_2t5
private theorem n755_2_3j5 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨1061,6400,by decide,by decide⟩ : ℚ) (⟨449,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n755_2_3v (by simp) n755_2_3t5
private theorem n755_1_1j5 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨893,5400,by decide,by decide⟩ : ℚ) (⟨449,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n755_2_2j5 n755_2_3j5
private theorem n755_0_0j5 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨33,200,by decide,by decide⟩ : ℚ) (⟨449,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n755_1_0j5 n755_1_1j5
private theorem n755_0_0j4 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨33,200,by decide,by decide⟩ : ℚ) (⟨449,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion40.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue755_valid endpointValue756_valid endpointPass755_4
private theorem n755_0_0j10 : SpanFeatureComponent (atomOwner ⟨755,by decide⟩) 33 (⟨33,200,by decide,by decide⟩ : ℚ) (⟨449,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion261.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue755_valid endpointValue756_valid endpointPass755_10
theorem atomReplay755 : Numerics.SpanFeatureBounds (atomOwner ⟨755,by decide⟩) (atomSpan ⟨755,by decide⟩) (atomLeft ⟨755,by decide⟩) (atomRight ⟨755,by decide⟩) := by
  have hs : atomSpan ⟨755,by decide⟩ = 33 := by decide +kernel
  have hl : atomLeft ⟨755,by decide⟩ = (⟨33,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨755,by decide⟩ = (⟨449,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n755_0_0j0
  · exact n755_0_0j1
  · exact n755_0_0j2
  · exact n755_0_0j3
  · exact n755_0_0j4
  · exact n755_0_0j5
  · exact n755_0_0j6
  · exact n755_0_0j7
  · exact n755_0_0j8
  · exact n755_0_0j9
  · exact n755_0_0j10
private theorem n756_0_0j0 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨449,2700,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n756_0_0v (by simp) n756_0_0t0
private theorem n756_0_0j1 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨449,2700,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n756_0_0v (by simp) n756_0_0t1
private theorem n756_0_0j2 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨449,2700,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n756_0_0v (by simp) n756_0_0t2
private theorem n756_0_0j3 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨449,2700,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n756_0_0v (by simp) n756_0_0t3
private theorem n756_0_0j7 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨449,2700,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n756_0_0v (by simp) n756_0_0t7
private theorem n756_0_0j8 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨449,2700,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n756_0_0v (by simp) n756_0_0t8
private theorem n756_0_0j9 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨449,2700,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n756_0_0v (by simp) n756_0_0t9
private theorem n756_1_0j5 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨449,2700,by decide,by decide⟩ : ℚ) (⟨67,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n756_1_0v (by simp) n756_1_0t5
private theorem n756_1_0j6 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨449,2700,by decide,by decide⟩ : ℚ) (⟨67,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes33) n756_1_0v (fun _ => activeSpan33) n756_1_0t6
private theorem n756_1_1j6 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨67,400,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes33) n756_1_1v (fun _ => activeSpan33) n756_1_1t6
private theorem n756_2_2j5 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨67,400,by decide,by decide⟩ : ℚ) (⟨29051,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n756_2_2v (by simp) n756_2_2t5
private theorem n756_2_3j5 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨29051,172800,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n756_2_3v (by simp) n756_2_3t5
private theorem n756_1_1j5 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨67,400,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n756_2_2j5 n756_2_3j5
private theorem n756_0_0j5 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨449,2700,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n756_1_0j5 n756_1_1j5
private theorem n756_0_0j6 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨449,2700,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n756_1_0j6 n756_1_1j6
private theorem n756_0_0j4 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨449,2700,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion40.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue756_valid endpointValue757_valid endpointPass756_4
private theorem n756_0_0j10 : SpanFeatureComponent (atomOwner ⟨756,by decide⟩) 33 (⟨449,2700,by decide,by decide⟩ : ℚ) (⟨911,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion261.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue756_valid endpointValue757_valid endpointPass756_10
theorem atomReplay756 : Numerics.SpanFeatureBounds (atomOwner ⟨756,by decide⟩) (atomSpan ⟨756,by decide⟩) (atomLeft ⟨756,by decide⟩) (atomRight ⟨756,by decide⟩) := by
  have hs : atomSpan ⟨756,by decide⟩ = 33 := by decide +kernel
  have hl : atomLeft ⟨756,by decide⟩ = (⟨449,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨756,by decide⟩ = (⟨911,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n756_0_0j0
  · exact n756_0_0j1
  · exact n756_0_0j2
  · exact n756_0_0j3
  · exact n756_0_0j4
  · exact n756_0_0j5
  · exact n756_0_0j6
  · exact n756_0_0j7
  · exact n756_0_0j8
  · exact n756_0_0j9
  · exact n756_0_0j10
private theorem n757_0_0j0 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨911,5400,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n757_0_0v (by simp) n757_0_0t0
private theorem n757_0_0j1 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨911,5400,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n757_0_0v (by simp) n757_0_0t1
private theorem n757_0_0j2 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨911,5400,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n757_0_0v (by simp) n757_0_0t2
private theorem n757_0_0j3 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨911,5400,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n757_0_0v (by simp) n757_0_0t3
private theorem n757_0_0j7 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨911,5400,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n757_0_0v (by simp) n757_0_0t7
private theorem n757_0_0j8 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨911,5400,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n757_0_0v (by simp) n757_0_0t8
private theorem n757_0_0j9 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨911,5400,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n757_0_0v (by simp) n757_0_0t9
private theorem n757_1_0j5 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨911,5400,by decide,by decide⟩ : ℚ) (⟨229,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n757_1_0v (by simp) n757_1_0t5
private theorem n757_1_0j6 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨911,5400,by decide,by decide⟩ : ℚ) (⟨229,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes33) n757_1_0v (fun _ => activeSpan33) n757_1_0t6
private theorem n757_1_1j6 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨229,1350,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes33) n757_1_1v (fun _ => activeSpan33) n757_1_1t6
private theorem n757_2_2j5 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨229,1350,by decide,by decide⟩ : ℚ) (⟨29359,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n757_2_2v (by simp) n757_2_2t5
private theorem n757_2_3j5 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨29359,172800,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n757_2_3v (by simp) n757_2_3t5
private theorem n757_1_1j5 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨229,1350,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n757_2_2j5 n757_2_3j5
private theorem n757_0_0j5 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨911,5400,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n757_1_0j5 n757_1_1j5
private theorem n757_0_0j6 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨911,5400,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n757_1_0j6 n757_1_1j6
private theorem n757_0_0j4 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨911,5400,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion40.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue757_valid endpointValue758_valid endpointPass757_4
private theorem n757_0_0j10 : SpanFeatureComponent (atomOwner ⟨757,by decide⟩) 33 (⟨911,5400,by decide,by decide⟩ : ℚ) (⟨17,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion261.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue757_valid endpointValue758_valid endpointPass757_10
theorem atomReplay757 : Numerics.SpanFeatureBounds (atomOwner ⟨757,by decide⟩) (atomSpan ⟨757,by decide⟩) (atomLeft ⟨757,by decide⟩) (atomRight ⟨757,by decide⟩) := by
  have hs : atomSpan ⟨757,by decide⟩ = 33 := by decide +kernel
  have hl : atomLeft ⟨757,by decide⟩ = (⟨911,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨757,by decide⟩ = (⟨17,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n757_0_0j0
  · exact n757_0_0j1
  · exact n757_0_0j2
  · exact n757_0_0j3
  · exact n757_0_0j4
  · exact n757_0_0j5
  · exact n757_0_0j6
  · exact n757_0_0j7
  · exact n757_0_0j8
  · exact n757_0_0j9
  · exact n757_0_0j10
private theorem n758_0_0j0 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨17,100,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n758_0_0v (by simp) n758_0_0t0
private theorem n758_0_0j1 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨17,100,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n758_0_0v (by simp) n758_0_0t1
private theorem n758_0_0j2 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨17,100,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n758_0_0v (by simp) n758_0_0t2
private theorem n758_0_0j3 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨17,100,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n758_0_0v (by simp) n758_0_0t3
private theorem n758_0_0j7 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨17,100,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n758_0_0v (by simp) n758_0_0t7
private theorem n758_0_0j8 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨17,100,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n758_0_0v (by simp) n758_0_0t8
private theorem n758_0_0j9 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨17,100,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n758_0_0v (by simp) n758_0_0t9
private theorem n758_1_0j5 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨17,100,by decide,by decide⟩ : ℚ) (⟨23,135,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n758_1_0v (by simp) n758_1_0t5
private theorem n758_1_0j6 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨17,100,by decide,by decide⟩ : ℚ) (⟨23,135,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes34) n758_1_0v (fun _ => activeSpan34) n758_1_0t6
private theorem n758_1_1j6 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨23,135,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes34) n758_1_1v (fun _ => activeSpan34) n758_1_1t6
private theorem n758_2_2j5 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨23,135,by decide,by decide⟩ : ℚ) (⟨1093,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n758_2_2v (by simp) n758_2_2t5
private theorem n758_2_3j5 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨1093,6400,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n758_2_3v (by simp) n758_2_3t5
private theorem n758_1_1j5 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨23,135,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n758_2_2j5 n758_2_3j5
private theorem n758_0_0j5 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨17,100,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n758_1_0j5 n758_1_1j5
private theorem n758_0_0j6 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨17,100,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n758_1_0j6 n758_1_1j6
private theorem n758_0_0j4 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨17,100,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion41.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue758_valid endpointValue759_valid endpointPass758_4
private theorem n758_0_0j10 : SpanFeatureComponent (atomOwner ⟨758,by decide⟩) 34 (⟨17,100,by decide,by decide⟩ : ℚ) (⟨37,216,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion262.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue758_valid endpointValue759_valid endpointPass758_10
theorem atomReplay758 : Numerics.SpanFeatureBounds (atomOwner ⟨758,by decide⟩) (atomSpan ⟨758,by decide⟩) (atomLeft ⟨758,by decide⟩) (atomRight ⟨758,by decide⟩) := by
  have hs : atomSpan ⟨758,by decide⟩ = 34 := by decide +kernel
  have hl : atomLeft ⟨758,by decide⟩ = (⟨17,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨758,by decide⟩ = (⟨37,216,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n758_0_0j0
  · exact n758_0_0j1
  · exact n758_0_0j2
  · exact n758_0_0j3
  · exact n758_0_0j4
  · exact n758_0_0j5
  · exact n758_0_0j6
  · exact n758_0_0j7
  · exact n758_0_0j8
  · exact n758_0_0j9
  · exact n758_0_0j10
private theorem n759_0_0j0 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨37,216,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n759_0_0v (by simp) n759_0_0t0
private theorem n759_0_0j1 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨37,216,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n759_0_0v (by simp) n759_0_0t1
private theorem n759_0_0j2 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨37,216,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n759_0_0v (by simp) n759_0_0t2
private theorem n759_0_0j3 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨37,216,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n759_0_0v (by simp) n759_0_0t3
private theorem n759_0_0j7 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨37,216,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n759_0_0v (by simp) n759_0_0t7
private theorem n759_0_0j8 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨37,216,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n759_0_0v (by simp) n759_0_0t8
private theorem n759_0_0j9 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨37,216,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n759_0_0v (by simp) n759_0_0t9
private theorem n759_1_0j5 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨37,216,by decide,by decide⟩ : ℚ) (⟨69,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n759_1_0v (by simp) n759_1_0t5
private theorem n759_1_0j6 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨37,216,by decide,by decide⟩ : ℚ) (⟨69,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes34) n759_1_0v (fun _ => activeSpan34) n759_1_0t6
private theorem n759_1_1j6 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨69,400,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes34) n759_1_1v (fun _ => activeSpan34) n759_1_1t6
private theorem n759_2_2j5 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨69,400,by decide,by decide⟩ : ℚ) (⟨5983,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n759_2_2v (by simp) n759_2_2t5
private theorem n759_2_3j5 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨5983,34560,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n759_2_3v (by simp) n759_2_3t5
private theorem n759_1_1j5 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨69,400,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n759_2_2j5 n759_2_3j5
private theorem n759_0_0j5 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨37,216,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n759_1_0j5 n759_1_1j5
private theorem n759_0_0j6 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨37,216,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n759_1_0j6 n759_1_1j6
private theorem n759_0_0j4 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨37,216,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion41.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue759_valid endpointValue760_valid endpointPass759_4
private theorem n759_0_0j10 : SpanFeatureComponent (atomOwner ⟨759,by decide⟩) 34 (⟨37,216,by decide,by decide⟩ : ℚ) (⟨469,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion262.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue759_valid endpointValue760_valid endpointPass759_10
theorem atomReplay759 : Numerics.SpanFeatureBounds (atomOwner ⟨759,by decide⟩) (atomSpan ⟨759,by decide⟩) (atomLeft ⟨759,by decide⟩) (atomRight ⟨759,by decide⟩) := by
  have hs : atomSpan ⟨759,by decide⟩ = 34 := by decide +kernel
  have hl : atomLeft ⟨759,by decide⟩ = (⟨37,216,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨759,by decide⟩ = (⟨469,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n759_0_0j0
  · exact n759_0_0j1
  · exact n759_0_0j2
  · exact n759_0_0j3
  · exact n759_0_0j4
  · exact n759_0_0j5
  · exact n759_0_0j6
  · exact n759_0_0j7
  · exact n759_0_0j8
  · exact n759_0_0j9
  · exact n759_0_0j10
private theorem n760_0_0j0 : SpanFeatureComponent (atomOwner ⟨760,by decide⟩) 34 (⟨469,2700,by decide,by decide⟩ : ℚ) (⟨7,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n760_0_0v (by simp) n760_0_0t0
private theorem n760_0_0j1 : SpanFeatureComponent (atomOwner ⟨760,by decide⟩) 34 (⟨469,2700,by decide,by decide⟩ : ℚ) (⟨7,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n760_0_0v (by simp) n760_0_0t1
private theorem n760_0_0j2 : SpanFeatureComponent (atomOwner ⟨760,by decide⟩) 34 (⟨469,2700,by decide,by decide⟩ : ℚ) (⟨7,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n760_0_0v (by simp) n760_0_0t2
private theorem n760_0_0j3 : SpanFeatureComponent (atomOwner ⟨760,by decide⟩) 34 (⟨469,2700,by decide,by decide⟩ : ℚ) (⟨7,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n760_0_0v (by simp) n760_0_0t3
private theorem n760_0_0j5 : SpanFeatureComponent (atomOwner ⟨760,by decide⟩) 34 (⟨469,2700,by decide,by decide⟩ : ℚ) (⟨7,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n760_0_0v (by simp) n760_0_0t5
private theorem n760_0_0j6 : SpanFeatureComponent (atomOwner ⟨760,by decide⟩) 34 (⟨469,2700,by decide,by decide⟩ : ℚ) (⟨7,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes34) n760_0_0v (fun _ => activeSpan34) n760_0_0t6
private theorem n760_0_0j7 : SpanFeatureComponent (atomOwner ⟨760,by decide⟩) 34 (⟨469,2700,by decide,by decide⟩ : ℚ) (⟨7,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n760_0_0v (by simp) n760_0_0t7
private theorem n760_0_0j8 : SpanFeatureComponent (atomOwner ⟨760,by decide⟩) 34 (⟨469,2700,by decide,by decide⟩ : ℚ) (⟨7,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n760_0_0v (by simp) n760_0_0t8
private theorem n760_0_0j9 : SpanFeatureComponent (atomOwner ⟨760,by decide⟩) 34 (⟨469,2700,by decide,by decide⟩ : ℚ) (⟨7,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n760_0_0v (by simp) n760_0_0t9
private theorem n760_0_0j4 : SpanFeatureComponent (atomOwner ⟨760,by decide⟩) 34 (⟨469,2700,by decide,by decide⟩ : ℚ) (⟨7,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion41.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue760_valid endpointValue761_valid endpointPass760_4
private theorem n760_0_0j10 : SpanFeatureComponent (atomOwner ⟨760,by decide⟩) 34 (⟨469,2700,by decide,by decide⟩ : ℚ) (⟨7,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion262.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue760_valid endpointValue761_valid endpointPass760_10
theorem atomReplay760 : Numerics.SpanFeatureBounds (atomOwner ⟨760,by decide⟩) (atomSpan ⟨760,by decide⟩) (atomLeft ⟨760,by decide⟩) (atomRight ⟨760,by decide⟩) := by
  have hs : atomSpan ⟨760,by decide⟩ = 34 := by decide +kernel
  have hl : atomLeft ⟨760,by decide⟩ = (⟨469,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨760,by decide⟩ = (⟨7,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n760_0_0j0
  · exact n760_0_0j1
  · exact n760_0_0j2
  · exact n760_0_0j3
  · exact n760_0_0j4
  · exact n760_0_0j5
  · exact n760_0_0j6
  · exact n760_0_0j7
  · exact n760_0_0j8
  · exact n760_0_0j9
  · exact n760_0_0j10
private theorem n761_0_0j0 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨7,40,by decide,by decide⟩ : ℚ) (⟨119,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n761_0_0v (by simp) n761_0_0t0
private theorem n761_0_0j1 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨7,40,by decide,by decide⟩ : ℚ) (⟨119,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n761_0_0v (by simp) n761_0_0t1
private theorem n761_0_0j2 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨7,40,by decide,by decide⟩ : ℚ) (⟨119,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n761_0_0v (by simp) n761_0_0t2
private theorem n761_0_0j3 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨7,40,by decide,by decide⟩ : ℚ) (⟨119,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n761_0_0v (by simp) n761_0_0t3
private theorem n761_0_0j6 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨7,40,by decide,by decide⟩ : ℚ) (⟨119,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes35) n761_0_0v (fun _ => activeSpan35) n761_0_0t6
private theorem n761_0_0j7 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨7,40,by decide,by decide⟩ : ℚ) (⟨119,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n761_0_0v (by simp) n761_0_0t7
private theorem n761_0_0j8 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨7,40,by decide,by decide⟩ : ℚ) (⟨119,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n761_0_0v (by simp) n761_0_0t8
private theorem n761_0_0j9 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨7,40,by decide,by decide⟩ : ℚ) (⟨119,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n761_0_0v (by simp) n761_0_0t9
private theorem n761_1_0j5 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨7,40,by decide,by decide⟩ : ℚ) (⟨947,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n761_1_0v (by simp) n761_1_0t5
private theorem n761_2_2j5 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨947,5400,by decide,by decide⟩ : ℚ) (⟨45,256,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n761_2_2v (by simp) n761_2_2t5
private theorem n761_2_3j5 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨45,256,by decide,by decide⟩ : ℚ) (⟨119,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n761_2_3v (by simp) n761_2_3t5
private theorem n761_1_1j5 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨947,5400,by decide,by decide⟩ : ℚ) (⟨119,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n761_2_2j5 n761_2_3j5
private theorem n761_0_0j5 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨7,40,by decide,by decide⟩ : ℚ) (⟨119,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n761_1_0j5 n761_1_1j5
private theorem n761_0_0j4 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨7,40,by decide,by decide⟩ : ℚ) (⟨119,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion42.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue761_valid endpointValue762_valid endpointPass761_4
private theorem n761_0_0j10 : SpanFeatureComponent (atomOwner ⟨761,by decide⟩) 35 (⟨7,40,by decide,by decide⟩ : ℚ) (⟨119,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion263.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue761_valid endpointValue762_valid endpointPass761_10
theorem atomReplay761 : Numerics.SpanFeatureBounds (atomOwner ⟨761,by decide⟩) (atomSpan ⟨761,by decide⟩) (atomLeft ⟨761,by decide⟩) (atomRight ⟨761,by decide⟩) := by
  have hs : atomSpan ⟨761,by decide⟩ = 35 := by decide +kernel
  have hl : atomLeft ⟨761,by decide⟩ = (⟨7,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨761,by decide⟩ = (⟨119,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n761_0_0j0
  · exact n761_0_0j1
  · exact n761_0_0j2
  · exact n761_0_0j3
  · exact n761_0_0j4
  · exact n761_0_0j5
  · exact n761_0_0j6
  · exact n761_0_0j7
  · exact n761_0_0j8
  · exact n761_0_0j9
  · exact n761_0_0j10
private theorem n762_0_0j0 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n762_0_0v (by simp) n762_0_0t0
private theorem n762_0_0j1 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n762_0_0v (by simp) n762_0_0t1
private theorem n762_0_0j2 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n762_0_0v (by simp) n762_0_0t2
private theorem n762_0_0j3 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n762_0_0v (by simp) n762_0_0t3
private theorem n762_0_0j7 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n762_0_0v (by simp) n762_0_0t7
private theorem n762_0_0j8 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n762_0_0v (by simp) n762_0_0t8
private theorem n762_0_0j9 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n762_0_0v (by simp) n762_0_0t9
private theorem n762_1_0j5 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨193,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n762_1_0v (by simp) n762_1_0t5
private theorem n762_2_0j6 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨71,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes35) n762_2_0v (fun _ => activeSpan35) n762_2_0t6
private theorem n762_2_1j6 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨71,400,by decide,by decide⟩ : ℚ) (⟨193,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes35) n762_2_1v (fun _ => activeSpan35) n762_2_1t6
private theorem n762_1_0j6 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨193,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n762_2_0j6 n762_2_1j6
private theorem n762_2_2j5 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨193,1080,by decide,by decide⟩ : ℚ) (⟨97,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n762_2_2v (by simp) n762_2_2t5
private theorem n762_2_2j6 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨193,1080,by decide,by decide⟩ : ℚ) (⟨97,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes35) n762_2_2v (fun _ => activeSpan35) n762_2_2t6
private theorem n762_2_3j6 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨97,540,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes35) n762_2_3v (fun _ => activeSpan35) n762_2_3t6
private theorem n762_3_6j5 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨97,540,by decide,by decide⟩ : ℚ) (⟨31087,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n762_3_6v (by simp) n762_3_6t5
private theorem n762_3_7j5 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨31087,172800,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n762_3_7v (by simp) n762_3_7t5
private theorem n762_2_3j5 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨97,540,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n762_3_6j5 n762_3_7j5
private theorem n762_1_1j5 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨193,1080,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n762_2_2j5 n762_2_3j5
private theorem n762_1_1j6 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨193,1080,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n762_2_2j6 n762_2_3j6
private theorem n762_0_0j5 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n762_1_0j5 n762_1_1j5
private theorem n762_0_0j6 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n762_1_0j6 n762_1_1j6
private theorem n762_0_0j4 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion42.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue762_valid endpointValue763_valid endpointPass762_4
private theorem n762_0_0j10 : SpanFeatureComponent (atomOwner ⟨762,by decide⟩) 35 (⟨119,675,by decide,by decide⟩ : ℚ) (⟨9,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion263.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue762_valid endpointValue763_valid endpointPass762_10
theorem atomReplay762 : Numerics.SpanFeatureBounds (atomOwner ⟨762,by decide⟩) (atomSpan ⟨762,by decide⟩) (atomLeft ⟨762,by decide⟩) (atomRight ⟨762,by decide⟩) := by
  have hs : atomSpan ⟨762,by decide⟩ = 35 := by decide +kernel
  have hl : atomLeft ⟨762,by decide⟩ = (⟨119,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨762,by decide⟩ = (⟨9,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n762_0_0j0
  · exact n762_0_0j1
  · exact n762_0_0j2
  · exact n762_0_0j3
  · exact n762_0_0j4
  · exact n762_0_0j5
  · exact n762_0_0j6
  · exact n762_0_0j7
  · exact n762_0_0j8
  · exact n762_0_0j9
  · exact n762_0_0j10
private theorem n763_0_0j0 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n763_0_0v (by simp) n763_0_0t0
private theorem n763_0_0j1 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n763_0_0v (by simp) n763_0_0t1
private theorem n763_0_0j2 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n763_0_0v (by simp) n763_0_0t2
private theorem n763_0_0j3 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n763_0_0v (by simp) n763_0_0t3
private theorem n763_0_0j7 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n763_0_0v (by simp) n763_0_0t7
private theorem n763_0_0j8 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n763_0_0v (by simp) n763_0_0t8
private theorem n763_0_0j9 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n763_0_0v (by simp) n763_0_0t9
private theorem n763_1_0j5 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨979,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n763_1_0v (by simp) n763_1_0t5
private theorem n763_2_0j6 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨487,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes36) n763_2_0v (fun _ => activeSpan36) n763_2_0t6
private theorem n763_2_1j6 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨487,2700,by decide,by decide⟩ : ℚ) (⟨979,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes36) n763_2_1v (fun _ => activeSpan36) n763_2_1t6
private theorem n763_1_0j6 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨979,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n763_2_0j6 n763_2_1j6
private theorem n763_1_1j6 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨979,5400,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes36) n763_1_1v (fun _ => activeSpan36) n763_1_1t6
private theorem n763_2_2j5 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨979,5400,by decide,by decide⟩ : ℚ) (⟨73,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n763_2_2v (by simp) n763_2_2t5
private theorem n763_3_6j5 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨73,400,by decide,by decide⟩ : ℚ) (⟨31643,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n763_3_6v (by simp) n763_3_6t5
private theorem n763_3_7j5 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨31643,172800,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n763_3_7v (by simp) n763_3_7t5
private theorem n763_2_3j5 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨73,400,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n763_3_6j5 n763_3_7j5
private theorem n763_1_1j5 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨979,5400,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n763_2_2j5 n763_2_3j5
private theorem n763_0_0j5 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n763_1_0j5 n763_1_1j5
private theorem n763_0_0j6 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n763_1_0j6 n763_1_1j6
private theorem n763_0_0j4 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion43.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue763_valid endpointValue764_valid endpointPass763_4
private theorem n763_0_0j10 : SpanFeatureComponent (atomOwner ⟨763,by decide⟩) 36 (⟨9,50,by decide,by decide⟩ : ℚ) (⟨124,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion264.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue763_valid endpointValue764_valid endpointPass763_10
theorem atomReplay763 : Numerics.SpanFeatureBounds (atomOwner ⟨763,by decide⟩) (atomSpan ⟨763,by decide⟩) (atomLeft ⟨763,by decide⟩) (atomRight ⟨763,by decide⟩) := by
  have hs : atomSpan ⟨763,by decide⟩ = 36 := by decide +kernel
  have hl : atomLeft ⟨763,by decide⟩ = (⟨9,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨763,by decide⟩ = (⟨124,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n763_0_0j0
  · exact n763_0_0j1
  · exact n763_0_0j2
  · exact n763_0_0j3
  · exact n763_0_0j4
  · exact n763_0_0j5
  · exact n763_0_0j6
  · exact n763_0_0j7
  · exact n763_0_0j8
  · exact n763_0_0j9
  · exact n763_0_0j10
private theorem n764_0_0j0 : SpanFeatureComponent (atomOwner ⟨764,by decide⟩) 36 (⟨124,675,by decide,by decide⟩ : ℚ) (⟨37,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n764_0_0v (by simp) n764_0_0t0
private theorem n764_0_0j1 : SpanFeatureComponent (atomOwner ⟨764,by decide⟩) 36 (⟨124,675,by decide,by decide⟩ : ℚ) (⟨37,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n764_0_0v (by simp) n764_0_0t1
private theorem n764_0_0j2 : SpanFeatureComponent (atomOwner ⟨764,by decide⟩) 36 (⟨124,675,by decide,by decide⟩ : ℚ) (⟨37,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n764_0_0v (by simp) n764_0_0t2
private theorem n764_0_0j3 : SpanFeatureComponent (atomOwner ⟨764,by decide⟩) 36 (⟨124,675,by decide,by decide⟩ : ℚ) (⟨37,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n764_0_0v (by simp) n764_0_0t3
private theorem n764_0_0j5 : SpanFeatureComponent (atomOwner ⟨764,by decide⟩) 36 (⟨124,675,by decide,by decide⟩ : ℚ) (⟨37,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n764_0_0v (by simp) n764_0_0t5
private theorem n764_0_0j6 : SpanFeatureComponent (atomOwner ⟨764,by decide⟩) 36 (⟨124,675,by decide,by decide⟩ : ℚ) (⟨37,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes36) n764_0_0v (fun _ => activeSpan36) n764_0_0t6
private theorem n764_0_0j7 : SpanFeatureComponent (atomOwner ⟨764,by decide⟩) 36 (⟨124,675,by decide,by decide⟩ : ℚ) (⟨37,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n764_0_0v (by simp) n764_0_0t7
private theorem n764_0_0j8 : SpanFeatureComponent (atomOwner ⟨764,by decide⟩) 36 (⟨124,675,by decide,by decide⟩ : ℚ) (⟨37,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n764_0_0v (by simp) n764_0_0t8
private theorem n764_0_0j9 : SpanFeatureComponent (atomOwner ⟨764,by decide⟩) 36 (⟨124,675,by decide,by decide⟩ : ℚ) (⟨37,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n764_0_0v (by simp) n764_0_0t9
private theorem n764_0_0j4 : SpanFeatureComponent (atomOwner ⟨764,by decide⟩) 36 (⟨124,675,by decide,by decide⟩ : ℚ) (⟨37,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion43.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue764_valid endpointValue765_valid endpointPass764_4
private theorem n764_0_0j10 : SpanFeatureComponent (atomOwner ⟨764,by decide⟩) 36 (⟨124,675,by decide,by decide⟩ : ℚ) (⟨37,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion264.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue764_valid endpointValue765_valid endpointPass764_10
theorem atomReplay764 : Numerics.SpanFeatureBounds (atomOwner ⟨764,by decide⟩) (atomSpan ⟨764,by decide⟩) (atomLeft ⟨764,by decide⟩) (atomRight ⟨764,by decide⟩) := by
  have hs : atomSpan ⟨764,by decide⟩ = 36 := by decide +kernel
  have hl : atomLeft ⟨764,by decide⟩ = (⟨124,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨764,by decide⟩ = (⟨37,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n764_0_0j0
  · exact n764_0_0j1
  · exact n764_0_0j2
  · exact n764_0_0j3
  · exact n764_0_0j4
  · exact n764_0_0j5
  · exact n764_0_0j6
  · exact n764_0_0j7
  · exact n764_0_0j8
  · exact n764_0_0j9
  · exact n764_0_0j10
private theorem n765_0_0j0 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨37,200,by decide,by decide⟩ : ℚ) (⟨503,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n765_0_0v (by simp) n765_0_0t0
private theorem n765_0_0j1 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨37,200,by decide,by decide⟩ : ℚ) (⟨503,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n765_0_0v (by simp) n765_0_0t1
private theorem n765_0_0j2 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨37,200,by decide,by decide⟩ : ℚ) (⟨503,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n765_0_0v (by simp) n765_0_0t2
private theorem n765_0_0j3 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨37,200,by decide,by decide⟩ : ℚ) (⟨503,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n765_0_0v (by simp) n765_0_0t3
private theorem n765_0_0j6 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨37,200,by decide,by decide⟩ : ℚ) (⟨503,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes37) n765_0_0v (fun _ => activeSpan37) n765_0_0t6
private theorem n765_0_0j7 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨37,200,by decide,by decide⟩ : ℚ) (⟨503,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n765_0_0v (by simp) n765_0_0t7
private theorem n765_0_0j8 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨37,200,by decide,by decide⟩ : ℚ) (⟨503,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n765_0_0v (by simp) n765_0_0t8
private theorem n765_0_0j9 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨37,200,by decide,by decide⟩ : ℚ) (⟨503,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n765_0_0v (by simp) n765_0_0t9
private theorem n765_1_0j5 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨37,200,by decide,by decide⟩ : ℚ) (⟨1001,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n765_1_0v (by simp) n765_1_0t5
private theorem n765_2_2j5 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨1001,5400,by decide,by decide⟩ : ℚ) (⟨1189,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n765_2_2v (by simp) n765_2_2t5
private theorem n765_2_3j5 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨1189,6400,by decide,by decide⟩ : ℚ) (⟨503,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n765_2_3v (by simp) n765_2_3t5
private theorem n765_1_1j5 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨1001,5400,by decide,by decide⟩ : ℚ) (⟨503,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n765_2_2j5 n765_2_3j5
private theorem n765_0_0j5 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨37,200,by decide,by decide⟩ : ℚ) (⟨503,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n765_1_0j5 n765_1_1j5
private theorem n765_0_0j4 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨37,200,by decide,by decide⟩ : ℚ) (⟨503,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion44.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue765_valid endpointValue766_valid endpointPass765_4
private theorem n765_0_0j10 : SpanFeatureComponent (atomOwner ⟨765,by decide⟩) 37 (⟨37,200,by decide,by decide⟩ : ℚ) (⟨503,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion265.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue765_valid endpointValue766_valid endpointPass765_10
theorem atomReplay765 : Numerics.SpanFeatureBounds (atomOwner ⟨765,by decide⟩) (atomSpan ⟨765,by decide⟩) (atomLeft ⟨765,by decide⟩) (atomRight ⟨765,by decide⟩) := by
  have hs : atomSpan ⟨765,by decide⟩ = 37 := by decide +kernel
  have hl : atomLeft ⟨765,by decide⟩ = (⟨37,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨765,by decide⟩ = (⟨503,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n765_0_0j0
  · exact n765_0_0j1
  · exact n765_0_0j2
  · exact n765_0_0j3
  · exact n765_0_0j4
  · exact n765_0_0j5
  · exact n765_0_0j6
  · exact n765_0_0j7
  · exact n765_0_0j8
  · exact n765_0_0j9
  · exact n765_0_0j10
private theorem n766_0_0j0 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_0_0v (by simp) n766_0_0t0
private theorem n766_0_0j1 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_0_0v (by simp) n766_0_0t1
private theorem n766_0_0j2 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_0_0v (by simp) n766_0_0t2
private theorem n766_0_0j3 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_0_0v (by simp) n766_0_0t3
private theorem n766_0_0j7 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_0_0v (by simp) n766_0_0t7
private theorem n766_0_0j8 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_0_0v (by simp) n766_0_0t8
private theorem n766_0_0j9 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_0_0v (by simp) n766_0_0t9
private theorem n766_1_0j5 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨1019,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_1_0v (by simp) n766_1_0t5
private theorem n766_2_0j6 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨3,16,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes37) n766_2_0v (fun _ => activeSpan37) n766_2_0t6
private theorem n766_9_0j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨8439333247,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_0v (by simp) n766_9_0t4
private theorem n766_9_1j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8439333247,45298483200,by decide,by decide⟩ : ℚ) (⟨39072813,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_1v (by simp) n766_9_1t4
private theorem n766_8_0j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨39072813,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_0j4 n766_9_1j4
private theorem n766_9_2j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39072813,209715200,by decide,by decide⟩ : ℚ) (⟨337604909,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_2v (by simp) n766_9_2t4
private theorem n766_9_3j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨337604909,1811939328,by decide,by decide⟩ : ℚ) (⟨131883103,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_3v (by simp) n766_9_3t4
private theorem n766_8_1j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39072813,209715200,by decide,by decide⟩ : ℚ) (⟨131883103,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_2j4 n766_9_3j4
private theorem n766_7_0j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨131883103,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_0j4 n766_8_1j4
private theorem n766_9_4j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨131883103,707788800,by decide,by decide⟩ : ℚ) (⟨312626489,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_4v (by simp) n766_9_4t4
private theorem n766_9_5j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨312626489,1677721600,by decide,by decide⟩ : ℚ) (⟨1055164069,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_5v (by simp) n766_9_5t4
private theorem n766_8_2j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨131883103,707788800,by decide,by decide⟩ : ℚ) (⟨1055164069,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_4j4 n766_9_5j4
private theorem n766_9_6j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1055164069,5662310400,by decide,by decide⟩ : ℚ) (⟨8441710633,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_6v (by simp) n766_9_6t4
private theorem n766_9_7j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8441710633,45298483200,by decide,by decide⟩ : ℚ) (⟨122137,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_7v (by simp) n766_9_7t4
private theorem n766_8_3j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1055164069,5662310400,by decide,by decide⟩ : ℚ) (⟨122137,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_6j4 n766_9_7j4
private theorem n766_7_1j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨131883103,707788800,by decide,by decide⟩ : ℚ) (⟨122137,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_2j4 n766_8_3j4
private theorem n766_6_0j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨122137,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_0j4 n766_7_1j4
private theorem n766_9_8j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨122137,655360,by decide,by decide⟩ : ℚ) (⟨8442508967,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_8v (by simp) n766_9_8t4
private theorem n766_9_9j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8442508967,45298483200,by decide,by decide⟩ : ℚ) (⟨1055363651,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_9v (by simp) n766_9_9t4
private theorem n766_8_4j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨122137,655360,by decide,by decide⟩ : ℚ) (⟨1055363651,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_8j4 n766_9_9j4
private theorem n766_9_10j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1055363651,5662310400,by decide,by decide⟩ : ℚ) (⟨312715191,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_10v (by simp) n766_9_10t4
private theorem n766_9_11j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨312715191,1677721600,by decide,by decide⟩ : ℚ) (⟨131932997,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_11v (by simp) n766_9_11t4
private theorem n766_8_5j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1055363651,5662310400,by decide,by decide⟩ : ℚ) (⟨131932997,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_10j4 n766_9_11j4
private theorem n766_7_2j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨122137,655360,by decide,by decide⟩ : ℚ) (⟨131932997,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_4j4 n766_8_5j4
private theorem n766_9_12j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨131932997,707788800,by decide,by decide⟩ : ℚ) (⟨1688822831,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_12v (by simp) n766_9_12t4
private theorem n766_9_13j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1688822831,9059696640,by decide,by decide⟩ : ℚ) (⟨39094987,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_13v (by simp) n766_9_13t4
private theorem n766_8_6j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨131932997,707788800,by decide,by decide⟩ : ℚ) (⟨39094987,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_12j4 n766_9_13j4
private theorem n766_9_14j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39094987,209715200,by decide,by decide⟩ : ℚ) (⟨8444920913,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_14v (by simp) n766_9_14t4
private theorem n766_9_15j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8444920913,45298483200,by decide,by decide⟩ : ℚ) (⟨2061847,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_15v (by simp) n766_9_15t4
private theorem n766_8_7j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39094987,209715200,by decide,by decide⟩ : ℚ) (⟨2061847,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_14j4 n766_9_15j4
private theorem n766_7_3j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨131932997,707788800,by decide,by decide⟩ : ℚ) (⟨2061847,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_6j4 n766_8_7j4
private theorem n766_6_1j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨122137,655360,by decide,by decide⟩ : ℚ) (⟨2061847,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_2j4 n766_7_3j4
private theorem n766_5_0j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨2061847,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_0j4 n766_6_1j4
private theorem n766_9_16j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2061847,11059200,by decide,by decide⟩ : ℚ) (⟨312804829,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_16v (by simp) n766_9_16t4
private theorem n766_9_17j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨312804829,1677721600,by decide,by decide⟩ : ℚ) (⟨211153403,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_17v (by simp) n766_9_17t4
private theorem n766_8_8j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2061847,11059200,by decide,by decide⟩ : ℚ) (⟨211153403,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_16j4 n766_9_17j4
private theorem n766_9_18j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨211153403,1132462080,by decide,by decide⟩ : ℚ) (⟨8446542517,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_18v (by simp) n766_9_18t4
private theorem n766_9_19j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8446542517,45298483200,by decide,by decide⟩ : ℚ) (⟨4888281,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_19v (by simp) n766_9_19t4
private theorem n766_8_9j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨211153403,1132462080,by decide,by decide⟩ : ℚ) (⟨4888281,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_18j4 n766_9_19j4
private theorem n766_7_4j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2061847,11059200,by decide,by decide⟩ : ℚ) (⟨4888281,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_8j4 n766_8_9j4
private theorem n766_9_20j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4888281,26214400,by decide,by decide⟩ : ℚ) (⟨8447357267,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_20v (by simp) n766_9_20t4
private theorem n766_9_21j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8447357267,45298483200,by decide,by decide⟩ : ℚ) (⟨1055970701,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_21v (by simp) n766_9_21t4
private theorem n766_8_10j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4888281,26214400,by decide,by decide⟩ : ℚ) (⟨1055970701,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_20j4 n766_9_21j4
private theorem n766_9_22j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1055970701,5662310400,by decide,by decide⟩ : ℚ) (⟨62579071,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_22v (by simp) n766_9_22t4
private theorem n766_9_23j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨62579071,335544320,by decide,by decide⟩ : ℚ) (⟨16501141,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_23v (by simp) n766_9_23t4
private theorem n766_8_11j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1055970701,5662310400,by decide,by decide⟩ : ℚ) (⟨16501141,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_22j4 n766_9_23j4
private theorem n766_7_5j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4888281,26214400,by decide,by decide⟩ : ℚ) (⟨16501141,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_10j4 n766_8_11j4
private theorem n766_6_2j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2061847,11059200,by decide,by decide⟩ : ℚ) (⟨16501141,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_4j4 n766_7_5j4
private theorem n766_9_24j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16501141,88473600,by decide,by decide⟩ : ℚ) (⟨8448994423,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_24v (by simp) n766_9_24t4
private theorem n766_9_25j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8448994423,45298483200,by decide,by decide⟩ : ℚ) (⟨39117617,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_25v (by simp) n766_9_25t4
private theorem n766_8_12j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16501141,88473600,by decide,by decide⟩ : ℚ) (⟨39117617,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_24j4 n766_9_25j4
private theorem n766_9_26j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39117617,209715200,by decide,by decide⟩ : ℚ) (⟨8449816733,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_26v (by simp) n766_9_26t4
private theorem n766_9_27j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8449816733,45298483200,by decide,by decide⟩ : ℚ) (⟨5281393,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_27v (by simp) n766_9_27t4
private theorem n766_8_13j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39117617,209715200,by decide,by decide⟩ : ℚ) (⟨5281393,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_26j4 n766_9_27j4
private theorem n766_7_6j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16501141,88473600,by decide,by decide⟩ : ℚ) (⟨5281393,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_12j4 n766_8_13j4
private theorem n766_9_28j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨5281393,28311552,by decide,by decide⟩ : ℚ) (⟨312986721,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_28v (by simp) n766_9_28t4
private theorem n766_9_29j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨312986721,1677721600,by decide,by decide⟩ : ℚ) (⟨1056381841,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_29v (by simp) n766_9_29t4
private theorem n766_8_14j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨5281393,28311552,by decide,by decide⟩ : ℚ) (⟨1056381841,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_28j4 n766_9_29j4
private theorem n766_9_30j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1056381841,5662310400,by decide,by decide⟩ : ℚ) (⟨8451468577,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_30v (by simp) n766_9_30t4
private theorem n766_9_31j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8451468577,45298483200,by decide,by decide⟩ : ℚ) (⟨9553,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_31v (by simp) n766_9_31t4
private theorem n766_8_15j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1056381841,5662310400,by decide,by decide⟩ : ℚ) (⟨9553,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_30j4 n766_9_31j4
private theorem n766_7_7j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨5281393,28311552,by decide,by decide⟩ : ℚ) (⟨9553,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_14j4 n766_8_15j4
private theorem n766_6_3j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16501141,88473600,by decide,by decide⟩ : ℚ) (⟨9553,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_6j4 n766_7_7j4
private theorem n766_5_1j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2061847,11059200,by decide,by decide⟩ : ℚ) (⟨9553,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_2j4 n766_6_3j4
private theorem n766_4_0j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨9553,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_0j4 n766_5_1j4
private theorem n766_9_32j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9553,51200,by decide,by decide⟩ : ℚ) (⟨1690459603,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_32v (by simp) n766_9_32t4
private theorem n766_9_33j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1690459603,9059696640,by decide,by decide⟩ : ℚ) (⟨1056589199,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_33v (by simp) n766_9_33t4
private theorem n766_8_16j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9553,51200,by decide,by decide⟩ : ℚ) (⟨1056589199,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_32j4 n766_9_33j4
private theorem n766_9_34j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1056589199,5662310400,by decide,by decide⟩ : ℚ) (⟨313078879,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_34v (by simp) n766_9_34t4
private theorem n766_9_35j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨313078879,1677721600,by decide,by decide⟩ : ℚ) (⟨132086663,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_35v (by simp) n766_9_35t4
private theorem n766_8_17j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1056589199,5662310400,by decide,by decide⟩ : ℚ) (⟨132086663,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_34j4 n766_9_35j4
private theorem n766_7_8j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9553,51200,by decide,by decide⟩ : ℚ) (⟨132086663,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_16j4 n766_8_17j4
private theorem n766_9_36j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132086663,707788800,by decide,by decide⟩ : ℚ) (⟨8453963683,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_36v (by simp) n766_9_36t4
private theorem n766_9_37j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8453963683,45298483200,by decide,by decide⟩ : ℚ) (⟨7828131,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_37v (by simp) n766_9_37t4
private theorem n766_8_18j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132086663,707788800,by decide,by decide⟩ : ℚ) (⟨7828131,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_36j4 n766_9_37j4
private theorem n766_9_38j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨7828131,41943040,by decide,by decide⟩ : ℚ) (⟨8454799817,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_38v (by simp) n766_9_38t4
private theorem n766_9_39j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8454799817,45298483200,by decide,by decide⟩ : ℚ) (⟨16514099,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_39v (by simp) n766_9_39t4
private theorem n766_8_19j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨7828131,41943040,by decide,by decide⟩ : ℚ) (⟨16514099,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_38j4 n766_9_39j4
private theorem n766_7_9j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132086663,707788800,by decide,by decide⟩ : ℚ) (⟨16514099,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_18j4 n766_8_19j4
private theorem n766_6_4j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9553,51200,by decide,by decide⟩ : ℚ) (⟨16514099,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_8j4 n766_7_9j4
private theorem n766_9_40j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16514099,88473600,by decide,by decide⟩ : ℚ) (⟨313171781,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_40v (by simp) n766_9_40t4
private theorem n766_9_41j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨313171781,1677721600,by decide,by decide⟩ : ℚ) (⟨1057007251,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_41v (by simp) n766_9_41t4
private theorem n766_8_20j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16514099,88473600,by decide,by decide⟩ : ℚ) (⟨1057007251,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_40j4 n766_9_41j4
private theorem n766_9_42j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1057007251,5662310400,by decide,by decide⟩ : ℚ) (⟨1691295689,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_42v (by simp) n766_9_42t4
private theorem n766_9_43j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1691295689,9059696640,by decide,by decide⟩ : ℚ) (⟨4894039,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_43v (by simp) n766_9_43t4
private theorem n766_8_21j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1057007251,5662310400,by decide,by decide⟩ : ℚ) (⟨4894039,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_42j4 n766_9_43j4
private theorem n766_7_10j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16514099,88473600,by decide,by decide⟩ : ℚ) (⟨4894039,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_20j4 n766_8_21j4
private theorem n766_9_44j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4894039,26214400,by decide,by decide⟩ : ℚ) (⟨8457320843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_44v (by simp) n766_9_44t4
private theorem n766_9_45j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8457320843,45298483200,by decide,by decide⟩ : ℚ) (⟨1057217849,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_45v (by simp) n766_9_45t4
private theorem n766_8_22j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4894039,26214400,by decide,by decide⟩ : ℚ) (⟨1057217849,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_44j4 n766_9_45j4
private theorem n766_9_46j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1057217849,5662310400,by decide,by decide⟩ : ℚ) (⟨313265379,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_46v (by simp) n766_9_46t4
private theorem n766_9_47j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨313265379,1677721600,by decide,by decide⟩ : ℚ) (⟨413017,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_47v (by simp) n766_9_47t4
private theorem n766_8_23j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1057217849,5662310400,by decide,by decide⟩ : ℚ) (⟨413017,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_46j4 n766_9_47j4
private theorem n766_7_11j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4894039,26214400,by decide,by decide⟩ : ℚ) (⟨413017,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_22j4 n766_8_23j4
private theorem n766_6_5j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16514099,88473600,by decide,by decide⟩ : ℚ) (⟨413017,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_10j4 n766_7_11j4
private theorem n766_5_2j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9553,51200,by decide,by decide⟩ : ℚ) (⟨413017,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_4j4 n766_6_5j4
private theorem n766_8_24j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨413017,2211840,by decide,by decide⟩ : ℚ) (⟨39164053,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_24v (by simp) n766_8_24t4
private theorem n766_8_25j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39164053,209715200,by decide,by decide⟩ : ℚ) (⟨132191947,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_25v (by simp) n766_8_25t4
private theorem n766_7_12j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨413017,2211840,by decide,by decide⟩ : ℚ) (⟨132191947,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_24j4 n766_8_25j4
private theorem n766_8_26j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132191947,707788800,by decide,by decide⟩ : ℚ) (⟨1057641949,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_26v (by simp) n766_8_26t4
private theorem n766_8_27j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1057641949,5662310400,by decide,by decide⟩ : ℚ) (⟨612123,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_27v (by simp) n766_8_27t4
private theorem n766_7_13j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132191947,707788800,by decide,by decide⟩ : ℚ) (⟨612123,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_26j4 n766_8_27j4
private theorem n766_6_6j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨413017,2211840,by decide,by decide⟩ : ℚ) (⟨612123,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_12j4 n766_7_13j4
private theorem n766_8_28j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨612123,3276800,by decide,by decide⟩ : ℚ) (⟨211571071,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_28v (by simp) n766_8_28t4
private theorem n766_8_29j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨211571071,1132462080,by decide,by decide⟩ : ℚ) (⟨132245297,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_29v (by simp) n766_8_29t4
private theorem n766_7_14j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨612123,3276800,by decide,by decide⟩ : ℚ) (⟨132245297,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_28j4 n766_8_29j4
private theorem n766_8_30j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132245297,707788800,by decide,by decide⟩ : ℚ) (⟨39187763,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_30v (by simp) n766_8_30t4
private theorem n766_8_31j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39187763,209715200,by decide,by decide⟩ : ℚ) (⟨32293,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_31v (by simp) n766_8_31t4
private theorem n766_7_15j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132245297,707788800,by decide,by decide⟩ : ℚ) (⟨32293,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_30j4 n766_8_31j4
private theorem n766_6_7j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨612123,3276800,by decide,by decide⟩ : ℚ) (⟨32293,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_14j4 n766_7_15j4
private theorem n766_5_3j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨413017,2211840,by decide,by decide⟩ : ℚ) (⟨32293,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_6j4 n766_6_7j4
private theorem n766_4_1j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9553,51200,by decide,by decide⟩ : ℚ) (⟨32293,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_2j4 n766_5_3j4
private theorem n766_3_0j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨32293,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_4_0j4 n766_4_1j4
private theorem n766_8_32j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨32293,172800,by decide,by decide⟩ : ℚ) (⟨1058284639,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_32v (by simp) n766_8_32t4
private theorem n766_8_33j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1058284639,5662310400,by decide,by decide⟩ : ℚ) (⟨979993,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_33v (by simp) n766_8_33t4
private theorem n766_7_16j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨32293,172800,by decide,by decide⟩ : ℚ) (⟨979993,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_32j4 n766_8_33j4
private theorem n766_8_34j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨979993,5242880,by decide,by decide⟩ : ℚ) (⟨1058500421,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_34v (by simp) n766_8_34t4
private theorem n766_8_35j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1058500421,5662310400,by decide,by decide⟩ : ℚ) (⟨16540759,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_35v (by simp) n766_8_35t4
private theorem n766_7_17j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨979993,5242880,by decide,by decide⟩ : ℚ) (⟨16540759,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_34j4 n766_8_35j4
private theorem n766_6_8j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨32293,172800,by decide,by decide⟩ : ℚ) (⟨16540759,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_16j4 n766_7_17j4
private theorem n766_8_36j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16540759,88473600,by decide,by decide⟩ : ℚ) (⟨39211737,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_36v (by simp) n766_8_36t4
private theorem n766_8_37j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39211737,209715200,by decide,by decide⟩ : ℚ) (⟨132353173,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_37v (by simp) n766_8_37t4
private theorem n766_7_18j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16540759,88473600,by decide,by decide⟩ : ℚ) (⟨132353173,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_36j4 n766_8_37j4
private theorem n766_8_38j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132353173,707788800,by decide,by decide⟩ : ℚ) (⟨42357361,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_38v (by simp) n766_8_38t4
private theorem n766_8_39j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨42357361,226492416,by decide,by decide⟩ : ℚ) (⟨76609,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_39v (by simp) n766_8_39t4
private theorem n766_7_19j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132353173,707788800,by decide,by decide⟩ : ℚ) (⟨76609,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_38j4 n766_8_39j4
private theorem n766_6_9j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16540759,88473600,by decide,by decide⟩ : ℚ) (⟨76609,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_18j4 n766_7_19j4
private theorem n766_5_4j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨32293,172800,by decide,by decide⟩ : ℚ) (⟨76609,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_8j4 n766_6_9j4
private theorem n766_8_40j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨76609,409600,by decide,by decide⟩ : ℚ) (⟨1059151751,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_40v (by simp) n766_8_40t4
private theorem n766_8_41j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1059151751,5662310400,by decide,by decide⟩ : ℚ) (⟨132407603,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_41v (by simp) n766_8_41t4
private theorem n766_7_20j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨76609,409600,by decide,by decide⟩ : ℚ) (⟨132407603,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_40j4 n766_8_41j4
private theorem n766_8_42j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132407603,707788800,by decide,by decide⟩ : ℚ) (⟨39235927,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_42v (by simp) n766_8_42t4
private theorem n766_8_43j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39235927,209715200,by decide,by decide⟩ : ℚ) (⟨3310873,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_43v (by simp) n766_8_43t4
private theorem n766_7_21j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132407603,707788800,by decide,by decide⟩ : ℚ) (⟨3310873,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_42j4 n766_8_43j4
private theorem n766_6_10j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨76609,409600,by decide,by decide⟩ : ℚ) (⟨3310873,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_20j4 n766_7_21j4
private theorem n766_8_44j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3310873,17694720,by decide,by decide⟩ : ℚ) (⟨1059588811,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_44v (by simp) n766_8_44t4
private theorem n766_8_45j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1059588811,5662310400,by decide,by decide⟩ : ℚ) (⟨4906011,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_45v (by simp) n766_8_45t4
private theorem n766_7_22j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3310873,17694720,by decide,by decide⟩ : ℚ) (⟨4906011,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_44j4 n766_8_45j4
private theorem n766_8_46j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4906011,26214400,by decide,by decide⟩ : ℚ) (⟨1059808049,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_46v (by simp) n766_8_46t4
private theorem n766_8_47j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1059808049,5662310400,by decide,by decide⟩ : ℚ) (⟨258769,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_47v (by simp) n766_8_47t4
private theorem n766_7_23j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4906011,26214400,by decide,by decide⟩ : ℚ) (⟨258769,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_46j4 n766_8_47j4
private theorem n766_6_11j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3310873,17694720,by decide,by decide⟩ : ℚ) (⟨258769,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_22j4 n766_7_23j4
private theorem n766_5_5j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨76609,409600,by decide,by decide⟩ : ℚ) (⟨258769,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_10j4 n766_6_11j4
private theorem n766_4_2j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨32293,172800,by decide,by decide⟩ : ℚ) (⟨258769,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_4j4 n766_5_5j4
private theorem n766_8_48j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨258769,1382400,by decide,by decide⟩ : ℚ) (⟨7852057,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_48v (by simp) n766_8_48t4
private theorem n766_8_49j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨7852057,41943040,by decide,by decide⟩ : ℚ) (⟨132517207,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_49v (by simp) n766_8_49t4
private theorem n766_7_24j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨258769,1382400,by decide,by decide⟩ : ℚ) (⟨132517207,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_48j4 n766_8_49j4
private theorem n766_8_50j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132517207,707788800,by decide,by decide⟩ : ℚ) (⟨1060247701,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_50v (by simp) n766_8_50t4
private theorem n766_8_51j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1060247701,5662310400,by decide,by decide⟩ : ℚ) (⟨613633,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_51v (by simp) n766_8_51t4
private theorem n766_7_25j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132517207,707788800,by decide,by decide⟩ : ℚ) (⟨613633,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_50j4 n766_8_51j4
private theorem n766_6_12j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨258769,1382400,by decide,by decide⟩ : ℚ) (⟨613633,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_24j4 n766_7_25j4
private theorem n766_8_52j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨613633,3276800,by decide,by decide⟩ : ℚ) (⟨1060468019,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_52v (by simp) n766_8_52t4
private theorem n766_8_53j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1060468019,5662310400,by decide,by decide⟩ : ℚ) (⟨26514457,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_53v (by simp) n766_8_53t4
private theorem n766_7_26j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨613633,3276800,by decide,by decide⟩ : ℚ) (⟨26514457,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_52j4 n766_8_53j4
private theorem n766_8_54j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26514457,141557760,by decide,by decide⟩ : ℚ) (⟨39284763,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_54v (by simp) n766_8_54t4
private theorem n766_8_55j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39284763,209715200,by decide,by decide⟩ : ℚ) (⟨2071873,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_55v (by simp) n766_8_55t4
private theorem n766_7_27j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26514457,141557760,by decide,by decide⟩ : ℚ) (⟨2071873,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_54j4 n766_8_55j4
private theorem n766_6_13j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨613633,3276800,by decide,by decide⟩ : ℚ) (⟨2071873,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_26j4 n766_7_27j4
private theorem n766_5_6j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨258769,1382400,by decide,by decide⟩ : ℚ) (⟨2071873,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_12j4 n766_6_13j4
private theorem n766_8_56j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2071873,11059200,by decide,by decide⟩ : ℚ) (⟨1060909399,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_56v (by simp) n766_8_56t4
private theorem n766_8_57j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1060909399,5662310400,by decide,by decide⟩ : ℚ) (⟨4912129,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_57v (by simp) n766_8_57t4
private theorem n766_7_28j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2071873,11059200,by decide,by decide⟩ : ℚ) (⟨4912129,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_56j4 n766_8_57j4
private theorem n766_8_58j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4912129,26214400,by decide,by decide⟩ : ℚ) (⟨212226073,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_58v (by simp) n766_8_58t4
private theorem n766_8_59j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨212226073,1132462080,by decide,by decide⟩ : ℚ) (⟨16581889,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_59v (by simp) n766_8_59t4
private theorem n766_7_29j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4912129,26214400,by decide,by decide⟩ : ℚ) (⟨16581889,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_58j4 n766_8_59j4
private theorem n766_6_14j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2071873,11059200,by decide,by decide⟩ : ℚ) (⟨16581889,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_28j4 n766_7_29j4
private theorem n766_8_60j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16581889,88473600,by decide,by decide⟩ : ℚ) (⟨39309313,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_60v (by simp) n766_8_60t4
private theorem n766_8_61j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39309313,209715200,by decide,by decide⟩ : ℚ) (⟨132682753,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_61v (by simp) n766_8_61t4
private theorem n766_7_30j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16581889,88473600,by decide,by decide⟩ : ℚ) (⟨132682753,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_60j4 n766_8_61j4
private theorem n766_8_62j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132682753,707788800,by decide,by decide⟩ : ℚ) (⟨1061572609,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_62v (by simp) n766_8_62t4
private theorem n766_8_63j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1061572609,5662310400,by decide,by decide⟩ : ℚ) (⟨3,16,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_63v (by simp) n766_8_63t4
private theorem n766_7_31j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132682753,707788800,by decide,by decide⟩ : ℚ) (⟨3,16,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_62j4 n766_8_63j4
private theorem n766_6_15j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16581889,88473600,by decide,by decide⟩ : ℚ) (⟨3,16,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_30j4 n766_7_31j4
private theorem n766_5_7j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2071873,11059200,by decide,by decide⟩ : ℚ) (⟨3,16,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_14j4 n766_6_15j4
private theorem n766_4_3j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨258769,1382400,by decide,by decide⟩ : ℚ) (⟨3,16,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_6j4 n766_5_7j4
private theorem n766_3_1j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨32293,172800,by decide,by decide⟩ : ℚ) (⟨3,16,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_4_2j4 n766_4_3j4
private theorem n766_2_0j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨3,16,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_3_0j4 n766_3_1j4
private theorem n766_2_1j6 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3,16,by decide,by decide⟩ : ℚ) (⟨1019,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes37) n766_2_1v (fun _ => activeSpan37) n766_2_1t6
private theorem n766_8_64j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3,16,by decide,by decide⟩ : ℚ) (⟨1061793791,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_64v (by simp) n766_8_64t4
private theorem n766_8_65j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1061793791,5662310400,by decide,by decide⟩ : ℚ) (⟨132738047,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_65v (by simp) n766_8_65t4
private theorem n766_7_32j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3,16,by decide,by decide⟩ : ℚ) (⟨132738047,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_64j4 n766_8_65j4
private theorem n766_9_132j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132738047,707788800,by decide,by decide⟩ : ℚ) (⟨1699135463,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_132v (by simp) n766_9_132t4
private theorem n766_9_133j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1699135463,9059696640,by decide,by decide⟩ : ℚ) (⟨39333887,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_133v (by simp) n766_9_133t4
private theorem n766_8_66j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132738047,707788800,by decide,by decide⟩ : ℚ) (⟨39333887,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_132j4 n766_9_133j4
private theorem n766_9_134j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39333887,209715200,by decide,by decide⟩ : ℚ) (⟨8496561833,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_134v (by simp) n766_9_134t4
private theorem n766_9_135j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8496561833,45298483200,by decide,by decide⟩ : ℚ) (⟨16595711,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_135v (by simp) n766_9_135t4
private theorem n766_8_67j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39333887,209715200,by decide,by decide⟩ : ℚ) (⟨16595711,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_134j4 n766_9_135j4
private theorem n766_7_33j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132738047,707788800,by decide,by decide⟩ : ℚ) (⟨16595711,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_66j4 n766_8_67j4
private theorem n766_6_16j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3,16,by decide,by decide⟩ : ℚ) (⟨16595711,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_32j4 n766_7_33j4
private theorem n766_9_136j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16595711,88473600,by decide,by decide⟩ : ℚ) (⟨314720229,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_136v (by simp) n766_9_136t4
private theorem n766_9_137j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨314720229,1677721600,by decide,by decide⟩ : ℚ) (⟨212447207,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_137v (by simp) n766_9_137t4
private theorem n766_8_68j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16595711,88473600,by decide,by decide⟩ : ℚ) (⟨212447207,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_136j4 n766_9_137j4
private theorem n766_9_138j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨212447207,1132462080,by decide,by decide⟩ : ℚ) (⟨8498330317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_138v (by simp) n766_9_138t4
private theorem n766_9_139j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8498330317,45298483200,by decide,by decide⟩ : ℚ) (⟨4918271,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_139v (by simp) n766_9_139t4
private theorem n766_8_69j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨212447207,1132462080,by decide,by decide⟩ : ℚ) (⟨4918271,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_138j4 n766_9_139j4
private theorem n766_7_34j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16595711,88473600,by decide,by decide⟩ : ℚ) (⟨4918271,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_68j4 n766_8_69j4
private theorem n766_9_140j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4918271,26214400,by decide,by decide⟩ : ℚ) (⟨8499214187,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_140v (by simp) n766_9_140t4
private theorem n766_9_141j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8499214187,45298483200,by decide,by decide⟩ : ℚ) (⟨1062457001,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_141v (by simp) n766_9_141t4
private theorem n766_8_70j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4918271,26214400,by decide,by decide⟩ : ℚ) (⟨1062457001,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_140j4 n766_9_141j4
private theorem n766_9_142j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1062457001,5662310400,by decide,by decide⟩ : ℚ) (⟨62963687,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_142v (by simp) n766_9_142t4
private theorem n766_9_143j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨62963687,335544320,by decide,by decide⟩ : ℚ) (⟨2075327,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_143v (by simp) n766_9_143t4
private theorem n766_8_71j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1062457001,5662310400,by decide,by decide⟩ : ℚ) (⟨2075327,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_142j4 n766_9_143j4
private theorem n766_7_35j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4918271,26214400,by decide,by decide⟩ : ℚ) (⟨2075327,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_70j4 n766_8_71j4
private theorem n766_6_17j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16595711,88473600,by decide,by decide⟩ : ℚ) (⟨2075327,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_34j4 n766_7_35j4
private theorem n766_5_8j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3,16,by decide,by decide⟩ : ℚ) (⟨2075327,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_16j4 n766_6_17j4
private theorem n766_9_144j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2075327,11059200,by decide,by decide⟩ : ℚ) (⟨8500980943,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_144v (by simp) n766_9_144t4
private theorem n766_9_145j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8500980943,45298483200,by decide,by decide⟩ : ℚ) (⟨39358437,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_145v (by simp) n766_9_145t4
private theorem n766_8_72j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2075327,11059200,by decide,by decide⟩ : ℚ) (⟨39358437,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_144j4 n766_9_145j4
private theorem n766_9_146j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39358437,209715200,by decide,by decide⟩ : ℚ) (⟨8501863733,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_146v (by simp) n766_9_146t4
private theorem n766_9_147j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8501863733,45298483200,by decide,by decide⟩ : ℚ) (⟨26569703,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_147v (by simp) n766_9_147t4
private theorem n766_8_73j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39358437,209715200,by decide,by decide⟩ : ℚ) (⟨26569703,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_146j4 n766_9_147j4
private theorem n766_7_36j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2075327,11059200,by decide,by decide⟩ : ℚ) (⟨26569703,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_72j4 n766_8_73j4
private theorem n766_9_148j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26569703,141557760,by decide,by decide⟩ : ℚ) (⟨314916521,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_148v (by simp) n766_9_148t4
private theorem n766_9_149j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨314916521,1677721600,by decide,by decide⟩ : ℚ) (⟨1062898381,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_149v (by simp) n766_9_149t4
private theorem n766_8_74j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26569703,141557760,by decide,by decide⟩ : ℚ) (⟨1062898381,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_148j4 n766_9_149j4
private theorem n766_9_150j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1062898381,5662310400,by decide,by decide⟩ : ℚ) (⟨8503627897,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_150v (by simp) n766_9_150t4
private theorem n766_9_151j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8503627897,45298483200,by decide,by decide⟩ : ℚ) (⟨615167,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_151v (by simp) n766_9_151t4
private theorem n766_8_75j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1062898381,5662310400,by decide,by decide⟩ : ℚ) (⟨615167,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_150j4 n766_9_151j4
private theorem n766_7_37j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26569703,141557760,by decide,by decide⟩ : ℚ) (⟨615167,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_74j4 n766_8_75j4
private theorem n766_6_18j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2075327,11059200,by decide,by decide⟩ : ℚ) (⟨615167,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_36j4 n766_7_37j4
private theorem n766_9_152j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨615167,3276800,by decide,by decide⟩ : ℚ) (⟨340180367,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_152v (by simp) n766_9_152t4
private theorem n766_9_153j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨340180367,1811939328,by decide,by decide⟩ : ℚ) (⟨1063118699,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_153v (by simp) n766_9_153t4
private theorem n766_8_76j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨615167,3276800,by decide,by decide⟩ : ℚ) (⟨1063118699,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_152j4 n766_9_153j4
private theorem n766_9_154j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1063118699,5662310400,by decide,by decide⟩ : ℚ) (⟨315014439,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_154v (by simp) n766_9_154t4
private theorem n766_9_155j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨315014439,1677721600,by decide,by decide⟩ : ℚ) (⟨132903593,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_155v (by simp) n766_9_155t4
private theorem n766_8_77j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1063118699,5662310400,by decide,by decide⟩ : ℚ) (⟨132903593,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_154j4 n766_9_155j4
private theorem n766_7_38j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨615167,3276800,by decide,by decide⟩ : ℚ) (⟨132903593,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_76j4 n766_8_77j4
private theorem n766_9_156j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132903593,707788800,by decide,by decide⟩ : ℚ) (⟨8506269883,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_156v (by simp) n766_9_156t4
private theorem n766_9_157j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8506269883,45298483200,by decide,by decide⟩ : ℚ) (⟨7876583,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_157v (by simp) n766_9_157t4
private theorem n766_8_78j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132903593,707788800,by decide,by decide⟩ : ℚ) (⟨7876583,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_156j4 n766_9_157j4
private theorem n766_9_158j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨7876583,41943040,by decide,by decide⟩ : ℚ) (⟨8507149217,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_158v (by simp) n766_9_158t4
private theorem n766_9_159j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8507149217,45298483200,by decide,by decide⟩ : ℚ) (⟨259631,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_159v (by simp) n766_9_159t4
private theorem n766_8_79j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨7876583,41943040,by decide,by decide⟩ : ℚ) (⟨259631,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_158j4 n766_9_159j4
private theorem n766_7_39j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨132903593,707788800,by decide,by decide⟩ : ℚ) (⟨259631,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_78j4 n766_8_79j4
private theorem n766_6_19j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨615167,3276800,by decide,by decide⟩ : ℚ) (⟨259631,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_38j4 n766_7_39j4
private theorem n766_5_9j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2075327,11059200,by decide,by decide⟩ : ℚ) (⟨259631,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_18j4 n766_6_19j4
private theorem n766_4_4j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3,16,by decide,by decide⟩ : ℚ) (⟨259631,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_8j4 n766_5_9j4
private theorem n766_9_160j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨259631,1382400,by decide,by decide⟩ : ℚ) (⟨315112141,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_160v (by simp) n766_9_160t4
private theorem n766_9_161j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨315112141,1677721600,by decide,by decide⟩ : ℚ) (⟨1063558351,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_161v (by simp) n766_9_161t4
private theorem n766_8_80j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨259631,1382400,by decide,by decide⟩ : ℚ) (⟨1063558351,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_160j4 n766_9_161j4
private theorem n766_9_162j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1063558351,5662310400,by decide,by decide⟩ : ℚ) (⟨1701781121,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_162v (by simp) n766_9_162t4
private theorem n766_9_163j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1701781121,9059696640,by decide,by decide⟩ : ℚ) (⟨4924389,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_163v (by simp) n766_9_163t4
private theorem n766_8_81j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1063558351,5662310400,by decide,by decide⟩ : ℚ) (⟨4924389,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_162j4 n766_9_163j4
private theorem n766_7_40j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨259631,1382400,by decide,by decide⟩ : ℚ) (⟨4924389,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_80j4 n766_8_81j4
private theorem n766_9_164j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4924389,26214400,by decide,by decide⟩ : ℚ) (⟨8509782563,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_164v (by simp) n766_9_164t4
private theorem n766_9_165j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8509782563,45298483200,by decide,by decide⟩ : ℚ) (⟨1063777589,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_165v (by simp) n766_9_165t4
private theorem n766_8_82j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4924389,26214400,by decide,by decide⟩ : ℚ) (⟨1063777589,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_164j4 n766_9_165j4
private theorem n766_9_166j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1063777589,5662310400,by decide,by decide⟩ : ℚ) (⟨315209579,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_166v (by simp) n766_9_166t4
private theorem n766_9_167j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨315209579,1677721600,by decide,by decide⟩ : ℚ) (⟨3324647,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_167v (by simp) n766_9_167t4
private theorem n766_8_83j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1063777589,5662310400,by decide,by decide⟩ : ℚ) (⟨3324647,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_166j4 n766_9_167j4
private theorem n766_7_41j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4924389,26214400,by decide,by decide⟩ : ℚ) (⟨3324647,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_82j4 n766_8_83j4
private theorem n766_6_20j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨259631,1382400,by decide,by decide⟩ : ℚ) (⟨3324647,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_40j4 n766_7_41j4
private theorem n766_9_168j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3324647,17694720,by decide,by decide⟩ : ℚ) (⟨8511533767,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_168v (by simp) n766_9_168t4
private theorem n766_9_169j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8511533767,45298483200,by decide,by decide⟩ : ℚ) (⟨39407273,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_169v (by simp) n766_9_169t4
private theorem n766_8_84j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3324647,17694720,by decide,by decide⟩ : ℚ) (⟨39407273,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_168j4 n766_9_169j4
private theorem n766_9_170j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39407273,209715200,by decide,by decide⟩ : ℚ) (⟨8512407917,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_170v (by simp) n766_9_170t4
private theorem n766_9_171j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8512407917,45298483200,by decide,by decide⟩ : ℚ) (⟨133013197,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_171v (by simp) n766_9_171t4
private theorem n766_8_85j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39407273,209715200,by decide,by decide⟩ : ℚ) (⟨133013197,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_170j4 n766_9_171j4
private theorem n766_7_42j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3324647,17694720,by decide,by decide⟩ : ℚ) (⟨133013197,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_84j4 n766_8_85j4
private theorem n766_9_172j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133013197,707788800,by decide,by decide⟩ : ℚ) (⟨63061341,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_172v (by simp) n766_9_172t4
private theorem n766_9_173j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨63061341,335544320,by decide,by decide⟩ : ℚ) (⟨1064214649,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_173v (by simp) n766_9_173t4
private theorem n766_8_86j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133013197,707788800,by decide,by decide⟩ : ℚ) (⟨1064214649,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_172j4 n766_9_173j4
private theorem n766_9_174j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1064214649,5662310400,by decide,by decide⟩ : ℚ) (⟨8514153073,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_174v (by simp) n766_9_174t4
private theorem n766_9_175j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8514153073,45298483200,by decide,by decide⟩ : ℚ) (⟨76991,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_175v (by simp) n766_9_175t4
private theorem n766_8_87j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1064214649,5662310400,by decide,by decide⟩ : ℚ) (⟨76991,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_174j4 n766_9_175j4
private theorem n766_7_43j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133013197,707788800,by decide,by decide⟩ : ℚ) (⟨76991,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_86j4 n766_8_87j4
private theorem n766_6_21j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3324647,17694720,by decide,by decide⟩ : ℚ) (⟨76991,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_42j4 n766_7_43j4
private theorem n766_5_10j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨259631,1382400,by decide,by decide⟩ : ℚ) (⟨76991,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_20j4 n766_6_21j4
private theorem n766_9_176j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨76991,409600,by decide,by decide⟩ : ℚ) (⟨8515023983,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_176v (by simp) n766_9_176t4
private theorem n766_9_177j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8515023983,45298483200,by decide,by decide⟩ : ℚ) (⟨42577295,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_177v (by simp) n766_9_177t4
private theorem n766_8_88j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨76991,409600,by decide,by decide⟩ : ℚ) (⟨42577295,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_176j4 n766_9_177j4
private theorem n766_9_178j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨42577295,226492416,by decide,by decide⟩ : ℚ) (⟨315403471,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_178v (by simp) n766_9_178t4
private theorem n766_9_179j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨315403471,1677721600,by decide,by decide⟩ : ℚ) (⟨133067627,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_179v (by simp) n766_9_179t4
private theorem n766_8_89j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨42577295,226492416,by decide,by decide⟩ : ℚ) (⟨133067627,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_178j4 n766_9_179j4
private theorem n766_7_44j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨76991,409600,by decide,by decide⟩ : ℚ) (⟨133067627,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_88j4 n766_8_89j4
private theorem n766_9_180j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133067627,707788800,by decide,by decide⟩ : ℚ) (⟨8516762227,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_180v (by simp) n766_9_180t4
private theorem n766_9_181j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8516762227,45298483200,by decide,by decide⟩ : ℚ) (⟨39431463,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_181v (by simp) n766_9_181t4
private theorem n766_8_90j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133067627,707788800,by decide,by decide⟩ : ℚ) (⟨39431463,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_180j4 n766_9_181j4
private theorem n766_9_182j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39431463,209715200,by decide,by decide⟩ : ℚ) (⟨1703525893,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_182v (by simp) n766_9_182t4
private theorem n766_9_183j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1703525893,9059696640,by decide,by decide⟩ : ℚ) (⟨16636841,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_183v (by simp) n766_9_183t4
private theorem n766_8_91j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39431463,209715200,by decide,by decide⟩ : ℚ) (⟨16636841,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_182j4 n766_9_183j4
private theorem n766_7_45j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133067627,707788800,by decide,by decide⟩ : ℚ) (⟨16636841,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_90j4 n766_8_91j4
private theorem n766_6_22j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨76991,409600,by decide,by decide⟩ : ℚ) (⟨16636841,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_44j4 n766_7_45j4
private theorem n766_9_184j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16636841,88473600,by decide,by decide⟩ : ℚ) (⟨315499829,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_184v (by simp) n766_9_184t4
private theorem n766_9_185j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨315499829,1677721600,by decide,by decide⟩ : ℚ) (⟨1064865979,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_185v (by simp) n766_9_185t4
private theorem n766_8_92j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16636841,88473600,by decide,by decide⟩ : ℚ) (⟨1064865979,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_184j4 n766_9_185j4
private theorem n766_9_186j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1064865979,5662310400,by decide,by decide⟩ : ℚ) (⟨8519359933,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_186v (by simp) n766_9_186t4
private theorem n766_9_187j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8519359933,45298483200,by decide,by decide⟩ : ℚ) (⟨986087,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_187v (by simp) n766_9_187t4
private theorem n766_8_93j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1064865979,5662310400,by decide,by decide⟩ : ℚ) (⟨986087,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_186j4 n766_9_187j4
private theorem n766_7_46j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16636841,88473600,by decide,by decide⟩ : ℚ) (⟨986087,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_92j4 n766_8_93j4
private theorem n766_9_188j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨986087,5242880,by decide,by decide⟩ : ℚ) (⟨8520223067,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_188v (by simp) n766_9_188t4
private theorem n766_9_189j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8520223067,45298483200,by decide,by decide⟩ : ℚ) (⟨1065081761,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_189v (by simp) n766_9_189t4
private theorem n766_8_94j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨986087,5242880,by decide,by decide⟩ : ℚ) (⟨1065081761,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_188j4 n766_9_189j4
private theorem n766_9_190j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1065081761,5662310400,by decide,by decide⟩ : ℚ) (⟨315595731,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_190v (by simp) n766_9_190t4
private theorem n766_9_191j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨315595731,1677721600,by decide,by decide⟩ : ℚ) (⟨32507,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_191v (by simp) n766_9_191t4
private theorem n766_8_95j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1065081761,5662310400,by decide,by decide⟩ : ℚ) (⟨32507,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_190j4 n766_9_191j4
private theorem n766_7_47j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨986087,5242880,by decide,by decide⟩ : ℚ) (⟨32507,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_94j4 n766_8_95j4
private theorem n766_6_23j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16636841,88473600,by decide,by decide⟩ : ℚ) (⟨32507,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_46j4 n766_7_47j4
private theorem n766_5_11j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨76991,409600,by decide,by decide⟩ : ℚ) (⟨32507,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_22j4 n766_6_23j4
private theorem n766_4_5j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨259631,1382400,by decide,by decide⟩ : ℚ) (⟨32507,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_10j4 n766_5_11j4
private theorem n766_3_2j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3,16,by decide,by decide⟩ : ℚ) (⟨32507,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_4_4j4 n766_4_5j4
private theorem n766_9_192j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨32507,172800,by decide,by decide⟩ : ℚ) (⟨1704388979,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_192v (by simp) n766_9_192t4
private theorem n766_9_193j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1704388979,9059696640,by decide,by decide⟩ : ℚ) (⟨39455437,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_193v (by simp) n766_9_193t4
private theorem n766_8_96j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨32507,172800,by decide,by decide⟩ : ℚ) (⟨39455437,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_192j4 n766_9_193j4
private theorem n766_9_194j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39455437,209715200,by decide,by decide⟩ : ℚ) (⟨8522803493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_194v (by simp) n766_9_194t4
private theorem n766_9_195j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8522803493,45298483200,by decide,by decide⟩ : ℚ) (⟨133175503,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_195v (by simp) n766_9_195t4
private theorem n766_8_97j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39455437,209715200,by decide,by decide⟩ : ℚ) (⟨133175503,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_194j4 n766_9_195j4
private theorem n766_7_48j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨32507,172800,by decide,by decide⟩ : ℚ) (⟨133175503,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_96j4 n766_8_97j4
private theorem n766_9_196j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133175503,707788800,by decide,by decide⟩ : ℚ) (⟨315691129,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_196v (by simp) n766_9_196t4
private theorem n766_9_197j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨315691129,1677721600,by decide,by decide⟩ : ℚ) (⟨213102209,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_197v (by simp) n766_9_197t4
private theorem n766_8_98j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133175503,707788800,by decide,by decide⟩ : ℚ) (⟨213102209,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_196j4 n766_9_197j4
private theorem n766_9_198j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨213102209,1132462080,by decide,by decide⟩ : ℚ) (⟨8524515817,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_198v (by simp) n766_9_198t4
private theorem n766_9_199j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8524515817,45298483200,by decide,by decide⟩ : ℚ) (⟨616677,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_199v (by simp) n766_9_199t4
private theorem n766_8_99j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨213102209,1132462080,by decide,by decide⟩ : ℚ) (⟨616677,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_198j4 n766_9_199j4
private theorem n766_7_49j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133175503,707788800,by decide,by decide⟩ : ℚ) (⟨616677,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_98j4 n766_8_99j4
private theorem n766_6_24j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨32507,172800,by decide,by decide⟩ : ℚ) (⟨616677,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_48j4 n766_7_49j4
private theorem n766_9_200j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨616677,3276800,by decide,by decide⟩ : ℚ) (⟨8525369447,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_200v (by simp) n766_9_200t4
private theorem n766_9_201j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8525369447,45298483200,by decide,by decide⟩ : ℚ) (⟨1065724451,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_201v (by simp) n766_9_201t4
private theorem n766_8_100j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨616677,3276800,by decide,by decide⟩ : ℚ) (⟨1065724451,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_200j4 n766_9_201j4
private theorem n766_9_202j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1065724451,5662310400,by decide,by decide⟩ : ℚ) (⟨12631439,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_202v (by simp) n766_9_202t4
private theorem n766_9_203j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨12631439,67108864,by decide,by decide⟩ : ℚ) (⟨133228853,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_203v (by simp) n766_9_203t4
private theorem n766_8_101j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1065724451,5662310400,by decide,by decide⟩ : ℚ) (⟨133228853,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_202j4 n766_9_203j4
private theorem n766_7_50j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨616677,3276800,by decide,by decide⟩ : ℚ) (⟨133228853,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_100j4 n766_8_101j4
private theorem n766_9_204j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133228853,707788800,by decide,by decide⟩ : ℚ) (⟨8527071403,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_204v (by simp) n766_9_204t4
private theorem n766_9_205j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8527071403,45298483200,by decide,by decide⟩ : ℚ) (⟨39479147,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_205v (by simp) n766_9_205t4
private theorem n766_8_102j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133228853,707788800,by decide,by decide⟩ : ℚ) (⟨39479147,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_204j4 n766_9_205j4
private theorem n766_9_206j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39479147,209715200,by decide,by decide⟩ : ℚ) (⟨8527919633,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_206v (by simp) n766_9_206t4
private theorem n766_9_207j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8527919633,45298483200,by decide,by decide⟩ : ℚ) (⟨416423,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_207v (by simp) n766_9_207t4
private theorem n766_8_103j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39479147,209715200,by decide,by decide⟩ : ℚ) (⟨416423,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_206j4 n766_9_207j4
private theorem n766_7_51j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133228853,707788800,by decide,by decide⟩ : ℚ) (⟨416423,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_102j4 n766_8_103j4
private theorem n766_6_25j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨616677,3276800,by decide,by decide⟩ : ℚ) (⟨416423,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_50j4 n766_7_51j4
private theorem n766_5_12j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨32507,172800,by decide,by decide⟩ : ℚ) (⟨416423,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_24j4 n766_6_25j4
private theorem n766_9_208j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨416423,2211840,by decide,by decide⟩ : ℚ) (⟨315880221,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_208v (by simp) n766_9_208t4
private theorem n766_9_209j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨315880221,1677721600,by decide,by decide⟩ : ℚ) (⟨1066148551,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_209v (by simp) n766_9_209t4
private theorem n766_8_104j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨416423,2211840,by decide,by decide⟩ : ℚ) (⟨1066148551,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_208j4 n766_9_209j4
private theorem n766_9_210j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1066148551,5662310400,by decide,by decide⟩ : ℚ) (⟨8529610357,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_210v (by simp) n766_9_210t4
private theorem n766_9_211j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8529610357,45298483200,by decide,by decide⟩ : ℚ) (⟨4936361,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_211v (by simp) n766_9_211t4
private theorem n766_8_105j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1066148551,5662310400,by decide,by decide⟩ : ℚ) (⟨4936361,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_210j4 n766_9_211j4
private theorem n766_7_52j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨416423,2211840,by decide,by decide⟩ : ℚ) (⟨4936361,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_104j4 n766_8_105j4
private theorem n766_9_212j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4936361,26214400,by decide,by decide⟩ : ℚ) (⟨1706090551,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_212v (by simp) n766_9_212t4
private theorem n766_9_213j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1706090551,9059696640,by decide,by decide⟩ : ℚ) (⟨1066359149,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_213v (by simp) n766_9_213t4
private theorem n766_8_106j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4936361,26214400,by decide,by decide⟩ : ℚ) (⟨1066359149,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_212j4 n766_9_213j4
private theorem n766_9_214j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1066359149,5662310400,by decide,by decide⟩ : ℚ) (⟨315973819,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_214v (by simp) n766_9_214t4
private theorem n766_9_215j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨315973819,1677721600,by decide,by decide⟩ : ℚ) (⟨16663501,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_215v (by simp) n766_9_215t4
private theorem n766_8_107j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1066359149,5662310400,by decide,by decide⟩ : ℚ) (⟨16663501,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_214j4 n766_9_215j4
private theorem n766_7_53j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4936361,26214400,by decide,by decide⟩ : ℚ) (⟨16663501,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_106j4 n766_8_107j4
private theorem n766_6_26j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨416423,2211840,by decide,by decide⟩ : ℚ) (⟨16663501,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_52j4 n766_7_53j4
private theorem n766_9_216j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16663501,88473600,by decide,by decide⟩ : ℚ) (⟨8532131383,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_216v (by simp) n766_9_216t4
private theorem n766_9_217j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8532131383,45298483200,by decide,by decide⟩ : ℚ) (⟨7900509,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_217v (by simp) n766_9_217t4
private theorem n766_8_108j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16663501,88473600,by decide,by decide⟩ : ℚ) (⟨7900509,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_216j4 n766_9_217j4
private theorem n766_9_218j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨7900509,41943040,by decide,by decide⟩ : ℚ) (⟨8532967517,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_218v (by simp) n766_9_218t4
private theorem n766_9_219j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8532967517,45298483200,by decide,by decide⟩ : ℚ) (⟨133334137,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_219v (by simp) n766_9_219t4
private theorem n766_8_109j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨7900509,41943040,by decide,by decide⟩ : ℚ) (⟨133334137,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_218j4 n766_9_219j4
private theorem n766_7_54j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16663501,88473600,by decide,by decide⟩ : ℚ) (⟨133334137,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_108j4 n766_8_109j4
private theorem n766_9_220j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133334137,707788800,by decide,by decide⟩ : ℚ) (⟨316066721,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_220v (by simp) n766_9_220t4
private theorem n766_9_221j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨316066721,1677721600,by decide,by decide⟩ : ℚ) (⟨1066777201,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_221v (by simp) n766_9_221t4
private theorem n766_8_110j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133334137,707788800,by decide,by decide⟩ : ℚ) (⟨1066777201,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_220j4 n766_9_221j4
private theorem n766_9_222j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1066777201,5662310400,by decide,by decide⟩ : ℚ) (⟨1706926637,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_222v (by simp) n766_9_222t4
private theorem n766_9_223j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1706926637,9059696640,by decide,by decide⟩ : ℚ) (⟨9647,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_223v (by simp) n766_9_223t4
private theorem n766_8_111j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1066777201,5662310400,by decide,by decide⟩ : ℚ) (⟨9647,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_222j4 n766_9_223j4
private theorem n766_7_55j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133334137,707788800,by decide,by decide⟩ : ℚ) (⟨9647,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_110j4 n766_8_111j4
private theorem n766_6_27j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16663501,88473600,by decide,by decide⟩ : ℚ) (⟨9647,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_54j4 n766_7_55j4
private theorem n766_5_13j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨416423,2211840,by decide,by decide⟩ : ℚ) (⟨9647,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_26j4 n766_6_27j4
private theorem n766_4_6j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨32507,172800,by decide,by decide⟩ : ℚ) (⟨9647,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_12j4 n766_5_13j4
private theorem n766_9_224j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9647,51200,by decide,by decide⟩ : ℚ) (⟨8535462623,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_224v (by simp) n766_9_224t4
private theorem n766_9_225j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8535462623,45298483200,by decide,by decide⟩ : ℚ) (⟨1066984559,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_225v (by simp) n766_9_225t4
private theorem n766_8_112j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9647,51200,by decide,by decide⟩ : ℚ) (⟨1066984559,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_224j4 n766_9_225j4
private theorem n766_9_226j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1066984559,5662310400,by decide,by decide⟩ : ℚ) (⟨316158879,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_226v (by simp) n766_9_226t4
private theorem n766_9_227j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨316158879,1677721600,by decide,by decide⟩ : ℚ) (⟨5335439,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_227v (by simp) n766_9_227t4
private theorem n766_8_113j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1066984559,5662310400,by decide,by decide⟩ : ℚ) (⟨5335439,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_226j4 n766_9_227j4
private theorem n766_7_56j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9647,51200,by decide,by decide⟩ : ℚ) (⟨5335439,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_112j4 n766_8_113j4
private theorem n766_9_228j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨5335439,28311552,by decide,by decide⟩ : ℚ) (⟨8537114467,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_228v (by simp) n766_9_228t4
private theorem n766_9_229j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8537114467,45298483200,by decide,by decide⟩ : ℚ) (⟨39525583,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_229v (by simp) n766_9_229t4
private theorem n766_8_114j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨5335439,28311552,by decide,by decide⟩ : ℚ) (⟨39525583,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_228j4 n766_9_229j4
private theorem n766_9_230j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39525583,209715200,by decide,by decide⟩ : ℚ) (⟨8537936777,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_230v (by simp) n766_9_230t4
private theorem n766_9_231j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8537936777,45298483200,by decide,by decide⟩ : ℚ) (⟨16676459,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_231v (by simp) n766_9_231t4
private theorem n766_8_115j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39525583,209715200,by decide,by decide⟩ : ℚ) (⟨16676459,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_230j4 n766_9_231j4
private theorem n766_7_57j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨5335439,28311552,by decide,by decide⟩ : ℚ) (⟨16676459,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_114j4 n766_8_115j4
private theorem n766_6_28j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9647,51200,by decide,by decide⟩ : ℚ) (⟨16676459,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_56j4 n766_7_57j4
private theorem n766_9_232j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16676459,88473600,by decide,by decide⟩ : ℚ) (⟨63250049,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_232v (by simp) n766_9_232t4
private theorem n766_9_233j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨63250049,335544320,by decide,by decide⟩ : ℚ) (⟨1067395699,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_233v (by simp) n766_9_233t4
private theorem n766_8_116j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16676459,88473600,by decide,by decide⟩ : ℚ) (⟨1067395699,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_232j4 n766_9_233j4
private theorem n766_9_234j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1067395699,5662310400,by decide,by decide⟩ : ℚ) (⟨8539573933,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_234v (by simp) n766_9_234t4
private theorem n766_9_235j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8539573933,45298483200,by decide,by decide⟩ : ℚ) (⟨4942119,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_235v (by simp) n766_9_235t4
private theorem n766_8_117j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1067395699,5662310400,by decide,by decide⟩ : ℚ) (⟨4942119,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_234j4 n766_9_235j4
private theorem n766_7_58j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16676459,88473600,by decide,by decide⟩ : ℚ) (⟨4942119,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_116j4 n766_8_117j4
private theorem n766_9_236j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4942119,26214400,by decide,by decide⟩ : ℚ) (⟨8540388683,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_236v (by simp) n766_9_236t4
private theorem n766_9_237j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8540388683,45298483200,by decide,by decide⟩ : ℚ) (⟨213519877,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_237v (by simp) n766_9_237t4
private theorem n766_8_118j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4942119,26214400,by decide,by decide⟩ : ℚ) (⟨213519877,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_236j4 n766_9_237j4
private theorem n766_9_238j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨213519877,1132462080,by decide,by decide⟩ : ℚ) (⟨316340771,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_238v (by simp) n766_9_238t4
private theorem n766_9_239j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨316340771,1677721600,by decide,by decide⟩ : ℚ) (⟨2085353,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_239v (by simp) n766_9_239t4
private theorem n766_8_119j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨213519877,1132462080,by decide,by decide⟩ : ℚ) (⟨2085353,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_238j4 n766_9_239j4
private theorem n766_7_59j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4942119,26214400,by decide,by decide⟩ : ℚ) (⟨2085353,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_118j4 n766_8_119j4
private theorem n766_6_29j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16676459,88473600,by decide,by decide⟩ : ℚ) (⟨2085353,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_58j4 n766_7_59j4
private theorem n766_5_14j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9647,51200,by decide,by decide⟩ : ℚ) (⟨2085353,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_28j4 n766_6_29j4
private theorem n766_9_240j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2085353,11059200,by decide,by decide⟩ : ℚ) (⟨8542010287,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_240v (by simp) n766_9_240t4
private theorem n766_9_241j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8542010287,45298483200,by decide,by decide⟩ : ℚ) (⟨39548213,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_241v (by simp) n766_9_241t4
private theorem n766_8_120j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2085353,11059200,by decide,by decide⟩ : ℚ) (⟨39548213,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_240j4 n766_9_241j4
private theorem n766_9_242j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39548213,209715200,by decide,by decide⟩ : ℚ) (⟨1708563409,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_242v (by simp) n766_9_242t4
private theorem n766_9_243j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1708563409,9059696640,by decide,by decide⟩ : ℚ) (⟨133487803,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_243v (by simp) n766_9_243t4
private theorem n766_8_121j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39548213,209715200,by decide,by decide⟩ : ℚ) (⟨133487803,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_242j4 n766_9_243j4
private theorem n766_7_60j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2085353,11059200,by decide,by decide⟩ : ℚ) (⟨133487803,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_120j4 n766_8_121j4
private theorem n766_9_244j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133487803,707788800,by decide,by decide⟩ : ℚ) (⟨316430409,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_244v (by simp) n766_9_244t4
private theorem n766_9_245j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨316430409,1677721600,by decide,by decide⟩ : ℚ) (⟨1068002749,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_245v (by simp) n766_9_245t4
private theorem n766_8_122j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133487803,707788800,by decide,by decide⟩ : ℚ) (⟨1068002749,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_244j4 n766_9_245j4
private theorem n766_9_246j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1068002749,5662310400,by decide,by decide⟩ : ℚ) (⟨8544422233,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_246v (by simp) n766_9_246t4
private theorem n766_9_247j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8544422233,45298483200,by decide,by decide⟩ : ℚ) (⟨123623,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_247v (by simp) n766_9_247t4
private theorem n766_8_123j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1068002749,5662310400,by decide,by decide⟩ : ℚ) (⟨123623,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_246j4 n766_9_247j4
private theorem n766_7_61j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133487803,707788800,by decide,by decide⟩ : ℚ) (⟨123623,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_122j4 n766_8_123j4
private theorem n766_6_30j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2085353,11059200,by decide,by decide⟩ : ℚ) (⟨123623,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_60j4 n766_7_61j4
private theorem n766_9_248j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨123623,655360,by decide,by decide⟩ : ℚ) (⟨8545220567,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_248v (by simp) n766_9_248t4
private theorem n766_9_249j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8545220567,45298483200,by decide,by decide⟩ : ℚ) (⟨1068202331,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_249v (by simp) n766_9_249t4
private theorem n766_8_124j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨123623,655360,by decide,by decide⟩ : ℚ) (⟨1068202331,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_248j4 n766_9_249j4
private theorem n766_9_250j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1068202331,5662310400,by decide,by decide⟩ : ℚ) (⟨316519111,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_250v (by simp) n766_9_250t4
private theorem n766_9_251j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨316519111,1677721600,by decide,by decide⟩ : ℚ) (⟨133537697,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_251v (by simp) n766_9_251t4
private theorem n766_8_125j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1068202331,5662310400,by decide,by decide⟩ : ℚ) (⟨133537697,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_250j4 n766_9_251j4
private theorem n766_7_62j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨123623,655360,by decide,by decide⟩ : ℚ) (⟨133537697,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_124j4 n766_8_125j4
private theorem n766_9_252j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133537697,707788800,by decide,by decide⟩ : ℚ) (⟨341872339,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_252v (by simp) n766_9_252t4
private theorem n766_9_253j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨341872339,1811939328,by decide,by decide⟩ : ℚ) (⟨39570387,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_253v (by simp) n766_9_253t4
private theorem n766_8_126j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133537697,707788800,by decide,by decide⟩ : ℚ) (⟨39570387,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_252j4 n766_9_253j4
private theorem n766_9_254j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39570387,209715200,by decide,by decide⟩ : ℚ) (⟨8547597953,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_254v (by simp) n766_9_254t4
private theorem n766_9_255j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8547597953,45298483200,by decide,by decide⟩ : ℚ) (⟨1019,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_255v (by simp) n766_9_255t4
private theorem n766_8_127j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39570387,209715200,by decide,by decide⟩ : ℚ) (⟨1019,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_254j4 n766_9_255j4
private theorem n766_7_63j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133537697,707788800,by decide,by decide⟩ : ℚ) (⟨1019,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_126j4 n766_8_127j4
private theorem n766_6_31j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨123623,655360,by decide,by decide⟩ : ℚ) (⟨1019,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_62j4 n766_7_63j4
private theorem n766_5_15j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2085353,11059200,by decide,by decide⟩ : ℚ) (⟨1019,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_30j4 n766_6_31j4
private theorem n766_4_7j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9647,51200,by decide,by decide⟩ : ℚ) (⟨1019,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_14j4 n766_5_15j4
private theorem n766_3_3j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨32507,172800,by decide,by decide⟩ : ℚ) (⟨1019,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_4_6j4 n766_4_7j4
private theorem n766_2_1j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3,16,by decide,by decide⟩ : ℚ) (⟨1019,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_3_2j4 n766_3_3j4
private theorem n766_1_0j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨1019,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_2_0j4 n766_2_1j4
private theorem n766_1_0j6 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨1019,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n766_2_0j6 n766_2_1j6
private theorem n766_2_2j5 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1019,5400,by decide,by decide⟩ : ℚ) (⟨128,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_2_2v (by simp) n766_2_2t5
private theorem n766_2_2j6 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1019,5400,by decide,by decide⟩ : ℚ) (⟨128,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes37) n766_2_2v (fun _ => activeSpan37) n766_2_2t6
private theorem n766_9_256j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1019,5400,by decide,by decide⟩ : ℚ) (⟨316606829,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_256v (by simp) n766_9_256t4
private theorem n766_9_257j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨316606829,1677721600,by decide,by decide⟩ : ℚ) (⟨213719411,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_257v (by simp) n766_9_257t4
private theorem n766_8_128j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1019,5400,by decide,by decide⟩ : ℚ) (⟨213719411,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_256j4 n766_9_257j4
private theorem n766_9_258j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨213719411,1132462080,by decide,by decide⟩ : ℚ) (⟨8549167717,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_258v (by simp) n766_9_258t4
private theorem n766_9_259j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8549167717,45298483200,by decide,by decide⟩ : ℚ) (⟨4947661,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_259v (by simp) n766_9_259t4
private theorem n766_8_129j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨213719411,1132462080,by decide,by decide⟩ : ℚ) (⟨4947661,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_258j4 n766_9_259j4
private theorem n766_7_64j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1019,5400,by decide,by decide⟩ : ℚ) (⟨4947661,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_128j4 n766_8_129j4
private theorem n766_9_260j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4947661,26214400,by decide,by decide⟩ : ℚ) (⟨8549947907,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_260v (by simp) n766_9_260t4
private theorem n766_9_261j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8549947907,45298483200,by decide,by decide⟩ : ℚ) (⟨1068792101,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_261v (by simp) n766_9_261t4
private theorem n766_8_130j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4947661,26214400,by decide,by decide⟩ : ℚ) (⟨1068792101,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_260j4 n766_9_261j4
private theorem n766_9_262j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1068792101,5662310400,by decide,by decide⟩ : ℚ) (⟨63338703,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_262v (by simp) n766_9_262t4
private theorem n766_9_263j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨63338703,335544320,by decide,by decide⟩ : ℚ) (⟨16701391,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_263v (by simp) n766_9_263t4
private theorem n766_8_131j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1068792101,5662310400,by decide,by decide⟩ : ℚ) (⟨16701391,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_262j4 n766_9_263j4
private theorem n766_7_65j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4947661,26214400,by decide,by decide⟩ : ℚ) (⟨16701391,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_130j4 n766_8_131j4
private theorem n766_6_32j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1019,5400,by decide,by decide⟩ : ℚ) (⟨16701391,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_64j4 n766_7_65j4
private theorem n766_9_264j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16701391,88473600,by decide,by decide⟩ : ℚ) (⟨8551498663,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_264v (by simp) n766_9_264t4
private theorem n766_9_265j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8551498663,45298483200,by decide,by decide⟩ : ℚ) (⟨39592057,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_265v (by simp) n766_9_265t4
private theorem n766_8_132j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16701391,88473600,by decide,by decide⟩ : ℚ) (⟨39592057,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_264j4 n766_9_265j4
private theorem n766_9_266j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39592057,209715200,by decide,by decide⟩ : ℚ) (⟨8552269133,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_266v (by simp) n766_9_266t4
private theorem n766_9_267j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8552269133,45298483200,by decide,by decide⟩ : ℚ) (⟨26727041,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_267v (by simp) n766_9_267t4
private theorem n766_8_133j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39592057,209715200,by decide,by decide⟩ : ℚ) (⟨26727041,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_266j4 n766_9_267j4
private theorem n766_7_66j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16701391,88473600,by decide,by decide⟩ : ℚ) (⟨26727041,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_132j4 n766_8_133j4
private theorem n766_9_268j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26727041,141557760,by decide,by decide⟩ : ℚ) (⟨316779121,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_268v (by simp) n766_9_268t4
private theorem n766_9_269j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨316779121,1677721600,by decide,by decide⟩ : ℚ) (⟨1069177321,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_269v (by simp) n766_9_269t4
private theorem n766_8_134j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26727041,141557760,by decide,by decide⟩ : ℚ) (⟨1069177321,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_268j4 n766_9_269j4
private theorem n766_9_270j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1069177321,5662310400,by decide,by decide⟩ : ℚ) (⟨8553800017,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_270v (by simp) n766_9_270t4
private theorem n766_9_271j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8553800017,45298483200,by decide,by decide⟩ : ℚ) (⟨77349,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_271v (by simp) n766_9_271t4
private theorem n766_8_135j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1069177321,5662310400,by decide,by decide⟩ : ℚ) (⟨77349,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_270j4 n766_9_271j4
private theorem n766_7_67j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26727041,141557760,by decide,by decide⟩ : ℚ) (⟨77349,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_134j4 n766_8_135j4
private theorem n766_6_33j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16701391,88473600,by decide,by decide⟩ : ℚ) (⟨77349,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_66j4 n766_7_67j4
private theorem n766_5_16j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1019,5400,by decide,by decide⟩ : ℚ) (⟨77349,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_32j4 n766_6_33j4
private theorem n766_9_272j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨77349,409600,by decide,by decide⟩ : ℚ) (⟨1710912067,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_272v (by simp) n766_9_272t4
private theorem n766_9_273j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1710912067,9059696640,by decide,by decide⟩ : ℚ) (⟨1069367399,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_273v (by simp) n766_9_273t4
private theorem n766_8_136j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨77349,409600,by decide,by decide⟩ : ℚ) (⟨1069367399,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_272j4 n766_9_273j4
private theorem n766_9_274j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1069367399,5662310400,by decide,by decide⟩ : ℚ) (⟨316863599,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_274v (by simp) n766_9_274t4
private theorem n766_9_275j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨316863599,1677721600,by decide,by decide⟩ : ℚ) (⟨133682723,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_275v (by simp) n766_9_275t4
private theorem n766_8_137j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1069367399,5662310400,by decide,by decide⟩ : ℚ) (⟨133682723,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_274j4 n766_9_275j4
private theorem n766_7_68j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨77349,409600,by decide,by decide⟩ : ℚ) (⟨133682723,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_136j4 n766_8_137j4
private theorem n766_9_276j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133682723,707788800,by decide,by decide⟩ : ℚ) (⟨8556070483,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_276v (by simp) n766_9_276t4
private theorem n766_9_277j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8556070483,45298483200,by decide,by decide⟩ : ℚ) (⟨1584527,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_277v (by simp) n766_9_277t4
private theorem n766_8_138j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133682723,707788800,by decide,by decide⟩ : ℚ) (⟨1584527,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_276j4 n766_9_277j4
private theorem n766_9_278j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1584527,8388608,by decide,by decide⟩ : ℚ) (⟨8556820217,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_278v (by simp) n766_9_278t4
private theorem n766_9_279j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8556820217,45298483200,by decide,by decide⟩ : ℚ) (⟨16713269,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_279v (by simp) n766_9_279t4
private theorem n766_8_139j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1584527,8388608,by decide,by decide⟩ : ℚ) (⟨16713269,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_278j4 n766_9_279j4
private theorem n766_7_69j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133682723,707788800,by decide,by decide⟩ : ℚ) (⟨16713269,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_138j4 n766_8_139j4
private theorem n766_6_34j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨77349,409600,by decide,by decide⟩ : ℚ) (⟨16713269,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_68j4 n766_7_69j4
private theorem n766_9_280j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16713269,88473600,by decide,by decide⟩ : ℚ) (⟨316946901,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_280v (by simp) n766_9_280t4
private theorem n766_9_281j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨316946901,1677721600,by decide,by decide⟩ : ℚ) (⟨1069742251,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_281v (by simp) n766_9_281t4
private theorem n766_8_140j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16713269,88473600,by decide,by decide⟩ : ℚ) (⟨1069742251,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_280j4 n766_9_281j4
private theorem n766_9_282j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1069742251,5662310400,by decide,by decide⟩ : ℚ) (⟨1711661753,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_282v (by simp) n766_9_282t4
private theorem n766_9_283j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1711661753,9059696640,by decide,by decide⟩ : ℚ) (⟨4952939,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_283v (by simp) n766_9_283t4
private theorem n766_8_141j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1069742251,5662310400,by decide,by decide⟩ : ℚ) (⟨4952939,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_282j4 n766_9_283j4
private theorem n766_7_70j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16713269,88473600,by decide,by decide⟩ : ℚ) (⟨4952939,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_140j4 n766_8_141j4
private theorem n766_9_284j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4952939,26214400,by decide,by decide⟩ : ℚ) (⟨8559047483,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_284v (by simp) n766_9_284t4
private theorem n766_9_285j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8559047483,45298483200,by decide,by decide⟩ : ℚ) (⟨1069926929,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_285v (by simp) n766_9_285t4
private theorem n766_8_142j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4952939,26214400,by decide,by decide⟩ : ℚ) (⟨1069926929,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_284j4 n766_9_285j4
private theorem n766_9_286j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1069926929,5662310400,by decide,by decide⟩ : ℚ) (⟨317028979,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_286v (by simp) n766_9_286t4
private theorem n766_9_287j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨317028979,1677721600,by decide,by decide⟩ : ℚ) (⟨52247,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_287v (by simp) n766_9_287t4
private theorem n766_8_143j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1069926929,5662310400,by decide,by decide⟩ : ℚ) (⟨52247,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_286j4 n766_9_287j4
private theorem n766_7_71j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4952939,26214400,by decide,by decide⟩ : ℚ) (⟨52247,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_142j4 n766_8_143j4
private theorem n766_6_35j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16713269,88473600,by decide,by decide⟩ : ℚ) (⟨52247,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_70j4 n766_7_71j4
private theorem n766_5_17j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨77349,409600,by decide,by decide⟩ : ℚ) (⟨52247,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_34j4 n766_6_35j4
private theorem n766_4_8j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1019,5400,by decide,by decide⟩ : ℚ) (⟨52247,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_16j4 n766_5_17j4
private theorem n766_9_288j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨52247,276480,by decide,by decide⟩ : ℚ) (⟨8560513567,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_288v (by simp) n766_9_288t4
private theorem n766_9_289j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8560513567,45298483200,by decide,by decide⟩ : ℚ) (⟨39633693,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_289v (by simp) n766_9_289t4
private theorem n766_8_144j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨52247,276480,by decide,by decide⟩ : ℚ) (⟨39633693,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_288j4 n766_9_289j4
private theorem n766_9_290j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39633693,209715200,by decide,by decide⟩ : ℚ) (⟨8561240837,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_290v (by simp) n766_9_290t4
private theorem n766_9_291j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8561240837,45298483200,by decide,by decide⟩ : ℚ) (⟨133775047,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_291v (by simp) n766_9_291t4
private theorem n766_8_145j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39633693,209715200,by decide,by decide⟩ : ℚ) (⟨133775047,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_290j4 n766_9_291j4
private theorem n766_7_72j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨52247,276480,by decide,by decide⟩ : ℚ) (⟨133775047,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_144j4 n766_8_145j4
private theorem n766_9_292j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133775047,707788800,by decide,by decide⟩ : ℚ) (⟨63421957,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_292v (by simp) n766_9_292t4
private theorem n766_9_293j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨63421957,335544320,by decide,by decide⟩ : ℚ) (⟨1070290549,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_293v (by simp) n766_9_293t4
private theorem n766_8_146j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133775047,707788800,by decide,by decide⟩ : ℚ) (⟨1070290549,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_292j4 n766_9_293j4
private theorem n766_9_294j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1070290549,5662310400,by decide,by decide⟩ : ℚ) (⟨8562683593,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_294v (by simp) n766_9_294t4
private theorem n766_9_295j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8562683593,45298483200,by decide,by decide⟩ : ℚ) (⟨619433,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_295v (by simp) n766_9_295t4
private theorem n766_8_147j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1070290549,5662310400,by decide,by decide⟩ : ℚ) (⟨619433,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_294j4 n766_9_295j4
private theorem n766_7_73j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133775047,707788800,by decide,by decide⟩ : ℚ) (⟨619433,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_146j4 n766_8_147j4
private theorem n766_6_36j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨52247,276480,by decide,by decide⟩ : ℚ) (⟨619433,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_72j4 n766_7_73j4
private theorem n766_9_296j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨619433,3276800,by decide,by decide⟩ : ℚ) (⟨8563398983,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_296v (by simp) n766_9_296t4
private theorem n766_9_297j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8563398983,45298483200,by decide,by decide⟩ : ℚ) (⟨214093879,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_297v (by simp) n766_9_297t4
private theorem n766_8_148j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨619433,3276800,by decide,by decide⟩ : ℚ) (⟨214093879,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_296j4 n766_9_297j4
private theorem n766_9_298j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨214093879,1132462080,by decide,by decide⟩ : ℚ) (⟨317189271,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_298v (by simp) n766_9_298t4
private theorem n766_9_299j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨317189271,1677721600,by decide,by decide⟩ : ℚ) (⟨133819757,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_299v (by simp) n766_9_299t4
private theorem n766_8_149j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨214093879,1132462080,by decide,by decide⟩ : ℚ) (⟨133819757,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_298j4 n766_9_299j4
private theorem n766_7_74j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨619433,3276800,by decide,by decide⟩ : ℚ) (⟨133819757,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_148j4 n766_8_149j4
private theorem n766_9_300j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133819757,707788800,by decide,by decide⟩ : ℚ) (⟨8564817547,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_300v (by simp) n766_9_300t4
private theorem n766_9_301j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8564817547,45298483200,by decide,by decide⟩ : ℚ) (⟨39653563,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_301v (by simp) n766_9_301t4
private theorem n766_8_150j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133819757,707788800,by decide,by decide⟩ : ℚ) (⟨39653563,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_300j4 n766_9_301j4
private theorem n766_9_302j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39653563,209715200,by decide,by decide⟩ : ℚ) (⟨342620825,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_302v (by simp) n766_9_302t4
private theorem n766_9_303j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨342620825,1811939328,by decide,by decide⟩ : ℚ) (⟨2091277,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_303v (by simp) n766_9_303t4
private theorem n766_8_151j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39653563,209715200,by decide,by decide⟩ : ℚ) (⟨2091277,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_302j4 n766_9_303j4
private theorem n766_7_75j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133819757,707788800,by decide,by decide⟩ : ℚ) (⟨2091277,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_150j4 n766_8_151j4
private theorem n766_6_37j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨619433,3276800,by decide,by decide⟩ : ℚ) (⟨2091277,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_74j4 n766_7_75j4
private theorem n766_5_18j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨52247,276480,by decide,by decide⟩ : ℚ) (⟨2091277,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_36j4 n766_6_37j4
private theorem n766_9_304j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2091277,11059200,by decide,by decide⟩ : ℚ) (⟨317267389,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_304v (by simp) n766_9_304t4
private theorem n766_9_305j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨317267389,1677721600,by decide,by decide⟩ : ℚ) (⟨1070820919,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_305v (by simp) n766_9_305t4
private theorem n766_8_152j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2091277,11059200,by decide,by decide⟩ : ℚ) (⟨1070820919,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_304j4 n766_9_305j4
private theorem n766_9_306j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1070820919,5662310400,by decide,by decide⟩ : ℚ) (⟨8566914133,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_306v (by simp) n766_9_306t4
private theorem n766_9_307j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8566914133,45298483200,by decide,by decide⟩ : ℚ) (⟨991581,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_307v (by simp) n766_9_307t4
private theorem n766_8_153j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1070820919,5662310400,by decide,by decide⟩ : ℚ) (⟨991581,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_306j4 n766_9_307j4
private theorem n766_7_76j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2091277,11059200,by decide,by decide⟩ : ℚ) (⟨991581,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_152j4 n766_8_153j4
private theorem n766_9_308j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨991581,5242880,by decide,by decide⟩ : ℚ) (⟨8567604467,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_308v (by simp) n766_9_308t4
private theorem n766_9_309j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8567604467,45298483200,by decide,by decide⟩ : ℚ) (⟨1070993501,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_309v (by simp) n766_9_309t4
private theorem n766_8_154j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨991581,5242880,by decide,by decide⟩ : ℚ) (⟨1070993501,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_308j4 n766_9_309j4
private theorem n766_9_310j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1070993501,5662310400,by decide,by decide⟩ : ℚ) (⟨317344091,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_310v (by simp) n766_9_310t4
private theorem n766_9_311j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨317344091,1677721600,by decide,by decide⟩ : ℚ) (⟨16735609,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_311v (by simp) n766_9_311t4
private theorem n766_8_155j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1070993501,5662310400,by decide,by decide⟩ : ℚ) (⟨16735609,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_310j4 n766_9_311j4
private theorem n766_7_77j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨991581,5242880,by decide,by decide⟩ : ℚ) (⟨16735609,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_154j4 n766_8_155j4
private theorem n766_6_38j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2091277,11059200,by decide,by decide⟩ : ℚ) (⟨16735609,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_76j4 n766_7_77j4
private theorem n766_9_312j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16735609,88473600,by decide,by decide⟩ : ℚ) (⟨1713794411,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_312v (by simp) n766_9_312t4
private theorem n766_9_313j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1713794411,9059696640,by decide,by decide⟩ : ℚ) (⟨39672737,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_313v (by simp) n766_9_313t4
private theorem n766_8_156j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16735609,88473600,by decide,by decide⟩ : ℚ) (⟨39672737,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_312j4 n766_9_313j4
private theorem n766_9_314j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39672737,209715200,by decide,by decide⟩ : ℚ) (⟨8569649213,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_314v (by simp) n766_9_314t4
private theorem n766_9_315j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8569649213,45298483200,by decide,by decide⟩ : ℚ) (⟨133906033,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_315v (by simp) n766_9_315t4
private theorem n766_8_157j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39672737,209715200,by decide,by decide⟩ : ℚ) (⟨133906033,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_314j4 n766_9_315j4
private theorem n766_7_78j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16735609,88473600,by decide,by decide⟩ : ℚ) (⟨133906033,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_156j4 n766_8_157j4
private theorem n766_9_316j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133906033,707788800,by decide,by decide⟩ : ℚ) (⟨317419329,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_316v (by simp) n766_9_316t4
private theorem n766_9_317j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨317419329,1677721600,by decide,by decide⟩ : ℚ) (⟨214266413,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_317v (by simp) n766_9_317t4
private theorem n766_8_158j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133906033,707788800,by decide,by decide⟩ : ℚ) (⟨214266413,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_316j4 n766_9_317j4
private theorem n766_9_318j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨214266413,1132462080,by decide,by decide⟩ : ℚ) (⟨8570990017,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_318v (by simp) n766_9_318t4
private theorem n766_9_319j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8570990017,45298483200,by decide,by decide⟩ : ℚ) (⟨1211,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_319v (by simp) n766_9_319t4
private theorem n766_8_159j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨214266413,1132462080,by decide,by decide⟩ : ℚ) (⟨1211,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_318j4 n766_9_319j4
private theorem n766_7_79j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133906033,707788800,by decide,by decide⟩ : ℚ) (⟨1211,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_158j4 n766_8_159j4
private theorem n766_6_39j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16735609,88473600,by decide,by decide⟩ : ℚ) (⟨1211,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_78j4 n766_7_79j4
private theorem n766_5_19j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2091277,11059200,by decide,by decide⟩ : ℚ) (⟨1211,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_38j4 n766_6_39j4
private theorem n766_4_9j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨52247,276480,by decide,by decide⟩ : ℚ) (⟨1211,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_18j4 n766_5_19j4
private theorem n766_3_4j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1019,5400,by decide,by decide⟩ : ℚ) (⟨1211,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_4_8j4 n766_4_9j4
private theorem n766_9_320j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1211,6400,by decide,by decide⟩ : ℚ) (⟨8571653567,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_320v (by simp) n766_9_320t4
private theorem n766_9_321j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8571653567,45298483200,by decide,by decide⟩ : ℚ) (⟨1071497951,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_321v (by simp) n766_9_321t4
private theorem n766_8_160j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1211,6400,by decide,by decide⟩ : ℚ) (⟨1071497951,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_320j4 n766_9_321j4
private theorem n766_9_322j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1071497951,5662310400,by decide,by decide⟩ : ℚ) (⟨63498611,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_322v (by simp) n766_9_322t4
private theorem n766_9_323j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨63498611,335544320,by decide,by decide⟩ : ℚ) (⟨133947503,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_323v (by simp) n766_9_323t4
private theorem n766_8_161j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1071497951,5662310400,by decide,by decide⟩ : ℚ) (⟨133947503,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_322j4 n766_9_323j4
private theorem n766_7_80j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1211,6400,by decide,by decide⟩ : ℚ) (⟨133947503,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_160j4 n766_8_161j4
private theorem n766_9_324j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133947503,707788800,by decide,by decide⟩ : ℚ) (⟨8572966723,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_324v (by simp) n766_9_324t4
private theorem n766_9_325j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8572966723,45298483200,by decide,by decide⟩ : ℚ) (⟨39691167,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_325v (by simp) n766_9_325t4
private theorem n766_8_162j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133947503,707788800,by decide,by decide⟩ : ℚ) (⟨39691167,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_324j4 n766_9_325j4
private theorem n766_9_326j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39691167,209715200,by decide,by decide⟩ : ℚ) (⟨8573616233,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_326v (by simp) n766_9_326t4
private theorem n766_9_327j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8573616233,45298483200,by decide,by decide⟩ : ℚ) (⟨669839,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_327v (by simp) n766_9_327t4
private theorem n766_8_163j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39691167,209715200,by decide,by decide⟩ : ℚ) (⟨669839,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_326j4 n766_9_327j4
private theorem n766_7_81j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨133947503,707788800,by decide,by decide⟩ : ℚ) (⟨669839,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_162j4 n766_8_163j4
private theorem n766_6_40j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1211,6400,by decide,by decide⟩ : ℚ) (⟨669839,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_80j4 n766_7_81j4
private theorem n766_9_328j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨669839,3538944,by decide,by decide⟩ : ℚ) (⟨317565221,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_328v (by simp) n766_9_328t4
private theorem n766_9_329j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨317565221,1677721600,by decide,by decide⟩ : ℚ) (⟨1071822691,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_329v (by simp) n766_9_329t4
private theorem n766_8_164j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨669839,3538944,by decide,by decide⟩ : ℚ) (⟨1071822691,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_328j4 n766_9_329j4
private theorem n766_9_330j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1071822691,5662310400,by decide,by decide⟩ : ℚ) (⟨8574900877,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_330v (by simp) n766_9_330t4
private theorem n766_9_331j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8574900877,45298483200,by decide,by decide⟩ : ℚ) (⟨4962511,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_331v (by simp) n766_9_331t4
private theorem n766_8_165j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1071822691,5662310400,by decide,by decide⟩ : ℚ) (⟨4962511,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_330j4 n766_9_331j4
private theorem n766_7_82j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨669839,3538944,by decide,by decide⟩ : ℚ) (⟨4962511,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_164j4 n766_8_165j4
private theorem n766_9_332j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4962511,26214400,by decide,by decide⟩ : ℚ) (⟨1715107183,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_332v (by simp) n766_9_332t4
private theorem n766_9_333j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1715107183,9059696640,by decide,by decide⟩ : ℚ) (⟨1071981449,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_333v (by simp) n766_9_333t4
private theorem n766_8_166j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4962511,26214400,by decide,by decide⟩ : ℚ) (⟨1071981449,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_332j4 n766_9_333j4
private theorem n766_9_334j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1071981449,5662310400,by decide,by decide⟩ : ℚ) (⟨317635779,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_334v (by simp) n766_9_334t4
private theorem n766_9_335j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨317635779,1677721600,by decide,by decide⟩ : ℚ) (⟨2093867,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_335v (by simp) n766_9_335t4
private theorem n766_8_167j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1071981449,5662310400,by decide,by decide⟩ : ℚ) (⟨2093867,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_334j4 n766_9_335j4
private theorem n766_7_83j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4962511,26214400,by decide,by decide⟩ : ℚ) (⟨2093867,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_166j4 n766_8_167j4
private theorem n766_6_41j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨669839,3538944,by decide,by decide⟩ : ℚ) (⟨2093867,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_82j4 n766_7_83j4
private theorem n766_5_20j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1211,6400,by decide,by decide⟩ : ℚ) (⟨2093867,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_40j4 n766_6_41j4
private theorem n766_9_336j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2093867,11059200,by decide,by decide⟩ : ℚ) (⟨8576791183,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_336v (by simp) n766_9_336t4
private theorem n766_9_337j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8576791183,45298483200,by decide,by decide⟩ : ℚ) (⟨7941761,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_337v (by simp) n766_9_337t4
private theorem n766_8_168j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2093867,11059200,by decide,by decide⟩ : ℚ) (⟨7941761,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_336j4 n766_9_337j4
private theorem n766_9_338j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨7941761,41943040,by decide,by decide⟩ : ℚ) (⟨8577411317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_338v (by simp) n766_9_338t4
private theorem n766_9_339j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8577411317,45298483200,by decide,by decide⟩ : ℚ) (⟨134026867,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_339v (by simp) n766_9_339t4
private theorem n766_8_169j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨7941761,41943040,by decide,by decide⟩ : ℚ) (⟨134026867,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_338j4 n766_9_339j4
private theorem n766_7_84j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2093867,11059200,by decide,by decide⟩ : ℚ) (⟨134026867,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_168j4 n766_8_169j4
private theorem n766_9_340j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134026867,707788800,by decide,by decide⟩ : ℚ) (⟨317704681,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_340v (by simp) n766_9_340t4
private theorem n766_9_341j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨317704681,1677721600,by decide,by decide⟩ : ℚ) (⟨1072291501,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_341v (by simp) n766_9_341t4
private theorem n766_8_170j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134026867,707788800,by decide,by decide⟩ : ℚ) (⟨1072291501,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_340j4 n766_9_341j4
private theorem n766_9_342j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1072291501,5662310400,by decide,by decide⟩ : ℚ) (⟨1715727269,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_342v (by simp) n766_9_342t4
private theorem n766_9_343j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1715727269,9059696640,by decide,by decide⟩ : ℚ) (⟨620583,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_343v (by simp) n766_9_343t4
private theorem n766_8_171j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1072291501,5662310400,by decide,by decide⟩ : ℚ) (⟨620583,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_342j4 n766_9_343j4
private theorem n766_7_85j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134026867,707788800,by decide,by decide⟩ : ℚ) (⟨620583,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_170j4 n766_8_171j4
private theorem n766_6_42j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2093867,11059200,by decide,by decide⟩ : ℚ) (⟨620583,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_84j4 n766_7_85j4
private theorem n766_9_344j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨620583,3276800,by decide,by decide⟩ : ℚ) (⟨8579241143,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_344v (by simp) n766_9_344t4
private theorem n766_9_345j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8579241143,45298483200,by decide,by decide⟩ : ℚ) (⟨1072442699,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_345v (by simp) n766_9_345t4
private theorem n766_8_172j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨620583,3276800,by decide,by decide⟩ : ℚ) (⟨1072442699,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_344j4 n766_9_345j4
private theorem n766_9_346j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1072442699,5662310400,by decide,by decide⟩ : ℚ) (⟨317771879,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_346v (by simp) n766_9_346t4
private theorem n766_9_347j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨317771879,1677721600,by decide,by decide⟩ : ℚ) (⟨26812933,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_347v (by simp) n766_9_347t4
private theorem n766_8_173j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1072442699,5662310400,by decide,by decide⟩ : ℚ) (⟨26812933,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_346j4 n766_9_347j4
private theorem n766_7_86j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨620583,3276800,by decide,by decide⟩ : ℚ) (⟨26812933,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_172j4 n766_8_173j4
private theorem n766_9_348j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26812933,141557760,by decide,by decide⟩ : ℚ) (⟨8580435067,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_348v (by simp) n766_9_348t4
private theorem n766_9_349j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8580435067,45298483200,by decide,by decide⟩ : ℚ) (⟨39725603,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_349v (by simp) n766_9_349t4
private theorem n766_8_174j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26812933,141557760,by decide,by decide⟩ : ℚ) (⟨39725603,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_348j4 n766_9_349j4
private theorem n766_9_350j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39725603,209715200,by decide,by decide⟩ : ℚ) (⟨8581024097,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_350v (by simp) n766_9_350t4
private theorem n766_9_351j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8581024097,45298483200,by decide,by decide⟩ : ℚ) (⟨261881,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_351v (by simp) n766_9_351t4
private theorem n766_8_175j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39725603,209715200,by decide,by decide⟩ : ℚ) (⟨261881,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_350j4 n766_9_351j4
private theorem n766_7_87j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26812933,141557760,by decide,by decide⟩ : ℚ) (⟨261881,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_174j4 n766_8_175j4
private theorem n766_6_43j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨620583,3276800,by decide,by decide⟩ : ℚ) (⟨261881,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_86j4 n766_7_87j4
private theorem n766_5_21j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2093867,11059200,by decide,by decide⟩ : ℚ) (⟨261881,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_42j4 n766_6_43j4
private theorem n766_4_10j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1211,6400,by decide,by decide⟩ : ℚ) (⟨261881,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_20j4 n766_5_21j4
private theorem n766_9_352j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨261881,1382400,by decide,by decide⟩ : ℚ) (⟨12713493,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_352v (by simp) n766_9_352t4
private theorem n766_9_353j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨12713493,67108864,by decide,by decide⟩ : ℚ) (⟨1072737199,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_353v (by simp) n766_9_353t4
private theorem n766_8_176j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨261881,1382400,by decide,by decide⟩ : ℚ) (⟨1072737199,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_352j4 n766_9_353j4
private theorem n766_9_354j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1072737199,5662310400,by decide,by decide⟩ : ℚ) (⟨8582186053,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_354v (by simp) n766_9_354t4
private theorem n766_9_355j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8582186053,45298483200,by decide,by decide⟩ : ℚ) (⟨4966709,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_355v (by simp) n766_9_355t4
private theorem n766_8_177j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1072737199,5662310400,by decide,by decide⟩ : ℚ) (⟨4966709,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_354j4 n766_9_355j4
private theorem n766_7_88j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨261881,1382400,by decide,by decide⟩ : ℚ) (⟨4966709,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_176j4 n766_8_177j4
private theorem n766_9_356j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4966709,26214400,by decide,by decide⟩ : ℚ) (⟨8582758883,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_356v (by simp) n766_9_356t4
private theorem n766_9_357j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8582758883,45298483200,by decide,by decide⟩ : ℚ) (⟨214576081,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_357v (by simp) n766_9_357t4
private theorem n766_8_178j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4966709,26214400,by decide,by decide⟩ : ℚ) (⟨214576081,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_356j4 n766_9_357j4
private theorem n766_9_358j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨214576081,1132462080,by decide,by decide⟩ : ℚ) (⟨317900971,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_358v (by simp) n766_9_358t4
private theorem n766_9_359j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨317900971,1677721600,by decide,by decide⟩ : ℚ) (⟨16764859,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_359v (by simp) n766_9_359t4
private theorem n766_8_179j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨214576081,1132462080,by decide,by decide⟩ : ℚ) (⟨16764859,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_358j4 n766_9_359j4
private theorem n766_7_89j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4966709,26214400,by decide,by decide⟩ : ℚ) (⟨16764859,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_178j4 n766_8_179j4
private theorem n766_6_44j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨261881,1382400,by decide,by decide⟩ : ℚ) (⟨16764859,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_88j4 n766_7_89j4
private theorem n766_9_360j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16764859,88473600,by decide,by decide⟩ : ℚ) (⟨8583888007,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_360v (by simp) n766_9_360t4
private theorem n766_9_361j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8583888007,45298483200,by decide,by decide⟩ : ℚ) (⟨39741513,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_361v (by simp) n766_9_361t4
private theorem n766_8_180j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16764859,88473600,by decide,by decide⟩ : ℚ) (⟨39741513,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_360j4 n766_9_361j4
private theorem n766_9_362j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39741513,209715200,by decide,by decide⟩ : ℚ) (⟨1716888841,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_362v (by simp) n766_9_362t4
private theorem n766_9_363j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1716888841,9059696640,by decide,by decide⟩ : ℚ) (⟨134136253,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_363v (by simp) n766_9_363t4
private theorem n766_8_181j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39741513,209715200,by decide,by decide⟩ : ℚ) (⟨134136253,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_362j4 n766_9_363j4
private theorem n766_7_90j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16764859,88473600,by decide,by decide⟩ : ℚ) (⟨134136253,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_180j4 n766_8_181j4
private theorem n766_9_364j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134136253,707788800,by decide,by decide⟩ : ℚ) (⟨317962769,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_364v (by simp) n766_9_364t4
private theorem n766_9_365j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨317962769,1677721600,by decide,by decide⟩ : ℚ) (⟨1073158489,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_365v (by simp) n766_9_365t4
private theorem n766_8_182j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134136253,707788800,by decide,by decide⟩ : ℚ) (⟨1073158489,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_364j4 n766_9_365j4
private theorem n766_9_366j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1073158489,5662310400,by decide,by decide⟩ : ℚ) (⟨8585539633,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_366v (by simp) n766_9_366t4
private theorem n766_9_367j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8585539633,45298483200,by decide,by decide⟩ : ℚ) (⟨15527,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_367v (by simp) n766_9_367t4
private theorem n766_8_183j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1073158489,5662310400,by decide,by decide⟩ : ℚ) (⟨15527,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_366j4 n766_9_367j4
private theorem n766_7_91j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134136253,707788800,by decide,by decide⟩ : ℚ) (⟨15527,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_182j4 n766_8_183j4
private theorem n766_6_45j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16764859,88473600,by decide,by decide⟩ : ℚ) (⟨15527,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_90j4 n766_7_91j4
private theorem n766_5_22j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨261881,1382400,by decide,by decide⟩ : ℚ) (⟨15527,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_44j4 n766_6_45j4
private theorem n766_9_368j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨15527,81920,by decide,by decide⟩ : ℚ) (⟨8586078767,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_368v (by simp) n766_9_368t4
private theorem n766_9_369j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8586078767,45298483200,by decide,by decide⟩ : ℚ) (⟨1073293271,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_369v (by simp) n766_9_369t4
private theorem n766_8_184j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨15527,81920,by decide,by decide⟩ : ℚ) (⟨1073293271,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_368j4 n766_9_369j4
private theorem n766_9_370j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1073293271,5662310400,by decide,by decide⟩ : ℚ) (⟨318022671,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_370v (by simp) n766_9_370t4
private theorem n766_9_371j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨318022671,1677721600,by decide,by decide⟩ : ℚ) (⟨134169947,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_371v (by simp) n766_9_371t4
private theorem n766_8_185j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1073293271,5662310400,by decide,by decide⟩ : ℚ) (⟨134169947,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_370j4 n766_9_371j4
private theorem n766_7_92j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨15527,81920,by decide,by decide⟩ : ℚ) (⟨134169947,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_184j4 n766_8_185j4
private theorem n766_9_372j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134169947,707788800,by decide,by decide⟩ : ℚ) (⟨1717427927,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_372v (by simp) n766_9_372t4
private theorem n766_9_373j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1717427927,9059696640,by decide,by decide⟩ : ℚ) (⟨39756487,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_373v (by simp) n766_9_373t4
private theorem n766_8_186j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134169947,707788800,by decide,by decide⟩ : ℚ) (⟨39756487,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_372j4 n766_9_373j4
private theorem n766_9_374j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39756487,209715200,by decide,by decide⟩ : ℚ) (⟨8587661273,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_374v (by simp) n766_9_374t4
private theorem n766_9_375j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8587661273,45298483200,by decide,by decide⟩ : ℚ) (⟨16773281,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_375v (by simp) n766_9_375t4
private theorem n766_8_187j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39756487,209715200,by decide,by decide⟩ : ℚ) (⟨16773281,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_374j4 n766_9_375j4
private theorem n766_7_93j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134169947,707788800,by decide,by decide⟩ : ℚ) (⟨16773281,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_186j4 n766_8_187j4
private theorem n766_6_46j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨15527,81920,by decide,by decide⟩ : ℚ) (⟨16773281,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_92j4 n766_7_93j4
private theorem n766_9_376j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16773281,88473600,by decide,by decide⟩ : ℚ) (⟨318080629,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_376v (by simp) n766_9_376t4
private theorem n766_9_377j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨318080629,1677721600,by decide,by decide⟩ : ℚ) (⟨42942163,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_377v (by simp) n766_9_377t4
private theorem n766_8_188j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16773281,88473600,by decide,by decide⟩ : ℚ) (⟨42942163,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_376j4 n766_9_377j4
private theorem n766_9_378j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨42942163,226492416,by decide,by decide⟩ : ℚ) (⟨8588686717,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_378v (by simp) n766_9_378t4
private theorem n766_9_379j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8588686717,45298483200,by decide,by decide⟩ : ℚ) (⟨4970451,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_379v (by simp) n766_9_379t4
private theorem n766_8_189j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨42942163,226492416,by decide,by decide⟩ : ℚ) (⟨4970451,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_378j4 n766_9_379j4
private theorem n766_7_94j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16773281,88473600,by decide,by decide⟩ : ℚ) (⟨4970451,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_188j4 n766_8_189j4
private theorem n766_9_380j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4970451,26214400,by decide,by decide⟩ : ℚ) (⟨8589190427,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_380v (by simp) n766_9_380t4
private theorem n766_9_381j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8589190427,45298483200,by decide,by decide⟩ : ℚ) (⟨1073680001,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_381v (by simp) n766_9_381t4
private theorem n766_8_190j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4970451,26214400,by decide,by decide⟩ : ℚ) (⟨1073680001,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_380j4 n766_9_381j4
private theorem n766_9_382j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1073680001,5662310400,by decide,by decide⟩ : ℚ) (⟨63627319,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_382v (by simp) n766_9_382t4
private theorem n766_9_383j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨63627319,335544320,by decide,by decide⟩ : ℚ) (⟨128,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_383v (by simp) n766_9_383t4
private theorem n766_8_191j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1073680001,5662310400,by decide,by decide⟩ : ℚ) (⟨128,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_382j4 n766_9_383j4
private theorem n766_7_95j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4970451,26214400,by decide,by decide⟩ : ℚ) (⟨128,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_190j4 n766_8_191j4
private theorem n766_6_47j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16773281,88473600,by decide,by decide⟩ : ℚ) (⟨128,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_94j4 n766_7_95j4
private theorem n766_5_23j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨15527,81920,by decide,by decide⟩ : ℚ) (⟨128,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_46j4 n766_6_47j4
private theorem n766_4_11j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨261881,1382400,by decide,by decide⟩ : ℚ) (⟨128,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_22j4 n766_5_23j4
private theorem n766_3_5j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1211,6400,by decide,by decide⟩ : ℚ) (⟨128,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_4_10j4 n766_4_11j4
private theorem n766_2_2j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1019,5400,by decide,by decide⟩ : ℚ) (⟨128,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_3_4j4 n766_3_5j4
private theorem n766_2_3j6 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨128,675,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes37) n766_2_3v (fun _ => activeSpan37) n766_2_3t6
private theorem n766_3_6j5 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨128,675,by decide,by decide⟩ : ℚ) (⟨6563,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_3_6v (by simp) n766_3_6t5
private theorem n766_9_384j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨128,675,by decide,by decide⟩ : ℚ) (⟨8590179583,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_384v (by simp) n766_9_384t4
private theorem n766_9_385j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8590179583,45298483200,by decide,by decide⟩ : ℚ) (⟨39770477,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_385v (by simp) n766_9_385t4
private theorem n766_8_192j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨128,675,by decide,by decide⟩ : ℚ) (⟨39770477,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_384j4 n766_9_385j4
private theorem n766_9_386j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39770477,209715200,by decide,by decide⟩ : ℚ) (⟨8590664933,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_386v (by simp) n766_9_386t4
private theorem n766_9_387j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8590664933,45298483200,by decide,by decide⟩ : ℚ) (⟨26846579,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_387v (by simp) n766_9_387t4
private theorem n766_8_193j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39770477,209715200,by decide,by decide⟩ : ℚ) (⟨26846579,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_386j4 n766_9_387j4
private theorem n766_7_96j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨128,675,by decide,by decide⟩ : ℚ) (⟨26846579,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_192j4 n766_8_193j4
private theorem n766_9_388j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26846579,141557760,by decide,by decide⟩ : ℚ) (⟨318190521,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_388v (by simp) n766_9_388t4
private theorem n766_9_389j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨318190521,1677721600,by decide,by decide⟩ : ℚ) (⟨1073922661,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_389v (by simp) n766_9_389t4
private theorem n766_8_194j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26846579,141557760,by decide,by decide⟩ : ℚ) (⟨1073922661,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_388j4 n766_9_389j4
private theorem n766_9_390j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1073922661,5662310400,by decide,by decide⟩ : ℚ) (⟨8591616937,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_390v (by simp) n766_9_390t4
private theorem n766_9_391j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8591616937,45298483200,by decide,by decide⟩ : ℚ) (⟨621517,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_391v (by simp) n766_9_391t4
private theorem n766_8_195j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1073922661,5662310400,by decide,by decide⟩ : ℚ) (⟨621517,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_390j4 n766_9_391j4
private theorem n766_7_97j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26846579,141557760,by decide,by decide⟩ : ℚ) (⟨621517,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_194j4 n766_8_195j4
private theorem n766_6_48j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨128,675,by decide,by decide⟩ : ℚ) (⟨621517,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_96j4 n766_7_97j4
private theorem n766_9_392j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨621517,3276800,by decide,by decide⟩ : ℚ) (⟨1718416699,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_392v (by simp) n766_9_392t4
private theorem n766_9_393j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1718416699,9059696640,by decide,by decide⟩ : ℚ) (⟨1074039299,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_393v (by simp) n766_9_393t4
private theorem n766_8_196j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨621517,3276800,by decide,by decide⟩ : ℚ) (⟨1074039299,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_392j4 n766_9_393j4
private theorem n766_9_394j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1074039299,5662310400,by decide,by decide⟩ : ℚ) (⟨318242359,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_394v (by simp) n766_9_394t4
private theorem n766_9_395j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨318242359,1677721600,by decide,by decide⟩ : ℚ) (⟨134262053,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_395v (by simp) n766_9_395t4
private theorem n766_8_197j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1074039299,5662310400,by decide,by decide⟩ : ℚ) (⟨134262053,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_394j4 n766_9_395j4
private theorem n766_7_98j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨621517,3276800,by decide,by decide⟩ : ℚ) (⟨134262053,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_196j4 n766_8_197j4
private theorem n766_9_396j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134262053,707788800,by decide,by decide⟩ : ℚ) (⟨8592997483,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_396v (by simp) n766_9_396t4
private theorem n766_9_397j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8592997483,45298483200,by decide,by decide⟩ : ℚ) (⟨7956687,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_397v (by simp) n766_9_397t4
private theorem n766_8_198j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134262053,707788800,by decide,by decide⟩ : ℚ) (⟨7956687,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_396j4 n766_9_397j4
private theorem n766_9_398j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨7956687,41943040,by decide,by decide⟩ : ℚ) (⟨8593444817,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_398v (by simp) n766_9_398t4
private theorem n766_9_399j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8593444817,45298483200,by decide,by decide⟩ : ℚ) (⟨2098063,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_399v (by simp) n766_9_399t4
private theorem n766_8_199j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨7956687,41943040,by decide,by decide⟩ : ℚ) (⟨2098063,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_398j4 n766_9_399j4
private theorem n766_7_99j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134262053,707788800,by decide,by decide⟩ : ℚ) (⟨2098063,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_198j4 n766_8_199j4
private theorem n766_6_49j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨621517,3276800,by decide,by decide⟩ : ℚ) (⟨2098063,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_98j4 n766_7_99j4
private theorem n766_5_24j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨128,675,by decide,by decide⟩ : ℚ) (⟨2098063,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_48j4 n766_6_49j4
private theorem n766_9_400j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2098063,11059200,by decide,by decide⟩ : ℚ) (⟨318292061,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_400v (by simp) n766_9_400t4
private theorem n766_9_401j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨318292061,1677721600,by decide,by decide⟩ : ℚ) (⟨1074262951,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_401v (by simp) n766_9_401t4
private theorem n766_8_200j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2098063,11059200,by decide,by decide⟩ : ℚ) (⟨1074262951,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_400j4 n766_9_401j4
private theorem n766_9_402j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1074262951,5662310400,by decide,by decide⟩ : ℚ) (⟨343772797,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_402v (by simp) n766_9_402t4
private theorem n766_9_403j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨343772797,1811939328,by decide,by decide⟩ : ℚ) (⟨4973689,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_403v (by simp) n766_9_403t4
private theorem n766_8_201j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1074262951,5662310400,by decide,by decide⟩ : ℚ) (⟨4973689,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_402j4 n766_9_403j4
private theorem n766_7_100j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2098063,11059200,by decide,by decide⟩ : ℚ) (⟨4973689,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_200j4 n766_8_201j4
private theorem n766_9_404j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4973689,26214400,by decide,by decide⟩ : ℚ) (⟨8594747603,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_404v (by simp) n766_9_404t4
private theorem n766_9_405j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8594747603,45298483200,by decide,by decide⟩ : ℚ) (⟨1074369869,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_405v (by simp) n766_9_405t4
private theorem n766_8_202j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4973689,26214400,by decide,by decide⟩ : ℚ) (⟨1074369869,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_404j4 n766_9_405j4
private theorem n766_9_406j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1074369869,5662310400,by decide,by decide⟩ : ℚ) (⟨318339579,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_406v (by simp) n766_9_406t4
private theorem n766_9_407j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨318339579,1677721600,by decide,by decide⟩ : ℚ) (⟨3357569,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_407v (by simp) n766_9_407t4
private theorem n766_8_203j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1074369869,5662310400,by decide,by decide⟩ : ℚ) (⟨3357569,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_406j4 n766_9_407j4
private theorem n766_7_101j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4973689,26214400,by decide,by decide⟩ : ℚ) (⟨3357569,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_202j4 n766_8_203j4
private theorem n766_6_50j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2098063,11059200,by decide,by decide⟩ : ℚ) (⟨3357569,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_100j4 n766_7_101j4
private theorem n766_9_408j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3357569,17694720,by decide,by decide⟩ : ℚ) (⟨8595582967,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_408v (by simp) n766_9_408t4
private theorem n766_9_409j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8595582967,45298483200,by decide,by decide⟩ : ℚ) (⟨39795313,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_409v (by simp) n766_9_409t4
private theorem n766_8_204j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3357569,17694720,by decide,by decide⟩ : ℚ) (⟨39795313,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_408j4 n766_9_409j4
private theorem n766_9_410j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39795313,209715200,by decide,by decide⟩ : ℚ) (⟨8595990557,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_410v (by simp) n766_9_410t4
private theorem n766_9_411j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨8595990557,45298483200,by decide,by decide⟩ : ℚ) (⟨134315497,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_411v (by simp) n766_9_411t4
private theorem n766_8_205j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39795313,209715200,by decide,by decide⟩ : ℚ) (⟨134315497,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_410j4 n766_9_411j4
private theorem n766_7_102j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3357569,17694720,by decide,by decide⟩ : ℚ) (⟨134315497,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_204j4 n766_8_205j4
private theorem n766_9_412j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134315497,707788800,by decide,by decide⟩ : ℚ) (⟨63676973,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_412v (by simp) n766_9_412t4
private theorem n766_9_413j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨63676973,335544320,by decide,by decide⟩ : ℚ) (⟨1074573649,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_9_413v (by simp) n766_9_413t4
private theorem n766_8_206j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134315497,707788800,by decide,by decide⟩ : ℚ) (⟨1074573649,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_9_412j4 n766_9_413j4
private theorem n766_8_207j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1074573649,5662310400,by decide,by decide⟩ : ℚ) (⟨9717,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_207v (by simp) n766_8_207t4
private theorem n766_7_103j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134315497,707788800,by decide,by decide⟩ : ℚ) (⟨9717,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_206j4 n766_8_207j4
private theorem n766_6_51j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨3357569,17694720,by decide,by decide⟩ : ℚ) (⟨9717,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_102j4 n766_7_103j4
private theorem n766_5_25j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2098063,11059200,by decide,by decide⟩ : ℚ) (⟨9717,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_50j4 n766_6_51j4
private theorem n766_4_12j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨128,675,by decide,by decide⟩ : ℚ) (⟨9717,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_24j4 n766_5_25j4
private theorem n766_8_208j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9717,51200,by decide,by decide⟩ : ℚ) (⟨214934083,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_208v (by simp) n766_8_208t4
private theorem n766_8_209j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨214934083,1132462080,by decide,by decide⟩ : ℚ) (⟨134339687,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_209v (by simp) n766_8_209t4
private theorem n766_7_104j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9717,51200,by decide,by decide⟩ : ℚ) (⟨134339687,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_208j4 n766_8_209j4
private theorem n766_8_210j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134339687,707788800,by decide,by decide⟩ : ℚ) (⟨39806063,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_210v (by simp) n766_8_210t4
private theorem n766_8_211j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39806063,209715200,by decide,by decide⟩ : ℚ) (⟨16793891,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_211v (by simp) n766_8_211t4
private theorem n766_7_105j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134339687,707788800,by decide,by decide⟩ : ℚ) (⟨16793891,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_210j4 n766_8_211j4
private theorem n766_6_52j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9717,51200,by decide,by decide⟩ : ℚ) (⟨16793891,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_104j4 n766_7_105j4
private theorem n766_8_212j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16793891,88473600,by decide,by decide⟩ : ℚ) (⟨1074853459,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_212v (by simp) n766_8_212t4
private theorem n766_8_213j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1074853459,5662310400,by decide,by decide⟩ : ℚ) (⟨199055,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_213v (by simp) n766_8_213t4
private theorem n766_7_106j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16793891,88473600,by decide,by decide⟩ : ℚ) (⟨199055,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_212j4 n766_8_213j4
private theorem n766_8_214j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨199055,1048576,by decide,by decide⟩ : ℚ) (⟨1074939641,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_214v (by simp) n766_8_214t4
private theorem n766_8_215j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1074939641,5662310400,by decide,by decide⟩ : ℚ) (⟨2099573,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_215v (by simp) n766_8_215t4
private theorem n766_7_107j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨199055,1048576,by decide,by decide⟩ : ℚ) (⟨2099573,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_214j4 n766_8_215j4
private theorem n766_6_53j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16793891,88473600,by decide,by decide⟩ : ℚ) (⟨2099573,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_106j4 n766_7_107j4
private theorem n766_5_26j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9717,51200,by decide,by decide⟩ : ℚ) (⟨2099573,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_52j4 n766_6_53j4
private theorem n766_8_216j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2099573,11059200,by decide,by decide⟩ : ℚ) (⟨39815637,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_216v (by simp) n766_8_216t4
private theorem n766_8_217j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39815637,209715200,by decide,by decide⟩ : ℚ) (⟨134382763,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_217v (by simp) n766_8_217t4
private theorem n766_7_108j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2099573,11059200,by decide,by decide⟩ : ℚ) (⟨134382763,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_216j4 n766_8_217j4
private theorem n766_8_218j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134382763,707788800,by decide,by decide⟩ : ℚ) (⟨215020217,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_218v (by simp) n766_8_218t4
private theorem n766_8_219j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨215020217,1132462080,by decide,by decide⟩ : ℚ) (⟨622187,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_219v (by simp) n766_8_219t4
private theorem n766_7_109j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134382763,707788800,by decide,by decide⟩ : ℚ) (⟨622187,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_218j4 n766_8_219j4
private theorem n766_6_54j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2099573,11059200,by decide,by decide⟩ : ℚ) (⟨622187,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_108j4 n766_7_109j4
private theorem n766_8_220j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨622187,3276800,by decide,by decide⟩ : ℚ) (⟨1075176251,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_220v (by simp) n766_8_220t4
private theorem n766_8_221j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1075176251,5662310400,by decide,by decide⟩ : ℚ) (⟨134401553,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_221v (by simp) n766_8_221t4
private theorem n766_7_110j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨622187,3276800,by decide,by decide⟩ : ℚ) (⟨134401553,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_220j4 n766_8_221j4
private theorem n766_8_222j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134401553,707788800,by decide,by decide⟩ : ℚ) (⟨39823987,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_222v (by simp) n766_8_222t4
private theorem n766_8_223j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨39823987,209715200,by decide,by decide⟩ : ℚ) (⟨6563,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_223v (by simp) n766_8_223t4
private theorem n766_7_111j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134401553,707788800,by decide,by decide⟩ : ℚ) (⟨6563,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_222j4 n766_8_223j4
private theorem n766_6_55j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨622187,3276800,by decide,by decide⟩ : ℚ) (⟨6563,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_110j4 n766_7_111j4
private theorem n766_5_27j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2099573,11059200,by decide,by decide⟩ : ℚ) (⟨6563,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_54j4 n766_6_55j4
private theorem n766_4_13j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨9717,51200,by decide,by decide⟩ : ℚ) (⟨6563,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_26j4 n766_5_27j4
private theorem n766_3_6j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨128,675,by decide,by decide⟩ : ℚ) (⟨6563,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_4_12j4 n766_4_13j4
private theorem n766_4_14j5 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨6563,34560,by decide,by decide⟩ : ℚ) (⟨262621,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_4_14v (by simp) n766_4_14t5
private theorem n766_8_224j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨6563,34560,by decide,by decide⟩ : ℚ) (⟨1075315231,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_224v (by simp) n766_8_224t4
private theorem n766_8_225j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1075315231,5662310400,by decide,by decide⟩ : ℚ) (⟨4978461,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_225v (by simp) n766_8_225t4
private theorem n766_7_112j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨6563,34560,by decide,by decide⟩ : ℚ) (⟨4978461,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_224j4 n766_8_225j4
private theorem n766_8_226j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4978461,26214400,by decide,by decide⟩ : ℚ) (⟨1075378949,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_226v (by simp) n766_8_226t4
private theorem n766_8_227j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1075378949,5662310400,by decide,by decide⟩ : ℚ) (⟨16803271,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_227v (by simp) n766_8_227t4
private theorem n766_7_113j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4978461,26214400,by decide,by decide⟩ : ℚ) (⟨16803271,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_226j4 n766_8_227j4
private theorem n766_6_56j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨6563,34560,by decide,by decide⟩ : ℚ) (⟨16803271,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_112j4 n766_7_113j4
private theorem n766_8_228j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16803271,88473600,by decide,by decide⟩ : ℚ) (⟨7966213,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_228v (by simp) n766_8_228t4
private theorem n766_8_229j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨7966213,41943040,by decide,by decide⟩ : ℚ) (⟨134433397,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_229v (by simp) n766_8_229t4
private theorem n766_7_114j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16803271,88473600,by decide,by decide⟩ : ℚ) (⟨134433397,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_228j4 n766_8_229j4
private theorem n766_8_230j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134433397,707788800,by decide,by decide⟩ : ℚ) (⟨1075494601,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_230v (by simp) n766_8_230t4
private theorem n766_8_231j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1075494601,5662310400,by decide,by decide⟩ : ℚ) (⟨77801,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_8_231v (by simp) n766_8_231t4
private theorem n766_7_115j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134433397,707788800,by decide,by decide⟩ : ℚ) (⟨77801,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_8_230j4 n766_8_231j4
private theorem n766_6_57j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16803271,88473600,by decide,by decide⟩ : ℚ) (⟨77801,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_114j4 n766_7_115j4
private theorem n766_5_28j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨6563,34560,by decide,by decide⟩ : ℚ) (⟨77801,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_56j4 n766_6_57j4
private theorem n766_7_116j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨77801,409600,by decide,by decide⟩ : ℚ) (⟨26889271,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_7_116v (by simp) n766_7_116t4
private theorem n766_7_117j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨26889271,141557760,by decide,by decide⟩ : ℚ) (⟨16806509,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_7_117v (by simp) n766_7_117t4
private theorem n766_6_58j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨77801,409600,by decide,by decide⟩ : ℚ) (⟨16806509,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_116j4 n766_7_117j4
private theorem n766_7_118j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16806509,88473600,by decide,by decide⟩ : ℚ) (⟨4979899,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_7_118v (by simp) n766_7_118t4
private theorem n766_7_119j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨4979899,26214400,by decide,by decide⟩ : ℚ) (⟨262621,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_7_119v (by simp) n766_7_119t4
private theorem n766_6_59j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨16806509,88473600,by decide,by decide⟩ : ℚ) (⟨262621,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_118j4 n766_7_119j4
private theorem n766_5_29j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨77801,409600,by decide,by decide⟩ : ℚ) (⟨262621,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_58j4 n766_6_59j4
private theorem n766_4_14j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨6563,34560,by decide,by decide⟩ : ℚ) (⟨262621,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_28j4 n766_5_29j4
private theorem n766_4_15j5 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨262621,1382400,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_4_15v (by simp) n766_4_15t5
private theorem n766_7_120j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨262621,1382400,by decide,by decide⟩ : ℚ) (⟨134466103,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_7_120v (by simp) n766_7_120t4
private theorem n766_7_121j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨134466103,707788800,by decide,by decide⟩ : ℚ) (⟨124509,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_7_121v (by simp) n766_7_121t4
private theorem n766_6_60j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨262621,1382400,by decide,by decide⟩ : ℚ) (⟨124509,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_7_120j4 n766_7_121j4
private theorem n766_6_61j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨124509,655360,by decide,by decide⟩ : ℚ) (⟨2101177,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_6_61v (by simp) n766_6_61t4
private theorem n766_5_30j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨262621,1382400,by decide,by decide⟩ : ℚ) (⟨2101177,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_6_60j4 n766_6_61j4
private theorem n766_5_31j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨2101177,11059200,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n766_5_31v (by simp) n766_5_31t4
private theorem n766_4_15j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨262621,1382400,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_5_30j4 n766_5_31j4
private theorem n766_3_7j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨6563,34560,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_4_14j4 n766_4_15j4
private theorem n766_3_7j5 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨6563,34560,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n766_4_14j5 n766_4_15j5
private theorem n766_2_3j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨128,675,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_3_6j4 n766_3_7j4
private theorem n766_2_3j5 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨128,675,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n766_3_6j5 n766_3_7j5
private theorem n766_1_1j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1019,5400,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_2_2j4 n766_2_3j4
private theorem n766_1_1j5 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1019,5400,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n766_2_2j5 n766_2_3j5
private theorem n766_1_1j6 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨1019,5400,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n766_2_2j6 n766_2_3j6
private theorem n766_0_0j4 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n766_1_0j4 n766_1_1j4
private theorem n766_0_0j5 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n766_1_0j5 n766_1_1j5
private theorem n766_0_0j6 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n766_1_0j6 n766_1_1j6
private theorem n766_0_0j10 : SpanFeatureComponent (atomOwner ⟨766,by decide⟩) 37 (⟨503,2700,by decide,by decide⟩ : ℚ) (⟨19,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion265.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue766_valid endpointValue767_valid endpointPass766_10
theorem atomReplay766 : Numerics.SpanFeatureBounds (atomOwner ⟨766,by decide⟩) (atomSpan ⟨766,by decide⟩) (atomLeft ⟨766,by decide⟩) (atomRight ⟨766,by decide⟩) := by
  have hs : atomSpan ⟨766,by decide⟩ = 37 := by decide +kernel
  have hl : atomLeft ⟨766,by decide⟩ = (⟨503,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨766,by decide⟩ = (⟨19,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n766_0_0j0
  · exact n766_0_0j1
  · exact n766_0_0j2
  · exact n766_0_0j3
  · exact n766_0_0j4
  · exact n766_0_0j5
  · exact n766_0_0j6
  · exact n766_0_0j7
  · exact n766_0_0j8
  · exact n766_0_0j9
  · exact n766_0_0j10
private theorem n767_0_0j0 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n767_0_0v (by simp) n767_0_0t0
private theorem n767_0_0j1 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n767_0_0v (by simp) n767_0_0t1
private theorem n767_0_0j2 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n767_0_0v (by simp) n767_0_0t2
private theorem n767_0_0j3 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n767_0_0v (by simp) n767_0_0t3
private theorem n767_0_0j7 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n767_0_0v (by simp) n767_0_0t7
private theorem n767_0_0j8 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n767_0_0v (by simp) n767_0_0t8
private theorem n767_0_0j9 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n767_0_0v (by simp) n767_0_0t9
private theorem n767_1_0j5 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨1033,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n767_1_0v (by simp) n767_1_0t5
private theorem n767_3_0j6 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨32849,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes38) n767_3_0v (fun _ => activeSpan38) n767_3_0t6
private theorem n767_3_1j6 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨32849,172800,by decide,by decide⟩ : ℚ) (⟨257,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes38) n767_3_1v (fun _ => activeSpan38) n767_3_1t6
private theorem n767_2_0j6 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨257,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n767_3_0j6 n767_3_1j6
private theorem n767_2_1j6 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨257,1350,by decide,by decide⟩ : ℚ) (⟨1033,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes38) n767_2_1v (fun _ => activeSpan38) n767_2_1t6
private theorem n767_1_0j6 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨1033,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n767_2_0j6 n767_2_1j6
private theorem n767_1_1j6 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨1033,5400,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes38) n767_1_1v (fun _ => activeSpan38) n767_1_1t6
private theorem n767_2_2j5 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨1033,5400,by decide,by decide⟩ : ℚ) (⟨77,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n767_2_2v (by simp) n767_2_2t5
private theorem n767_3_6j5 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨77,400,by decide,by decide⟩ : ℚ) (⟨33371,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n767_3_6v (by simp) n767_3_6t5
private theorem n767_3_7j5 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨33371,172800,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n767_3_7v (by simp) n767_3_7t5
private theorem n767_2_3j5 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨77,400,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n767_3_6j5 n767_3_7j5
private theorem n767_1_1j5 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨1033,5400,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n767_2_2j5 n767_2_3j5
private theorem n767_0_0j5 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n767_1_0j5 n767_1_1j5
private theorem n767_0_0j6 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n767_1_0j6 n767_1_1j6
private theorem n767_0_0j4 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion45.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue767_valid endpointValue768_valid endpointPass767_4
private theorem n767_0_0j10 : SpanFeatureComponent (atomOwner ⟨767,by decide⟩) 38 (⟨19,100,by decide,by decide⟩ : ℚ) (⟨523,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion266.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue767_valid endpointValue768_valid endpointPass767_10
theorem atomReplay767 : Numerics.SpanFeatureBounds (atomOwner ⟨767,by decide⟩) (atomSpan ⟨767,by decide⟩) (atomLeft ⟨767,by decide⟩) (atomRight ⟨767,by decide⟩) := by
  have hs : atomSpan ⟨767,by decide⟩ = 38 := by decide +kernel
  have hl : atomLeft ⟨767,by decide⟩ = (⟨19,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨767,by decide⟩ = (⟨523,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n767_0_0j0
  · exact n767_0_0j1
  · exact n767_0_0j2
  · exact n767_0_0j3
  · exact n767_0_0j4
  · exact n767_0_0j5
  · exact n767_0_0j6
  · exact n767_0_0j7
  · exact n767_0_0j8
  · exact n767_0_0j9
  · exact n767_0_0j10

theorem replayPart23 : CoversIndices AtomReplayed 736 768 := by
  refine coversIndices_of_fin (P := AtomReplayed) 736 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay736
  · intro h
    exact atomReplay737
  · intro h
    exact atomReplay738
  · intro h
    exact atomReplay739
  · intro h
    exact atomReplay740
  · intro h
    exact atomReplay741
  · intro h
    exact atomReplay742
  · intro h
    exact atomReplay743
  · intro h
    exact atomReplay744
  · intro h
    exact atomReplay745
  · intro h
    exact atomReplay746
  · intro h
    exact atomReplay747
  · intro h
    exact atomReplay748
  · intro h
    exact atomReplay749
  · intro h
    exact atomReplay750
  · intro h
    exact atomReplay751
  · intro h
    exact atomReplay752
  · intro h
    exact atomReplay753
  · intro h
    exact atomReplay754
  · intro h
    exact atomReplay755
  · intro h
    exact atomReplay756
  · intro h
    exact atomReplay757
  · intro h
    exact atomReplay758
  · intro h
    exact atomReplay759
  · intro h
    exact atomReplay760
  · intro h
    exact atomReplay761
  · intro h
    exact atomReplay762
  · intro h
    exact atomReplay763
  · intro h
    exact atomReplay764
  · intro h
    exact atomReplay765
  · intro h
    exact atomReplay766
  · intro h
    exact atomReplay767
end Frankl.CertificateFeature
