import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part021
import Frankl.CertificateFeatureReplay.Part019
import Frankl.CertificateActiveSets.Part002
import Frankl.CertificateActiveSets.Part003
import Frankl.CertificateActiveSets.Part004
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part002
import Frankl.CertificateDerivativeRegions.Part003
import Frankl.CertificateDerivativeRegions.Part029
import Frankl.CertificateDerivativeRegions.Part030
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n672_0_0j0 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨1,20,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n672_0_0v (by simp) n672_0_0t0
private theorem n672_0_0j1 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨1,20,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n672_0_0v (by simp) n672_0_0t1
private theorem n672_0_0j2 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨1,20,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n672_0_0v (by simp) n672_0_0t2
private theorem n672_0_0j3 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨1,20,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n672_0_0v (by simp) n672_0_0t3
private theorem n672_0_0j7 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨1,20,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n672_0_0v (by simp) n672_0_0t7
private theorem n672_0_0j8 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨1,20,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n672_0_0v (by simp) n672_0_0t8
private theorem n672_0_0j9 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨1,20,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n672_0_0v (by simp) n672_0_0t9
private theorem n672_1_0j5 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨1,20,by decide,by decide⟩ : ℚ) (⟨34,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n672_1_0v (by simp) n672_1_0t5
private theorem n672_1_0j6 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨1,20,by decide,by decide⟩ : ℚ) (⟨34,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes10) n672_1_0v (fun _ => activeSpan10) n672_1_0t6
private theorem n672_1_1j6 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨34,675,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes10) n672_1_1v (fun _ => activeSpan10) n672_1_1t6
private theorem n672_2_2j5 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨34,675,by decide,by decide⟩ : ℚ) (⟨13,256,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n672_2_2v (by simp) n672_2_2t5
private theorem n672_3_6j5 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨13,256,by decide,by decide⟩ : ℚ) (⟨70541,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n672_3_6v (by simp) n672_3_6t5
private theorem n672_4_14j5 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨70541,1382400,by decide,by decide⟩ : ℚ) (⟨4191,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n672_4_14v (by simp) n672_4_14t5
private theorem n672_4_15j5 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨4191,81920,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n672_4_15v (by simp) n672_4_15t5
private theorem n672_3_7j5 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨70541,1382400,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n672_4_14j5 n672_4_15j5
private theorem n672_2_3j5 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨13,256,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n672_3_6j5 n672_3_7j5
private theorem n672_1_1j5 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨34,675,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n672_2_2j5 n672_2_3j5
private theorem n672_0_0j5 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨1,20,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n672_1_0j5 n672_1_1j5
private theorem n672_0_0j6 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨1,20,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n672_1_0j6 n672_1_1j6
private theorem n672_0_0j4 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨1,20,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion17.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue672_valid endpointValue673_valid endpointPass672_4
private theorem n672_0_0j10 : SpanFeatureComponent (atomOwner ⟨672,by decide⟩) 10 (⟨1,20,by decide,by decide⟩ : ℚ) (⟨277,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion238.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue672_valid endpointValue673_valid endpointPass672_10
theorem atomReplay672 : Numerics.SpanFeatureBounds (atomOwner ⟨672,by decide⟩) (atomSpan ⟨672,by decide⟩) (atomLeft ⟨672,by decide⟩) (atomRight ⟨672,by decide⟩) := by
  have hs : atomSpan ⟨672,by decide⟩ = 10 := by decide +kernel
  have hl : atomLeft ⟨672,by decide⟩ = (⟨1,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨672,by decide⟩ = (⟨277,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n672_0_0j0
  · exact n672_0_0j1
  · exact n672_0_0j2
  · exact n672_0_0j3
  · exact n672_0_0j4
  · exact n672_0_0j5
  · exact n672_0_0j6
  · exact n672_0_0j7
  · exact n672_0_0j8
  · exact n672_0_0j9
  · exact n672_0_0j10
private theorem n673_0_0j0 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨277,5400,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n673_0_0v (by simp) n673_0_0t0
private theorem n673_0_0j1 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨277,5400,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n673_0_0v (by simp) n673_0_0t1
private theorem n673_0_0j2 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨277,5400,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n673_0_0v (by simp) n673_0_0t2
private theorem n673_0_0j3 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨277,5400,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n673_0_0v (by simp) n673_0_0t3
private theorem n673_0_0j6 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨277,5400,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes10) n673_0_0v (fun _ => activeSpan10) n673_0_0t6
private theorem n673_0_0j7 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨277,5400,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n673_0_0v (by simp) n673_0_0t7
private theorem n673_0_0j8 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨277,5400,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n673_0_0v (by simp) n673_0_0t8
private theorem n673_0_0j9 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨277,5400,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n673_0_0v (by simp) n673_0_0t9
private theorem n673_1_0j5 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨277,5400,by decide,by decide⟩ : ℚ) (⟨1793,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n673_1_0v (by simp) n673_1_0t5
private theorem n673_2_2j5 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨1793,34560,by decide,by decide⟩ : ℚ) (⟨14429,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n673_2_2v (by simp) n673_2_2t5
private theorem n673_3_6j5 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨14429,276480,by decide,by decide⟩ : ℚ) (⟨578881,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n673_3_6v (by simp) n673_3_6t5
private theorem n673_3_7j5 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨578881,11059200,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n673_3_7v (by simp) n673_3_7t5
private theorem n673_2_3j5 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨14429,276480,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n673_3_6j5 n673_3_7j5
private theorem n673_1_1j5 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨1793,34560,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n673_2_2j5 n673_2_3j5
private theorem n673_0_0j5 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨277,5400,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n673_1_0j5 n673_1_1j5
private theorem n673_0_0j4 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨277,5400,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion17.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue673_valid endpointValue674_valid endpointPass673_4
private theorem n673_0_0j10 : SpanFeatureComponent (atomOwner ⟨673,by decide⟩) 10 (⟨277,5400,by decide,by decide⟩ : ℚ) (⟨21,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion238.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue673_valid endpointValue674_valid endpointPass673_10
theorem atomReplay673 : Numerics.SpanFeatureBounds (atomOwner ⟨673,by decide⟩) (atomSpan ⟨673,by decide⟩) (atomLeft ⟨673,by decide⟩) (atomRight ⟨673,by decide⟩) := by
  have hs : atomSpan ⟨673,by decide⟩ = 10 := by decide +kernel
  have hl : atomLeft ⟨673,by decide⟩ = (⟨277,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨673,by decide⟩ = (⟨21,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n673_0_0j0
  · exact n673_0_0j1
  · exact n673_0_0j2
  · exact n673_0_0j3
  · exact n673_0_0j4
  · exact n673_0_0j5
  · exact n673_0_0j6
  · exact n673_0_0j7
  · exact n673_0_0j8
  · exact n673_0_0j9
  · exact n673_0_0j10
private theorem n674_0_0j0 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨21,400,by decide,by decide⟩ : ℚ) (⟨29,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n674_0_0v (by simp) n674_0_0t0
private theorem n674_0_0j1 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨21,400,by decide,by decide⟩ : ℚ) (⟨29,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n674_0_0v (by simp) n674_0_0t1
private theorem n674_0_0j2 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨21,400,by decide,by decide⟩ : ℚ) (⟨29,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n674_0_0v (by simp) n674_0_0t2
private theorem n674_0_0j3 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨21,400,by decide,by decide⟩ : ℚ) (⟨29,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n674_0_0v (by simp) n674_0_0t3
private theorem n674_0_0j6 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨21,400,by decide,by decide⟩ : ℚ) (⟨29,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes10) n674_0_0v (fun _ => activeSpan10) n674_0_0t6
private theorem n674_0_0j7 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨21,400,by decide,by decide⟩ : ℚ) (⟨29,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n674_0_0v (by simp) n674_0_0t7
private theorem n674_0_0j8 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨21,400,by decide,by decide⟩ : ℚ) (⟨29,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n674_0_0v (by simp) n674_0_0t8
private theorem n674_0_0j9 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨21,400,by decide,by decide⟩ : ℚ) (⟨29,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n674_0_0v (by simp) n674_0_0t9
private theorem n674_1_0j5 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨21,400,by decide,by decide⟩ : ℚ) (⟨9179,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n674_1_0v (by simp) n674_1_0t5
private theorem n674_2_2j5 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨9179,172800,by decide,by decide⟩ : ℚ) (⟨547,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n674_2_2v (by simp) n674_2_2t5
private theorem n674_2_3j5 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨547,10240,by decide,by decide⟩ : ℚ) (⟨29,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n674_2_3v (by simp) n674_2_3t5
private theorem n674_1_1j5 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨9179,172800,by decide,by decide⟩ : ℚ) (⟨29,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n674_2_2j5 n674_2_3j5
private theorem n674_0_0j5 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨21,400,by decide,by decide⟩ : ℚ) (⟨29,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n674_1_0j5 n674_1_1j5
private theorem n674_0_0j4 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨21,400,by decide,by decide⟩ : ℚ) (⟨29,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion17.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue674_valid endpointValue675_valid endpointPass674_4
private theorem n674_0_0j10 : SpanFeatureComponent (atomOwner ⟨674,by decide⟩) 10 (⟨21,400,by decide,by decide⟩ : ℚ) (⟨29,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion238.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue674_valid endpointValue675_valid endpointPass674_10
theorem atomReplay674 : Numerics.SpanFeatureBounds (atomOwner ⟨674,by decide⟩) (atomSpan ⟨674,by decide⟩) (atomLeft ⟨674,by decide⟩) (atomRight ⟨674,by decide⟩) := by
  have hs : atomSpan ⟨674,by decide⟩ = 10 := by decide +kernel
  have hl : atomLeft ⟨674,by decide⟩ = (⟨21,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨674,by decide⟩ = (⟨29,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n674_0_0j0
  · exact n674_0_0j1
  · exact n674_0_0j2
  · exact n674_0_0j3
  · exact n674_0_0j4
  · exact n674_0_0j5
  · exact n674_0_0j6
  · exact n674_0_0j7
  · exact n674_0_0j8
  · exact n674_0_0j9
  · exact n674_0_0j10
private theorem n675_0_0j0 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨29,540,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n675_0_0v (by simp) n675_0_0t0
private theorem n675_0_0j1 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨29,540,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n675_0_0v (by simp) n675_0_0t1
private theorem n675_0_0j2 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨29,540,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n675_0_0v (by simp) n675_0_0t2
private theorem n675_0_0j3 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨29,540,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n675_0_0v (by simp) n675_0_0t3
private theorem n675_0_0j7 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨29,540,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n675_0_0v (by simp) n675_0_0t7
private theorem n675_0_0j8 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨29,540,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n675_0_0v (by simp) n675_0_0t8
private theorem n675_0_0j9 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨29,540,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n675_0_0v (by simp) n675_0_0t9
private theorem n675_1_0j5 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨29,540,by decide,by decide⟩ : ℚ) (⟨59,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n675_1_0v (by simp) n675_1_0t5
private theorem n675_1_0j6 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨29,540,by decide,by decide⟩ : ℚ) (⟨59,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes10) n675_1_0v (fun _ => activeSpan10) n675_1_0t6
private theorem n675_1_1j6 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨59,1080,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes10) n675_1_1v (fun _ => activeSpan10) n675_1_1t6
private theorem n675_2_2j5 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨59,1080,by decide,by decide⟩ : ℚ) (⟨9487,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n675_2_2v (by simp) n675_2_2t5
private theorem n675_2_3j5 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨9487,172800,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n675_2_3v (by simp) n675_2_3t5
private theorem n675_1_1j5 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨59,1080,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n675_2_2j5 n675_2_3j5
private theorem n675_0_0j5 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨29,540,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n675_1_0j5 n675_1_1j5
private theorem n675_0_0j6 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨29,540,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n675_1_0j6 n675_1_1j6
private theorem n675_0_0j4 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨29,540,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion17.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue675_valid endpointValue676_valid endpointPass675_4
private theorem n675_0_0j10 : SpanFeatureComponent (atomOwner ⟨675,by decide⟩) 10 (⟨29,540,by decide,by decide⟩ : ℚ) (⟨11,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion238.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue675_valid endpointValue676_valid endpointPass675_10
theorem atomReplay675 : Numerics.SpanFeatureBounds (atomOwner ⟨675,by decide⟩) (atomSpan ⟨675,by decide⟩) (atomLeft ⟨675,by decide⟩) (atomRight ⟨675,by decide⟩) := by
  have hs : atomSpan ⟨675,by decide⟩ = 10 := by decide +kernel
  have hl : atomLeft ⟨675,by decide⟩ = (⟨29,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨675,by decide⟩ = (⟨11,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n675_0_0j0
  · exact n675_0_0j1
  · exact n675_0_0j2
  · exact n675_0_0j3
  · exact n675_0_0j4
  · exact n675_0_0j5
  · exact n675_0_0j6
  · exact n675_0_0j7
  · exact n675_0_0j8
  · exact n675_0_0j9
  · exact n675_0_0j10
private theorem n676_0_0j0 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨11,200,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n676_0_0v (by simp) n676_0_0t0
private theorem n676_0_0j1 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨11,200,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n676_0_0v (by simp) n676_0_0t1
private theorem n676_0_0j2 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨11,200,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n676_0_0v (by simp) n676_0_0t2
private theorem n676_0_0j3 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨11,200,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n676_0_0v (by simp) n676_0_0t3
private theorem n676_0_0j7 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨11,200,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n676_0_0v (by simp) n676_0_0t7
private theorem n676_0_0j8 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨11,200,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n676_0_0v (by simp) n676_0_0t8
private theorem n676_0_0j9 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨11,200,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n676_0_0v (by simp) n676_0_0t9
private theorem n676_1_0j5 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨11,200,by decide,by decide⟩ : ℚ) (⟨299,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n676_1_0v (by simp) n676_1_0t5
private theorem n676_1_0j6 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨11,200,by decide,by decide⟩ : ℚ) (⟨299,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes11) n676_1_0v (fun _ => activeSpan11) n676_1_0t6
private theorem n676_1_1j6 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨299,5400,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes11) n676_1_1v (fun _ => activeSpan11) n676_1_1t6
private theorem n676_2_2j5 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨299,5400,by decide,by decide⟩ : ℚ) (⟨357,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n676_2_2v (by simp) n676_2_2t5
private theorem n676_3_6j5 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨357,6400,by decide,by decide⟩ : ℚ) (⟨77453,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n676_3_6v (by simp) n676_3_6t5
private theorem n676_3_7j5 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨77453,1382400,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n676_3_7v (by simp) n676_3_7t5
private theorem n676_2_3j5 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨357,6400,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n676_3_6j5 n676_3_7j5
private theorem n676_1_1j5 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨299,5400,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n676_2_2j5 n676_2_3j5
private theorem n676_0_0j5 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨11,200,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n676_1_0j5 n676_1_1j5
private theorem n676_0_0j6 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨11,200,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n676_1_0j6 n676_1_1j6
private theorem n676_0_0j4 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨11,200,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion18.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue676_valid endpointValue677_valid endpointPass676_4
private theorem n676_0_0j10 : SpanFeatureComponent (atomOwner ⟨676,by decide⟩) 11 (⟨11,200,by decide,by decide⟩ : ℚ) (⟨38,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion239.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue676_valid endpointValue677_valid endpointPass676_10
theorem atomReplay676 : Numerics.SpanFeatureBounds (atomOwner ⟨676,by decide⟩) (atomSpan ⟨676,by decide⟩) (atomLeft ⟨676,by decide⟩) (atomRight ⟨676,by decide⟩) := by
  have hs : atomSpan ⟨676,by decide⟩ = 11 := by decide +kernel
  have hl : atomLeft ⟨676,by decide⟩ = (⟨11,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨676,by decide⟩ = (⟨38,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n676_0_0j0
  · exact n676_0_0j1
  · exact n676_0_0j2
  · exact n676_0_0j3
  · exact n676_0_0j4
  · exact n676_0_0j5
  · exact n676_0_0j6
  · exact n676_0_0j7
  · exact n676_0_0j8
  · exact n676_0_0j9
  · exact n676_0_0j10
private theorem n677_0_0j0 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨38,675,by decide,by decide⟩ : ℚ) (⟨23,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n677_0_0v (by simp) n677_0_0t0
private theorem n677_0_0j1 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨38,675,by decide,by decide⟩ : ℚ) (⟨23,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n677_0_0v (by simp) n677_0_0t1
private theorem n677_0_0j2 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨38,675,by decide,by decide⟩ : ℚ) (⟨23,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n677_0_0v (by simp) n677_0_0t2
private theorem n677_0_0j3 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨38,675,by decide,by decide⟩ : ℚ) (⟨23,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n677_0_0v (by simp) n677_0_0t3
private theorem n677_0_0j6 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨38,675,by decide,by decide⟩ : ℚ) (⟨23,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes11) n677_0_0v (fun _ => activeSpan11) n677_0_0t6
private theorem n677_0_0j7 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨38,675,by decide,by decide⟩ : ℚ) (⟨23,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n677_0_0v (by simp) n677_0_0t7
private theorem n677_0_0j8 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨38,675,by decide,by decide⟩ : ℚ) (⟨23,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n677_0_0v (by simp) n677_0_0t8
private theorem n677_0_0j9 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨38,675,by decide,by decide⟩ : ℚ) (⟨23,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n677_0_0v (by simp) n677_0_0t9
private theorem n677_1_0j5 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨38,675,by decide,by decide⟩ : ℚ) (⟨9829,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n677_1_0v (by simp) n677_1_0t5
private theorem n677_2_2j5 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨9829,172800,by decide,by decide⟩ : ℚ) (⟨79057,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n677_2_2v (by simp) n677_2_2t5
private theorem n677_2_3j5 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨79057,1382400,by decide,by decide⟩ : ℚ) (⟨23,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n677_2_3v (by simp) n677_2_3t5
private theorem n677_1_1j5 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨9829,172800,by decide,by decide⟩ : ℚ) (⟨23,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n677_2_2j5 n677_2_3j5
private theorem n677_0_0j5 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨38,675,by decide,by decide⟩ : ℚ) (⟨23,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n677_1_0j5 n677_1_1j5
private theorem n677_0_0j4 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨38,675,by decide,by decide⟩ : ℚ) (⟨23,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion18.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue677_valid endpointValue678_valid endpointPass677_4
private theorem n677_0_0j10 : SpanFeatureComponent (atomOwner ⟨677,by decide⟩) 11 (⟨38,675,by decide,by decide⟩ : ℚ) (⟨23,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion239.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue677_valid endpointValue678_valid endpointPass677_10
theorem atomReplay677 : Numerics.SpanFeatureBounds (atomOwner ⟨677,by decide⟩) (atomSpan ⟨677,by decide⟩) (atomLeft ⟨677,by decide⟩) (atomRight ⟨677,by decide⟩) := by
  have hs : atomSpan ⟨677,by decide⟩ = 11 := by decide +kernel
  have hl : atomLeft ⟨677,by decide⟩ = (⟨38,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨677,by decide⟩ = (⟨23,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n677_0_0j0
  · exact n677_0_0j1
  · exact n677_0_0j2
  · exact n677_0_0j3
  · exact n677_0_0j4
  · exact n677_0_0j5
  · exact n677_0_0j6
  · exact n677_0_0j7
  · exact n677_0_0j8
  · exact n677_0_0j9
  · exact n677_0_0j10
private theorem n678_0_0j0 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨23,400,by decide,by decide⟩ : ℚ) (⟨317,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n678_0_0v (by simp) n678_0_0t0
private theorem n678_0_0j1 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨23,400,by decide,by decide⟩ : ℚ) (⟨317,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n678_0_0v (by simp) n678_0_0t1
private theorem n678_0_0j2 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨23,400,by decide,by decide⟩ : ℚ) (⟨317,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n678_0_0v (by simp) n678_0_0t2
private theorem n678_0_0j3 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨23,400,by decide,by decide⟩ : ℚ) (⟨317,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n678_0_0v (by simp) n678_0_0t3
private theorem n678_0_0j6 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨23,400,by decide,by decide⟩ : ℚ) (⟨317,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes11) n678_0_0v (fun _ => activeSpan11) n678_0_0t6
private theorem n678_0_0j7 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨23,400,by decide,by decide⟩ : ℚ) (⟨317,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n678_0_0v (by simp) n678_0_0t7
private theorem n678_0_0j8 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨23,400,by decide,by decide⟩ : ℚ) (⟨317,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n678_0_0v (by simp) n678_0_0t8
private theorem n678_0_0j9 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨23,400,by decide,by decide⟩ : ℚ) (⟨317,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n678_0_0v (by simp) n678_0_0t9
private theorem n678_1_0j5 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨23,400,by decide,by decide⟩ : ℚ) (⟨10043,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n678_1_0v (by simp) n678_1_0t5
private theorem n678_2_2j5 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨10043,172800,by decide,by decide⟩ : ℚ) (⟨2991,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n678_2_2v (by simp) n678_2_2t5
private theorem n678_2_3j5 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨2991,51200,by decide,by decide⟩ : ℚ) (⟨317,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n678_2_3v (by simp) n678_2_3t5
private theorem n678_1_1j5 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨10043,172800,by decide,by decide⟩ : ℚ) (⟨317,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n678_2_2j5 n678_2_3j5
private theorem n678_0_0j5 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨23,400,by decide,by decide⟩ : ℚ) (⟨317,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n678_1_0j5 n678_1_1j5
private theorem n678_0_0j4 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨23,400,by decide,by decide⟩ : ℚ) (⟨317,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion18.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue678_valid endpointValue679_valid endpointPass678_4
private theorem n678_0_0j10 : SpanFeatureComponent (atomOwner ⟨678,by decide⟩) 11 (⟨23,400,by decide,by decide⟩ : ℚ) (⟨317,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion239.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue678_valid endpointValue679_valid endpointPass678_10
theorem atomReplay678 : Numerics.SpanFeatureBounds (atomOwner ⟨678,by decide⟩) (atomSpan ⟨678,by decide⟩) (atomLeft ⟨678,by decide⟩) (atomRight ⟨678,by decide⟩) := by
  have hs : atomSpan ⟨678,by decide⟩ = 11 := by decide +kernel
  have hl : atomLeft ⟨678,by decide⟩ = (⟨23,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨678,by decide⟩ = (⟨317,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n678_0_0j0
  · exact n678_0_0j1
  · exact n678_0_0j2
  · exact n678_0_0j3
  · exact n678_0_0j4
  · exact n678_0_0j5
  · exact n678_0_0j6
  · exact n678_0_0j7
  · exact n678_0_0j8
  · exact n678_0_0j9
  · exact n678_0_0j10
private theorem n679_0_0j0 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨317,5400,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n679_0_0v (by simp) n679_0_0t0
private theorem n679_0_0j1 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨317,5400,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n679_0_0v (by simp) n679_0_0t1
private theorem n679_0_0j2 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨317,5400,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n679_0_0v (by simp) n679_0_0t2
private theorem n679_0_0j3 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨317,5400,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n679_0_0v (by simp) n679_0_0t3
private theorem n679_0_0j7 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨317,5400,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n679_0_0v (by simp) n679_0_0t7
private theorem n679_0_0j8 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨317,5400,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n679_0_0v (by simp) n679_0_0t8
private theorem n679_0_0j9 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨317,5400,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n679_0_0v (by simp) n679_0_0t9
private theorem n679_1_0j5 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨317,5400,by decide,by decide⟩ : ℚ) (⟨161,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n679_1_0v (by simp) n679_1_0t5
private theorem n679_1_0j6 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨317,5400,by decide,by decide⟩ : ℚ) (⟨161,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes11) n679_1_0v (fun _ => activeSpan11) n679_1_0t6
private theorem n679_1_1j6 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨161,2700,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes11) n679_1_1v (fun _ => activeSpan11) n679_1_1t6
private theorem n679_2_2j5 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨161,2700,by decide,by decide⟩ : ℚ) (⟨10351,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n679_2_2v (by simp) n679_2_2t5
private theorem n679_2_3j5 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨10351,172800,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n679_2_3v (by simp) n679_2_3t5
private theorem n679_1_1j5 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨161,2700,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n679_2_2j5 n679_2_3j5
private theorem n679_0_0j5 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨317,5400,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n679_1_0j5 n679_1_1j5
private theorem n679_0_0j6 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨317,5400,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n679_1_0j6 n679_1_1j6
private theorem n679_0_0j4 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨317,5400,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion18.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue679_valid endpointValue680_valid endpointPass679_4
private theorem n679_0_0j10 : SpanFeatureComponent (atomOwner ⟨679,by decide⟩) 11 (⟨317,5400,by decide,by decide⟩ : ℚ) (⟨3,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion239.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue679_valid endpointValue680_valid endpointPass679_10
theorem atomReplay679 : Numerics.SpanFeatureBounds (atomOwner ⟨679,by decide⟩) (atomSpan ⟨679,by decide⟩) (atomLeft ⟨679,by decide⟩) (atomRight ⟨679,by decide⟩) := by
  have hs : atomSpan ⟨679,by decide⟩ = 11 := by decide +kernel
  have hl : atomLeft ⟨679,by decide⟩ = (⟨317,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨679,by decide⟩ = (⟨3,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n679_0_0j0
  · exact n679_0_0j1
  · exact n679_0_0j2
  · exact n679_0_0j3
  · exact n679_0_0j4
  · exact n679_0_0j5
  · exact n679_0_0j6
  · exact n679_0_0j7
  · exact n679_0_0j8
  · exact n679_0_0j9
  · exact n679_0_0j10
private theorem n680_0_0j0 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨3,50,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n680_0_0v (by simp) n680_0_0t0
private theorem n680_0_0j1 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨3,50,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n680_0_0v (by simp) n680_0_0t1
private theorem n680_0_0j2 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨3,50,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n680_0_0v (by simp) n680_0_0t2
private theorem n680_0_0j3 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨3,50,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n680_0_0v (by simp) n680_0_0t3
private theorem n680_0_0j7 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨3,50,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n680_0_0v (by simp) n680_0_0t7
private theorem n680_0_0j8 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨3,50,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n680_0_0v (by simp) n680_0_0t8
private theorem n680_0_0j9 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨3,50,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n680_0_0v (by simp) n680_0_0t9
private theorem n680_1_0j5 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨3,50,by decide,by decide⟩ : ℚ) (⟨163,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n680_1_0v (by simp) n680_1_0t5
private theorem n680_1_0j6 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨3,50,by decide,by decide⟩ : ℚ) (⟨163,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes12) n680_1_0v (fun _ => activeSpan12) n680_1_0t6
private theorem n680_1_1j6 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨163,2700,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes12) n680_1_1v (fun _ => activeSpan12) n680_1_1t6
private theorem n680_2_2j5 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨163,2700,by decide,by decide⟩ : ℚ) (⟨389,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n680_2_2v (by simp) n680_2_2t5
private theorem n680_3_6j5 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨389,6400,by decide,by decide⟩ : ℚ) (⟨16873,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n680_3_6v (by simp) n680_3_6t5
private theorem n680_3_7j5 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨16873,276480,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n680_3_7v (by simp) n680_3_7t5
private theorem n680_2_3j5 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨389,6400,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n680_3_6j5 n680_3_7j5
private theorem n680_1_1j5 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨163,2700,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n680_2_2j5 n680_2_3j5
private theorem n680_0_0j5 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨3,50,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n680_1_0j5 n680_1_1j5
private theorem n680_0_0j6 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨3,50,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n680_1_0j6 n680_1_1j6
private theorem n680_0_0j4 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨3,50,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion19.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue680_valid endpointValue681_valid endpointPass680_4
private theorem n680_0_0j10 : SpanFeatureComponent (atomOwner ⟨680,by decide⟩) 12 (⟨3,50,by decide,by decide⟩ : ℚ) (⟨331,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion240.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue680_valid endpointValue681_valid endpointPass680_10
theorem atomReplay680 : Numerics.SpanFeatureBounds (atomOwner ⟨680,by decide⟩) (atomSpan ⟨680,by decide⟩) (atomLeft ⟨680,by decide⟩) (atomRight ⟨680,by decide⟩) := by
  have hs : atomSpan ⟨680,by decide⟩ = 12 := by decide +kernel
  have hl : atomLeft ⟨680,by decide⟩ = (⟨3,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨680,by decide⟩ = (⟨331,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n680_0_0j0
  · exact n680_0_0j1
  · exact n680_0_0j2
  · exact n680_0_0j3
  · exact n680_0_0j4
  · exact n680_0_0j5
  · exact n680_0_0j6
  · exact n680_0_0j7
  · exact n680_0_0j8
  · exact n680_0_0j9
  · exact n680_0_0j10
private theorem n681_0_0j0 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨331,5400,by decide,by decide⟩ : ℚ) (⟨1,16,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n681_0_0v (by simp) n681_0_0t0
private theorem n681_0_0j1 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨331,5400,by decide,by decide⟩ : ℚ) (⟨1,16,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n681_0_0v (by simp) n681_0_0t1
private theorem n681_0_0j2 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨331,5400,by decide,by decide⟩ : ℚ) (⟨1,16,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n681_0_0v (by simp) n681_0_0t2
private theorem n681_0_0j3 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨331,5400,by decide,by decide⟩ : ℚ) (⟨1,16,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n681_0_0v (by simp) n681_0_0t3
private theorem n681_0_0j6 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨331,5400,by decide,by decide⟩ : ℚ) (⟨1,16,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes12) n681_0_0v (fun _ => activeSpan12) n681_0_0t6
private theorem n681_0_0j7 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨331,5400,by decide,by decide⟩ : ℚ) (⟨1,16,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n681_0_0v (by simp) n681_0_0t7
private theorem n681_0_0j8 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨331,5400,by decide,by decide⟩ : ℚ) (⟨1,16,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n681_0_0v (by simp) n681_0_0t8
private theorem n681_0_0j9 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨331,5400,by decide,by decide⟩ : ℚ) (⟨1,16,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n681_0_0v (by simp) n681_0_0t9
private theorem n681_1_0j5 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨331,5400,by decide,by decide⟩ : ℚ) (⟨10693,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n681_1_0v (by simp) n681_1_0t5
private theorem n681_2_2j5 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨10693,172800,by decide,by decide⟩ : ℚ) (⟨85969,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n681_2_2v (by simp) n681_2_2t5
private theorem n681_2_3j5 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨85969,1382400,by decide,by decide⟩ : ℚ) (⟨1,16,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n681_2_3v (by simp) n681_2_3t5
private theorem n681_1_1j5 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨10693,172800,by decide,by decide⟩ : ℚ) (⟨1,16,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n681_2_2j5 n681_2_3j5
private theorem n681_0_0j5 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨331,5400,by decide,by decide⟩ : ℚ) (⟨1,16,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n681_1_0j5 n681_1_1j5
private theorem n681_0_0j4 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨331,5400,by decide,by decide⟩ : ℚ) (⟨1,16,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion19.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue681_valid endpointValue682_valid endpointPass681_4
private theorem n681_0_0j10 : SpanFeatureComponent (atomOwner ⟨681,by decide⟩) 12 (⟨331,5400,by decide,by decide⟩ : ℚ) (⟨1,16,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion240.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue681_valid endpointValue682_valid endpointPass681_10
theorem atomReplay681 : Numerics.SpanFeatureBounds (atomOwner ⟨681,by decide⟩) (atomSpan ⟨681,by decide⟩) (atomLeft ⟨681,by decide⟩) (atomRight ⟨681,by decide⟩) := by
  have hs : atomSpan ⟨681,by decide⟩ = 12 := by decide +kernel
  have hl : atomLeft ⟨681,by decide⟩ = (⟨331,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨681,by decide⟩ = (⟨1,16,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n681_0_0j0
  · exact n681_0_0j1
  · exact n681_0_0j2
  · exact n681_0_0j3
  · exact n681_0_0j4
  · exact n681_0_0j5
  · exact n681_0_0j6
  · exact n681_0_0j7
  · exact n681_0_0j8
  · exact n681_0_0j9
  · exact n681_0_0j10
private theorem n682_0_0j0 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨1,16,by decide,by decide⟩ : ℚ) (⟨43,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n682_0_0v (by simp) n682_0_0t0
private theorem n682_0_0j1 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨1,16,by decide,by decide⟩ : ℚ) (⟨43,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n682_0_0v (by simp) n682_0_0t1
private theorem n682_0_0j2 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨1,16,by decide,by decide⟩ : ℚ) (⟨43,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n682_0_0v (by simp) n682_0_0t2
private theorem n682_0_0j3 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨1,16,by decide,by decide⟩ : ℚ) (⟨43,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n682_0_0v (by simp) n682_0_0t3
private theorem n682_0_0j6 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨1,16,by decide,by decide⟩ : ℚ) (⟨43,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes12) n682_0_0v (fun _ => activeSpan12) n682_0_0t6
private theorem n682_0_0j7 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨1,16,by decide,by decide⟩ : ℚ) (⟨43,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n682_0_0v (by simp) n682_0_0t7
private theorem n682_0_0j8 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨1,16,by decide,by decide⟩ : ℚ) (⟨43,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n682_0_0v (by simp) n682_0_0t8
private theorem n682_0_0j9 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨1,16,by decide,by decide⟩ : ℚ) (⟨43,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n682_0_0v (by simp) n682_0_0t9
private theorem n682_1_0j5 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨1,16,by decide,by decide⟩ : ℚ) (⟨10907,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n682_1_0v (by simp) n682_1_0t5
private theorem n682_2_2j5 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨10907,172800,by decide,by decide⟩ : ℚ) (⟨3247,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n682_2_2v (by simp) n682_2_2t5
private theorem n682_2_3j5 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨3247,51200,by decide,by decide⟩ : ℚ) (⟨43,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n682_2_3v (by simp) n682_2_3t5
private theorem n682_1_1j5 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨10907,172800,by decide,by decide⟩ : ℚ) (⟨43,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n682_2_2j5 n682_2_3j5
private theorem n682_0_0j5 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨1,16,by decide,by decide⟩ : ℚ) (⟨43,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n682_1_0j5 n682_1_1j5
private theorem n682_0_0j4 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨1,16,by decide,by decide⟩ : ℚ) (⟨43,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion19.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue682_valid endpointValue683_valid endpointPass682_4
private theorem n682_0_0j10 : SpanFeatureComponent (atomOwner ⟨682,by decide⟩) 12 (⟨1,16,by decide,by decide⟩ : ℚ) (⟨43,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion240.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue682_valid endpointValue683_valid endpointPass682_10
theorem atomReplay682 : Numerics.SpanFeatureBounds (atomOwner ⟨682,by decide⟩) (atomSpan ⟨682,by decide⟩) (atomLeft ⟨682,by decide⟩) (atomRight ⟨682,by decide⟩) := by
  have hs : atomSpan ⟨682,by decide⟩ = 12 := by decide +kernel
  have hl : atomLeft ⟨682,by decide⟩ = (⟨1,16,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨682,by decide⟩ = (⟨43,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n682_0_0j0
  · exact n682_0_0j1
  · exact n682_0_0j2
  · exact n682_0_0j3
  · exact n682_0_0j4
  · exact n682_0_0j5
  · exact n682_0_0j6
  · exact n682_0_0j7
  · exact n682_0_0j8
  · exact n682_0_0j9
  · exact n682_0_0j10
private theorem n683_0_0j0 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨43,675,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n683_0_0v (by simp) n683_0_0t0
private theorem n683_0_0j1 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨43,675,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n683_0_0v (by simp) n683_0_0t1
private theorem n683_0_0j2 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨43,675,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n683_0_0v (by simp) n683_0_0t2
private theorem n683_0_0j3 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨43,675,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n683_0_0v (by simp) n683_0_0t3
private theorem n683_0_0j7 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨43,675,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n683_0_0v (by simp) n683_0_0t7
private theorem n683_0_0j8 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨43,675,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n683_0_0v (by simp) n683_0_0t8
private theorem n683_0_0j9 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨43,675,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n683_0_0v (by simp) n683_0_0t9
private theorem n683_1_0j5 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨43,675,by decide,by decide⟩ : ℚ) (⟨349,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n683_1_0v (by simp) n683_1_0t5
private theorem n683_1_0j6 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨43,675,by decide,by decide⟩ : ℚ) (⟨349,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes12) n683_1_0v (fun _ => activeSpan12) n683_1_0t6
private theorem n683_1_1j6 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨349,5400,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes12) n683_1_1v (fun _ => activeSpan12) n683_1_1t6
private theorem n683_2_2j5 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨349,5400,by decide,by decide⟩ : ℚ) (⟨2243,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n683_2_2v (by simp) n683_2_2t5
private theorem n683_2_3j5 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨2243,34560,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n683_2_3v (by simp) n683_2_3t5
private theorem n683_1_1j5 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨349,5400,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n683_2_2j5 n683_2_3j5
private theorem n683_0_0j5 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨43,675,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n683_1_0j5 n683_1_1j5
private theorem n683_0_0j6 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨43,675,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n683_1_0j6 n683_1_1j6
private theorem n683_0_0j4 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨43,675,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion19.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue683_valid endpointValue684_valid endpointPass683_4
private theorem n683_0_0j10 : SpanFeatureComponent (atomOwner ⟨683,by decide⟩) 12 (⟨43,675,by decide,by decide⟩ : ℚ) (⟨13,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion240.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue683_valid endpointValue684_valid endpointPass683_10
theorem atomReplay683 : Numerics.SpanFeatureBounds (atomOwner ⟨683,by decide⟩) (atomSpan ⟨683,by decide⟩) (atomLeft ⟨683,by decide⟩) (atomRight ⟨683,by decide⟩) := by
  have hs : atomSpan ⟨683,by decide⟩ = 12 := by decide +kernel
  have hl : atomLeft ⟨683,by decide⟩ = (⟨43,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨683,by decide⟩ = (⟨13,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n683_0_0j0
  · exact n683_0_0j1
  · exact n683_0_0j2
  · exact n683_0_0j3
  · exact n683_0_0j4
  · exact n683_0_0j5
  · exact n683_0_0j6
  · exact n683_0_0j7
  · exact n683_0_0j8
  · exact n683_0_0j9
  · exact n683_0_0j10
private theorem n684_0_0j0 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨13,200,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n684_0_0v (by simp) n684_0_0t0
private theorem n684_0_0j1 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨13,200,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n684_0_0v (by simp) n684_0_0t1
private theorem n684_0_0j2 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨13,200,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n684_0_0v (by simp) n684_0_0t2
private theorem n684_0_0j3 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨13,200,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n684_0_0v (by simp) n684_0_0t3
private theorem n684_0_0j7 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨13,200,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n684_0_0v (by simp) n684_0_0t7
private theorem n684_0_0j8 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨13,200,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n684_0_0v (by simp) n684_0_0t8
private theorem n684_0_0j9 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨13,200,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n684_0_0v (by simp) n684_0_0t9
private theorem n684_1_0j5 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨13,200,by decide,by decide⟩ : ℚ) (⟨353,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n684_1_0v (by simp) n684_1_0t5
private theorem n684_1_0j6 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨13,200,by decide,by decide⟩ : ℚ) (⟨353,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes13) n684_1_0v (fun _ => activeSpan13) n684_1_0t6
private theorem n684_1_1j6 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨353,5400,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes13) n684_1_1v (fun _ => activeSpan13) n684_1_1t6
private theorem n684_2_2j5 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨353,5400,by decide,by decide⟩ : ℚ) (⟨421,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n684_2_2v (by simp) n684_2_2t5
private theorem n684_2_3j5 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨421,6400,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n684_2_3v (by simp) n684_2_3t5
private theorem n684_1_1j5 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨353,5400,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n684_2_2j5 n684_2_3j5
private theorem n684_0_0j5 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨13,200,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n684_1_0j5 n684_1_1j5
private theorem n684_0_0j6 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨13,200,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n684_1_0j6 n684_1_1j6
private theorem n684_0_0j4 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨13,200,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion20.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue684_valid endpointValue685_valid endpointPass684_4
private theorem n684_0_0j10 : SpanFeatureComponent (atomOwner ⟨684,by decide⟩) 13 (⟨13,200,by decide,by decide⟩ : ℚ) (⟨179,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion241.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue684_valid endpointValue685_valid endpointPass684_10
theorem atomReplay684 : Numerics.SpanFeatureBounds (atomOwner ⟨684,by decide⟩) (atomSpan ⟨684,by decide⟩) (atomLeft ⟨684,by decide⟩) (atomRight ⟨684,by decide⟩) := by
  have hs : atomSpan ⟨684,by decide⟩ = 13 := by decide +kernel
  have hl : atomLeft ⟨684,by decide⟩ = (⟨13,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨684,by decide⟩ = (⟨179,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n684_0_0j0
  · exact n684_0_0j1
  · exact n684_0_0j2
  · exact n684_0_0j3
  · exact n684_0_0j4
  · exact n684_0_0j5
  · exact n684_0_0j6
  · exact n684_0_0j7
  · exact n684_0_0j8
  · exact n684_0_0j9
  · exact n684_0_0j10
private theorem n685_0_0j0 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨179,2700,by decide,by decide⟩ : ℚ) (⟨27,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n685_0_0v (by simp) n685_0_0t0
private theorem n685_0_0j1 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨179,2700,by decide,by decide⟩ : ℚ) (⟨27,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n685_0_0v (by simp) n685_0_0t1
private theorem n685_0_0j2 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨179,2700,by decide,by decide⟩ : ℚ) (⟨27,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n685_0_0v (by simp) n685_0_0t2
private theorem n685_0_0j3 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨179,2700,by decide,by decide⟩ : ℚ) (⟨27,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n685_0_0v (by simp) n685_0_0t3
private theorem n685_0_0j6 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨179,2700,by decide,by decide⟩ : ℚ) (⟨27,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes13) n685_0_0v (fun _ => activeSpan13) n685_0_0t6
private theorem n685_0_0j7 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨179,2700,by decide,by decide⟩ : ℚ) (⟨27,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n685_0_0v (by simp) n685_0_0t7
private theorem n685_0_0j8 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨179,2700,by decide,by decide⟩ : ℚ) (⟨27,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n685_0_0v (by simp) n685_0_0t8
private theorem n685_0_0j9 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨179,2700,by decide,by decide⟩ : ℚ) (⟨27,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n685_0_0v (by simp) n685_0_0t9
private theorem n685_1_0j5 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨179,2700,by decide,by decide⟩ : ℚ) (⟨11557,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n685_1_0v (by simp) n685_1_0t5
private theorem n685_2_2j5 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨11557,172800,by decide,by decide⟩ : ℚ) (⟨92881,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n685_2_2v (by simp) n685_2_2t5
private theorem n685_2_3j5 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨92881,1382400,by decide,by decide⟩ : ℚ) (⟨27,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n685_2_3v (by simp) n685_2_3t5
private theorem n685_1_1j5 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨11557,172800,by decide,by decide⟩ : ℚ) (⟨27,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n685_2_2j5 n685_2_3j5
private theorem n685_0_0j5 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨179,2700,by decide,by decide⟩ : ℚ) (⟨27,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n685_1_0j5 n685_1_1j5
private theorem n685_0_0j4 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨179,2700,by decide,by decide⟩ : ℚ) (⟨27,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion20.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue685_valid endpointValue686_valid endpointPass685_4
private theorem n685_0_0j10 : SpanFeatureComponent (atomOwner ⟨685,by decide⟩) 13 (⟨179,2700,by decide,by decide⟩ : ℚ) (⟨27,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion241.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue685_valid endpointValue686_valid endpointPass685_10
theorem atomReplay685 : Numerics.SpanFeatureBounds (atomOwner ⟨685,by decide⟩) (atomSpan ⟨685,by decide⟩) (atomLeft ⟨685,by decide⟩) (atomRight ⟨685,by decide⟩) := by
  have hs : atomSpan ⟨685,by decide⟩ = 13 := by decide +kernel
  have hl : atomLeft ⟨685,by decide⟩ = (⟨179,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨685,by decide⟩ = (⟨27,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n685_0_0j0
  · exact n685_0_0j1
  · exact n685_0_0j2
  · exact n685_0_0j3
  · exact n685_0_0j4
  · exact n685_0_0j5
  · exact n685_0_0j6
  · exact n685_0_0j7
  · exact n685_0_0j8
  · exact n685_0_0j9
  · exact n685_0_0j10
private theorem n686_0_0j0 : SpanFeatureComponent (atomOwner ⟨686,by decide⟩) 13 (⟨27,400,by decide,by decide⟩ : ℚ) (⟨371,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n686_0_0v (by simp) n686_0_0t0
private theorem n686_0_0j1 : SpanFeatureComponent (atomOwner ⟨686,by decide⟩) 13 (⟨27,400,by decide,by decide⟩ : ℚ) (⟨371,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n686_0_0v (by simp) n686_0_0t1
private theorem n686_0_0j2 : SpanFeatureComponent (atomOwner ⟨686,by decide⟩) 13 (⟨27,400,by decide,by decide⟩ : ℚ) (⟨371,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n686_0_0v (by simp) n686_0_0t2
private theorem n686_0_0j3 : SpanFeatureComponent (atomOwner ⟨686,by decide⟩) 13 (⟨27,400,by decide,by decide⟩ : ℚ) (⟨371,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n686_0_0v (by simp) n686_0_0t3
private theorem n686_0_0j6 : SpanFeatureComponent (atomOwner ⟨686,by decide⟩) 13 (⟨27,400,by decide,by decide⟩ : ℚ) (⟨371,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes13) n686_0_0v (fun _ => activeSpan13) n686_0_0t6
private theorem n686_0_0j7 : SpanFeatureComponent (atomOwner ⟨686,by decide⟩) 13 (⟨27,400,by decide,by decide⟩ : ℚ) (⟨371,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n686_0_0v (by simp) n686_0_0t7
private theorem n686_0_0j8 : SpanFeatureComponent (atomOwner ⟨686,by decide⟩) 13 (⟨27,400,by decide,by decide⟩ : ℚ) (⟨371,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n686_0_0v (by simp) n686_0_0t8
private theorem n686_0_0j9 : SpanFeatureComponent (atomOwner ⟨686,by decide⟩) 13 (⟨27,400,by decide,by decide⟩ : ℚ) (⟨371,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n686_0_0v (by simp) n686_0_0t9
private theorem n686_1_0j5 : SpanFeatureComponent (atomOwner ⟨686,by decide⟩) 13 (⟨27,400,by decide,by decide⟩ : ℚ) (⟨11771,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n686_1_0v (by simp) n686_1_0t5
private theorem n686_1_1j5 : SpanFeatureComponent (atomOwner ⟨686,by decide⟩) 13 (⟨11771,172800,by decide,by decide⟩ : ℚ) (⟨371,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n686_1_1v (by simp) n686_1_1t5
private theorem n686_0_0j5 : SpanFeatureComponent (atomOwner ⟨686,by decide⟩) 13 (⟨27,400,by decide,by decide⟩ : ℚ) (⟨371,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n686_1_0j5 n686_1_1j5
private theorem n686_0_0j4 : SpanFeatureComponent (atomOwner ⟨686,by decide⟩) 13 (⟨27,400,by decide,by decide⟩ : ℚ) (⟨371,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion20.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue686_valid endpointValue687_valid endpointPass686_4
private theorem n686_0_0j10 : SpanFeatureComponent (atomOwner ⟨686,by decide⟩) 13 (⟨27,400,by decide,by decide⟩ : ℚ) (⟨371,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion241.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue686_valid endpointValue687_valid endpointPass686_10
theorem atomReplay686 : Numerics.SpanFeatureBounds (atomOwner ⟨686,by decide⟩) (atomSpan ⟨686,by decide⟩) (atomLeft ⟨686,by decide⟩) (atomRight ⟨686,by decide⟩) := by
  have hs : atomSpan ⟨686,by decide⟩ = 13 := by decide +kernel
  have hl : atomLeft ⟨686,by decide⟩ = (⟨27,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨686,by decide⟩ = (⟨371,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n686_0_0j0
  · exact n686_0_0j1
  · exact n686_0_0j2
  · exact n686_0_0j3
  · exact n686_0_0j4
  · exact n686_0_0j5
  · exact n686_0_0j6
  · exact n686_0_0j7
  · exact n686_0_0j8
  · exact n686_0_0j9
  · exact n686_0_0j10
private theorem n687_0_0j0 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨371,5400,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n687_0_0v (by simp) n687_0_0t0
private theorem n687_0_0j1 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨371,5400,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n687_0_0v (by simp) n687_0_0t1
private theorem n687_0_0j2 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨371,5400,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n687_0_0v (by simp) n687_0_0t2
private theorem n687_0_0j3 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨371,5400,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n687_0_0v (by simp) n687_0_0t3
private theorem n687_0_0j7 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨371,5400,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n687_0_0v (by simp) n687_0_0t7
private theorem n687_0_0j8 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨371,5400,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n687_0_0v (by simp) n687_0_0t8
private theorem n687_0_0j9 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨371,5400,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n687_0_0v (by simp) n687_0_0t9
private theorem n687_1_0j5 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨371,5400,by decide,by decide⟩ : ℚ) (⟨47,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n687_1_0v (by simp) n687_1_0t5
private theorem n687_1_0j6 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨371,5400,by decide,by decide⟩ : ℚ) (⟨47,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes13) n687_1_0v (fun _ => activeSpan13) n687_1_0t6
private theorem n687_1_1j6 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨47,675,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes13) n687_1_1v (fun _ => activeSpan13) n687_1_1t6
private theorem n687_2_2j5 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨47,675,by decide,by decide⟩ : ℚ) (⟨12079,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n687_2_2v (by simp) n687_2_2t5
private theorem n687_2_3j5 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨12079,172800,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n687_2_3v (by simp) n687_2_3t5
private theorem n687_1_1j5 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨47,675,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n687_2_2j5 n687_2_3j5
private theorem n687_0_0j5 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨371,5400,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n687_1_0j5 n687_1_1j5
private theorem n687_0_0j6 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨371,5400,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n687_1_0j6 n687_1_1j6
private theorem n687_0_0j4 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨371,5400,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion20.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue687_valid endpointValue688_valid endpointPass687_4
private theorem n687_0_0j10 : SpanFeatureComponent (atomOwner ⟨687,by decide⟩) 13 (⟨371,5400,by decide,by decide⟩ : ℚ) (⟨7,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion241.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue687_valid endpointValue688_valid endpointPass687_10
theorem atomReplay687 : Numerics.SpanFeatureBounds (atomOwner ⟨687,by decide⟩) (atomSpan ⟨687,by decide⟩) (atomLeft ⟨687,by decide⟩) (atomRight ⟨687,by decide⟩) := by
  have hs : atomSpan ⟨687,by decide⟩ = 13 := by decide +kernel
  have hl : atomLeft ⟨687,by decide⟩ = (⟨371,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨687,by decide⟩ = (⟨7,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n687_0_0j0
  · exact n687_0_0j1
  · exact n687_0_0j2
  · exact n687_0_0j3
  · exact n687_0_0j4
  · exact n687_0_0j5
  · exact n687_0_0j6
  · exact n687_0_0j7
  · exact n687_0_0j8
  · exact n687_0_0j9
  · exact n687_0_0j10
private theorem n688_0_0j0 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n688_0_0v (by simp) n688_0_0t0
private theorem n688_0_0j1 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n688_0_0v (by simp) n688_0_0t1
private theorem n688_0_0j2 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n688_0_0v (by simp) n688_0_0t2
private theorem n688_0_0j3 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n688_0_0v (by simp) n688_0_0t3
private theorem n688_0_0j7 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n688_0_0v (by simp) n688_0_0t7
private theorem n688_0_0j8 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n688_0_0v (by simp) n688_0_0t8
private theorem n688_0_0j9 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n688_0_0v (by simp) n688_0_0t9
private theorem n688_1_0j5 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨19,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n688_1_0v (by simp) n688_1_0t5
private theorem n688_2_0j6 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨12113,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes14) n688_2_0v (fun _ => activeSpan14) n688_2_0t6
private theorem n688_2_1j6 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨12113,172800,by decide,by decide⟩ : ℚ) (⟨19,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes14) n688_2_1v (fun _ => activeSpan14) n688_2_1t6
private theorem n688_1_0j6 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨19,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n688_2_0j6 n688_2_1j6
private theorem n688_1_1j6 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨19,270,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes14) n688_1_1v (fun _ => activeSpan14) n688_1_1t6
private theorem n688_2_2j5 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨19,270,by decide,by decide⟩ : ℚ) (⟨453,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n688_2_2v (by simp) n688_2_2t5
private theorem n688_2_3j5 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨453,6400,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n688_2_3v (by simp) n688_2_3t5
private theorem n688_1_1j5 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨19,270,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n688_2_2j5 n688_2_3j5
private theorem n688_0_0j5 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n688_1_0j5 n688_1_1j5
private theorem n688_0_0j6 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n688_1_0j6 n688_1_1j6
private theorem n688_0_0j4 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion21.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue688_valid endpointValue689_valid endpointPass688_4
private theorem n688_0_0j10 : SpanFeatureComponent (atomOwner ⟨688,by decide⟩) 14 (⟨7,100,by decide,by decide⟩ : ℚ) (⟨77,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion242.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue688_valid endpointValue689_valid endpointPass688_10
theorem atomReplay688 : Numerics.SpanFeatureBounds (atomOwner ⟨688,by decide⟩) (atomSpan ⟨688,by decide⟩) (atomLeft ⟨688,by decide⟩) (atomRight ⟨688,by decide⟩) := by
  have hs : atomSpan ⟨688,by decide⟩ = 14 := by decide +kernel
  have hl : atomLeft ⟨688,by decide⟩ = (⟨7,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨688,by decide⟩ = (⟨77,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n688_0_0j0
  · exact n688_0_0j1
  · exact n688_0_0j2
  · exact n688_0_0j3
  · exact n688_0_0j4
  · exact n688_0_0j5
  · exact n688_0_0j6
  · exact n688_0_0j7
  · exact n688_0_0j8
  · exact n688_0_0j9
  · exact n688_0_0j10
private theorem n689_0_0j0 : SpanFeatureComponent (atomOwner ⟨689,by decide⟩) 14 (⟨77,1080,by decide,by decide⟩ : ℚ) (⟨29,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n689_0_0v (by simp) n689_0_0t0
private theorem n689_0_0j1 : SpanFeatureComponent (atomOwner ⟨689,by decide⟩) 14 (⟨77,1080,by decide,by decide⟩ : ℚ) (⟨29,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n689_0_0v (by simp) n689_0_0t1
private theorem n689_0_0j2 : SpanFeatureComponent (atomOwner ⟨689,by decide⟩) 14 (⟨77,1080,by decide,by decide⟩ : ℚ) (⟨29,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n689_0_0v (by simp) n689_0_0t2
private theorem n689_0_0j3 : SpanFeatureComponent (atomOwner ⟨689,by decide⟩) 14 (⟨77,1080,by decide,by decide⟩ : ℚ) (⟨29,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n689_0_0v (by simp) n689_0_0t3
private theorem n689_0_0j6 : SpanFeatureComponent (atomOwner ⟨689,by decide⟩) 14 (⟨77,1080,by decide,by decide⟩ : ℚ) (⟨29,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes14) n689_0_0v (fun _ => activeSpan14) n689_0_0t6
private theorem n689_0_0j7 : SpanFeatureComponent (atomOwner ⟨689,by decide⟩) 14 (⟨77,1080,by decide,by decide⟩ : ℚ) (⟨29,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n689_0_0v (by simp) n689_0_0t7
private theorem n689_0_0j8 : SpanFeatureComponent (atomOwner ⟨689,by decide⟩) 14 (⟨77,1080,by decide,by decide⟩ : ℚ) (⟨29,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n689_0_0v (by simp) n689_0_0t8
private theorem n689_0_0j9 : SpanFeatureComponent (atomOwner ⟨689,by decide⟩) 14 (⟨77,1080,by decide,by decide⟩ : ℚ) (⟨29,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n689_0_0v (by simp) n689_0_0t9
private theorem n689_1_0j5 : SpanFeatureComponent (atomOwner ⟨689,by decide⟩) 14 (⟨77,1080,by decide,by decide⟩ : ℚ) (⟨12421,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n689_1_0v (by simp) n689_1_0t5
private theorem n689_1_1j5 : SpanFeatureComponent (atomOwner ⟨689,by decide⟩) 14 (⟨12421,172800,by decide,by decide⟩ : ℚ) (⟨29,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n689_1_1v (by simp) n689_1_1t5
private theorem n689_0_0j5 : SpanFeatureComponent (atomOwner ⟨689,by decide⟩) 14 (⟨77,1080,by decide,by decide⟩ : ℚ) (⟨29,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n689_1_0j5 n689_1_1j5
private theorem n689_0_0j4 : SpanFeatureComponent (atomOwner ⟨689,by decide⟩) 14 (⟨77,1080,by decide,by decide⟩ : ℚ) (⟨29,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion21.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue689_valid endpointValue690_valid endpointPass689_4
private theorem n689_0_0j10 : SpanFeatureComponent (atomOwner ⟨689,by decide⟩) 14 (⟨77,1080,by decide,by decide⟩ : ℚ) (⟨29,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion242.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue689_valid endpointValue690_valid endpointPass689_10
theorem atomReplay689 : Numerics.SpanFeatureBounds (atomOwner ⟨689,by decide⟩) (atomSpan ⟨689,by decide⟩) (atomLeft ⟨689,by decide⟩) (atomRight ⟨689,by decide⟩) := by
  have hs : atomSpan ⟨689,by decide⟩ = 14 := by decide +kernel
  have hl : atomLeft ⟨689,by decide⟩ = (⟨77,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨689,by decide⟩ = (⟨29,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n689_0_0j0
  · exact n689_0_0j1
  · exact n689_0_0j2
  · exact n689_0_0j3
  · exact n689_0_0j4
  · exact n689_0_0j5
  · exact n689_0_0j6
  · exact n689_0_0j7
  · exact n689_0_0j8
  · exact n689_0_0j9
  · exact n689_0_0j10
private theorem n690_0_0j0 : SpanFeatureComponent (atomOwner ⟨690,by decide⟩) 14 (⟨29,400,by decide,by decide⟩ : ℚ) (⟨199,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n690_0_0v (by simp) n690_0_0t0
private theorem n690_0_0j1 : SpanFeatureComponent (atomOwner ⟨690,by decide⟩) 14 (⟨29,400,by decide,by decide⟩ : ℚ) (⟨199,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n690_0_0v (by simp) n690_0_0t1
private theorem n690_0_0j2 : SpanFeatureComponent (atomOwner ⟨690,by decide⟩) 14 (⟨29,400,by decide,by decide⟩ : ℚ) (⟨199,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n690_0_0v (by simp) n690_0_0t2
private theorem n690_0_0j3 : SpanFeatureComponent (atomOwner ⟨690,by decide⟩) 14 (⟨29,400,by decide,by decide⟩ : ℚ) (⟨199,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n690_0_0v (by simp) n690_0_0t3
private theorem n690_0_0j6 : SpanFeatureComponent (atomOwner ⟨690,by decide⟩) 14 (⟨29,400,by decide,by decide⟩ : ℚ) (⟨199,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes14) n690_0_0v (fun _ => activeSpan14) n690_0_0t6
private theorem n690_0_0j7 : SpanFeatureComponent (atomOwner ⟨690,by decide⟩) 14 (⟨29,400,by decide,by decide⟩ : ℚ) (⟨199,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n690_0_0v (by simp) n690_0_0t7
private theorem n690_0_0j8 : SpanFeatureComponent (atomOwner ⟨690,by decide⟩) 14 (⟨29,400,by decide,by decide⟩ : ℚ) (⟨199,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n690_0_0v (by simp) n690_0_0t8
private theorem n690_0_0j9 : SpanFeatureComponent (atomOwner ⟨690,by decide⟩) 14 (⟨29,400,by decide,by decide⟩ : ℚ) (⟨199,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n690_0_0v (by simp) n690_0_0t9
private theorem n690_1_0j5 : SpanFeatureComponent (atomOwner ⟨690,by decide⟩) 14 (⟨29,400,by decide,by decide⟩ : ℚ) (⟨2527,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n690_1_0v (by simp) n690_1_0t5
private theorem n690_1_1j5 : SpanFeatureComponent (atomOwner ⟨690,by decide⟩) 14 (⟨2527,34560,by decide,by decide⟩ : ℚ) (⟨199,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n690_1_1v (by simp) n690_1_1t5
private theorem n690_0_0j5 : SpanFeatureComponent (atomOwner ⟨690,by decide⟩) 14 (⟨29,400,by decide,by decide⟩ : ℚ) (⟨199,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n690_1_0j5 n690_1_1j5
private theorem n690_0_0j4 : SpanFeatureComponent (atomOwner ⟨690,by decide⟩) 14 (⟨29,400,by decide,by decide⟩ : ℚ) (⟨199,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion21.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue690_valid endpointValue691_valid endpointPass690_4
private theorem n690_0_0j10 : SpanFeatureComponent (atomOwner ⟨690,by decide⟩) 14 (⟨29,400,by decide,by decide⟩ : ℚ) (⟨199,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion242.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue690_valid endpointValue691_valid endpointPass690_10
theorem atomReplay690 : Numerics.SpanFeatureBounds (atomOwner ⟨690,by decide⟩) (atomSpan ⟨690,by decide⟩) (atomLeft ⟨690,by decide⟩) (atomRight ⟨690,by decide⟩) := by
  have hs : atomSpan ⟨690,by decide⟩ = 14 := by decide +kernel
  have hl : atomLeft ⟨690,by decide⟩ = (⟨29,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨690,by decide⟩ = (⟨199,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n690_0_0j0
  · exact n690_0_0j1
  · exact n690_0_0j2
  · exact n690_0_0j3
  · exact n690_0_0j4
  · exact n690_0_0j5
  · exact n690_0_0j6
  · exact n690_0_0j7
  · exact n690_0_0j8
  · exact n690_0_0j9
  · exact n690_0_0j10
private theorem n691_0_0j0 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨199,2700,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n691_0_0v (by simp) n691_0_0t0
private theorem n691_0_0j1 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨199,2700,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n691_0_0v (by simp) n691_0_0t1
private theorem n691_0_0j2 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨199,2700,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n691_0_0v (by simp) n691_0_0t2
private theorem n691_0_0j3 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨199,2700,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n691_0_0v (by simp) n691_0_0t3
private theorem n691_0_0j7 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨199,2700,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n691_0_0v (by simp) n691_0_0t7
private theorem n691_0_0j8 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨199,2700,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n691_0_0v (by simp) n691_0_0t8
private theorem n691_0_0j9 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨199,2700,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n691_0_0v (by simp) n691_0_0t9
private theorem n691_1_0j5 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨199,2700,by decide,by decide⟩ : ℚ) (⟨403,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n691_1_0v (by simp) n691_1_0t5
private theorem n691_1_0j6 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨199,2700,by decide,by decide⟩ : ℚ) (⟨403,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes14) n691_1_0v (fun _ => activeSpan14) n691_1_0t6
private theorem n691_1_1j6 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨403,5400,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes14) n691_1_1v (fun _ => activeSpan14) n691_1_1t6
private theorem n691_2_2j5 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨403,5400,by decide,by decide⟩ : ℚ) (⟨12943,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n691_2_2v (by simp) n691_2_2t5
private theorem n691_2_3j5 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨12943,172800,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n691_2_3v (by simp) n691_2_3t5
private theorem n691_1_1j5 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨403,5400,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n691_2_2j5 n691_2_3j5
private theorem n691_0_0j5 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨199,2700,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n691_1_0j5 n691_1_1j5
private theorem n691_0_0j6 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨199,2700,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n691_1_0j6 n691_1_1j6
private theorem n691_0_0j4 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨199,2700,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion21.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue691_valid endpointValue692_valid endpointPass691_4
private theorem n691_0_0j10 : SpanFeatureComponent (atomOwner ⟨691,by decide⟩) 14 (⟨199,2700,by decide,by decide⟩ : ℚ) (⟨3,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion242.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue691_valid endpointValue692_valid endpointPass691_10
theorem atomReplay691 : Numerics.SpanFeatureBounds (atomOwner ⟨691,by decide⟩) (atomSpan ⟨691,by decide⟩) (atomLeft ⟨691,by decide⟩) (atomRight ⟨691,by decide⟩) := by
  have hs : atomSpan ⟨691,by decide⟩ = 14 := by decide +kernel
  have hl : atomLeft ⟨691,by decide⟩ = (⟨199,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨691,by decide⟩ = (⟨3,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n691_0_0j0
  · exact n691_0_0j1
  · exact n691_0_0j2
  · exact n691_0_0j3
  · exact n691_0_0j4
  · exact n691_0_0j5
  · exact n691_0_0j6
  · exact n691_0_0j7
  · exact n691_0_0j8
  · exact n691_0_0j9
  · exact n691_0_0j10
private theorem n692_0_0j0 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n692_0_0v (by simp) n692_0_0t0
private theorem n692_0_0j1 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n692_0_0v (by simp) n692_0_0t1
private theorem n692_0_0j2 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n692_0_0v (by simp) n692_0_0t2
private theorem n692_0_0j3 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n692_0_0v (by simp) n692_0_0t3
private theorem n692_0_0j7 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n692_0_0v (by simp) n692_0_0t7
private theorem n692_0_0j8 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n692_0_0v (by simp) n692_0_0t8
private theorem n692_0_0j9 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n692_0_0v (by simp) n692_0_0t9
private theorem n692_1_0j5 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨407,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n692_1_0v (by simp) n692_1_0t5
private theorem n692_2_0j6 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨12977,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes15) n692_2_0v (fun _ => activeSpan15) n692_2_0t6
private theorem n692_2_1j6 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨12977,172800,by decide,by decide⟩ : ℚ) (⟨407,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes15) n692_2_1v (fun _ => activeSpan15) n692_2_1t6
private theorem n692_1_0j6 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨407,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n692_2_0j6 n692_2_1j6
private theorem n692_1_1j6 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨407,5400,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes15) n692_1_1v (fun _ => activeSpan15) n692_1_1t6
private theorem n692_2_2j5 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨407,5400,by decide,by decide⟩ : ℚ) (⟨97,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n692_2_2v (by simp) n692_2_2t5
private theorem n692_2_3j5 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨97,1280,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n692_2_3v (by simp) n692_2_3t5
private theorem n692_1_1j5 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨407,5400,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n692_2_2j5 n692_2_3j5
private theorem n692_0_0j5 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n692_1_0j5 n692_1_1j5
private theorem n692_0_0j6 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n692_1_0j6 n692_1_1j6
private theorem n692_0_0j4 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion22.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue692_valid endpointValue693_valid endpointPass692_4
private theorem n692_0_0j10 : SpanFeatureComponent (atomOwner ⟨692,by decide⟩) 15 (⟨3,40,by decide,by decide⟩ : ℚ) (⟨103,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion243.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue692_valid endpointValue693_valid endpointPass692_10
theorem atomReplay692 : Numerics.SpanFeatureBounds (atomOwner ⟨692,by decide⟩) (atomSpan ⟨692,by decide⟩) (atomLeft ⟨692,by decide⟩) (atomRight ⟨692,by decide⟩) := by
  have hs : atomSpan ⟨692,by decide⟩ = 15 := by decide +kernel
  have hl : atomLeft ⟨692,by decide⟩ = (⟨3,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨692,by decide⟩ = (⟨103,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n692_0_0j0
  · exact n692_0_0j1
  · exact n692_0_0j2
  · exact n692_0_0j3
  · exact n692_0_0j4
  · exact n692_0_0j5
  · exact n692_0_0j6
  · exact n692_0_0j7
  · exact n692_0_0j8
  · exact n692_0_0j9
  · exact n692_0_0j10
private theorem n693_0_0j0 : SpanFeatureComponent (atomOwner ⟨693,by decide⟩) 15 (⟨103,1350,by decide,by decide⟩ : ℚ) (⟨31,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n693_0_0v (by simp) n693_0_0t0
private theorem n693_0_0j1 : SpanFeatureComponent (atomOwner ⟨693,by decide⟩) 15 (⟨103,1350,by decide,by decide⟩ : ℚ) (⟨31,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n693_0_0v (by simp) n693_0_0t1
private theorem n693_0_0j2 : SpanFeatureComponent (atomOwner ⟨693,by decide⟩) 15 (⟨103,1350,by decide,by decide⟩ : ℚ) (⟨31,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n693_0_0v (by simp) n693_0_0t2
private theorem n693_0_0j3 : SpanFeatureComponent (atomOwner ⟨693,by decide⟩) 15 (⟨103,1350,by decide,by decide⟩ : ℚ) (⟨31,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n693_0_0v (by simp) n693_0_0t3
private theorem n693_0_0j6 : SpanFeatureComponent (atomOwner ⟨693,by decide⟩) 15 (⟨103,1350,by decide,by decide⟩ : ℚ) (⟨31,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes15) n693_0_0v (fun _ => activeSpan15) n693_0_0t6
private theorem n693_0_0j7 : SpanFeatureComponent (atomOwner ⟨693,by decide⟩) 15 (⟨103,1350,by decide,by decide⟩ : ℚ) (⟨31,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n693_0_0v (by simp) n693_0_0t7
private theorem n693_0_0j8 : SpanFeatureComponent (atomOwner ⟨693,by decide⟩) 15 (⟨103,1350,by decide,by decide⟩ : ℚ) (⟨31,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n693_0_0v (by simp) n693_0_0t8
private theorem n693_0_0j9 : SpanFeatureComponent (atomOwner ⟨693,by decide⟩) 15 (⟨103,1350,by decide,by decide⟩ : ℚ) (⟨31,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n693_0_0v (by simp) n693_0_0t9
private theorem n693_1_0j5 : SpanFeatureComponent (atomOwner ⟨693,by decide⟩) 15 (⟨103,1350,by decide,by decide⟩ : ℚ) (⟨2657,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n693_1_0v (by simp) n693_1_0t5
private theorem n693_1_1j5 : SpanFeatureComponent (atomOwner ⟨693,by decide⟩) 15 (⟨2657,34560,by decide,by decide⟩ : ℚ) (⟨31,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n693_1_1v (by simp) n693_1_1t5
private theorem n693_0_0j5 : SpanFeatureComponent (atomOwner ⟨693,by decide⟩) 15 (⟨103,1350,by decide,by decide⟩ : ℚ) (⟨31,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n693_1_0j5 n693_1_1j5
private theorem n693_0_0j4 : SpanFeatureComponent (atomOwner ⟨693,by decide⟩) 15 (⟨103,1350,by decide,by decide⟩ : ℚ) (⟨31,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion22.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue693_valid endpointValue694_valid endpointPass693_4
private theorem n693_0_0j10 : SpanFeatureComponent (atomOwner ⟨693,by decide⟩) 15 (⟨103,1350,by decide,by decide⟩ : ℚ) (⟨31,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion243.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue693_valid endpointValue694_valid endpointPass693_10
theorem atomReplay693 : Numerics.SpanFeatureBounds (atomOwner ⟨693,by decide⟩) (atomSpan ⟨693,by decide⟩) (atomLeft ⟨693,by decide⟩) (atomRight ⟨693,by decide⟩) := by
  have hs : atomSpan ⟨693,by decide⟩ = 15 := by decide +kernel
  have hl : atomLeft ⟨693,by decide⟩ = (⟨103,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨693,by decide⟩ = (⟨31,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n693_0_0j0
  · exact n693_0_0j1
  · exact n693_0_0j2
  · exact n693_0_0j3
  · exact n693_0_0j4
  · exact n693_0_0j5
  · exact n693_0_0j6
  · exact n693_0_0j7
  · exact n693_0_0j8
  · exact n693_0_0j9
  · exact n693_0_0j10
private theorem n694_0_0j0 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨17,216,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n694_0_0v (by simp) n694_0_0t0
private theorem n694_0_0j1 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨17,216,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n694_0_0v (by simp) n694_0_0t1
private theorem n694_0_0j2 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨17,216,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n694_0_0v (by simp) n694_0_0t2
private theorem n694_0_0j3 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨17,216,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n694_0_0v (by simp) n694_0_0t3
private theorem n694_0_0j7 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨17,216,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n694_0_0v (by simp) n694_0_0t7
private theorem n694_0_0j8 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨17,216,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n694_0_0v (by simp) n694_0_0t8
private theorem n694_0_0j9 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨17,216,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n694_0_0v (by simp) n694_0_0t9
private theorem n694_1_0j5 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨13499,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n694_1_0v (by simp) n694_1_0t5
private theorem n694_2_0j6 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨107567,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes15) n694_2_0v (fun _ => activeSpan15) n694_2_0t6
private theorem n694_2_1j6 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨107567,1382400,by decide,by decide⟩ : ℚ) (⟨13499,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes15) n694_2_1v (fun _ => activeSpan15) n694_2_1t6
private theorem n694_1_0j6 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨13499,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n694_2_0j6 n694_2_1j6
private theorem n694_1_1j5 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨13499,172800,by decide,by decide⟩ : ℚ) (⟨17,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n694_1_1v (by simp) n694_1_1t5
private theorem n694_1_1j6 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨13499,172800,by decide,by decide⟩ : ℚ) (⟨17,216,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes15) n694_1_1v (fun _ => activeSpan15) n694_1_1t6
private theorem n694_0_0j5 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨17,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n694_1_0j5 n694_1_1j5
private theorem n694_0_0j6 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨17,216,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n694_1_0j6 n694_1_1j6
private theorem n694_0_0j4 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨17,216,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion22.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue694_valid endpointValue695_valid endpointPass694_4
private theorem n694_0_0j10 : SpanFeatureComponent (atomOwner ⟨694,by decide⟩) 15 (⟨31,400,by decide,by decide⟩ : ℚ) (⟨17,216,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion243.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue694_valid endpointValue695_valid endpointPass694_10
theorem atomReplay694 : Numerics.SpanFeatureBounds (atomOwner ⟨694,by decide⟩) (atomSpan ⟨694,by decide⟩) (atomLeft ⟨694,by decide⟩) (atomRight ⟨694,by decide⟩) := by
  have hs : atomSpan ⟨694,by decide⟩ = 15 := by decide +kernel
  have hl : atomLeft ⟨694,by decide⟩ = (⟨31,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨694,by decide⟩ = (⟨17,216,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n694_0_0j0
  · exact n694_0_0j1
  · exact n694_0_0j2
  · exact n694_0_0j3
  · exact n694_0_0j4
  · exact n694_0_0j5
  · exact n694_0_0j6
  · exact n694_0_0j7
  · exact n694_0_0j8
  · exact n694_0_0j9
  · exact n694_0_0j10
private theorem n695_0_0j0 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨17,216,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n695_0_0v (by simp) n695_0_0t0
private theorem n695_0_0j1 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨17,216,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n695_0_0v (by simp) n695_0_0t1
private theorem n695_0_0j2 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨17,216,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n695_0_0v (by simp) n695_0_0t2
private theorem n695_0_0j3 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨17,216,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n695_0_0v (by simp) n695_0_0t3
private theorem n695_0_0j7 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨17,216,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n695_0_0v (by simp) n695_0_0t7
private theorem n695_0_0j8 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨17,216,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n695_0_0v (by simp) n695_0_0t8
private theorem n695_0_0j9 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨17,216,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n695_0_0v (by simp) n695_0_0t9
private theorem n695_1_0j5 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨17,216,by decide,by decide⟩ : ℚ) (⟨43,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n695_1_0v (by simp) n695_1_0t5
private theorem n695_1_0j6 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨17,216,by decide,by decide⟩ : ℚ) (⟨43,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes15) n695_1_0v (fun _ => activeSpan15) n695_1_0t6
private theorem n695_2_2j5 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨43,540,by decide,by decide⟩ : ℚ) (⟨13807,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n695_2_2v (by simp) n695_2_2t5
private theorem n695_2_2j6 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨43,540,by decide,by decide⟩ : ℚ) (⟨13807,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes15) n695_2_2v (fun _ => activeSpan15) n695_2_2t6
private theorem n695_2_3j5 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨13807,172800,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n695_2_3v (by simp) n695_2_3t5
private theorem n695_2_3j6 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨13807,172800,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes15) n695_2_3v (fun _ => activeSpan15) n695_2_3t6
private theorem n695_1_1j5 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨43,540,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n695_2_2j5 n695_2_3j5
private theorem n695_1_1j6 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨43,540,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n695_2_2j6 n695_2_3j6
private theorem n695_0_0j5 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨17,216,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n695_1_0j5 n695_1_1j5
private theorem n695_0_0j6 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨17,216,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n695_1_0j6 n695_1_1j6
private theorem n695_0_0j4 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨17,216,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion22.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue695_valid endpointValue696_valid endpointPass695_4
private theorem n695_0_0j10 : SpanFeatureComponent (atomOwner ⟨695,by decide⟩) 15 (⟨17,216,by decide,by decide⟩ : ℚ) (⟨2,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion243.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue695_valid endpointValue696_valid endpointPass695_10
theorem atomReplay695 : Numerics.SpanFeatureBounds (atomOwner ⟨695,by decide⟩) (atomSpan ⟨695,by decide⟩) (atomLeft ⟨695,by decide⟩) (atomRight ⟨695,by decide⟩) := by
  have hs : atomSpan ⟨695,by decide⟩ = 15 := by decide +kernel
  have hl : atomLeft ⟨695,by decide⟩ = (⟨17,216,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨695,by decide⟩ = (⟨2,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n695_0_0j0
  · exact n695_0_0j1
  · exact n695_0_0j2
  · exact n695_0_0j3
  · exact n695_0_0j4
  · exact n695_0_0j5
  · exact n695_0_0j6
  · exact n695_0_0j7
  · exact n695_0_0j8
  · exact n695_0_0j9
  · exact n695_0_0j10
private theorem n696_0_0j0 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n696_0_0v (by simp) n696_0_0t0
private theorem n696_0_0j1 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n696_0_0v (by simp) n696_0_0t1
private theorem n696_0_0j2 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n696_0_0v (by simp) n696_0_0t2
private theorem n696_0_0j3 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n696_0_0v (by simp) n696_0_0t3
private theorem n696_0_0j7 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n696_0_0v (by simp) n696_0_0t7
private theorem n696_0_0j8 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n696_0_0v (by simp) n696_0_0t8
private theorem n696_0_0j9 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n696_0_0v (by simp) n696_0_0t9
private theorem n696_1_0j5 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨217,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n696_1_0v (by simp) n696_1_0t5
private theorem n696_2_0j6 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨13841,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes16) n696_2_0v (fun _ => activeSpan16) n696_2_0t6
private theorem n696_2_1j6 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨13841,172800,by decide,by decide⟩ : ℚ) (⟨217,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes16) n696_2_1v (fun _ => activeSpan16) n696_2_1t6
private theorem n696_1_0j6 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨217,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n696_2_0j6 n696_2_1j6
private theorem n696_1_1j6 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨217,2700,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes16) n696_1_1v (fun _ => activeSpan16) n696_1_1t6
private theorem n696_2_2j5 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨217,2700,by decide,by decide⟩ : ℚ) (⟨517,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n696_2_2v (by simp) n696_2_2t5
private theorem n696_2_3j5 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨517,6400,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n696_2_3v (by simp) n696_2_3t5
private theorem n696_1_1j5 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨217,2700,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n696_2_2j5 n696_2_3j5
private theorem n696_0_0j5 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n696_1_0j5 n696_1_1j5
private theorem n696_0_0j6 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n696_1_0j6 n696_1_1j6
private theorem n696_0_0j4 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion23.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue696_valid endpointValue697_valid endpointPass696_4
private theorem n696_0_0j10 : SpanFeatureComponent (atomOwner ⟨696,by decide⟩) 16 (⟨2,25,by decide,by decide⟩ : ℚ) (⟨439,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion244.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue696_valid endpointValue697_valid endpointPass696_10
theorem atomReplay696 : Numerics.SpanFeatureBounds (atomOwner ⟨696,by decide⟩) (atomSpan ⟨696,by decide⟩) (atomLeft ⟨696,by decide⟩) (atomRight ⟨696,by decide⟩) := by
  have hs : atomSpan ⟨696,by decide⟩ = 16 := by decide +kernel
  have hl : atomLeft ⟨696,by decide⟩ = (⟨2,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨696,by decide⟩ = (⟨439,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n696_0_0j0
  · exact n696_0_0j1
  · exact n696_0_0j2
  · exact n696_0_0j3
  · exact n696_0_0j4
  · exact n696_0_0j5
  · exact n696_0_0j6
  · exact n696_0_0j7
  · exact n696_0_0j8
  · exact n696_0_0j9
  · exact n696_0_0j10
private theorem n697_0_0j0 : SpanFeatureComponent (atomOwner ⟨697,by decide⟩) 16 (⟨439,5400,by decide,by decide⟩ : ℚ) (⟨33,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n697_0_0v (by simp) n697_0_0t0
private theorem n697_0_0j1 : SpanFeatureComponent (atomOwner ⟨697,by decide⟩) 16 (⟨439,5400,by decide,by decide⟩ : ℚ) (⟨33,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n697_0_0v (by simp) n697_0_0t1
private theorem n697_0_0j2 : SpanFeatureComponent (atomOwner ⟨697,by decide⟩) 16 (⟨439,5400,by decide,by decide⟩ : ℚ) (⟨33,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n697_0_0v (by simp) n697_0_0t2
private theorem n697_0_0j3 : SpanFeatureComponent (atomOwner ⟨697,by decide⟩) 16 (⟨439,5400,by decide,by decide⟩ : ℚ) (⟨33,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n697_0_0v (by simp) n697_0_0t3
private theorem n697_0_0j6 : SpanFeatureComponent (atomOwner ⟨697,by decide⟩) 16 (⟨439,5400,by decide,by decide⟩ : ℚ) (⟨33,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes16) n697_0_0v (fun _ => activeSpan16) n697_0_0t6
private theorem n697_0_0j7 : SpanFeatureComponent (atomOwner ⟨697,by decide⟩) 16 (⟨439,5400,by decide,by decide⟩ : ℚ) (⟨33,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n697_0_0v (by simp) n697_0_0t7
private theorem n697_0_0j8 : SpanFeatureComponent (atomOwner ⟨697,by decide⟩) 16 (⟨439,5400,by decide,by decide⟩ : ℚ) (⟨33,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n697_0_0v (by simp) n697_0_0t8
private theorem n697_0_0j9 : SpanFeatureComponent (atomOwner ⟨697,by decide⟩) 16 (⟨439,5400,by decide,by decide⟩ : ℚ) (⟨33,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n697_0_0v (by simp) n697_0_0t9
private theorem n697_1_0j5 : SpanFeatureComponent (atomOwner ⟨697,by decide⟩) 16 (⟨439,5400,by decide,by decide⟩ : ℚ) (⟨14149,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n697_1_0v (by simp) n697_1_0t5
private theorem n697_1_1j5 : SpanFeatureComponent (atomOwner ⟨697,by decide⟩) 16 (⟨14149,172800,by decide,by decide⟩ : ℚ) (⟨33,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n697_1_1v (by simp) n697_1_1t5
private theorem n697_0_0j5 : SpanFeatureComponent (atomOwner ⟨697,by decide⟩) 16 (⟨439,5400,by decide,by decide⟩ : ℚ) (⟨33,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n697_1_0j5 n697_1_1j5
private theorem n697_0_0j4 : SpanFeatureComponent (atomOwner ⟨697,by decide⟩) 16 (⟨439,5400,by decide,by decide⟩ : ℚ) (⟨33,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion23.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue697_valid endpointValue698_valid endpointPass697_4
private theorem n697_0_0j10 : SpanFeatureComponent (atomOwner ⟨697,by decide⟩) 16 (⟨439,5400,by decide,by decide⟩ : ℚ) (⟨33,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion244.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue697_valid endpointValue698_valid endpointPass697_10
theorem atomReplay697 : Numerics.SpanFeatureBounds (atomOwner ⟨697,by decide⟩) (atomSpan ⟨697,by decide⟩) (atomLeft ⟨697,by decide⟩) (atomRight ⟨697,by decide⟩) := by
  have hs : atomSpan ⟨697,by decide⟩ = 16 := by decide +kernel
  have hl : atomLeft ⟨697,by decide⟩ = (⟨439,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨697,by decide⟩ = (⟨33,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n697_0_0j0
  · exact n697_0_0j1
  · exact n697_0_0j2
  · exact n697_0_0j3
  · exact n697_0_0j4
  · exact n697_0_0j5
  · exact n697_0_0j6
  · exact n697_0_0j7
  · exact n697_0_0j8
  · exact n697_0_0j9
  · exact n697_0_0j10
private theorem n698_0_0j0 : SpanFeatureComponent (atomOwner ⟨698,by decide⟩) 16 (⟨33,400,by decide,by decide⟩ : ℚ) (⟨113,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n698_0_0v (by simp) n698_0_0t0
private theorem n698_0_0j1 : SpanFeatureComponent (atomOwner ⟨698,by decide⟩) 16 (⟨33,400,by decide,by decide⟩ : ℚ) (⟨113,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n698_0_0v (by simp) n698_0_0t1
private theorem n698_0_0j2 : SpanFeatureComponent (atomOwner ⟨698,by decide⟩) 16 (⟨33,400,by decide,by decide⟩ : ℚ) (⟨113,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n698_0_0v (by simp) n698_0_0t2
private theorem n698_0_0j3 : SpanFeatureComponent (atomOwner ⟨698,by decide⟩) 16 (⟨33,400,by decide,by decide⟩ : ℚ) (⟨113,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n698_0_0v (by simp) n698_0_0t3
private theorem n698_0_0j6 : SpanFeatureComponent (atomOwner ⟨698,by decide⟩) 16 (⟨33,400,by decide,by decide⟩ : ℚ) (⟨113,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes16) n698_0_0v (fun _ => activeSpan16) n698_0_0t6
private theorem n698_0_0j7 : SpanFeatureComponent (atomOwner ⟨698,by decide⟩) 16 (⟨33,400,by decide,by decide⟩ : ℚ) (⟨113,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n698_0_0v (by simp) n698_0_0t7
private theorem n698_0_0j8 : SpanFeatureComponent (atomOwner ⟨698,by decide⟩) 16 (⟨33,400,by decide,by decide⟩ : ℚ) (⟨113,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n698_0_0v (by simp) n698_0_0t8
private theorem n698_0_0j9 : SpanFeatureComponent (atomOwner ⟨698,by decide⟩) 16 (⟨33,400,by decide,by decide⟩ : ℚ) (⟨113,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n698_0_0v (by simp) n698_0_0t9
private theorem n698_1_0j5 : SpanFeatureComponent (atomOwner ⟨698,by decide⟩) 16 (⟨33,400,by decide,by decide⟩ : ℚ) (⟨14363,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n698_1_0v (by simp) n698_1_0t5
private theorem n698_1_1j5 : SpanFeatureComponent (atomOwner ⟨698,by decide⟩) 16 (⟨14363,172800,by decide,by decide⟩ : ℚ) (⟨113,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n698_1_1v (by simp) n698_1_1t5
private theorem n698_0_0j5 : SpanFeatureComponent (atomOwner ⟨698,by decide⟩) 16 (⟨33,400,by decide,by decide⟩ : ℚ) (⟨113,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n698_1_0j5 n698_1_1j5
private theorem n698_0_0j4 : SpanFeatureComponent (atomOwner ⟨698,by decide⟩) 16 (⟨33,400,by decide,by decide⟩ : ℚ) (⟨113,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion23.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue698_valid endpointValue699_valid endpointPass698_4
private theorem n698_0_0j10 : SpanFeatureComponent (atomOwner ⟨698,by decide⟩) 16 (⟨33,400,by decide,by decide⟩ : ℚ) (⟨113,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion244.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue698_valid endpointValue699_valid endpointPass698_10
theorem atomReplay698 : Numerics.SpanFeatureBounds (atomOwner ⟨698,by decide⟩) (atomSpan ⟨698,by decide⟩) (atomLeft ⟨698,by decide⟩) (atomRight ⟨698,by decide⟩) := by
  have hs : atomSpan ⟨698,by decide⟩ = 16 := by decide +kernel
  have hl : atomLeft ⟨698,by decide⟩ = (⟨33,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨698,by decide⟩ = (⟨113,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n698_0_0j0
  · exact n698_0_0j1
  · exact n698_0_0j2
  · exact n698_0_0j3
  · exact n698_0_0j4
  · exact n698_0_0j5
  · exact n698_0_0j6
  · exact n698_0_0j7
  · exact n698_0_0j8
  · exact n698_0_0j9
  · exact n698_0_0j10
private theorem n699_0_0j0 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨113,1350,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n699_0_0v (by simp) n699_0_0t0
private theorem n699_0_0j1 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨113,1350,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n699_0_0v (by simp) n699_0_0t1
private theorem n699_0_0j2 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨113,1350,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n699_0_0v (by simp) n699_0_0t2
private theorem n699_0_0j3 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨113,1350,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n699_0_0v (by simp) n699_0_0t3
private theorem n699_0_0j7 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨113,1350,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n699_0_0v (by simp) n699_0_0t7
private theorem n699_0_0j8 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨113,1350,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n699_0_0v (by simp) n699_0_0t8
private theorem n699_0_0j9 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨113,1350,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n699_0_0v (by simp) n699_0_0t9
private theorem n699_1_0j5 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨113,1350,by decide,by decide⟩ : ℚ) (⟨457,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n699_1_0v (by simp) n699_1_0t5
private theorem n699_1_0j6 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨113,1350,by decide,by decide⟩ : ℚ) (⟨457,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes16) n699_1_0v (fun _ => activeSpan16) n699_1_0t6
private theorem n699_2_2j5 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨457,5400,by decide,by decide⟩ : ℚ) (⟨14671,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n699_2_2v (by simp) n699_2_2t5
private theorem n699_2_2j6 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨457,5400,by decide,by decide⟩ : ℚ) (⟨14671,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes16) n699_2_2v (fun _ => activeSpan16) n699_2_2t6
private theorem n699_2_3j5 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨14671,172800,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n699_2_3v (by simp) n699_2_3t5
private theorem n699_2_3j6 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨14671,172800,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes16) n699_2_3v (fun _ => activeSpan16) n699_2_3t6
private theorem n699_1_1j5 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨457,5400,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n699_2_2j5 n699_2_3j5
private theorem n699_1_1j6 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨457,5400,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n699_2_2j6 n699_2_3j6
private theorem n699_0_0j5 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨113,1350,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n699_1_0j5 n699_1_1j5
private theorem n699_0_0j6 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨113,1350,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n699_1_0j6 n699_1_1j6
private theorem n699_0_0j4 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨113,1350,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion23.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue699_valid endpointValue700_valid endpointPass699_4
private theorem n699_0_0j10 : SpanFeatureComponent (atomOwner ⟨699,by decide⟩) 16 (⟨113,1350,by decide,by decide⟩ : ℚ) (⟨17,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion244.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue699_valid endpointValue700_valid endpointPass699_10
theorem atomReplay699 : Numerics.SpanFeatureBounds (atomOwner ⟨699,by decide⟩) (atomSpan ⟨699,by decide⟩) (atomLeft ⟨699,by decide⟩) (atomRight ⟨699,by decide⟩) := by
  have hs : atomSpan ⟨699,by decide⟩ = 16 := by decide +kernel
  have hl : atomLeft ⟨699,by decide⟩ = (⟨113,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨699,by decide⟩ = (⟨17,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n699_0_0j0
  · exact n699_0_0j1
  · exact n699_0_0j2
  · exact n699_0_0j3
  · exact n699_0_0j4
  · exact n699_0_0j5
  · exact n699_0_0j6
  · exact n699_0_0j7
  · exact n699_0_0j8
  · exact n699_0_0j9
  · exact n699_0_0j10
private theorem n700_0_0j0 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨17,200,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n700_0_0v (by simp) n700_0_0t0
private theorem n700_0_0j1 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨17,200,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n700_0_0v (by simp) n700_0_0t1
private theorem n700_0_0j2 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨17,200,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n700_0_0v (by simp) n700_0_0t2
private theorem n700_0_0j3 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨17,200,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n700_0_0v (by simp) n700_0_0t3
private theorem n700_0_0j7 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨17,200,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n700_0_0v (by simp) n700_0_0t7
private theorem n700_0_0j8 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨17,200,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n700_0_0v (by simp) n700_0_0t8
private theorem n700_0_0j9 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨17,200,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n700_0_0v (by simp) n700_0_0t9
private theorem n700_1_0j5 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨17,200,by decide,by decide⟩ : ℚ) (⟨461,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n700_1_0v (by simp) n700_1_0t5
private theorem n700_1_0j6 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨17,200,by decide,by decide⟩ : ℚ) (⟨461,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes17) n700_1_0v (fun _ => activeSpan17) n700_1_0t6
private theorem n700_1_1j6 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨461,5400,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes17) n700_1_1v (fun _ => activeSpan17) n700_1_1t6
private theorem n700_2_2j5 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨461,5400,by decide,by decide⟩ : ℚ) (⟨549,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n700_2_2v (by simp) n700_2_2t5
private theorem n700_2_3j5 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨549,6400,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n700_2_3v (by simp) n700_2_3t5
private theorem n700_1_1j5 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨461,5400,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n700_2_2j5 n700_2_3j5
private theorem n700_0_0j5 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨17,200,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n700_1_0j5 n700_1_1j5
private theorem n700_0_0j6 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨17,200,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n700_1_0j6 n700_1_1j6
private theorem n700_0_0j4 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨17,200,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion24.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue700_valid endpointValue701_valid endpointPass700_4
private theorem n700_0_0j10 : SpanFeatureComponent (atomOwner ⟨700,by decide⟩) 17 (⟨17,200,by decide,by decide⟩ : ℚ) (⟨233,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion245.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue700_valid endpointValue701_valid endpointPass700_10
theorem atomReplay700 : Numerics.SpanFeatureBounds (atomOwner ⟨700,by decide⟩) (atomSpan ⟨700,by decide⟩) (atomLeft ⟨700,by decide⟩) (atomRight ⟨700,by decide⟩) := by
  have hs : atomSpan ⟨700,by decide⟩ = 17 := by decide +kernel
  have hl : atomLeft ⟨700,by decide⟩ = (⟨17,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨700,by decide⟩ = (⟨233,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n700_0_0j0
  · exact n700_0_0j1
  · exact n700_0_0j2
  · exact n700_0_0j3
  · exact n700_0_0j4
  · exact n700_0_0j5
  · exact n700_0_0j6
  · exact n700_0_0j7
  · exact n700_0_0j8
  · exact n700_0_0j9
  · exact n700_0_0j10
private theorem n701_0_0j0 : SpanFeatureComponent (atomOwner ⟨701,by decide⟩) 17 (⟨233,2700,by decide,by decide⟩ : ℚ) (⟨7,80,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n701_0_0v (by simp) n701_0_0t0
private theorem n701_0_0j1 : SpanFeatureComponent (atomOwner ⟨701,by decide⟩) 17 (⟨233,2700,by decide,by decide⟩ : ℚ) (⟨7,80,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n701_0_0v (by simp) n701_0_0t1
private theorem n701_0_0j2 : SpanFeatureComponent (atomOwner ⟨701,by decide⟩) 17 (⟨233,2700,by decide,by decide⟩ : ℚ) (⟨7,80,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n701_0_0v (by simp) n701_0_0t2
private theorem n701_0_0j3 : SpanFeatureComponent (atomOwner ⟨701,by decide⟩) 17 (⟨233,2700,by decide,by decide⟩ : ℚ) (⟨7,80,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n701_0_0v (by simp) n701_0_0t3
private theorem n701_0_0j6 : SpanFeatureComponent (atomOwner ⟨701,by decide⟩) 17 (⟨233,2700,by decide,by decide⟩ : ℚ) (⟨7,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes17) n701_0_0v (fun _ => activeSpan17) n701_0_0t6
private theorem n701_0_0j7 : SpanFeatureComponent (atomOwner ⟨701,by decide⟩) 17 (⟨233,2700,by decide,by decide⟩ : ℚ) (⟨7,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n701_0_0v (by simp) n701_0_0t7
private theorem n701_0_0j8 : SpanFeatureComponent (atomOwner ⟨701,by decide⟩) 17 (⟨233,2700,by decide,by decide⟩ : ℚ) (⟨7,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n701_0_0v (by simp) n701_0_0t8
private theorem n701_0_0j9 : SpanFeatureComponent (atomOwner ⟨701,by decide⟩) 17 (⟨233,2700,by decide,by decide⟩ : ℚ) (⟨7,80,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n701_0_0v (by simp) n701_0_0t9
private theorem n701_1_0j5 : SpanFeatureComponent (atomOwner ⟨701,by decide⟩) 17 (⟨233,2700,by decide,by decide⟩ : ℚ) (⟨15013,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n701_1_0v (by simp) n701_1_0t5
private theorem n701_1_1j5 : SpanFeatureComponent (atomOwner ⟨701,by decide⟩) 17 (⟨15013,172800,by decide,by decide⟩ : ℚ) (⟨7,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n701_1_1v (by simp) n701_1_1t5
private theorem n701_0_0j5 : SpanFeatureComponent (atomOwner ⟨701,by decide⟩) 17 (⟨233,2700,by decide,by decide⟩ : ℚ) (⟨7,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n701_1_0j5 n701_1_1j5
private theorem n701_0_0j4 : SpanFeatureComponent (atomOwner ⟨701,by decide⟩) 17 (⟨233,2700,by decide,by decide⟩ : ℚ) (⟨7,80,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion24.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue701_valid endpointValue702_valid endpointPass701_4
private theorem n701_0_0j10 : SpanFeatureComponent (atomOwner ⟨701,by decide⟩) 17 (⟨233,2700,by decide,by decide⟩ : ℚ) (⟨7,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion245.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue701_valid endpointValue702_valid endpointPass701_10
theorem atomReplay701 : Numerics.SpanFeatureBounds (atomOwner ⟨701,by decide⟩) (atomSpan ⟨701,by decide⟩) (atomLeft ⟨701,by decide⟩) (atomRight ⟨701,by decide⟩) := by
  have hs : atomSpan ⟨701,by decide⟩ = 17 := by decide +kernel
  have hl : atomLeft ⟨701,by decide⟩ = (⟨233,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨701,by decide⟩ = (⟨7,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n701_0_0j0
  · exact n701_0_0j1
  · exact n701_0_0j2
  · exact n701_0_0j3
  · exact n701_0_0j4
  · exact n701_0_0j5
  · exact n701_0_0j6
  · exact n701_0_0j7
  · exact n701_0_0j8
  · exact n701_0_0j9
  · exact n701_0_0j10
private theorem n702_0_0j0 : SpanFeatureComponent (atomOwner ⟨702,by decide⟩) 17 (⟨7,80,by decide,by decide⟩ : ℚ) (⟨479,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n702_0_0v (by simp) n702_0_0t0
private theorem n702_0_0j1 : SpanFeatureComponent (atomOwner ⟨702,by decide⟩) 17 (⟨7,80,by decide,by decide⟩ : ℚ) (⟨479,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n702_0_0v (by simp) n702_0_0t1
private theorem n702_0_0j2 : SpanFeatureComponent (atomOwner ⟨702,by decide⟩) 17 (⟨7,80,by decide,by decide⟩ : ℚ) (⟨479,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n702_0_0v (by simp) n702_0_0t2
private theorem n702_0_0j3 : SpanFeatureComponent (atomOwner ⟨702,by decide⟩) 17 (⟨7,80,by decide,by decide⟩ : ℚ) (⟨479,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n702_0_0v (by simp) n702_0_0t3
private theorem n702_0_0j6 : SpanFeatureComponent (atomOwner ⟨702,by decide⟩) 17 (⟨7,80,by decide,by decide⟩ : ℚ) (⟨479,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes17) n702_0_0v (fun _ => activeSpan17) n702_0_0t6
private theorem n702_0_0j7 : SpanFeatureComponent (atomOwner ⟨702,by decide⟩) 17 (⟨7,80,by decide,by decide⟩ : ℚ) (⟨479,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n702_0_0v (by simp) n702_0_0t7
private theorem n702_0_0j8 : SpanFeatureComponent (atomOwner ⟨702,by decide⟩) 17 (⟨7,80,by decide,by decide⟩ : ℚ) (⟨479,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n702_0_0v (by simp) n702_0_0t8
private theorem n702_0_0j9 : SpanFeatureComponent (atomOwner ⟨702,by decide⟩) 17 (⟨7,80,by decide,by decide⟩ : ℚ) (⟨479,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n702_0_0v (by simp) n702_0_0t9
private theorem n702_1_0j5 : SpanFeatureComponent (atomOwner ⟨702,by decide⟩) 17 (⟨7,80,by decide,by decide⟩ : ℚ) (⟨15227,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n702_1_0v (by simp) n702_1_0t5
private theorem n702_1_1j5 : SpanFeatureComponent (atomOwner ⟨702,by decide⟩) 17 (⟨15227,172800,by decide,by decide⟩ : ℚ) (⟨479,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n702_1_1v (by simp) n702_1_1t5
private theorem n702_0_0j5 : SpanFeatureComponent (atomOwner ⟨702,by decide⟩) 17 (⟨7,80,by decide,by decide⟩ : ℚ) (⟨479,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n702_1_0j5 n702_1_1j5
private theorem n702_0_0j4 : SpanFeatureComponent (atomOwner ⟨702,by decide⟩) 17 (⟨7,80,by decide,by decide⟩ : ℚ) (⟨479,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion24.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue702_valid endpointValue703_valid endpointPass702_4
private theorem n702_0_0j10 : SpanFeatureComponent (atomOwner ⟨702,by decide⟩) 17 (⟨7,80,by decide,by decide⟩ : ℚ) (⟨479,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion245.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue702_valid endpointValue703_valid endpointPass702_10
theorem atomReplay702 : Numerics.SpanFeatureBounds (atomOwner ⟨702,by decide⟩) (atomSpan ⟨702,by decide⟩) (atomLeft ⟨702,by decide⟩) (atomRight ⟨702,by decide⟩) := by
  have hs : atomSpan ⟨702,by decide⟩ = 17 := by decide +kernel
  have hl : atomLeft ⟨702,by decide⟩ = (⟨7,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨702,by decide⟩ = (⟨479,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n702_0_0j0
  · exact n702_0_0j1
  · exact n702_0_0j2
  · exact n702_0_0j3
  · exact n702_0_0j4
  · exact n702_0_0j5
  · exact n702_0_0j6
  · exact n702_0_0j7
  · exact n702_0_0j8
  · exact n702_0_0j9
  · exact n702_0_0j10
private theorem n703_0_0j0 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨479,5400,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n703_0_0v (by simp) n703_0_0t0
private theorem n703_0_0j1 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨479,5400,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n703_0_0v (by simp) n703_0_0t1
private theorem n703_0_0j2 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨479,5400,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n703_0_0v (by simp) n703_0_0t2
private theorem n703_0_0j3 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨479,5400,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n703_0_0v (by simp) n703_0_0t3
private theorem n703_0_0j7 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨479,5400,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n703_0_0v (by simp) n703_0_0t7
private theorem n703_0_0j8 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨479,5400,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n703_0_0v (by simp) n703_0_0t8
private theorem n703_0_0j9 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨479,5400,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n703_0_0v (by simp) n703_0_0t9
private theorem n703_1_0j5 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨479,5400,by decide,by decide⟩ : ℚ) (⟨121,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n703_1_0v (by simp) n703_1_0t5
private theorem n703_1_0j6 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨479,5400,by decide,by decide⟩ : ℚ) (⟨121,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes17) n703_1_0v (fun _ => activeSpan17) n703_1_0t6
private theorem n703_2_2j5 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨121,1350,by decide,by decide⟩ : ℚ) (⟨3107,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n703_2_2v (by simp) n703_2_2t5
private theorem n703_2_2j6 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨121,1350,by decide,by decide⟩ : ℚ) (⟨3107,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes17) n703_2_2v (fun _ => activeSpan17) n703_2_2t6
private theorem n703_2_3j6 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨3107,34560,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes17) n703_2_3v (fun _ => activeSpan17) n703_2_3t6
private theorem n703_3_6j5 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨3107,34560,by decide,by decide⟩ : ℚ) (⟨124381,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n703_3_6v (by simp) n703_3_6t5
private theorem n703_3_7j5 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨124381,1382400,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n703_3_7v (by simp) n703_3_7t5
private theorem n703_2_3j5 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨3107,34560,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n703_3_6j5 n703_3_7j5
private theorem n703_1_1j5 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨121,1350,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n703_2_2j5 n703_2_3j5
private theorem n703_1_1j6 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨121,1350,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n703_2_2j6 n703_2_3j6
private theorem n703_0_0j5 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨479,5400,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n703_1_0j5 n703_1_1j5
private theorem n703_0_0j6 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨479,5400,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n703_1_0j6 n703_1_1j6
private theorem n703_0_0j4 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨479,5400,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion24.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue703_valid endpointValue704_valid endpointPass703_4
private theorem n703_0_0j10 : SpanFeatureComponent (atomOwner ⟨703,by decide⟩) 17 (⟨479,5400,by decide,by decide⟩ : ℚ) (⟨9,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion245.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue703_valid endpointValue704_valid endpointPass703_10
theorem atomReplay703 : Numerics.SpanFeatureBounds (atomOwner ⟨703,by decide⟩) (atomSpan ⟨703,by decide⟩) (atomLeft ⟨703,by decide⟩) (atomRight ⟨703,by decide⟩) := by
  have hs : atomSpan ⟨703,by decide⟩ = 17 := by decide +kernel
  have hl : atomLeft ⟨703,by decide⟩ = (⟨479,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨703,by decide⟩ = (⟨9,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n703_0_0j0
  · exact n703_0_0j1
  · exact n703_0_0j2
  · exact n703_0_0j3
  · exact n703_0_0j4
  · exact n703_0_0j5
  · exact n703_0_0j6
  · exact n703_0_0j7
  · exact n703_0_0j8
  · exact n703_0_0j9
  · exact n703_0_0j10

theorem replayPart21 : CoversIndices AtomReplayed 672 704 := by
  refine coversIndices_of_fin (P := AtomReplayed) 672 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay672
  · intro h
    exact atomReplay673
  · intro h
    exact atomReplay674
  · intro h
    exact atomReplay675
  · intro h
    exact atomReplay676
  · intro h
    exact atomReplay677
  · intro h
    exact atomReplay678
  · intro h
    exact atomReplay679
  · intro h
    exact atomReplay680
  · intro h
    exact atomReplay681
  · intro h
    exact atomReplay682
  · intro h
    exact atomReplay683
  · intro h
    exact atomReplay684
  · intro h
    exact atomReplay685
  · intro h
    exact atomReplay686
  · intro h
    exact atomReplay687
  · intro h
    exact atomReplay688
  · intro h
    exact atomReplay689
  · intro h
    exact atomReplay690
  · intro h
    exact atomReplay691
  · intro h
    exact atomReplay692
  · intro h
    exact atomReplay693
  · intro h
    exact atomReplay694
  · intro h
    exact atomReplay695
  · intro h
    exact atomReplay696
  · intro h
    exact atomReplay697
  · intro h
    exact atomReplay698
  · intro h
    exact atomReplay699
  · intro h
    exact atomReplay700
  · intro h
    exact atomReplay701
  · intro h
    exact atomReplay702
  · intro h
    exact atomReplay703
end Frankl.CertificateFeature
