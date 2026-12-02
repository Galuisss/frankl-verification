import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part026
import Frankl.CertificateFeatureReplay.Part024
import Frankl.CertificateActiveSets.Part017
import Frankl.CertificateActiveSets.Part018
import Frankl.CertificateActiveSets.Part019
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part009
import Frankl.CertificateDerivativeRegions.Part010
import Frankl.CertificateDerivativeRegions.Part037
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n832_0_0j0 : SpanFeatureComponent (atomOwner ⟨832,by decide⟩) 71 (⟨143,400,by decide,by decide⟩ : ℚ) (⟨1937,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n832_0_0v (by simp) n832_0_0t0
private theorem n832_0_0j1 : SpanFeatureComponent (atomOwner ⟨832,by decide⟩) 71 (⟨143,400,by decide,by decide⟩ : ℚ) (⟨1937,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n832_0_0v (by simp) n832_0_0t1
private theorem n832_0_0j2 : SpanFeatureComponent (atomOwner ⟨832,by decide⟩) 71 (⟨143,400,by decide,by decide⟩ : ℚ) (⟨1937,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n832_0_0v (by simp) n832_0_0t2
private theorem n832_0_0j3 : SpanFeatureComponent (atomOwner ⟨832,by decide⟩) 71 (⟨143,400,by decide,by decide⟩ : ℚ) (⟨1937,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n832_0_0v (by simp) n832_0_0t3
private theorem n832_0_0j6 : SpanFeatureComponent (atomOwner ⟨832,by decide⟩) 71 (⟨143,400,by decide,by decide⟩ : ℚ) (⟨1937,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes71) n832_0_0v (fun _ => activeSpan71) n832_0_0t6
private theorem n832_0_0j7 : SpanFeatureComponent (atomOwner ⟨832,by decide⟩) 71 (⟨143,400,by decide,by decide⟩ : ℚ) (⟨1937,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n832_0_0v (by simp) n832_0_0t7
private theorem n832_0_0j8 : SpanFeatureComponent (atomOwner ⟨832,by decide⟩) 71 (⟨143,400,by decide,by decide⟩ : ℚ) (⟨1937,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n832_0_0v (by simp) n832_0_0t8
private theorem n832_0_0j9 : SpanFeatureComponent (atomOwner ⟨832,by decide⟩) 71 (⟨143,400,by decide,by decide⟩ : ℚ) (⟨1937,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n832_0_0v (by simp) n832_0_0t9
private theorem n832_1_0j5 : SpanFeatureComponent (atomOwner ⟨832,by decide⟩) 71 (⟨143,400,by decide,by decide⟩ : ℚ) (⟨61883,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n832_1_0v (by simp) n832_1_0t5
private theorem n832_1_1j5 : SpanFeatureComponent (atomOwner ⟨832,by decide⟩) 71 (⟨61883,172800,by decide,by decide⟩ : ℚ) (⟨1937,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n832_1_1v (by simp) n832_1_1t5
private theorem n832_0_0j5 : SpanFeatureComponent (atomOwner ⟨832,by decide⟩) 71 (⟨143,400,by decide,by decide⟩ : ℚ) (⟨1937,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n832_1_0j5 n832_1_1j5
private theorem n832_0_0j4 : SpanFeatureComponent (atomOwner ⟨832,by decide⟩) 71 (⟨143,400,by decide,by decide⟩ : ℚ) (⟨1937,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion78.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue832_valid endpointValue833_valid endpointPass832_4
private theorem n832_0_0j10 : SpanFeatureComponent (atomOwner ⟨832,by decide⟩) 71 (⟨143,400,by decide,by decide⟩ : ℚ) (⟨1937,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion298.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue832_valid endpointValue833_valid endpointPass832_10
theorem atomReplay832 : Numerics.SpanFeatureBounds (atomOwner ⟨832,by decide⟩) (atomSpan ⟨832,by decide⟩) (atomLeft ⟨832,by decide⟩) (atomRight ⟨832,by decide⟩) := by
  have hs : atomSpan ⟨832,by decide⟩ = 71 := by decide +kernel
  have hl : atomLeft ⟨832,by decide⟩ = (⟨143,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨832,by decide⟩ = (⟨1937,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n832_0_0j0
  · exact n832_0_0j1
  · exact n832_0_0j2
  · exact n832_0_0j3
  · exact n832_0_0j4
  · exact n832_0_0j5
  · exact n832_0_0j6
  · exact n832_0_0j7
  · exact n832_0_0j8
  · exact n832_0_0j9
  · exact n832_0_0j10
private theorem n833_0_0j0 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨9,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n833_0_0v (by simp) n833_0_0t0
private theorem n833_0_0j1 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨9,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n833_0_0v (by simp) n833_0_0t1
private theorem n833_0_0j2 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨9,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n833_0_0v (by simp) n833_0_0t2
private theorem n833_0_0j3 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨9,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n833_0_0v (by simp) n833_0_0t3
private theorem n833_0_0j7 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨9,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n833_0_0v (by simp) n833_0_0t7
private theorem n833_0_0j8 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨9,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n833_0_0v (by simp) n833_0_0t8
private theorem n833_0_0j9 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨9,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n833_0_0v (by simp) n833_0_0t9
private theorem n833_1_0j6 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨971,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes71) n833_1_0v (fun _ => activeSpan71) n833_1_0t6
private theorem n833_2_0j5 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨2299,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n833_2_0v (by simp) n833_2_0t5
private theorem n833_2_1j5 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨2299,6400,by decide,by decide⟩ : ℚ) (⟨971,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n833_2_1v (by simp) n833_2_1t5
private theorem n833_1_0j5 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨971,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n833_2_0j5 n833_2_1j5
private theorem n833_1_1j5 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨971,2700,by decide,by decide⟩ : ℚ) (⟨9,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n833_1_1v (by simp) n833_1_1t5
private theorem n833_1_1j6 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨971,2700,by decide,by decide⟩ : ℚ) (⟨9,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes71) n833_1_1v (fun _ => activeSpan71) n833_1_1t6
private theorem n833_0_0j5 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨9,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n833_1_0j5 n833_1_1j5
private theorem n833_0_0j6 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨9,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n833_1_0j6 n833_1_1j6
private theorem n833_0_0j4 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨9,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion78.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue833_valid endpointValue834_valid endpointPass833_4
private theorem n833_0_0j10 : SpanFeatureComponent (atomOwner ⟨833,by decide⟩) 71 (⟨1937,5400,by decide,by decide⟩ : ℚ) (⟨9,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion298.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue833_valid endpointValue834_valid endpointPass833_10
theorem atomReplay833 : Numerics.SpanFeatureBounds (atomOwner ⟨833,by decide⟩) (atomSpan ⟨833,by decide⟩) (atomLeft ⟨833,by decide⟩) (atomRight ⟨833,by decide⟩) := by
  have hs : atomSpan ⟨833,by decide⟩ = 71 := by decide +kernel
  have hl : atomLeft ⟨833,by decide⟩ = (⟨1937,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨833,by decide⟩ = (⟨9,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n833_0_0j0
  · exact n833_0_0j1
  · exact n833_0_0j2
  · exact n833_0_0j3
  · exact n833_0_0j4
  · exact n833_0_0j5
  · exact n833_0_0j6
  · exact n833_0_0j7
  · exact n833_0_0j8
  · exact n833_0_0j9
  · exact n833_0_0j10
private theorem n834_0_0j0 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨1951,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n834_0_0v (by simp) n834_0_0t0
private theorem n834_0_0j1 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨1951,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n834_0_0v (by simp) n834_0_0t1
private theorem n834_0_0j2 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨1951,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n834_0_0v (by simp) n834_0_0t2
private theorem n834_0_0j3 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨1951,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n834_0_0v (by simp) n834_0_0t3
private theorem n834_0_0j7 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨1951,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n834_0_0v (by simp) n834_0_0t7
private theorem n834_0_0j8 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨1951,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n834_0_0v (by simp) n834_0_0t8
private theorem n834_0_0j9 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨1951,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n834_0_0v (by simp) n834_0_0t9
private theorem n834_2_0j5 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨2489,6912,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n834_2_0v (by simp) n834_2_0t5
private theorem n834_2_0j6 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨2489,6912,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes72) n834_2_0v (fun _ => activeSpan72) n834_2_0t6
private theorem n834_2_1j5 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨2489,6912,by decide,by decide⟩ : ℚ) (⟨973,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n834_2_1v (by simp) n834_2_1t5
private theorem n834_2_1j6 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨2489,6912,by decide,by decide⟩ : ℚ) (⟨973,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes72) n834_2_1v (fun _ => activeSpan72) n834_2_1t6
private theorem n834_1_0j5 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨973,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n834_2_0j5 n834_2_1j5
private theorem n834_1_0j6 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨973,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n834_2_0j6 n834_2_1j6
private theorem n834_1_1j5 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨973,2700,by decide,by decide⟩ : ℚ) (⟨1951,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n834_1_1v (by simp) n834_1_1t5
private theorem n834_1_1j6 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨973,2700,by decide,by decide⟩ : ℚ) (⟨1951,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes72) n834_1_1v (fun _ => activeSpan72) n834_1_1t6
private theorem n834_0_0j5 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨1951,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n834_1_0j5 n834_1_1j5
private theorem n834_0_0j6 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨1951,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n834_1_0j6 n834_1_1j6
private theorem n834_0_0j4 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨1951,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion79.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue834_valid endpointValue835_valid endpointPass834_4
private theorem n834_0_0j10 : SpanFeatureComponent (atomOwner ⟨834,by decide⟩) 72 (⟨9,25,by decide,by decide⟩ : ℚ) (⟨1951,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion299.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue834_valid endpointValue835_valid endpointPass834_10
theorem atomReplay834 : Numerics.SpanFeatureBounds (atomOwner ⟨834,by decide⟩) (atomSpan ⟨834,by decide⟩) (atomLeft ⟨834,by decide⟩) (atomRight ⟨834,by decide⟩) := by
  have hs : atomSpan ⟨834,by decide⟩ = 72 := by decide +kernel
  have hl : atomLeft ⟨834,by decide⟩ = (⟨9,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨834,by decide⟩ = (⟨1951,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n834_0_0j0
  · exact n834_0_0j1
  · exact n834_0_0j2
  · exact n834_0_0j3
  · exact n834_0_0j4
  · exact n834_0_0j5
  · exact n834_0_0j6
  · exact n834_0_0j7
  · exact n834_0_0j8
  · exact n834_0_0j9
  · exact n834_0_0j10
private theorem n835_0_0j0 : SpanFeatureComponent (atomOwner ⟨835,by decide⟩) 72 (⟨1951,5400,by decide,by decide⟩ : ℚ) (⟨29,80,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n835_0_0v (by simp) n835_0_0t0
private theorem n835_0_0j1 : SpanFeatureComponent (atomOwner ⟨835,by decide⟩) 72 (⟨1951,5400,by decide,by decide⟩ : ℚ) (⟨29,80,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n835_0_0v (by simp) n835_0_0t1
private theorem n835_0_0j2 : SpanFeatureComponent (atomOwner ⟨835,by decide⟩) 72 (⟨1951,5400,by decide,by decide⟩ : ℚ) (⟨29,80,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n835_0_0v (by simp) n835_0_0t2
private theorem n835_0_0j3 : SpanFeatureComponent (atomOwner ⟨835,by decide⟩) 72 (⟨1951,5400,by decide,by decide⟩ : ℚ) (⟨29,80,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n835_0_0v (by simp) n835_0_0t3
private theorem n835_0_0j6 : SpanFeatureComponent (atomOwner ⟨835,by decide⟩) 72 (⟨1951,5400,by decide,by decide⟩ : ℚ) (⟨29,80,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes72) n835_0_0v (fun _ => activeSpan72) n835_0_0t6
private theorem n835_0_0j7 : SpanFeatureComponent (atomOwner ⟨835,by decide⟩) 72 (⟨1951,5400,by decide,by decide⟩ : ℚ) (⟨29,80,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n835_0_0v (by simp) n835_0_0t7
private theorem n835_0_0j8 : SpanFeatureComponent (atomOwner ⟨835,by decide⟩) 72 (⟨1951,5400,by decide,by decide⟩ : ℚ) (⟨29,80,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n835_0_0v (by simp) n835_0_0t8
private theorem n835_0_0j9 : SpanFeatureComponent (atomOwner ⟨835,by decide⟩) 72 (⟨1951,5400,by decide,by decide⟩ : ℚ) (⟨29,80,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n835_0_0v (by simp) n835_0_0t9
private theorem n835_1_0j5 : SpanFeatureComponent (atomOwner ⟨835,by decide⟩) 72 (⟨1951,5400,by decide,by decide⟩ : ℚ) (⟨62533,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n835_1_0v (by simp) n835_1_0t5
private theorem n835_1_1j5 : SpanFeatureComponent (atomOwner ⟨835,by decide⟩) 72 (⟨62533,172800,by decide,by decide⟩ : ℚ) (⟨29,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n835_1_1v (by simp) n835_1_1t5
private theorem n835_0_0j5 : SpanFeatureComponent (atomOwner ⟨835,by decide⟩) 72 (⟨1951,5400,by decide,by decide⟩ : ℚ) (⟨29,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n835_1_0j5 n835_1_1j5
private theorem n835_0_0j4 : SpanFeatureComponent (atomOwner ⟨835,by decide⟩) 72 (⟨1951,5400,by decide,by decide⟩ : ℚ) (⟨29,80,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion79.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue835_valid endpointValue836_valid endpointPass835_4
private theorem n835_0_0j10 : SpanFeatureComponent (atomOwner ⟨835,by decide⟩) 72 (⟨1951,5400,by decide,by decide⟩ : ℚ) (⟨29,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion299.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue835_valid endpointValue836_valid endpointPass835_10
theorem atomReplay835 : Numerics.SpanFeatureBounds (atomOwner ⟨835,by decide⟩) (atomSpan ⟨835,by decide⟩) (atomLeft ⟨835,by decide⟩) (atomRight ⟨835,by decide⟩) := by
  have hs : atomSpan ⟨835,by decide⟩ = 72 := by decide +kernel
  have hl : atomLeft ⟨835,by decide⟩ = (⟨1951,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨835,by decide⟩ = (⟨29,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n835_0_0j0
  · exact n835_0_0j1
  · exact n835_0_0j2
  · exact n835_0_0j3
  · exact n835_0_0j4
  · exact n835_0_0j5
  · exact n835_0_0j6
  · exact n835_0_0j7
  · exact n835_0_0j8
  · exact n835_0_0j9
  · exact n835_0_0j10
private theorem n836_0_0j0 : SpanFeatureComponent (atomOwner ⟨836,by decide⟩) 72 (⟨29,80,by decide,by decide⟩ : ℚ) (⟨491,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n836_0_0v (by simp) n836_0_0t0
private theorem n836_0_0j1 : SpanFeatureComponent (atomOwner ⟨836,by decide⟩) 72 (⟨29,80,by decide,by decide⟩ : ℚ) (⟨491,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n836_0_0v (by simp) n836_0_0t1
private theorem n836_0_0j2 : SpanFeatureComponent (atomOwner ⟨836,by decide⟩) 72 (⟨29,80,by decide,by decide⟩ : ℚ) (⟨491,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n836_0_0v (by simp) n836_0_0t2
private theorem n836_0_0j3 : SpanFeatureComponent (atomOwner ⟨836,by decide⟩) 72 (⟨29,80,by decide,by decide⟩ : ℚ) (⟨491,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n836_0_0v (by simp) n836_0_0t3
private theorem n836_0_0j6 : SpanFeatureComponent (atomOwner ⟨836,by decide⟩) 72 (⟨29,80,by decide,by decide⟩ : ℚ) (⟨491,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes72) n836_0_0v (fun _ => activeSpan72) n836_0_0t6
private theorem n836_0_0j7 : SpanFeatureComponent (atomOwner ⟨836,by decide⟩) 72 (⟨29,80,by decide,by decide⟩ : ℚ) (⟨491,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n836_0_0v (by simp) n836_0_0t7
private theorem n836_0_0j8 : SpanFeatureComponent (atomOwner ⟨836,by decide⟩) 72 (⟨29,80,by decide,by decide⟩ : ℚ) (⟨491,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n836_0_0v (by simp) n836_0_0t8
private theorem n836_0_0j9 : SpanFeatureComponent (atomOwner ⟨836,by decide⟩) 72 (⟨29,80,by decide,by decide⟩ : ℚ) (⟨491,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n836_0_0v (by simp) n836_0_0t9
private theorem n836_1_0j5 : SpanFeatureComponent (atomOwner ⟨836,by decide⟩) 72 (⟨29,80,by decide,by decide⟩ : ℚ) (⟨62747,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n836_1_0v (by simp) n836_1_0t5
private theorem n836_1_1j5 : SpanFeatureComponent (atomOwner ⟨836,by decide⟩) 72 (⟨62747,172800,by decide,by decide⟩ : ℚ) (⟨491,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n836_1_1v (by simp) n836_1_1t5
private theorem n836_0_0j5 : SpanFeatureComponent (atomOwner ⟨836,by decide⟩) 72 (⟨29,80,by decide,by decide⟩ : ℚ) (⟨491,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n836_1_0j5 n836_1_1j5
private theorem n836_0_0j4 : SpanFeatureComponent (atomOwner ⟨836,by decide⟩) 72 (⟨29,80,by decide,by decide⟩ : ℚ) (⟨491,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion79.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue836_valid endpointValue837_valid endpointPass836_4
private theorem n836_0_0j10 : SpanFeatureComponent (atomOwner ⟨836,by decide⟩) 72 (⟨29,80,by decide,by decide⟩ : ℚ) (⟨491,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion299.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue836_valid endpointValue837_valid endpointPass836_10
theorem atomReplay836 : Numerics.SpanFeatureBounds (atomOwner ⟨836,by decide⟩) (atomSpan ⟨836,by decide⟩) (atomLeft ⟨836,by decide⟩) (atomRight ⟨836,by decide⟩) := by
  have hs : atomSpan ⟨836,by decide⟩ = 72 := by decide +kernel
  have hl : atomLeft ⟨836,by decide⟩ = (⟨29,80,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨836,by decide⟩ = (⟨491,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n836_0_0j0
  · exact n836_0_0j1
  · exact n836_0_0j2
  · exact n836_0_0j3
  · exact n836_0_0j4
  · exact n836_0_0j5
  · exact n836_0_0j6
  · exact n836_0_0j7
  · exact n836_0_0j8
  · exact n836_0_0j9
  · exact n836_0_0j10
private theorem n837_0_0j0 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨73,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n837_0_0v (by simp) n837_0_0t0
private theorem n837_0_0j1 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨73,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n837_0_0v (by simp) n837_0_0t1
private theorem n837_0_0j2 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨73,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n837_0_0v (by simp) n837_0_0t2
private theorem n837_0_0j3 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨73,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n837_0_0v (by simp) n837_0_0t3
private theorem n837_0_0j7 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨73,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n837_0_0v (by simp) n837_0_0t7
private theorem n837_0_0j8 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨73,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n837_0_0v (by simp) n837_0_0t8
private theorem n837_0_0j9 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨73,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n837_0_0v (by simp) n837_0_0t9
private theorem n837_1_0j6 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨1969,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes72) n837_1_0v (fun _ => activeSpan72) n837_1_0t6
private theorem n837_2_0j5 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨2331,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n837_2_0v (by simp) n837_2_0t5
private theorem n837_2_1j5 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨2331,6400,by decide,by decide⟩ : ℚ) (⟨1969,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n837_2_1v (by simp) n837_2_1t5
private theorem n837_1_0j5 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨1969,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n837_2_0j5 n837_2_1j5
private theorem n837_1_1j5 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨1969,5400,by decide,by decide⟩ : ℚ) (⟨73,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n837_1_1v (by simp) n837_1_1t5
private theorem n837_1_1j6 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨1969,5400,by decide,by decide⟩ : ℚ) (⟨73,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes72) n837_1_1v (fun _ => activeSpan72) n837_1_1t6
private theorem n837_0_0j5 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨73,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n837_1_0j5 n837_1_1j5
private theorem n837_0_0j6 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨73,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n837_1_0j6 n837_1_1j6
private theorem n837_0_0j4 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨73,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion79.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue837_valid endpointValue838_valid endpointPass837_4
private theorem n837_0_0j10 : SpanFeatureComponent (atomOwner ⟨837,by decide⟩) 72 (⟨491,1350,by decide,by decide⟩ : ℚ) (⟨73,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion299.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue837_valid endpointValue838_valid endpointPass837_10
theorem atomReplay837 : Numerics.SpanFeatureBounds (atomOwner ⟨837,by decide⟩) (atomSpan ⟨837,by decide⟩) (atomLeft ⟨837,by decide⟩) (atomRight ⟨837,by decide⟩) := by
  have hs : atomSpan ⟨837,by decide⟩ = 72 := by decide +kernel
  have hl : atomLeft ⟨837,by decide⟩ = (⟨491,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨837,by decide⟩ = (⟨73,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n837_0_0j0
  · exact n837_0_0j1
  · exact n837_0_0j2
  · exact n837_0_0j3
  · exact n837_0_0j4
  · exact n837_0_0j5
  · exact n837_0_0j6
  · exact n837_0_0j7
  · exact n837_0_0j8
  · exact n837_0_0j9
  · exact n837_0_0j10
private theorem n838_0_0j0 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨989,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n838_0_0v (by simp) n838_0_0t0
private theorem n838_0_0j1 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨989,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n838_0_0v (by simp) n838_0_0t1
private theorem n838_0_0j2 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨989,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n838_0_0v (by simp) n838_0_0t2
private theorem n838_0_0j3 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨989,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n838_0_0v (by simp) n838_0_0t3
private theorem n838_0_0j7 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨989,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n838_0_0v (by simp) n838_0_0t7
private theorem n838_0_0j8 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨989,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n838_0_0v (by simp) n838_0_0t8
private theorem n838_0_0j9 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨989,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n838_0_0v (by simp) n838_0_0t9
private theorem n838_1_0j6 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨1973,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes73) n838_1_0v (fun _ => activeSpan73) n838_1_0t6
private theorem n838_2_0j5 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨63089,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n838_2_0v (by simp) n838_2_0t5
private theorem n838_2_1j5 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨63089,172800,by decide,by decide⟩ : ℚ) (⟨1973,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n838_2_1v (by simp) n838_2_1t5
private theorem n838_1_0j5 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨1973,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n838_2_0j5 n838_2_1j5
private theorem n838_1_1j5 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨1973,5400,by decide,by decide⟩ : ℚ) (⟨989,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n838_1_1v (by simp) n838_1_1t5
private theorem n838_1_1j6 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨1973,5400,by decide,by decide⟩ : ℚ) (⟨989,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes73) n838_1_1v (fun _ => activeSpan73) n838_1_1t6
private theorem n838_0_0j5 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨989,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n838_1_0j5 n838_1_1j5
private theorem n838_0_0j6 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨989,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n838_1_0j6 n838_1_1j6
private theorem n838_0_0j4 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨989,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion80.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue838_valid endpointValue839_valid endpointPass838_4
private theorem n838_0_0j10 : SpanFeatureComponent (atomOwner ⟨838,by decide⟩) 73 (⟨73,200,by decide,by decide⟩ : ℚ) (⟨989,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion300.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue838_valid endpointValue839_valid endpointPass838_10
theorem atomReplay838 : Numerics.SpanFeatureBounds (atomOwner ⟨838,by decide⟩) (atomSpan ⟨838,by decide⟩) (atomLeft ⟨838,by decide⟩) (atomRight ⟨838,by decide⟩) := by
  have hs : atomSpan ⟨838,by decide⟩ = 73 := by decide +kernel
  have hl : atomLeft ⟨838,by decide⟩ = (⟨73,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨838,by decide⟩ = (⟨989,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n838_0_0j0
  · exact n838_0_0j1
  · exact n838_0_0j2
  · exact n838_0_0j3
  · exact n838_0_0j4
  · exact n838_0_0j5
  · exact n838_0_0j6
  · exact n838_0_0j7
  · exact n838_0_0j8
  · exact n838_0_0j9
  · exact n838_0_0j10
private theorem n839_0_0j0 : SpanFeatureComponent (atomOwner ⟨839,by decide⟩) 73 (⟨989,2700,by decide,by decide⟩ : ℚ) (⟨147,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n839_0_0v (by simp) n839_0_0t0
private theorem n839_0_0j1 : SpanFeatureComponent (atomOwner ⟨839,by decide⟩) 73 (⟨989,2700,by decide,by decide⟩ : ℚ) (⟨147,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n839_0_0v (by simp) n839_0_0t1
private theorem n839_0_0j2 : SpanFeatureComponent (atomOwner ⟨839,by decide⟩) 73 (⟨989,2700,by decide,by decide⟩ : ℚ) (⟨147,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n839_0_0v (by simp) n839_0_0t2
private theorem n839_0_0j3 : SpanFeatureComponent (atomOwner ⟨839,by decide⟩) 73 (⟨989,2700,by decide,by decide⟩ : ℚ) (⟨147,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n839_0_0v (by simp) n839_0_0t3
private theorem n839_0_0j6 : SpanFeatureComponent (atomOwner ⟨839,by decide⟩) 73 (⟨989,2700,by decide,by decide⟩ : ℚ) (⟨147,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes73) n839_0_0v (fun _ => activeSpan73) n839_0_0t6
private theorem n839_0_0j7 : SpanFeatureComponent (atomOwner ⟨839,by decide⟩) 73 (⟨989,2700,by decide,by decide⟩ : ℚ) (⟨147,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n839_0_0v (by simp) n839_0_0t7
private theorem n839_0_0j8 : SpanFeatureComponent (atomOwner ⟨839,by decide⟩) 73 (⟨989,2700,by decide,by decide⟩ : ℚ) (⟨147,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n839_0_0v (by simp) n839_0_0t8
private theorem n839_0_0j9 : SpanFeatureComponent (atomOwner ⟨839,by decide⟩) 73 (⟨989,2700,by decide,by decide⟩ : ℚ) (⟨147,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n839_0_0v (by simp) n839_0_0t9
private theorem n839_1_0j5 : SpanFeatureComponent (atomOwner ⟨839,by decide⟩) 73 (⟨989,2700,by decide,by decide⟩ : ℚ) (⟨63397,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n839_1_0v (by simp) n839_1_0t5
private theorem n839_1_1j5 : SpanFeatureComponent (atomOwner ⟨839,by decide⟩) 73 (⟨63397,172800,by decide,by decide⟩ : ℚ) (⟨147,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n839_1_1v (by simp) n839_1_1t5
private theorem n839_0_0j5 : SpanFeatureComponent (atomOwner ⟨839,by decide⟩) 73 (⟨989,2700,by decide,by decide⟩ : ℚ) (⟨147,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n839_1_0j5 n839_1_1j5
private theorem n839_0_0j4 : SpanFeatureComponent (atomOwner ⟨839,by decide⟩) 73 (⟨989,2700,by decide,by decide⟩ : ℚ) (⟨147,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion80.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue839_valid endpointValue840_valid endpointPass839_4
private theorem n839_0_0j10 : SpanFeatureComponent (atomOwner ⟨839,by decide⟩) 73 (⟨989,2700,by decide,by decide⟩ : ℚ) (⟨147,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion300.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue839_valid endpointValue840_valid endpointPass839_10
theorem atomReplay839 : Numerics.SpanFeatureBounds (atomOwner ⟨839,by decide⟩) (atomSpan ⟨839,by decide⟩) (atomLeft ⟨839,by decide⟩) (atomRight ⟨839,by decide⟩) := by
  have hs : atomSpan ⟨839,by decide⟩ = 73 := by decide +kernel
  have hl : atomLeft ⟨839,by decide⟩ = (⟨989,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨839,by decide⟩ = (⟨147,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n839_0_0j0
  · exact n839_0_0j1
  · exact n839_0_0j2
  · exact n839_0_0j3
  · exact n839_0_0j4
  · exact n839_0_0j5
  · exact n839_0_0j6
  · exact n839_0_0j7
  · exact n839_0_0j8
  · exact n839_0_0j9
  · exact n839_0_0j10
private theorem n840_0_0j0 : SpanFeatureComponent (atomOwner ⟨840,by decide⟩) 73 (⟨147,400,by decide,by decide⟩ : ℚ) (⟨1991,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n840_0_0v (by simp) n840_0_0t0
private theorem n840_0_0j1 : SpanFeatureComponent (atomOwner ⟨840,by decide⟩) 73 (⟨147,400,by decide,by decide⟩ : ℚ) (⟨1991,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n840_0_0v (by simp) n840_0_0t1
private theorem n840_0_0j2 : SpanFeatureComponent (atomOwner ⟨840,by decide⟩) 73 (⟨147,400,by decide,by decide⟩ : ℚ) (⟨1991,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n840_0_0v (by simp) n840_0_0t2
private theorem n840_0_0j3 : SpanFeatureComponent (atomOwner ⟨840,by decide⟩) 73 (⟨147,400,by decide,by decide⟩ : ℚ) (⟨1991,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n840_0_0v (by simp) n840_0_0t3
private theorem n840_0_0j6 : SpanFeatureComponent (atomOwner ⟨840,by decide⟩) 73 (⟨147,400,by decide,by decide⟩ : ℚ) (⟨1991,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes73) n840_0_0v (fun _ => activeSpan73) n840_0_0t6
private theorem n840_0_0j7 : SpanFeatureComponent (atomOwner ⟨840,by decide⟩) 73 (⟨147,400,by decide,by decide⟩ : ℚ) (⟨1991,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n840_0_0v (by simp) n840_0_0t7
private theorem n840_0_0j8 : SpanFeatureComponent (atomOwner ⟨840,by decide⟩) 73 (⟨147,400,by decide,by decide⟩ : ℚ) (⟨1991,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n840_0_0v (by simp) n840_0_0t8
private theorem n840_0_0j9 : SpanFeatureComponent (atomOwner ⟨840,by decide⟩) 73 (⟨147,400,by decide,by decide⟩ : ℚ) (⟨1991,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n840_0_0v (by simp) n840_0_0t9
private theorem n840_1_0j5 : SpanFeatureComponent (atomOwner ⟨840,by decide⟩) 73 (⟨147,400,by decide,by decide⟩ : ℚ) (⟨63611,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n840_1_0v (by simp) n840_1_0t5
private theorem n840_1_1j5 : SpanFeatureComponent (atomOwner ⟨840,by decide⟩) 73 (⟨63611,172800,by decide,by decide⟩ : ℚ) (⟨1991,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n840_1_1v (by simp) n840_1_1t5
private theorem n840_0_0j5 : SpanFeatureComponent (atomOwner ⟨840,by decide⟩) 73 (⟨147,400,by decide,by decide⟩ : ℚ) (⟨1991,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n840_1_0j5 n840_1_1j5
private theorem n840_0_0j4 : SpanFeatureComponent (atomOwner ⟨840,by decide⟩) 73 (⟨147,400,by decide,by decide⟩ : ℚ) (⟨1991,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion80.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue840_valid endpointValue841_valid endpointPass840_4
private theorem n840_0_0j10 : SpanFeatureComponent (atomOwner ⟨840,by decide⟩) 73 (⟨147,400,by decide,by decide⟩ : ℚ) (⟨1991,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion300.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue840_valid endpointValue841_valid endpointPass840_10
theorem atomReplay840 : Numerics.SpanFeatureBounds (atomOwner ⟨840,by decide⟩) (atomSpan ⟨840,by decide⟩) (atomLeft ⟨840,by decide⟩) (atomRight ⟨840,by decide⟩) := by
  have hs : atomSpan ⟨840,by decide⟩ = 73 := by decide +kernel
  have hl : atomLeft ⟨840,by decide⟩ = (⟨147,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨840,by decide⟩ = (⟨1991,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n840_0_0j0
  · exact n840_0_0j1
  · exact n840_0_0j2
  · exact n840_0_0j3
  · exact n840_0_0j4
  · exact n840_0_0j5
  · exact n840_0_0j6
  · exact n840_0_0j7
  · exact n840_0_0j8
  · exact n840_0_0j9
  · exact n840_0_0j10
private theorem n841_0_0j0 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨37,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n841_0_0v (by simp) n841_0_0t0
private theorem n841_0_0j1 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨37,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n841_0_0v (by simp) n841_0_0t1
private theorem n841_0_0j2 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨37,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n841_0_0v (by simp) n841_0_0t2
private theorem n841_0_0j3 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨37,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n841_0_0v (by simp) n841_0_0t3
private theorem n841_0_0j7 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨37,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n841_0_0v (by simp) n841_0_0t7
private theorem n841_0_0j8 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨37,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n841_0_0v (by simp) n841_0_0t8
private theorem n841_0_0j9 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨37,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n841_0_0v (by simp) n841_0_0t9
private theorem n841_1_0j6 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨499,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes73) n841_1_0v (fun _ => activeSpan73) n841_1_0t6
private theorem n841_2_0j5 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨2363,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n841_2_0v (by simp) n841_2_0t5
private theorem n841_2_1j5 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨2363,6400,by decide,by decide⟩ : ℚ) (⟨499,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n841_2_1v (by simp) n841_2_1t5
private theorem n841_1_0j5 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨499,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n841_2_0j5 n841_2_1j5
private theorem n841_1_1j5 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨499,1350,by decide,by decide⟩ : ℚ) (⟨37,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n841_1_1v (by simp) n841_1_1t5
private theorem n841_1_1j6 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨499,1350,by decide,by decide⟩ : ℚ) (⟨37,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes73) n841_1_1v (fun _ => activeSpan73) n841_1_1t6
private theorem n841_0_0j5 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨37,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n841_1_0j5 n841_1_1j5
private theorem n841_0_0j6 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨37,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n841_1_0j6 n841_1_1j6
private theorem n841_0_0j4 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨37,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion80.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue841_valid endpointValue842_valid endpointPass841_4
private theorem n841_0_0j10 : SpanFeatureComponent (atomOwner ⟨841,by decide⟩) 73 (⟨1991,5400,by decide,by decide⟩ : ℚ) (⟨37,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion300.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue841_valid endpointValue842_valid endpointPass841_10
theorem atomReplay841 : Numerics.SpanFeatureBounds (atomOwner ⟨841,by decide⟩) (atomSpan ⟨841,by decide⟩) (atomLeft ⟨841,by decide⟩) (atomRight ⟨841,by decide⟩) := by
  have hs : atomSpan ⟨841,by decide⟩ = 73 := by decide +kernel
  have hl : atomLeft ⟨841,by decide⟩ = (⟨1991,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨841,by decide⟩ = (⟨37,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n841_0_0j0
  · exact n841_0_0j1
  · exact n841_0_0j2
  · exact n841_0_0j3
  · exact n841_0_0j4
  · exact n841_0_0j5
  · exact n841_0_0j6
  · exact n841_0_0j7
  · exact n841_0_0j8
  · exact n841_0_0j9
  · exact n841_0_0j10
private theorem n842_0_0j0 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨401,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n842_0_0v (by simp) n842_0_0t0
private theorem n842_0_0j1 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨401,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n842_0_0v (by simp) n842_0_0t1
private theorem n842_0_0j2 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨401,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n842_0_0v (by simp) n842_0_0t2
private theorem n842_0_0j3 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨401,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n842_0_0v (by simp) n842_0_0t3
private theorem n842_0_0j7 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨401,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n842_0_0v (by simp) n842_0_0t7
private theorem n842_0_0j8 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨401,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n842_0_0v (by simp) n842_0_0t8
private theorem n842_0_0j9 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨401,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n842_0_0v (by simp) n842_0_0t9
private theorem n842_2_0j5 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨63953,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n842_2_0v (by simp) n842_2_0t5
private theorem n842_2_0j6 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨63953,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes74) n842_2_0v (fun _ => activeSpan74) n842_2_0t6
private theorem n842_2_1j5 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨63953,172800,by decide,by decide⟩ : ℚ) (⟨10,27,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n842_2_1v (by simp) n842_2_1t5
private theorem n842_2_1j6 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨63953,172800,by decide,by decide⟩ : ℚ) (⟨10,27,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes74) n842_2_1v (fun _ => activeSpan74) n842_2_1t6
private theorem n842_1_0j5 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨10,27,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n842_2_0j5 n842_2_1j5
private theorem n842_1_0j6 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨10,27,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n842_2_0j6 n842_2_1j6
private theorem n842_1_1j5 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨10,27,by decide,by decide⟩ : ℚ) (⟨401,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n842_1_1v (by simp) n842_1_1t5
private theorem n842_1_1j6 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨10,27,by decide,by decide⟩ : ℚ) (⟨401,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes74) n842_1_1v (fun _ => activeSpan74) n842_1_1t6
private theorem n842_0_0j5 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨401,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n842_1_0j5 n842_1_1j5
private theorem n842_0_0j6 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨401,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n842_1_0j6 n842_1_1j6
private theorem n842_0_0j4 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨401,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion81.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue842_valid endpointValue843_valid endpointPass842_4
private theorem n842_0_0j10 : SpanFeatureComponent (atomOwner ⟨842,by decide⟩) 74 (⟨37,100,by decide,by decide⟩ : ℚ) (⟨401,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion301.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue842_valid endpointValue843_valid endpointPass842_10
theorem atomReplay842 : Numerics.SpanFeatureBounds (atomOwner ⟨842,by decide⟩) (atomSpan ⟨842,by decide⟩) (atomLeft ⟨842,by decide⟩) (atomRight ⟨842,by decide⟩) := by
  have hs : atomSpan ⟨842,by decide⟩ = 74 := by decide +kernel
  have hl : atomLeft ⟨842,by decide⟩ = (⟨37,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨842,by decide⟩ = (⟨401,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n842_0_0j0
  · exact n842_0_0j1
  · exact n842_0_0j2
  · exact n842_0_0j3
  · exact n842_0_0j4
  · exact n842_0_0j5
  · exact n842_0_0j6
  · exact n842_0_0j7
  · exact n842_0_0j8
  · exact n842_0_0j9
  · exact n842_0_0j10
private theorem n843_0_0j0 : SpanFeatureComponent (atomOwner ⟨843,by decide⟩) 74 (⟨401,1080,by decide,by decide⟩ : ℚ) (⟨149,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n843_0_0v (by simp) n843_0_0t0
private theorem n843_0_0j1 : SpanFeatureComponent (atomOwner ⟨843,by decide⟩) 74 (⟨401,1080,by decide,by decide⟩ : ℚ) (⟨149,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n843_0_0v (by simp) n843_0_0t1
private theorem n843_0_0j2 : SpanFeatureComponent (atomOwner ⟨843,by decide⟩) 74 (⟨401,1080,by decide,by decide⟩ : ℚ) (⟨149,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n843_0_0v (by simp) n843_0_0t2
private theorem n843_0_0j3 : SpanFeatureComponent (atomOwner ⟨843,by decide⟩) 74 (⟨401,1080,by decide,by decide⟩ : ℚ) (⟨149,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n843_0_0v (by simp) n843_0_0t3
private theorem n843_0_0j6 : SpanFeatureComponent (atomOwner ⟨843,by decide⟩) 74 (⟨401,1080,by decide,by decide⟩ : ℚ) (⟨149,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes74) n843_0_0v (fun _ => activeSpan74) n843_0_0t6
private theorem n843_0_0j7 : SpanFeatureComponent (atomOwner ⟨843,by decide⟩) 74 (⟨401,1080,by decide,by decide⟩ : ℚ) (⟨149,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n843_0_0v (by simp) n843_0_0t7
private theorem n843_0_0j8 : SpanFeatureComponent (atomOwner ⟨843,by decide⟩) 74 (⟨401,1080,by decide,by decide⟩ : ℚ) (⟨149,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n843_0_0v (by simp) n843_0_0t8
private theorem n843_0_0j9 : SpanFeatureComponent (atomOwner ⟨843,by decide⟩) 74 (⟨401,1080,by decide,by decide⟩ : ℚ) (⟨149,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n843_0_0v (by simp) n843_0_0t9
private theorem n843_1_0j5 : SpanFeatureComponent (atomOwner ⟨843,by decide⟩) 74 (⟨401,1080,by decide,by decide⟩ : ℚ) (⟨64261,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n843_1_0v (by simp) n843_1_0t5
private theorem n843_1_1j5 : SpanFeatureComponent (atomOwner ⟨843,by decide⟩) 74 (⟨64261,172800,by decide,by decide⟩ : ℚ) (⟨149,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n843_1_1v (by simp) n843_1_1t5
private theorem n843_0_0j5 : SpanFeatureComponent (atomOwner ⟨843,by decide⟩) 74 (⟨401,1080,by decide,by decide⟩ : ℚ) (⟨149,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n843_1_0j5 n843_1_1j5
private theorem n843_0_0j4 : SpanFeatureComponent (atomOwner ⟨843,by decide⟩) 74 (⟨401,1080,by decide,by decide⟩ : ℚ) (⟨149,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion81.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue843_valid endpointValue844_valid endpointPass843_4
private theorem n843_0_0j10 : SpanFeatureComponent (atomOwner ⟨843,by decide⟩) 74 (⟨401,1080,by decide,by decide⟩ : ℚ) (⟨149,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion301.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue843_valid endpointValue844_valid endpointPass843_10
theorem atomReplay843 : Numerics.SpanFeatureBounds (atomOwner ⟨843,by decide⟩) (atomSpan ⟨843,by decide⟩) (atomLeft ⟨843,by decide⟩) (atomRight ⟨843,by decide⟩) := by
  have hs : atomSpan ⟨843,by decide⟩ = 74 := by decide +kernel
  have hl : atomLeft ⟨843,by decide⟩ = (⟨401,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨843,by decide⟩ = (⟨149,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n843_0_0j0
  · exact n843_0_0j1
  · exact n843_0_0j2
  · exact n843_0_0j3
  · exact n843_0_0j4
  · exact n843_0_0j5
  · exact n843_0_0j6
  · exact n843_0_0j7
  · exact n843_0_0j8
  · exact n843_0_0j9
  · exact n843_0_0j10
private theorem n844_0_0j0 : SpanFeatureComponent (atomOwner ⟨844,by decide⟩) 74 (⟨149,400,by decide,by decide⟩ : ℚ) (⟨1009,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n844_0_0v (by simp) n844_0_0t0
private theorem n844_0_0j1 : SpanFeatureComponent (atomOwner ⟨844,by decide⟩) 74 (⟨149,400,by decide,by decide⟩ : ℚ) (⟨1009,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n844_0_0v (by simp) n844_0_0t1
private theorem n844_0_0j2 : SpanFeatureComponent (atomOwner ⟨844,by decide⟩) 74 (⟨149,400,by decide,by decide⟩ : ℚ) (⟨1009,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n844_0_0v (by simp) n844_0_0t2
private theorem n844_0_0j3 : SpanFeatureComponent (atomOwner ⟨844,by decide⟩) 74 (⟨149,400,by decide,by decide⟩ : ℚ) (⟨1009,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n844_0_0v (by simp) n844_0_0t3
private theorem n844_0_0j6 : SpanFeatureComponent (atomOwner ⟨844,by decide⟩) 74 (⟨149,400,by decide,by decide⟩ : ℚ) (⟨1009,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes74) n844_0_0v (fun _ => activeSpan74) n844_0_0t6
private theorem n844_0_0j7 : SpanFeatureComponent (atomOwner ⟨844,by decide⟩) 74 (⟨149,400,by decide,by decide⟩ : ℚ) (⟨1009,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n844_0_0v (by simp) n844_0_0t7
private theorem n844_0_0j8 : SpanFeatureComponent (atomOwner ⟨844,by decide⟩) 74 (⟨149,400,by decide,by decide⟩ : ℚ) (⟨1009,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n844_0_0v (by simp) n844_0_0t8
private theorem n844_0_0j9 : SpanFeatureComponent (atomOwner ⟨844,by decide⟩) 74 (⟨149,400,by decide,by decide⟩ : ℚ) (⟨1009,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n844_0_0v (by simp) n844_0_0t9
private theorem n844_1_0j5 : SpanFeatureComponent (atomOwner ⟨844,by decide⟩) 74 (⟨149,400,by decide,by decide⟩ : ℚ) (⟨2579,6912,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n844_1_0v (by simp) n844_1_0t5
private theorem n844_1_1j5 : SpanFeatureComponent (atomOwner ⟨844,by decide⟩) 74 (⟨2579,6912,by decide,by decide⟩ : ℚ) (⟨1009,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n844_1_1v (by simp) n844_1_1t5
private theorem n844_0_0j5 : SpanFeatureComponent (atomOwner ⟨844,by decide⟩) 74 (⟨149,400,by decide,by decide⟩ : ℚ) (⟨1009,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n844_1_0j5 n844_1_1j5
private theorem n844_0_0j4 : SpanFeatureComponent (atomOwner ⟨844,by decide⟩) 74 (⟨149,400,by decide,by decide⟩ : ℚ) (⟨1009,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion81.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue844_valid endpointValue845_valid endpointPass844_4
private theorem n844_0_0j10 : SpanFeatureComponent (atomOwner ⟨844,by decide⟩) 74 (⟨149,400,by decide,by decide⟩ : ℚ) (⟨1009,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion301.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue844_valid endpointValue845_valid endpointPass844_10
theorem atomReplay844 : Numerics.SpanFeatureBounds (atomOwner ⟨844,by decide⟩) (atomSpan ⟨844,by decide⟩) (atomLeft ⟨844,by decide⟩) (atomRight ⟨844,by decide⟩) := by
  have hs : atomSpan ⟨844,by decide⟩ = 74 := by decide +kernel
  have hl : atomLeft ⟨844,by decide⟩ = (⟨149,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨844,by decide⟩ = (⟨1009,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n844_0_0j0
  · exact n844_0_0j1
  · exact n844_0_0j2
  · exact n844_0_0j3
  · exact n844_0_0j4
  · exact n844_0_0j5
  · exact n844_0_0j6
  · exact n844_0_0j7
  · exact n844_0_0j8
  · exact n844_0_0j9
  · exact n844_0_0j10
private theorem n845_0_0j0 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n845_0_0v (by simp) n845_0_0t0
private theorem n845_0_0j1 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n845_0_0v (by simp) n845_0_0t1
private theorem n845_0_0j2 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n845_0_0v (by simp) n845_0_0t2
private theorem n845_0_0j3 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n845_0_0v (by simp) n845_0_0t3
private theorem n845_0_0j7 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n845_0_0v (by simp) n845_0_0t7
private theorem n845_0_0j8 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n845_0_0v (by simp) n845_0_0t8
private theorem n845_0_0j9 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n845_0_0v (by simp) n845_0_0t9
private theorem n845_1_0j6 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨2023,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes74) n845_1_0v (fun _ => activeSpan74) n845_1_0t6
private theorem n845_2_0j5 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨479,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n845_2_0v (by simp) n845_2_0t5
private theorem n845_2_1j5 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨479,1280,by decide,by decide⟩ : ℚ) (⟨2023,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n845_2_1v (by simp) n845_2_1t5
private theorem n845_1_0j5 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨2023,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n845_2_0j5 n845_2_1j5
private theorem n845_1_1j5 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨2023,5400,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n845_1_1v (by simp) n845_1_1t5
private theorem n845_2_2j6 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨2023,5400,by decide,by decide⟩ : ℚ) (⟨64783,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes74) n845_2_2v (fun _ => activeSpan74) n845_2_2t6
private theorem n845_2_3j6 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨64783,172800,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes74) n845_2_3v (fun _ => activeSpan74) n845_2_3t6
private theorem n845_1_1j6 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨2023,5400,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n845_2_2j6 n845_2_3j6
private theorem n845_0_0j5 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n845_1_0j5 n845_1_1j5
private theorem n845_0_0j6 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n845_1_0j6 n845_1_1j6
private theorem n845_0_0j4 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion81.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue845_valid endpointValue846_valid endpointPass845_4
private theorem n845_0_0j10 : SpanFeatureComponent (atomOwner ⟨845,by decide⟩) 74 (⟨1009,2700,by decide,by decide⟩ : ℚ) (⟨3,8,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion301.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue845_valid endpointValue846_valid endpointPass845_10
theorem atomReplay845 : Numerics.SpanFeatureBounds (atomOwner ⟨845,by decide⟩) (atomSpan ⟨845,by decide⟩) (atomLeft ⟨845,by decide⟩) (atomRight ⟨845,by decide⟩) := by
  have hs : atomSpan ⟨845,by decide⟩ = 74 := by decide +kernel
  have hl : atomLeft ⟨845,by decide⟩ = (⟨1009,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨845,by decide⟩ = (⟨3,8,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n845_0_0j0
  · exact n845_0_0j1
  · exact n845_0_0j2
  · exact n845_0_0j3
  · exact n845_0_0j4
  · exact n845_0_0j5
  · exact n845_0_0j6
  · exact n845_0_0j7
  · exact n845_0_0j8
  · exact n845_0_0j9
  · exact n845_0_0j10
private theorem n846_0_0j0 : SpanFeatureComponent (atomOwner ⟨846,by decide⟩) 75 (⟨3,8,by decide,by decide⟩ : ℚ) (⟨2027,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n846_0_0v (by simp) n846_0_0t0
private theorem n846_0_0j1 : SpanFeatureComponent (atomOwner ⟨846,by decide⟩) 75 (⟨3,8,by decide,by decide⟩ : ℚ) (⟨2027,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n846_0_0v (by simp) n846_0_0t1
private theorem n846_0_0j2 : SpanFeatureComponent (atomOwner ⟨846,by decide⟩) 75 (⟨3,8,by decide,by decide⟩ : ℚ) (⟨2027,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n846_0_0v (by simp) n846_0_0t2
private theorem n846_0_0j3 : SpanFeatureComponent (atomOwner ⟨846,by decide⟩) 75 (⟨3,8,by decide,by decide⟩ : ℚ) (⟨2027,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n846_0_0v (by simp) n846_0_0t3
private theorem n846_0_0j6 : SpanFeatureComponent (atomOwner ⟨846,by decide⟩) 75 (⟨3,8,by decide,by decide⟩ : ℚ) (⟨2027,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes75) n846_0_0v (fun _ => activeSpan75) n846_0_0t6
private theorem n846_0_0j7 : SpanFeatureComponent (atomOwner ⟨846,by decide⟩) 75 (⟨3,8,by decide,by decide⟩ : ℚ) (⟨2027,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n846_0_0v (by simp) n846_0_0t7
private theorem n846_0_0j8 : SpanFeatureComponent (atomOwner ⟨846,by decide⟩) 75 (⟨3,8,by decide,by decide⟩ : ℚ) (⟨2027,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n846_0_0v (by simp) n846_0_0t8
private theorem n846_0_0j9 : SpanFeatureComponent (atomOwner ⟨846,by decide⟩) 75 (⟨3,8,by decide,by decide⟩ : ℚ) (⟨2027,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n846_0_0v (by simp) n846_0_0t9
private theorem n846_1_0j5 : SpanFeatureComponent (atomOwner ⟨846,by decide⟩) 75 (⟨3,8,by decide,by decide⟩ : ℚ) (⟨64817,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n846_1_0v (by simp) n846_1_0t5
private theorem n846_1_1j5 : SpanFeatureComponent (atomOwner ⟨846,by decide⟩) 75 (⟨64817,172800,by decide,by decide⟩ : ℚ) (⟨2027,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n846_1_1v (by simp) n846_1_1t5
private theorem n846_0_0j5 : SpanFeatureComponent (atomOwner ⟨846,by decide⟩) 75 (⟨3,8,by decide,by decide⟩ : ℚ) (⟨2027,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n846_1_0j5 n846_1_1j5
private theorem n846_0_0j4 : SpanFeatureComponent (atomOwner ⟨846,by decide⟩) 75 (⟨3,8,by decide,by decide⟩ : ℚ) (⟨2027,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion82.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue846_valid endpointValue847_valid endpointPass846_4
private theorem n846_0_0j10 : SpanFeatureComponent (atomOwner ⟨846,by decide⟩) 75 (⟨3,8,by decide,by decide⟩ : ℚ) (⟨2027,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion302.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue846_valid endpointValue847_valid endpointPass846_10
theorem atomReplay846 : Numerics.SpanFeatureBounds (atomOwner ⟨846,by decide⟩) (atomSpan ⟨846,by decide⟩) (atomLeft ⟨846,by decide⟩) (atomRight ⟨846,by decide⟩) := by
  have hs : atomSpan ⟨846,by decide⟩ = 75 := by decide +kernel
  have hl : atomLeft ⟨846,by decide⟩ = (⟨3,8,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨846,by decide⟩ = (⟨2027,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n846_0_0j0
  · exact n846_0_0j1
  · exact n846_0_0j2
  · exact n846_0_0j3
  · exact n846_0_0j4
  · exact n846_0_0j5
  · exact n846_0_0j6
  · exact n846_0_0j7
  · exact n846_0_0j8
  · exact n846_0_0j9
  · exact n846_0_0j10
private theorem n847_0_0j0 : SpanFeatureComponent (atomOwner ⟨847,by decide⟩) 75 (⟨2027,5400,by decide,by decide⟩ : ℚ) (⟨254,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n847_0_0v (by simp) n847_0_0t0
private theorem n847_0_0j1 : SpanFeatureComponent (atomOwner ⟨847,by decide⟩) 75 (⟨2027,5400,by decide,by decide⟩ : ℚ) (⟨254,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n847_0_0v (by simp) n847_0_0t1
private theorem n847_0_0j2 : SpanFeatureComponent (atomOwner ⟨847,by decide⟩) 75 (⟨2027,5400,by decide,by decide⟩ : ℚ) (⟨254,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n847_0_0v (by simp) n847_0_0t2
private theorem n847_0_0j3 : SpanFeatureComponent (atomOwner ⟨847,by decide⟩) 75 (⟨2027,5400,by decide,by decide⟩ : ℚ) (⟨254,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n847_0_0v (by simp) n847_0_0t3
private theorem n847_0_0j6 : SpanFeatureComponent (atomOwner ⟨847,by decide⟩) 75 (⟨2027,5400,by decide,by decide⟩ : ℚ) (⟨254,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes75) n847_0_0v (fun _ => activeSpan75) n847_0_0t6
private theorem n847_0_0j7 : SpanFeatureComponent (atomOwner ⟨847,by decide⟩) 75 (⟨2027,5400,by decide,by decide⟩ : ℚ) (⟨254,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n847_0_0v (by simp) n847_0_0t7
private theorem n847_0_0j8 : SpanFeatureComponent (atomOwner ⟨847,by decide⟩) 75 (⟨2027,5400,by decide,by decide⟩ : ℚ) (⟨254,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n847_0_0v (by simp) n847_0_0t8
private theorem n847_0_0j9 : SpanFeatureComponent (atomOwner ⟨847,by decide⟩) 75 (⟨2027,5400,by decide,by decide⟩ : ℚ) (⟨254,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n847_0_0v (by simp) n847_0_0t9
private theorem n847_1_0j5 : SpanFeatureComponent (atomOwner ⟨847,by decide⟩) 75 (⟨2027,5400,by decide,by decide⟩ : ℚ) (⟨481,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n847_1_0v (by simp) n847_1_0t5
private theorem n847_1_1j5 : SpanFeatureComponent (atomOwner ⟨847,by decide⟩) 75 (⟨481,1280,by decide,by decide⟩ : ℚ) (⟨254,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n847_1_1v (by simp) n847_1_1t5
private theorem n847_0_0j5 : SpanFeatureComponent (atomOwner ⟨847,by decide⟩) 75 (⟨2027,5400,by decide,by decide⟩ : ℚ) (⟨254,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n847_1_0j5 n847_1_1j5
private theorem n847_0_0j4 : SpanFeatureComponent (atomOwner ⟨847,by decide⟩) 75 (⟨2027,5400,by decide,by decide⟩ : ℚ) (⟨254,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion82.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue847_valid endpointValue848_valid endpointPass847_4
private theorem n847_0_0j10 : SpanFeatureComponent (atomOwner ⟨847,by decide⟩) 75 (⟨2027,5400,by decide,by decide⟩ : ℚ) (⟨254,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion302.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue847_valid endpointValue848_valid endpointPass847_10
theorem atomReplay847 : Numerics.SpanFeatureBounds (atomOwner ⟨847,by decide⟩) (atomSpan ⟨847,by decide⟩) (atomLeft ⟨847,by decide⟩) (atomRight ⟨847,by decide⟩) := by
  have hs : atomSpan ⟨847,by decide⟩ = 75 := by decide +kernel
  have hl : atomLeft ⟨847,by decide⟩ = (⟨2027,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨847,by decide⟩ = (⟨254,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n847_0_0j0
  · exact n847_0_0j1
  · exact n847_0_0j2
  · exact n847_0_0j3
  · exact n847_0_0j4
  · exact n847_0_0j5
  · exact n847_0_0j6
  · exact n847_0_0j7
  · exact n847_0_0j8
  · exact n847_0_0j9
  · exact n847_0_0j10
private theorem n848_0_0j0 : SpanFeatureComponent (atomOwner ⟨848,by decide⟩) 75 (⟨254,675,by decide,by decide⟩ : ℚ) (⟨2605,6912,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n848_0_0v (by simp) n848_0_0t0
private theorem n848_0_0j1 : SpanFeatureComponent (atomOwner ⟨848,by decide⟩) 75 (⟨254,675,by decide,by decide⟩ : ℚ) (⟨2605,6912,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n848_0_0v (by simp) n848_0_0t1
private theorem n848_0_0j2 : SpanFeatureComponent (atomOwner ⟨848,by decide⟩) 75 (⟨254,675,by decide,by decide⟩ : ℚ) (⟨2605,6912,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n848_0_0v (by simp) n848_0_0t2
private theorem n848_0_0j3 : SpanFeatureComponent (atomOwner ⟨848,by decide⟩) 75 (⟨254,675,by decide,by decide⟩ : ℚ) (⟨2605,6912,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n848_0_0v (by simp) n848_0_0t3
private theorem n848_0_0j5 : SpanFeatureComponent (atomOwner ⟨848,by decide⟩) 75 (⟨254,675,by decide,by decide⟩ : ℚ) (⟨2605,6912,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n848_0_0v (by simp) n848_0_0t5
private theorem n848_0_0j6 : SpanFeatureComponent (atomOwner ⟨848,by decide⟩) 75 (⟨254,675,by decide,by decide⟩ : ℚ) (⟨2605,6912,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes75) n848_0_0v (fun _ => activeSpan75) n848_0_0t6
private theorem n848_0_0j7 : SpanFeatureComponent (atomOwner ⟨848,by decide⟩) 75 (⟨254,675,by decide,by decide⟩ : ℚ) (⟨2605,6912,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n848_0_0v (by simp) n848_0_0t7
private theorem n848_0_0j8 : SpanFeatureComponent (atomOwner ⟨848,by decide⟩) 75 (⟨254,675,by decide,by decide⟩ : ℚ) (⟨2605,6912,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n848_0_0v (by simp) n848_0_0t8
private theorem n848_0_0j9 : SpanFeatureComponent (atomOwner ⟨848,by decide⟩) 75 (⟨254,675,by decide,by decide⟩ : ℚ) (⟨2605,6912,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n848_0_0v (by simp) n848_0_0t9
private theorem n848_0_0j4 : SpanFeatureComponent (atomOwner ⟨848,by decide⟩) 75 (⟨254,675,by decide,by decide⟩ : ℚ) (⟨2605,6912,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion82.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue848_valid endpointValue849_valid endpointPass848_4
private theorem n848_0_0j10 : SpanFeatureComponent (atomOwner ⟨848,by decide⟩) 75 (⟨254,675,by decide,by decide⟩ : ℚ) (⟨2605,6912,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion302.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue848_valid endpointValue849_valid endpointPass848_10
theorem atomReplay848 : Numerics.SpanFeatureBounds (atomOwner ⟨848,by decide⟩) (atomSpan ⟨848,by decide⟩) (atomLeft ⟨848,by decide⟩) (atomRight ⟨848,by decide⟩) := by
  have hs : atomSpan ⟨848,by decide⟩ = 75 := by decide +kernel
  have hl : atomLeft ⟨848,by decide⟩ = (⟨254,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨848,by decide⟩ = (⟨2605,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n848_0_0j0
  · exact n848_0_0j1
  · exact n848_0_0j2
  · exact n848_0_0j3
  · exact n848_0_0j4
  · exact n848_0_0j5
  · exact n848_0_0j6
  · exact n848_0_0j7
  · exact n848_0_0j8
  · exact n848_0_0j9
  · exact n848_0_0j10
private theorem n849_0_0j0 : SpanFeatureComponent (atomOwner ⟨849,by decide⟩) 75 (⟨2605,6912,by decide,by decide⟩ : ℚ) (⟨151,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n849_0_0v (by simp) n849_0_0t0
private theorem n849_0_0j1 : SpanFeatureComponent (atomOwner ⟨849,by decide⟩) 75 (⟨2605,6912,by decide,by decide⟩ : ℚ) (⟨151,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n849_0_0v (by simp) n849_0_0t1
private theorem n849_0_0j2 : SpanFeatureComponent (atomOwner ⟨849,by decide⟩) 75 (⟨2605,6912,by decide,by decide⟩ : ℚ) (⟨151,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n849_0_0v (by simp) n849_0_0t2
private theorem n849_0_0j3 : SpanFeatureComponent (atomOwner ⟨849,by decide⟩) 75 (⟨2605,6912,by decide,by decide⟩ : ℚ) (⟨151,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n849_0_0v (by simp) n849_0_0t3
private theorem n849_0_0j5 : SpanFeatureComponent (atomOwner ⟨849,by decide⟩) 75 (⟨2605,6912,by decide,by decide⟩ : ℚ) (⟨151,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n849_0_0v (by simp) n849_0_0t5
private theorem n849_0_0j6 : SpanFeatureComponent (atomOwner ⟨849,by decide⟩) 75 (⟨2605,6912,by decide,by decide⟩ : ℚ) (⟨151,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes75) n849_0_0v (fun _ => activeSpan75) n849_0_0t6
private theorem n849_0_0j7 : SpanFeatureComponent (atomOwner ⟨849,by decide⟩) 75 (⟨2605,6912,by decide,by decide⟩ : ℚ) (⟨151,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n849_0_0v (by simp) n849_0_0t7
private theorem n849_0_0j8 : SpanFeatureComponent (atomOwner ⟨849,by decide⟩) 75 (⟨2605,6912,by decide,by decide⟩ : ℚ) (⟨151,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n849_0_0v (by simp) n849_0_0t8
private theorem n849_0_0j9 : SpanFeatureComponent (atomOwner ⟨849,by decide⟩) 75 (⟨2605,6912,by decide,by decide⟩ : ℚ) (⟨151,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n849_0_0v (by simp) n849_0_0t9
private theorem n849_0_0j4 : SpanFeatureComponent (atomOwner ⟨849,by decide⟩) 75 (⟨2605,6912,by decide,by decide⟩ : ℚ) (⟨151,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion82.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue849_valid endpointValue850_valid endpointPass849_4
private theorem n849_0_0j10 : SpanFeatureComponent (atomOwner ⟨849,by decide⟩) 75 (⟨2605,6912,by decide,by decide⟩ : ℚ) (⟨151,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion302.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue849_valid endpointValue850_valid endpointPass849_10
theorem atomReplay849 : Numerics.SpanFeatureBounds (atomOwner ⟨849,by decide⟩) (atomSpan ⟨849,by decide⟩) (atomLeft ⟨849,by decide⟩) (atomRight ⟨849,by decide⟩) := by
  have hs : atomSpan ⟨849,by decide⟩ = 75 := by decide +kernel
  have hl : atomLeft ⟨849,by decide⟩ = (⟨2605,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨849,by decide⟩ = (⟨151,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n849_0_0j0
  · exact n849_0_0j1
  · exact n849_0_0j2
  · exact n849_0_0j3
  · exact n849_0_0j4
  · exact n849_0_0j5
  · exact n849_0_0j6
  · exact n849_0_0j7
  · exact n849_0_0j8
  · exact n849_0_0j9
  · exact n849_0_0j10
private theorem n850_0_0j0 : SpanFeatureComponent (atomOwner ⟨850,by decide⟩) 75 (⟨151,400,by decide,by decide⟩ : ℚ) (⟨65339,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n850_0_0v (by simp) n850_0_0t0
private theorem n850_0_0j1 : SpanFeatureComponent (atomOwner ⟨850,by decide⟩) 75 (⟨151,400,by decide,by decide⟩ : ℚ) (⟨65339,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n850_0_0v (by simp) n850_0_0t1
private theorem n850_0_0j2 : SpanFeatureComponent (atomOwner ⟨850,by decide⟩) 75 (⟨151,400,by decide,by decide⟩ : ℚ) (⟨65339,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n850_0_0v (by simp) n850_0_0t2
private theorem n850_0_0j3 : SpanFeatureComponent (atomOwner ⟨850,by decide⟩) 75 (⟨151,400,by decide,by decide⟩ : ℚ) (⟨65339,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n850_0_0v (by simp) n850_0_0t3
private theorem n850_0_0j5 : SpanFeatureComponent (atomOwner ⟨850,by decide⟩) 75 (⟨151,400,by decide,by decide⟩ : ℚ) (⟨65339,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n850_0_0v (by simp) n850_0_0t5
private theorem n850_0_0j6 : SpanFeatureComponent (atomOwner ⟨850,by decide⟩) 75 (⟨151,400,by decide,by decide⟩ : ℚ) (⟨65339,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes75) n850_0_0v (fun _ => activeSpan75) n850_0_0t6
private theorem n850_0_0j7 : SpanFeatureComponent (atomOwner ⟨850,by decide⟩) 75 (⟨151,400,by decide,by decide⟩ : ℚ) (⟨65339,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n850_0_0v (by simp) n850_0_0t7
private theorem n850_0_0j8 : SpanFeatureComponent (atomOwner ⟨850,by decide⟩) 75 (⟨151,400,by decide,by decide⟩ : ℚ) (⟨65339,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n850_0_0v (by simp) n850_0_0t8
private theorem n850_0_0j9 : SpanFeatureComponent (atomOwner ⟨850,by decide⟩) 75 (⟨151,400,by decide,by decide⟩ : ℚ) (⟨65339,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n850_0_0v (by simp) n850_0_0t9
private theorem n850_0_0j4 : SpanFeatureComponent (atomOwner ⟨850,by decide⟩) 75 (⟨151,400,by decide,by decide⟩ : ℚ) (⟨65339,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion82.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue850_valid endpointValue851_valid endpointPass850_4
private theorem n850_0_0j10 : SpanFeatureComponent (atomOwner ⟨850,by decide⟩) 75 (⟨151,400,by decide,by decide⟩ : ℚ) (⟨65339,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion302.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue850_valid endpointValue851_valid endpointPass850_10
theorem atomReplay850 : Numerics.SpanFeatureBounds (atomOwner ⟨850,by decide⟩) (atomSpan ⟨850,by decide⟩) (atomLeft ⟨850,by decide⟩) (atomRight ⟨850,by decide⟩) := by
  have hs : atomSpan ⟨850,by decide⟩ = 75 := by decide +kernel
  have hl : atomLeft ⟨850,by decide⟩ = (⟨151,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨850,by decide⟩ = (⟨65339,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n850_0_0j0
  · exact n850_0_0j1
  · exact n850_0_0j2
  · exact n850_0_0j3
  · exact n850_0_0j4
  · exact n850_0_0j5
  · exact n850_0_0j6
  · exact n850_0_0j7
  · exact n850_0_0j8
  · exact n850_0_0j9
  · exact n850_0_0j10
private theorem n851_0_0j0 : SpanFeatureComponent (atomOwner ⟨851,by decide⟩) 75 (⟨65339,172800,by decide,by decide⟩ : ℚ) (⟨409,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n851_0_0v (by simp) n851_0_0t0
private theorem n851_0_0j1 : SpanFeatureComponent (atomOwner ⟨851,by decide⟩) 75 (⟨65339,172800,by decide,by decide⟩ : ℚ) (⟨409,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n851_0_0v (by simp) n851_0_0t1
private theorem n851_0_0j2 : SpanFeatureComponent (atomOwner ⟨851,by decide⟩) 75 (⟨65339,172800,by decide,by decide⟩ : ℚ) (⟨409,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n851_0_0v (by simp) n851_0_0t2
private theorem n851_0_0j3 : SpanFeatureComponent (atomOwner ⟨851,by decide⟩) 75 (⟨65339,172800,by decide,by decide⟩ : ℚ) (⟨409,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n851_0_0v (by simp) n851_0_0t3
private theorem n851_0_0j5 : SpanFeatureComponent (atomOwner ⟨851,by decide⟩) 75 (⟨65339,172800,by decide,by decide⟩ : ℚ) (⟨409,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n851_0_0v (by simp) n851_0_0t5
private theorem n851_0_0j6 : SpanFeatureComponent (atomOwner ⟨851,by decide⟩) 75 (⟨65339,172800,by decide,by decide⟩ : ℚ) (⟨409,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes75) n851_0_0v (fun _ => activeSpan75) n851_0_0t6
private theorem n851_0_0j7 : SpanFeatureComponent (atomOwner ⟨851,by decide⟩) 75 (⟨65339,172800,by decide,by decide⟩ : ℚ) (⟨409,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n851_0_0v (by simp) n851_0_0t7
private theorem n851_0_0j8 : SpanFeatureComponent (atomOwner ⟨851,by decide⟩) 75 (⟨65339,172800,by decide,by decide⟩ : ℚ) (⟨409,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n851_0_0v (by simp) n851_0_0t8
private theorem n851_0_0j9 : SpanFeatureComponent (atomOwner ⟨851,by decide⟩) 75 (⟨65339,172800,by decide,by decide⟩ : ℚ) (⟨409,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n851_0_0v (by simp) n851_0_0t9
private theorem n851_0_0j4 : SpanFeatureComponent (atomOwner ⟨851,by decide⟩) 75 (⟨65339,172800,by decide,by decide⟩ : ℚ) (⟨409,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion82.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue851_valid endpointValue852_valid endpointPass851_4
private theorem n851_0_0j10 : SpanFeatureComponent (atomOwner ⟨851,by decide⟩) 75 (⟨65339,172800,by decide,by decide⟩ : ℚ) (⟨409,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion302.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue851_valid endpointValue852_valid endpointPass851_10
theorem atomReplay851 : Numerics.SpanFeatureBounds (atomOwner ⟨851,by decide⟩) (atomSpan ⟨851,by decide⟩) (atomLeft ⟨851,by decide⟩) (atomRight ⟨851,by decide⟩) := by
  have hs : atomSpan ⟨851,by decide⟩ = 75 := by decide +kernel
  have hl : atomLeft ⟨851,by decide⟩ = (⟨65339,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨851,by decide⟩ = (⟨409,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n851_0_0j0
  · exact n851_0_0j1
  · exact n851_0_0j2
  · exact n851_0_0j3
  · exact n851_0_0j4
  · exact n851_0_0j5
  · exact n851_0_0j6
  · exact n851_0_0j7
  · exact n851_0_0j8
  · exact n851_0_0j9
  · exact n851_0_0j10
private theorem n852_0_0j0 : SpanFeatureComponent (atomOwner ⟨852,by decide⟩) 75 (⟨409,1080,by decide,by decide⟩ : ℚ) (⟨41,108,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n852_0_0v (by simp) n852_0_0t0
private theorem n852_0_0j1 : SpanFeatureComponent (atomOwner ⟨852,by decide⟩) 75 (⟨409,1080,by decide,by decide⟩ : ℚ) (⟨41,108,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n852_0_0v (by simp) n852_0_0t1
private theorem n852_0_0j2 : SpanFeatureComponent (atomOwner ⟨852,by decide⟩) 75 (⟨409,1080,by decide,by decide⟩ : ℚ) (⟨41,108,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n852_0_0v (by simp) n852_0_0t2
private theorem n852_0_0j3 : SpanFeatureComponent (atomOwner ⟨852,by decide⟩) 75 (⟨409,1080,by decide,by decide⟩ : ℚ) (⟨41,108,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n852_0_0v (by simp) n852_0_0t3
private theorem n852_0_0j6 : SpanFeatureComponent (atomOwner ⟨852,by decide⟩) 75 (⟨409,1080,by decide,by decide⟩ : ℚ) (⟨41,108,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes75) n852_0_0v (fun _ => activeSpan75) n852_0_0t6
private theorem n852_0_0j7 : SpanFeatureComponent (atomOwner ⟨852,by decide⟩) 75 (⟨409,1080,by decide,by decide⟩ : ℚ) (⟨41,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n852_0_0v (by simp) n852_0_0t7
private theorem n852_0_0j8 : SpanFeatureComponent (atomOwner ⟨852,by decide⟩) 75 (⟨409,1080,by decide,by decide⟩ : ℚ) (⟨41,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n852_0_0v (by simp) n852_0_0t8
private theorem n852_0_0j9 : SpanFeatureComponent (atomOwner ⟨852,by decide⟩) 75 (⟨409,1080,by decide,by decide⟩ : ℚ) (⟨41,108,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n852_0_0v (by simp) n852_0_0t9
private theorem n852_1_0j5 : SpanFeatureComponent (atomOwner ⟨852,by decide⟩) 75 (⟨409,1080,by decide,by decide⟩ : ℚ) (⟨2427,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n852_1_0v (by simp) n852_1_0t5
private theorem n852_1_1j5 : SpanFeatureComponent (atomOwner ⟨852,by decide⟩) 75 (⟨2427,6400,by decide,by decide⟩ : ℚ) (⟨41,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n852_1_1v (by simp) n852_1_1t5
private theorem n852_0_0j5 : SpanFeatureComponent (atomOwner ⟨852,by decide⟩) 75 (⟨409,1080,by decide,by decide⟩ : ℚ) (⟨41,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n852_1_0j5 n852_1_1j5
private theorem n852_0_0j4 : SpanFeatureComponent (atomOwner ⟨852,by decide⟩) 75 (⟨409,1080,by decide,by decide⟩ : ℚ) (⟨41,108,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion82.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue852_valid endpointValue853_valid endpointPass852_4
private theorem n852_0_0j10 : SpanFeatureComponent (atomOwner ⟨852,by decide⟩) 75 (⟨409,1080,by decide,by decide⟩ : ℚ) (⟨41,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion302.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue852_valid endpointValue853_valid endpointPass852_10
theorem atomReplay852 : Numerics.SpanFeatureBounds (atomOwner ⟨852,by decide⟩) (atomSpan ⟨852,by decide⟩) (atomLeft ⟨852,by decide⟩) (atomRight ⟨852,by decide⟩) := by
  have hs : atomSpan ⟨852,by decide⟩ = 75 := by decide +kernel
  have hl : atomLeft ⟨852,by decide⟩ = (⟨409,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨852,by decide⟩ = (⟨41,108,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n852_0_0j0
  · exact n852_0_0j1
  · exact n852_0_0j2
  · exact n852_0_0j3
  · exact n852_0_0j4
  · exact n852_0_0j5
  · exact n852_0_0j6
  · exact n852_0_0j7
  · exact n852_0_0j8
  · exact n852_0_0j9
  · exact n852_0_0j10
private theorem n853_0_0j0 : SpanFeatureComponent (atomOwner ⟨853,by decide⟩) 75 (⟨41,108,by decide,by decide⟩ : ℚ) (⟨19,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n853_0_0v (by simp) n853_0_0t0
private theorem n853_0_0j1 : SpanFeatureComponent (atomOwner ⟨853,by decide⟩) 75 (⟨41,108,by decide,by decide⟩ : ℚ) (⟨19,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n853_0_0v (by simp) n853_0_0t1
private theorem n853_0_0j2 : SpanFeatureComponent (atomOwner ⟨853,by decide⟩) 75 (⟨41,108,by decide,by decide⟩ : ℚ) (⟨19,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n853_0_0v (by simp) n853_0_0t2
private theorem n853_0_0j3 : SpanFeatureComponent (atomOwner ⟨853,by decide⟩) 75 (⟨41,108,by decide,by decide⟩ : ℚ) (⟨19,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n853_0_0v (by simp) n853_0_0t3
private theorem n853_0_0j5 : SpanFeatureComponent (atomOwner ⟨853,by decide⟩) 75 (⟨41,108,by decide,by decide⟩ : ℚ) (⟨19,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n853_0_0v (by simp) n853_0_0t5
private theorem n853_0_0j6 : SpanFeatureComponent (atomOwner ⟨853,by decide⟩) 75 (⟨41,108,by decide,by decide⟩ : ℚ) (⟨19,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes75) n853_0_0v (fun _ => activeSpan75) n853_0_0t6
private theorem n853_0_0j7 : SpanFeatureComponent (atomOwner ⟨853,by decide⟩) 75 (⟨41,108,by decide,by decide⟩ : ℚ) (⟨19,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n853_0_0v (by simp) n853_0_0t7
private theorem n853_0_0j8 : SpanFeatureComponent (atomOwner ⟨853,by decide⟩) 75 (⟨41,108,by decide,by decide⟩ : ℚ) (⟨19,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n853_0_0v (by simp) n853_0_0t8
private theorem n853_0_0j9 : SpanFeatureComponent (atomOwner ⟨853,by decide⟩) 75 (⟨41,108,by decide,by decide⟩ : ℚ) (⟨19,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n853_0_0v (by simp) n853_0_0t9
private theorem n853_0_0j4 : SpanFeatureComponent (atomOwner ⟨853,by decide⟩) 75 (⟨41,108,by decide,by decide⟩ : ℚ) (⟨19,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion82.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue853_valid endpointValue854_valid endpointPass853_4
private theorem n853_0_0j10 : SpanFeatureComponent (atomOwner ⟨853,by decide⟩) 75 (⟨41,108,by decide,by decide⟩ : ℚ) (⟨19,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion302.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue853_valid endpointValue854_valid endpointPass853_10
theorem atomReplay853 : Numerics.SpanFeatureBounds (atomOwner ⟨853,by decide⟩) (atomSpan ⟨853,by decide⟩) (atomLeft ⟨853,by decide⟩) (atomRight ⟨853,by decide⟩) := by
  have hs : atomSpan ⟨853,by decide⟩ = 75 := by decide +kernel
  have hl : atomLeft ⟨853,by decide⟩ = (⟨41,108,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨853,by decide⟩ = (⟨19,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n853_0_0j0
  · exact n853_0_0j1
  · exact n853_0_0j2
  · exact n853_0_0j3
  · exact n853_0_0j4
  · exact n853_0_0j5
  · exact n853_0_0j6
  · exact n853_0_0j7
  · exact n853_0_0j8
  · exact n853_0_0j9
  · exact n853_0_0j10
private theorem n854_0_0j0 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨19,50,by decide,by decide⟩ : ℚ) (⟨1027,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n854_0_0v (by simp) n854_0_0t0
private theorem n854_0_0j1 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨19,50,by decide,by decide⟩ : ℚ) (⟨1027,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n854_0_0v (by simp) n854_0_0t1
private theorem n854_0_0j2 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨19,50,by decide,by decide⟩ : ℚ) (⟨1027,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n854_0_0v (by simp) n854_0_0t2
private theorem n854_0_0j3 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨19,50,by decide,by decide⟩ : ℚ) (⟨1027,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n854_0_0v (by simp) n854_0_0t3
private theorem n854_0_0j7 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨19,50,by decide,by decide⟩ : ℚ) (⟨1027,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n854_0_0v (by simp) n854_0_0t7
private theorem n854_0_0j8 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨19,50,by decide,by decide⟩ : ℚ) (⟨1027,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n854_0_0v (by simp) n854_0_0t8
private theorem n854_0_0j9 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨19,50,by decide,by decide⟩ : ℚ) (⟨1027,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n854_0_0v (by simp) n854_0_0t9
private theorem n854_1_0j5 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨19,50,by decide,by decide⟩ : ℚ) (⟨65681,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n854_1_0v (by simp) n854_1_0t5
private theorem n854_1_0j6 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨19,50,by decide,by decide⟩ : ℚ) (⟨65681,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes76) n854_1_0v (fun _ => activeSpan76) n854_1_0t6
private theorem n854_1_1j5 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨65681,172800,by decide,by decide⟩ : ℚ) (⟨1027,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n854_1_1v (by simp) n854_1_1t5
private theorem n854_1_1j6 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨65681,172800,by decide,by decide⟩ : ℚ) (⟨1027,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes76) n854_1_1v (fun _ => activeSpan76) n854_1_1t6
private theorem n854_0_0j5 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨19,50,by decide,by decide⟩ : ℚ) (⟨1027,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n854_1_0j5 n854_1_1j5
private theorem n854_0_0j6 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨19,50,by decide,by decide⟩ : ℚ) (⟨1027,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n854_1_0j6 n854_1_1j6
private theorem n854_0_0j4 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨19,50,by decide,by decide⟩ : ℚ) (⟨1027,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion83.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue854_valid endpointValue855_valid endpointPass854_4
private theorem n854_0_0j10 : SpanFeatureComponent (atomOwner ⟨854,by decide⟩) 76 (⟨19,50,by decide,by decide⟩ : ℚ) (⟨1027,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion303.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue854_valid endpointValue855_valid endpointPass854_10
theorem atomReplay854 : Numerics.SpanFeatureBounds (atomOwner ⟨854,by decide⟩) (atomSpan ⟨854,by decide⟩) (atomLeft ⟨854,by decide⟩) (atomRight ⟨854,by decide⟩) := by
  have hs : atomSpan ⟨854,by decide⟩ = 76 := by decide +kernel
  have hl : atomLeft ⟨854,by decide⟩ = (⟨19,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨854,by decide⟩ = (⟨1027,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n854_0_0j0
  · exact n854_0_0j1
  · exact n854_0_0j2
  · exact n854_0_0j3
  · exact n854_0_0j4
  · exact n854_0_0j5
  · exact n854_0_0j6
  · exact n854_0_0j7
  · exact n854_0_0j8
  · exact n854_0_0j9
  · exact n854_0_0j10
private theorem n855_0_0j0 : SpanFeatureComponent (atomOwner ⟨855,by decide⟩) 76 (⟨1027,2700,by decide,by decide⟩ : ℚ) (⟨2059,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n855_0_0v (by simp) n855_0_0t0
private theorem n855_0_0j1 : SpanFeatureComponent (atomOwner ⟨855,by decide⟩) 76 (⟨1027,2700,by decide,by decide⟩ : ℚ) (⟨2059,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n855_0_0v (by simp) n855_0_0t1
private theorem n855_0_0j2 : SpanFeatureComponent (atomOwner ⟨855,by decide⟩) 76 (⟨1027,2700,by decide,by decide⟩ : ℚ) (⟨2059,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n855_0_0v (by simp) n855_0_0t2
private theorem n855_0_0j3 : SpanFeatureComponent (atomOwner ⟨855,by decide⟩) 76 (⟨1027,2700,by decide,by decide⟩ : ℚ) (⟨2059,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n855_0_0v (by simp) n855_0_0t3
private theorem n855_0_0j6 : SpanFeatureComponent (atomOwner ⟨855,by decide⟩) 76 (⟨1027,2700,by decide,by decide⟩ : ℚ) (⟨2059,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes76) n855_0_0v (fun _ => activeSpan76) n855_0_0t6
private theorem n855_0_0j7 : SpanFeatureComponent (atomOwner ⟨855,by decide⟩) 76 (⟨1027,2700,by decide,by decide⟩ : ℚ) (⟨2059,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n855_0_0v (by simp) n855_0_0t7
private theorem n855_0_0j8 : SpanFeatureComponent (atomOwner ⟨855,by decide⟩) 76 (⟨1027,2700,by decide,by decide⟩ : ℚ) (⟨2059,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n855_0_0v (by simp) n855_0_0t8
private theorem n855_0_0j9 : SpanFeatureComponent (atomOwner ⟨855,by decide⟩) 76 (⟨1027,2700,by decide,by decide⟩ : ℚ) (⟨2059,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n855_0_0v (by simp) n855_0_0t9
private theorem n855_1_0j5 : SpanFeatureComponent (atomOwner ⟨855,by decide⟩) 76 (⟨1027,2700,by decide,by decide⟩ : ℚ) (⟨2437,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n855_1_0v (by simp) n855_1_0t5
private theorem n855_1_1j5 : SpanFeatureComponent (atomOwner ⟨855,by decide⟩) 76 (⟨2437,6400,by decide,by decide⟩ : ℚ) (⟨2059,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n855_1_1v (by simp) n855_1_1t5
private theorem n855_0_0j5 : SpanFeatureComponent (atomOwner ⟨855,by decide⟩) 76 (⟨1027,2700,by decide,by decide⟩ : ℚ) (⟨2059,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n855_1_0j5 n855_1_1j5
private theorem n855_0_0j4 : SpanFeatureComponent (atomOwner ⟨855,by decide⟩) 76 (⟨1027,2700,by decide,by decide⟩ : ℚ) (⟨2059,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion83.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue855_valid endpointValue856_valid endpointPass855_4
private theorem n855_0_0j10 : SpanFeatureComponent (atomOwner ⟨855,by decide⟩) 76 (⟨1027,2700,by decide,by decide⟩ : ℚ) (⟨2059,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion303.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue855_valid endpointValue856_valid endpointPass855_10
theorem atomReplay855 : Numerics.SpanFeatureBounds (atomOwner ⟨855,by decide⟩) (atomSpan ⟨855,by decide⟩) (atomLeft ⟨855,by decide⟩) (atomRight ⟨855,by decide⟩) := by
  have hs : atomSpan ⟨855,by decide⟩ = 76 := by decide +kernel
  have hl : atomLeft ⟨855,by decide⟩ = (⟨1027,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨855,by decide⟩ = (⟨2059,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n855_0_0j0
  · exact n855_0_0j1
  · exact n855_0_0j2
  · exact n855_0_0j3
  · exact n855_0_0j4
  · exact n855_0_0j5
  · exact n855_0_0j6
  · exact n855_0_0j7
  · exact n855_0_0j8
  · exact n855_0_0j9
  · exact n855_0_0j10
private theorem n856_0_0j0 : SpanFeatureComponent (atomOwner ⟨856,by decide⟩) 76 (⟨2059,5400,by decide,by decide⟩ : ℚ) (⟨65989,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n856_0_0v (by simp) n856_0_0t0
private theorem n856_0_0j1 : SpanFeatureComponent (atomOwner ⟨856,by decide⟩) 76 (⟨2059,5400,by decide,by decide⟩ : ℚ) (⟨65989,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n856_0_0v (by simp) n856_0_0t1
private theorem n856_0_0j2 : SpanFeatureComponent (atomOwner ⟨856,by decide⟩) 76 (⟨2059,5400,by decide,by decide⟩ : ℚ) (⟨65989,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n856_0_0v (by simp) n856_0_0t2
private theorem n856_0_0j3 : SpanFeatureComponent (atomOwner ⟨856,by decide⟩) 76 (⟨2059,5400,by decide,by decide⟩ : ℚ) (⟨65989,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n856_0_0v (by simp) n856_0_0t3
private theorem n856_0_0j5 : SpanFeatureComponent (atomOwner ⟨856,by decide⟩) 76 (⟨2059,5400,by decide,by decide⟩ : ℚ) (⟨65989,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n856_0_0v (by simp) n856_0_0t5
private theorem n856_0_0j6 : SpanFeatureComponent (atomOwner ⟨856,by decide⟩) 76 (⟨2059,5400,by decide,by decide⟩ : ℚ) (⟨65989,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes76) n856_0_0v (fun _ => activeSpan76) n856_0_0t6
private theorem n856_0_0j7 : SpanFeatureComponent (atomOwner ⟨856,by decide⟩) 76 (⟨2059,5400,by decide,by decide⟩ : ℚ) (⟨65989,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n856_0_0v (by simp) n856_0_0t7
private theorem n856_0_0j8 : SpanFeatureComponent (atomOwner ⟨856,by decide⟩) 76 (⟨2059,5400,by decide,by decide⟩ : ℚ) (⟨65989,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n856_0_0v (by simp) n856_0_0t8
private theorem n856_0_0j9 : SpanFeatureComponent (atomOwner ⟨856,by decide⟩) 76 (⟨2059,5400,by decide,by decide⟩ : ℚ) (⟨65989,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n856_0_0v (by simp) n856_0_0t9
private theorem n856_0_0j4 : SpanFeatureComponent (atomOwner ⟨856,by decide⟩) 76 (⟨2059,5400,by decide,by decide⟩ : ℚ) (⟨65989,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion83.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue856_valid endpointValue857_valid endpointPass856_4
private theorem n856_0_0j10 : SpanFeatureComponent (atomOwner ⟨856,by decide⟩) 76 (⟨2059,5400,by decide,by decide⟩ : ℚ) (⟨65989,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion303.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue856_valid endpointValue857_valid endpointPass856_10
theorem atomReplay856 : Numerics.SpanFeatureBounds (atomOwner ⟨856,by decide⟩) (atomSpan ⟨856,by decide⟩) (atomLeft ⟨856,by decide⟩) (atomRight ⟨856,by decide⟩) := by
  have hs : atomSpan ⟨856,by decide⟩ = 76 := by decide +kernel
  have hl : atomLeft ⟨856,by decide⟩ = (⟨2059,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨856,by decide⟩ = (⟨65989,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n856_0_0j0
  · exact n856_0_0j1
  · exact n856_0_0j2
  · exact n856_0_0j3
  · exact n856_0_0j4
  · exact n856_0_0j5
  · exact n856_0_0j6
  · exact n856_0_0j7
  · exact n856_0_0j8
  · exact n856_0_0j9
  · exact n856_0_0j10
private theorem n857_0_0j0 : SpanFeatureComponent (atomOwner ⟨857,by decide⟩) 76 (⟨65989,172800,by decide,by decide⟩ : ℚ) (⟨153,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n857_0_0v (by simp) n857_0_0t0
private theorem n857_0_0j1 : SpanFeatureComponent (atomOwner ⟨857,by decide⟩) 76 (⟨65989,172800,by decide,by decide⟩ : ℚ) (⟨153,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n857_0_0v (by simp) n857_0_0t1
private theorem n857_0_0j2 : SpanFeatureComponent (atomOwner ⟨857,by decide⟩) 76 (⟨65989,172800,by decide,by decide⟩ : ℚ) (⟨153,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n857_0_0v (by simp) n857_0_0t2
private theorem n857_0_0j3 : SpanFeatureComponent (atomOwner ⟨857,by decide⟩) 76 (⟨65989,172800,by decide,by decide⟩ : ℚ) (⟨153,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n857_0_0v (by simp) n857_0_0t3
private theorem n857_0_0j5 : SpanFeatureComponent (atomOwner ⟨857,by decide⟩) 76 (⟨65989,172800,by decide,by decide⟩ : ℚ) (⟨153,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n857_0_0v (by simp) n857_0_0t5
private theorem n857_0_0j6 : SpanFeatureComponent (atomOwner ⟨857,by decide⟩) 76 (⟨65989,172800,by decide,by decide⟩ : ℚ) (⟨153,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes76) n857_0_0v (fun _ => activeSpan76) n857_0_0t6
private theorem n857_0_0j7 : SpanFeatureComponent (atomOwner ⟨857,by decide⟩) 76 (⟨65989,172800,by decide,by decide⟩ : ℚ) (⟨153,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n857_0_0v (by simp) n857_0_0t7
private theorem n857_0_0j8 : SpanFeatureComponent (atomOwner ⟨857,by decide⟩) 76 (⟨65989,172800,by decide,by decide⟩ : ℚ) (⟨153,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n857_0_0v (by simp) n857_0_0t8
private theorem n857_0_0j9 : SpanFeatureComponent (atomOwner ⟨857,by decide⟩) 76 (⟨65989,172800,by decide,by decide⟩ : ℚ) (⟨153,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n857_0_0v (by simp) n857_0_0t9
private theorem n857_0_0j4 : SpanFeatureComponent (atomOwner ⟨857,by decide⟩) 76 (⟨65989,172800,by decide,by decide⟩ : ℚ) (⟨153,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion83.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue857_valid endpointValue858_valid endpointPass857_4
private theorem n857_0_0j10 : SpanFeatureComponent (atomOwner ⟨857,by decide⟩) 76 (⟨65989,172800,by decide,by decide⟩ : ℚ) (⟨153,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion303.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue857_valid endpointValue858_valid endpointPass857_10
theorem atomReplay857 : Numerics.SpanFeatureBounds (atomOwner ⟨857,by decide⟩) (atomSpan ⟨857,by decide⟩) (atomLeft ⟨857,by decide⟩) (atomRight ⟨857,by decide⟩) := by
  have hs : atomSpan ⟨857,by decide⟩ = 76 := by decide +kernel
  have hl : atomLeft ⟨857,by decide⟩ = (⟨65989,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨857,by decide⟩ = (⟨153,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n857_0_0j0
  · exact n857_0_0j1
  · exact n857_0_0j2
  · exact n857_0_0j3
  · exact n857_0_0j4
  · exact n857_0_0j5
  · exact n857_0_0j6
  · exact n857_0_0j7
  · exact n857_0_0j8
  · exact n857_0_0j9
  · exact n857_0_0j10
private theorem n858_0_0j0 : SpanFeatureComponent (atomOwner ⟨858,by decide⟩) 76 (⟨153,400,by decide,by decide⟩ : ℚ) (⟨66203,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n858_0_0v (by simp) n858_0_0t0
private theorem n858_0_0j1 : SpanFeatureComponent (atomOwner ⟨858,by decide⟩) 76 (⟨153,400,by decide,by decide⟩ : ℚ) (⟨66203,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n858_0_0v (by simp) n858_0_0t1
private theorem n858_0_0j2 : SpanFeatureComponent (atomOwner ⟨858,by decide⟩) 76 (⟨153,400,by decide,by decide⟩ : ℚ) (⟨66203,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n858_0_0v (by simp) n858_0_0t2
private theorem n858_0_0j3 : SpanFeatureComponent (atomOwner ⟨858,by decide⟩) 76 (⟨153,400,by decide,by decide⟩ : ℚ) (⟨66203,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n858_0_0v (by simp) n858_0_0t3
private theorem n858_0_0j5 : SpanFeatureComponent (atomOwner ⟨858,by decide⟩) 76 (⟨153,400,by decide,by decide⟩ : ℚ) (⟨66203,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n858_0_0v (by simp) n858_0_0t5
private theorem n858_0_0j6 : SpanFeatureComponent (atomOwner ⟨858,by decide⟩) 76 (⟨153,400,by decide,by decide⟩ : ℚ) (⟨66203,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes76) n858_0_0v (fun _ => activeSpan76) n858_0_0t6
private theorem n858_0_0j7 : SpanFeatureComponent (atomOwner ⟨858,by decide⟩) 76 (⟨153,400,by decide,by decide⟩ : ℚ) (⟨66203,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n858_0_0v (by simp) n858_0_0t7
private theorem n858_0_0j8 : SpanFeatureComponent (atomOwner ⟨858,by decide⟩) 76 (⟨153,400,by decide,by decide⟩ : ℚ) (⟨66203,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n858_0_0v (by simp) n858_0_0t8
private theorem n858_0_0j9 : SpanFeatureComponent (atomOwner ⟨858,by decide⟩) 76 (⟨153,400,by decide,by decide⟩ : ℚ) (⟨66203,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n858_0_0v (by simp) n858_0_0t9
private theorem n858_0_0j4 : SpanFeatureComponent (atomOwner ⟨858,by decide⟩) 76 (⟨153,400,by decide,by decide⟩ : ℚ) (⟨66203,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion83.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue858_valid endpointValue859_valid endpointPass858_4
private theorem n858_0_0j10 : SpanFeatureComponent (atomOwner ⟨858,by decide⟩) 76 (⟨153,400,by decide,by decide⟩ : ℚ) (⟨66203,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion303.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue858_valid endpointValue859_valid endpointPass858_10
theorem atomReplay858 : Numerics.SpanFeatureBounds (atomOwner ⟨858,by decide⟩) (atomSpan ⟨858,by decide⟩) (atomLeft ⟨858,by decide⟩) (atomRight ⟨858,by decide⟩) := by
  have hs : atomSpan ⟨858,by decide⟩ = 76 := by decide +kernel
  have hl : atomLeft ⟨858,by decide⟩ = (⟨153,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨858,by decide⟩ = (⟨66203,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n858_0_0j0
  · exact n858_0_0j1
  · exact n858_0_0j2
  · exact n858_0_0j3
  · exact n858_0_0j4
  · exact n858_0_0j5
  · exact n858_0_0j6
  · exact n858_0_0j7
  · exact n858_0_0j8
  · exact n858_0_0j9
  · exact n858_0_0j10
private theorem n859_0_0j0 : SpanFeatureComponent (atomOwner ⟨859,by decide⟩) 76 (⟨66203,172800,by decide,by decide⟩ : ℚ) (⟨259,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n859_0_0v (by simp) n859_0_0t0
private theorem n859_0_0j1 : SpanFeatureComponent (atomOwner ⟨859,by decide⟩) 76 (⟨66203,172800,by decide,by decide⟩ : ℚ) (⟨259,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n859_0_0v (by simp) n859_0_0t1
private theorem n859_0_0j2 : SpanFeatureComponent (atomOwner ⟨859,by decide⟩) 76 (⟨66203,172800,by decide,by decide⟩ : ℚ) (⟨259,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n859_0_0v (by simp) n859_0_0t2
private theorem n859_0_0j3 : SpanFeatureComponent (atomOwner ⟨859,by decide⟩) 76 (⟨66203,172800,by decide,by decide⟩ : ℚ) (⟨259,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n859_0_0v (by simp) n859_0_0t3
private theorem n859_0_0j5 : SpanFeatureComponent (atomOwner ⟨859,by decide⟩) 76 (⟨66203,172800,by decide,by decide⟩ : ℚ) (⟨259,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n859_0_0v (by simp) n859_0_0t5
private theorem n859_0_0j6 : SpanFeatureComponent (atomOwner ⟨859,by decide⟩) 76 (⟨66203,172800,by decide,by decide⟩ : ℚ) (⟨259,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes76) n859_0_0v (fun _ => activeSpan76) n859_0_0t6
private theorem n859_0_0j7 : SpanFeatureComponent (atomOwner ⟨859,by decide⟩) 76 (⟨66203,172800,by decide,by decide⟩ : ℚ) (⟨259,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n859_0_0v (by simp) n859_0_0t7
private theorem n859_0_0j8 : SpanFeatureComponent (atomOwner ⟨859,by decide⟩) 76 (⟨66203,172800,by decide,by decide⟩ : ℚ) (⟨259,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n859_0_0v (by simp) n859_0_0t8
private theorem n859_0_0j9 : SpanFeatureComponent (atomOwner ⟨859,by decide⟩) 76 (⟨66203,172800,by decide,by decide⟩ : ℚ) (⟨259,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n859_0_0v (by simp) n859_0_0t9
private theorem n859_0_0j4 : SpanFeatureComponent (atomOwner ⟨859,by decide⟩) 76 (⟨66203,172800,by decide,by decide⟩ : ℚ) (⟨259,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion83.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue859_valid endpointValue860_valid endpointPass859_4
private theorem n859_0_0j10 : SpanFeatureComponent (atomOwner ⟨859,by decide⟩) 76 (⟨66203,172800,by decide,by decide⟩ : ℚ) (⟨259,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion303.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue859_valid endpointValue860_valid endpointPass859_10
theorem atomReplay859 : Numerics.SpanFeatureBounds (atomOwner ⟨859,by decide⟩) (atomSpan ⟨859,by decide⟩) (atomLeft ⟨859,by decide⟩) (atomRight ⟨859,by decide⟩) := by
  have hs : atomSpan ⟨859,by decide⟩ = 76 := by decide +kernel
  have hl : atomLeft ⟨859,by decide⟩ = (⟨66203,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨859,by decide⟩ = (⟨259,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n859_0_0j0
  · exact n859_0_0j1
  · exact n859_0_0j2
  · exact n859_0_0j3
  · exact n859_0_0j4
  · exact n859_0_0j5
  · exact n859_0_0j6
  · exact n859_0_0j7
  · exact n859_0_0j8
  · exact n859_0_0j9
  · exact n859_0_0j10
private theorem n860_0_0j0 : SpanFeatureComponent (atomOwner ⟨860,by decide⟩) 76 (⟨259,675,by decide,by decide⟩ : ℚ) (⟨2459,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n860_0_0v (by simp) n860_0_0t0
private theorem n860_0_0j1 : SpanFeatureComponent (atomOwner ⟨860,by decide⟩) 76 (⟨259,675,by decide,by decide⟩ : ℚ) (⟨2459,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n860_0_0v (by simp) n860_0_0t1
private theorem n860_0_0j2 : SpanFeatureComponent (atomOwner ⟨860,by decide⟩) 76 (⟨259,675,by decide,by decide⟩ : ℚ) (⟨2459,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n860_0_0v (by simp) n860_0_0t2
private theorem n860_0_0j3 : SpanFeatureComponent (atomOwner ⟨860,by decide⟩) 76 (⟨259,675,by decide,by decide⟩ : ℚ) (⟨2459,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n860_0_0v (by simp) n860_0_0t3
private theorem n860_0_0j5 : SpanFeatureComponent (atomOwner ⟨860,by decide⟩) 76 (⟨259,675,by decide,by decide⟩ : ℚ) (⟨2459,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n860_0_0v (by simp) n860_0_0t5
private theorem n860_0_0j6 : SpanFeatureComponent (atomOwner ⟨860,by decide⟩) 76 (⟨259,675,by decide,by decide⟩ : ℚ) (⟨2459,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes76) n860_0_0v (fun _ => activeSpan76) n860_0_0t6
private theorem n860_0_0j7 : SpanFeatureComponent (atomOwner ⟨860,by decide⟩) 76 (⟨259,675,by decide,by decide⟩ : ℚ) (⟨2459,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n860_0_0v (by simp) n860_0_0t7
private theorem n860_0_0j8 : SpanFeatureComponent (atomOwner ⟨860,by decide⟩) 76 (⟨259,675,by decide,by decide⟩ : ℚ) (⟨2459,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n860_0_0v (by simp) n860_0_0t8
private theorem n860_0_0j9 : SpanFeatureComponent (atomOwner ⟨860,by decide⟩) 76 (⟨259,675,by decide,by decide⟩ : ℚ) (⟨2459,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n860_0_0v (by simp) n860_0_0t9
private theorem n860_0_0j4 : SpanFeatureComponent (atomOwner ⟨860,by decide⟩) 76 (⟨259,675,by decide,by decide⟩ : ℚ) (⟨2459,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion83.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue860_valid endpointValue861_valid endpointPass860_4
private theorem n860_0_0j10 : SpanFeatureComponent (atomOwner ⟨860,by decide⟩) 76 (⟨259,675,by decide,by decide⟩ : ℚ) (⟨2459,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion303.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue860_valid endpointValue861_valid endpointPass860_10
theorem atomReplay860 : Numerics.SpanFeatureBounds (atomOwner ⟨860,by decide⟩) (atomSpan ⟨860,by decide⟩) (atomLeft ⟨860,by decide⟩) (atomRight ⟨860,by decide⟩) := by
  have hs : atomSpan ⟨860,by decide⟩ = 76 := by decide +kernel
  have hl : atomLeft ⟨860,by decide⟩ = (⟨259,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨860,by decide⟩ = (⟨2459,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n860_0_0j0
  · exact n860_0_0j1
  · exact n860_0_0j2
  · exact n860_0_0j3
  · exact n860_0_0j4
  · exact n860_0_0j5
  · exact n860_0_0j6
  · exact n860_0_0j7
  · exact n860_0_0j8
  · exact n860_0_0j9
  · exact n860_0_0j10
private theorem n861_0_0j0 : SpanFeatureComponent (atomOwner ⟨861,by decide⟩) 76 (⟨2459,6400,by decide,by decide⟩ : ℚ) (⟨2077,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n861_0_0v (by simp) n861_0_0t0
private theorem n861_0_0j1 : SpanFeatureComponent (atomOwner ⟨861,by decide⟩) 76 (⟨2459,6400,by decide,by decide⟩ : ℚ) (⟨2077,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n861_0_0v (by simp) n861_0_0t1
private theorem n861_0_0j2 : SpanFeatureComponent (atomOwner ⟨861,by decide⟩) 76 (⟨2459,6400,by decide,by decide⟩ : ℚ) (⟨2077,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n861_0_0v (by simp) n861_0_0t2
private theorem n861_0_0j3 : SpanFeatureComponent (atomOwner ⟨861,by decide⟩) 76 (⟨2459,6400,by decide,by decide⟩ : ℚ) (⟨2077,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n861_0_0v (by simp) n861_0_0t3
private theorem n861_0_0j5 : SpanFeatureComponent (atomOwner ⟨861,by decide⟩) 76 (⟨2459,6400,by decide,by decide⟩ : ℚ) (⟨2077,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n861_0_0v (by simp) n861_0_0t5
private theorem n861_0_0j6 : SpanFeatureComponent (atomOwner ⟨861,by decide⟩) 76 (⟨2459,6400,by decide,by decide⟩ : ℚ) (⟨2077,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes76) n861_0_0v (fun _ => activeSpan76) n861_0_0t6
private theorem n861_0_0j7 : SpanFeatureComponent (atomOwner ⟨861,by decide⟩) 76 (⟨2459,6400,by decide,by decide⟩ : ℚ) (⟨2077,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n861_0_0v (by simp) n861_0_0t7
private theorem n861_0_0j8 : SpanFeatureComponent (atomOwner ⟨861,by decide⟩) 76 (⟨2459,6400,by decide,by decide⟩ : ℚ) (⟨2077,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n861_0_0v (by simp) n861_0_0t8
private theorem n861_0_0j9 : SpanFeatureComponent (atomOwner ⟨861,by decide⟩) 76 (⟨2459,6400,by decide,by decide⟩ : ℚ) (⟨2077,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n861_0_0v (by simp) n861_0_0t9
private theorem n861_0_0j4 : SpanFeatureComponent (atomOwner ⟨861,by decide⟩) 76 (⟨2459,6400,by decide,by decide⟩ : ℚ) (⟨2077,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion83.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue861_valid endpointValue862_valid endpointPass861_4
private theorem n861_0_0j10 : SpanFeatureComponent (atomOwner ⟨861,by decide⟩) 76 (⟨2459,6400,by decide,by decide⟩ : ℚ) (⟨2077,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion303.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue861_valid endpointValue862_valid endpointPass861_10
theorem atomReplay861 : Numerics.SpanFeatureBounds (atomOwner ⟨861,by decide⟩) (atomSpan ⟨861,by decide⟩) (atomLeft ⟨861,by decide⟩) (atomRight ⟨861,by decide⟩) := by
  have hs : atomSpan ⟨861,by decide⟩ = 76 := by decide +kernel
  have hl : atomLeft ⟨861,by decide⟩ = (⟨2459,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨861,by decide⟩ = (⟨2077,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n861_0_0j0
  · exact n861_0_0j1
  · exact n861_0_0j2
  · exact n861_0_0j3
  · exact n861_0_0j4
  · exact n861_0_0j5
  · exact n861_0_0j6
  · exact n861_0_0j7
  · exact n861_0_0j8
  · exact n861_0_0j9
  · exact n861_0_0j10
private theorem n862_0_0j0 : SpanFeatureComponent (atomOwner ⟨862,by decide⟩) 76 (⟨2077,5400,by decide,by decide⟩ : ℚ) (⟨77,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n862_0_0v (by simp) n862_0_0t0
private theorem n862_0_0j1 : SpanFeatureComponent (atomOwner ⟨862,by decide⟩) 76 (⟨2077,5400,by decide,by decide⟩ : ℚ) (⟨77,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n862_0_0v (by simp) n862_0_0t1
private theorem n862_0_0j2 : SpanFeatureComponent (atomOwner ⟨862,by decide⟩) 76 (⟨2077,5400,by decide,by decide⟩ : ℚ) (⟨77,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n862_0_0v (by simp) n862_0_0t2
private theorem n862_0_0j3 : SpanFeatureComponent (atomOwner ⟨862,by decide⟩) 76 (⟨2077,5400,by decide,by decide⟩ : ℚ) (⟨77,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n862_0_0v (by simp) n862_0_0t3
private theorem n862_0_0j5 : SpanFeatureComponent (atomOwner ⟨862,by decide⟩) 76 (⟨2077,5400,by decide,by decide⟩ : ℚ) (⟨77,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n862_0_0v (by simp) n862_0_0t5
private theorem n862_0_0j7 : SpanFeatureComponent (atomOwner ⟨862,by decide⟩) 76 (⟨2077,5400,by decide,by decide⟩ : ℚ) (⟨77,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n862_0_0v (by simp) n862_0_0t7
private theorem n862_0_0j8 : SpanFeatureComponent (atomOwner ⟨862,by decide⟩) 76 (⟨2077,5400,by decide,by decide⟩ : ℚ) (⟨77,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n862_0_0v (by simp) n862_0_0t8
private theorem n862_0_0j9 : SpanFeatureComponent (atomOwner ⟨862,by decide⟩) 76 (⟨2077,5400,by decide,by decide⟩ : ℚ) (⟨77,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n862_0_0v (by simp) n862_0_0t9
private theorem n862_1_0j6 : SpanFeatureComponent (atomOwner ⟨862,by decide⟩) 76 (⟨2077,5400,by decide,by decide⟩ : ℚ) (⟨66511,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes76) n862_1_0v (fun _ => activeSpan76) n862_1_0t6
private theorem n862_1_1j6 : SpanFeatureComponent (atomOwner ⟨862,by decide⟩) 76 (⟨66511,172800,by decide,by decide⟩ : ℚ) (⟨77,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes76) n862_1_1v (fun _ => activeSpan76) n862_1_1t6
private theorem n862_0_0j6 : SpanFeatureComponent (atomOwner ⟨862,by decide⟩) 76 (⟨2077,5400,by decide,by decide⟩ : ℚ) (⟨77,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  spanFeatureComponent_join n862_1_0j6 n862_1_1j6
private theorem n862_0_0j4 : SpanFeatureComponent (atomOwner ⟨862,by decide⟩) 76 (⟨2077,5400,by decide,by decide⟩ : ℚ) (⟨77,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion83.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue862_valid endpointValue863_valid endpointPass862_4
private theorem n862_0_0j10 : SpanFeatureComponent (atomOwner ⟨862,by decide⟩) 76 (⟨2077,5400,by decide,by decide⟩ : ℚ) (⟨77,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion303.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue862_valid endpointValue863_valid endpointPass862_10
theorem atomReplay862 : Numerics.SpanFeatureBounds (atomOwner ⟨862,by decide⟩) (atomSpan ⟨862,by decide⟩) (atomLeft ⟨862,by decide⟩) (atomRight ⟨862,by decide⟩) := by
  have hs : atomSpan ⟨862,by decide⟩ = 76 := by decide +kernel
  have hl : atomLeft ⟨862,by decide⟩ = (⟨2077,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨862,by decide⟩ = (⟨77,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n862_0_0j0
  · exact n862_0_0j1
  · exact n862_0_0j2
  · exact n862_0_0j3
  · exact n862_0_0j4
  · exact n862_0_0j5
  · exact n862_0_0j6
  · exact n862_0_0j7
  · exact n862_0_0j8
  · exact n862_0_0j9
  · exact n862_0_0j10
private theorem n863_0_0j0 : SpanFeatureComponent (atomOwner ⟨863,by decide⟩) 77 (⟨77,200,by decide,by decide⟩ : ℚ) (⟨2081,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n863_0_0v (by simp) n863_0_0t0
private theorem n863_0_0j1 : SpanFeatureComponent (atomOwner ⟨863,by decide⟩) 77 (⟨77,200,by decide,by decide⟩ : ℚ) (⟨2081,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n863_0_0v (by simp) n863_0_0t1
private theorem n863_0_0j2 : SpanFeatureComponent (atomOwner ⟨863,by decide⟩) 77 (⟨77,200,by decide,by decide⟩ : ℚ) (⟨2081,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n863_0_0v (by simp) n863_0_0t2
private theorem n863_0_0j3 : SpanFeatureComponent (atomOwner ⟨863,by decide⟩) 77 (⟨77,200,by decide,by decide⟩ : ℚ) (⟨2081,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n863_0_0v (by simp) n863_0_0t3
private theorem n863_0_0j6 : SpanFeatureComponent (atomOwner ⟨863,by decide⟩) 77 (⟨77,200,by decide,by decide⟩ : ℚ) (⟨2081,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes77) n863_0_0v (fun _ => activeSpan77) n863_0_0t6
private theorem n863_0_0j7 : SpanFeatureComponent (atomOwner ⟨863,by decide⟩) 77 (⟨77,200,by decide,by decide⟩ : ℚ) (⟨2081,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n863_0_0v (by simp) n863_0_0t7
private theorem n863_0_0j8 : SpanFeatureComponent (atomOwner ⟨863,by decide⟩) 77 (⟨77,200,by decide,by decide⟩ : ℚ) (⟨2081,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n863_0_0v (by simp) n863_0_0t8
private theorem n863_0_0j9 : SpanFeatureComponent (atomOwner ⟨863,by decide⟩) 77 (⟨77,200,by decide,by decide⟩ : ℚ) (⟨2081,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n863_0_0v (by simp) n863_0_0t9
private theorem n863_1_0j5 : SpanFeatureComponent (atomOwner ⟨863,by decide⟩) 77 (⟨77,200,by decide,by decide⟩ : ℚ) (⟨13309,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n863_1_0v (by simp) n863_1_0t5
private theorem n863_1_1j5 : SpanFeatureComponent (atomOwner ⟨863,by decide⟩) 77 (⟨13309,34560,by decide,by decide⟩ : ℚ) (⟨2081,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n863_1_1v (by simp) n863_1_1t5
private theorem n863_0_0j5 : SpanFeatureComponent (atomOwner ⟨863,by decide⟩) 77 (⟨77,200,by decide,by decide⟩ : ℚ) (⟨2081,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n863_1_0j5 n863_1_1j5
private theorem n863_0_0j4 : SpanFeatureComponent (atomOwner ⟨863,by decide⟩) 77 (⟨77,200,by decide,by decide⟩ : ℚ) (⟨2081,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion84.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue863_valid endpointValue864_valid endpointPass863_4
private theorem n863_0_0j10 : SpanFeatureComponent (atomOwner ⟨863,by decide⟩) 77 (⟨77,200,by decide,by decide⟩ : ℚ) (⟨2081,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion304.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue863_valid endpointValue864_valid endpointPass863_10
theorem atomReplay863 : Numerics.SpanFeatureBounds (atomOwner ⟨863,by decide⟩) (atomSpan ⟨863,by decide⟩) (atomLeft ⟨863,by decide⟩) (atomRight ⟨863,by decide⟩) := by
  have hs : atomSpan ⟨863,by decide⟩ = 77 := by decide +kernel
  have hl : atomLeft ⟨863,by decide⟩ = (⟨77,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨863,by decide⟩ = (⟨2081,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n863_0_0j0
  · exact n863_0_0j1
  · exact n863_0_0j2
  · exact n863_0_0j3
  · exact n863_0_0j4
  · exact n863_0_0j5
  · exact n863_0_0j6
  · exact n863_0_0j7
  · exact n863_0_0j8
  · exact n863_0_0j9
  · exact n863_0_0j10

theorem replayPart26 : CoversIndices AtomReplayed 832 864 := by
  refine coversIndices_of_fin (P := AtomReplayed) 832 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay832
  · intro h
    exact atomReplay833
  · intro h
    exact atomReplay834
  · intro h
    exact atomReplay835
  · intro h
    exact atomReplay836
  · intro h
    exact atomReplay837
  · intro h
    exact atomReplay838
  · intro h
    exact atomReplay839
  · intro h
    exact atomReplay840
  · intro h
    exact atomReplay841
  · intro h
    exact atomReplay842
  · intro h
    exact atomReplay843
  · intro h
    exact atomReplay844
  · intro h
    exact atomReplay845
  · intro h
    exact atomReplay846
  · intro h
    exact atomReplay847
  · intro h
    exact atomReplay848
  · intro h
    exact atomReplay849
  · intro h
    exact atomReplay850
  · intro h
    exact atomReplay851
  · intro h
    exact atomReplay852
  · intro h
    exact atomReplay853
  · intro h
    exact atomReplay854
  · intro h
    exact atomReplay855
  · intro h
    exact atomReplay856
  · intro h
    exact atomReplay857
  · intro h
    exact atomReplay858
  · intro h
    exact atomReplay859
  · intro h
    exact atomReplay860
  · intro h
    exact atomReplay861
  · intro h
    exact atomReplay862
  · intro h
    exact atomReplay863
end Frankl.CertificateFeature
