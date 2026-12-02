import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part007
import Frankl.CertificateFeatureReplay.Part005
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n224_0_0j0 : SpanFeatureComponent (atomOwner ⟨224,by decide⟩) 0 (⟨69525,67108864,by decide,by decide⟩ : ℚ) (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n224_0_0v (by simp) n224_0_0t0
private theorem n224_0_0j1 : SpanFeatureComponent (atomOwner ⟨224,by decide⟩) 0 (⟨69525,67108864,by decide,by decide⟩ : ℚ) (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n224_0_0v (by simp) n224_0_0t1
private theorem n224_0_0j2 : SpanFeatureComponent (atomOwner ⟨224,by decide⟩) 0 (⟨69525,67108864,by decide,by decide⟩ : ℚ) (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n224_0_0v (by simp) n224_0_0t2
private theorem n224_0_0j3 : SpanFeatureComponent (atomOwner ⟨224,by decide⟩) 0 (⟨69525,67108864,by decide,by decide⟩ : ℚ) (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n224_0_0v (by simp) n224_0_0t3
private theorem n224_0_0j5 : SpanFeatureComponent (atomOwner ⟨224,by decide⟩) 0 (⟨69525,67108864,by decide,by decide⟩ : ℚ) (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n224_0_0v (by simp) n224_0_0t5
private theorem n224_0_0j6 : SpanFeatureComponent (atomOwner ⟨224,by decide⟩) 0 (⟨69525,67108864,by decide,by decide⟩ : ℚ) (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n224_0_0v (fun _ => activeSpan0) n224_0_0t6
private theorem n224_0_0j7 : SpanFeatureComponent (atomOwner ⟨224,by decide⟩) 0 (⟨69525,67108864,by decide,by decide⟩ : ℚ) (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n224_0_0v (by simp) n224_0_0t7
private theorem n224_0_0j8 : SpanFeatureComponent (atomOwner ⟨224,by decide⟩) 0 (⟨69525,67108864,by decide,by decide⟩ : ℚ) (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n224_0_0v (by simp) n224_0_0t8
private theorem n224_0_0j9 : SpanFeatureComponent (atomOwner ⟨224,by decide⟩) 0 (⟨69525,67108864,by decide,by decide⟩ : ℚ) (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n224_0_0v (by simp) n224_0_0t9
private theorem n224_0_0j4 : SpanFeatureComponent (atomOwner ⟨224,by decide⟩) 0 (⟨69525,67108864,by decide,by decide⟩ : ℚ) (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue224_valid endpointValue225_valid endpointPass224_4
private theorem n224_0_0j10 : SpanFeatureComponent (atomOwner ⟨224,by decide⟩) 0 (⟨69525,67108864,by decide,by decide⟩ : ℚ) (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue224_valid endpointValue225_valid endpointPass224_10
theorem atomReplay224 : Numerics.SpanFeatureBounds (atomOwner ⟨224,by decide⟩) (atomSpan ⟨224,by decide⟩) (atomLeft ⟨224,by decide⟩) (atomRight ⟨224,by decide⟩) := by
  have hs : atomSpan ⟨224,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨224,by decide⟩ = (⟨69525,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨224,by decide⟩ = (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n224_0_0j0
  · exact n224_0_0j1
  · exact n224_0_0j2
  · exact n224_0_0j3
  · exact n224_0_0j4
  · exact n224_0_0j5
  · exact n224_0_0j6
  · exact n224_0_0j7
  · exact n224_0_0j8
  · exact n224_0_0j9
  · exact n224_0_0j10
private theorem n225_0_0j0 : SpanFeatureComponent (atomOwner ⟨225,by decide⟩) 0 (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n225_0_0v (by simp) n225_0_0t0
private theorem n225_0_0j1 : SpanFeatureComponent (atomOwner ⟨225,by decide⟩) 0 (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n225_0_0v (by simp) n225_0_0t1
private theorem n225_0_0j2 : SpanFeatureComponent (atomOwner ⟨225,by decide⟩) 0 (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n225_0_0v (by simp) n225_0_0t2
private theorem n225_0_0j3 : SpanFeatureComponent (atomOwner ⟨225,by decide⟩) 0 (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n225_0_0v (by simp) n225_0_0t3
private theorem n225_0_0j5 : SpanFeatureComponent (atomOwner ⟨225,by decide⟩) 0 (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n225_0_0v (by simp) n225_0_0t5
private theorem n225_0_0j6 : SpanFeatureComponent (atomOwner ⟨225,by decide⟩) 0 (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n225_0_0v (fun _ => activeSpan0) n225_0_0t6
private theorem n225_0_0j7 : SpanFeatureComponent (atomOwner ⟨225,by decide⟩) 0 (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n225_0_0v (by simp) n225_0_0t7
private theorem n225_0_0j8 : SpanFeatureComponent (atomOwner ⟨225,by decide⟩) 0 (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n225_0_0v (by simp) n225_0_0t8
private theorem n225_0_0j9 : SpanFeatureComponent (atomOwner ⟨225,by decide⟩) 0 (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n225_0_0v (by simp) n225_0_0t9
private theorem n225_0_0j4 : SpanFeatureComponent (atomOwner ⟨225,by decide⟩) 0 (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue225_valid endpointValue226_valid endpointPass225_4
private theorem n225_0_0j10 : SpanFeatureComponent (atomOwner ⟨225,by decide⟩) 0 (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue225_valid endpointValue226_valid endpointPass225_10
theorem atomReplay225 : Numerics.SpanFeatureBounds (atomOwner ⟨225,by decide⟩) (atomSpan ⟨225,by decide⟩) (atomLeft ⟨225,by decide⟩) (atomRight ⟨225,by decide⟩) := by
  have hs : atomSpan ⟨225,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨225,by decide⟩ = (⟨5912047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨225,by decide⟩ = (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n225_0_0j0
  · exact n225_0_0j1
  · exact n225_0_0j2
  · exact n225_0_0j3
  · exact n225_0_0j4
  · exact n225_0_0j5
  · exact n225_0_0j6
  · exact n225_0_0j7
  · exact n225_0_0j8
  · exact n225_0_0j9
  · exact n225_0_0j10
private theorem n226_0_0j0 : SpanFeatureComponent (atomOwner ⟨226,by decide⟩) 0 (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) (⟨27797,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n226_0_0v (by simp) n226_0_0t0
private theorem n226_0_0j1 : SpanFeatureComponent (atomOwner ⟨226,by decide⟩) 0 (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) (⟨27797,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n226_0_0v (by simp) n226_0_0t1
private theorem n226_0_0j2 : SpanFeatureComponent (atomOwner ⟨226,by decide⟩) 0 (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) (⟨27797,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n226_0_0v (by simp) n226_0_0t2
private theorem n226_0_0j3 : SpanFeatureComponent (atomOwner ⟨226,by decide⟩) 0 (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) (⟨27797,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n226_0_0v (by simp) n226_0_0t3
private theorem n226_0_0j5 : SpanFeatureComponent (atomOwner ⟨226,by decide⟩) 0 (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) (⟨27797,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n226_0_0v (by simp) n226_0_0t5
private theorem n226_0_0j6 : SpanFeatureComponent (atomOwner ⟨226,by decide⟩) 0 (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) (⟨27797,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n226_0_0v (fun _ => activeSpan0) n226_0_0t6
private theorem n226_0_0j7 : SpanFeatureComponent (atomOwner ⟨226,by decide⟩) 0 (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) (⟨27797,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n226_0_0v (by simp) n226_0_0t7
private theorem n226_0_0j8 : SpanFeatureComponent (atomOwner ⟨226,by decide⟩) 0 (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) (⟨27797,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n226_0_0v (by simp) n226_0_0t8
private theorem n226_0_0j9 : SpanFeatureComponent (atomOwner ⟨226,by decide⟩) 0 (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) (⟨27797,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n226_0_0v (by simp) n226_0_0t9
private theorem n226_0_0j4 : SpanFeatureComponent (atomOwner ⟨226,by decide⟩) 0 (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) (⟨27797,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue226_valid endpointValue227_valid endpointPass226_4
private theorem n226_0_0j10 : SpanFeatureComponent (atomOwner ⟨226,by decide⟩) 0 (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) (⟨27797,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue226_valid endpointValue227_valid endpointPass226_10
theorem atomReplay226 : Numerics.SpanFeatureBounds (atomOwner ⟨226,by decide⟩) (atomSpan ⟨226,by decide⟩) (atomLeft ⟨226,by decide⟩) (atomRight ⟨226,by decide⟩) := by
  have hs : atomSpan ⟨226,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨226,by decide⟩ = (⟨1906573,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨226,by decide⟩ = (⟨27797,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n226_0_0j0
  · exact n226_0_0j1
  · exact n226_0_0j2
  · exact n226_0_0j3
  · exact n226_0_0j4
  · exact n226_0_0j5
  · exact n226_0_0j6
  · exact n226_0_0j7
  · exact n226_0_0j8
  · exact n226_0_0j9
  · exact n226_0_0j10
private theorem n227_0_0j0 : SpanFeatureComponent (atomOwner ⟨227,by decide⟩) 0 (⟨27797,26214400,by decide,by decide⟩ : ℚ) (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n227_0_0v (by simp) n227_0_0t0
private theorem n227_0_0j1 : SpanFeatureComponent (atomOwner ⟨227,by decide⟩) 0 (⟨27797,26214400,by decide,by decide⟩ : ℚ) (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n227_0_0v (by simp) n227_0_0t1
private theorem n227_0_0j2 : SpanFeatureComponent (atomOwner ⟨227,by decide⟩) 0 (⟨27797,26214400,by decide,by decide⟩ : ℚ) (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n227_0_0v (by simp) n227_0_0t2
private theorem n227_0_0j3 : SpanFeatureComponent (atomOwner ⟨227,by decide⟩) 0 (⟨27797,26214400,by decide,by decide⟩ : ℚ) (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n227_0_0v (by simp) n227_0_0t3
private theorem n227_0_0j5 : SpanFeatureComponent (atomOwner ⟨227,by decide⟩) 0 (⟨27797,26214400,by decide,by decide⟩ : ℚ) (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n227_0_0v (by simp) n227_0_0t5
private theorem n227_0_0j6 : SpanFeatureComponent (atomOwner ⟨227,by decide⟩) 0 (⟨27797,26214400,by decide,by decide⟩ : ℚ) (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n227_0_0v (fun _ => activeSpan0) n227_0_0t6
private theorem n227_0_0j7 : SpanFeatureComponent (atomOwner ⟨227,by decide⟩) 0 (⟨27797,26214400,by decide,by decide⟩ : ℚ) (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n227_0_0v (by simp) n227_0_0t7
private theorem n227_0_0j8 : SpanFeatureComponent (atomOwner ⟨227,by decide⟩) 0 (⟨27797,26214400,by decide,by decide⟩ : ℚ) (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n227_0_0v (by simp) n227_0_0t8
private theorem n227_0_0j9 : SpanFeatureComponent (atomOwner ⟨227,by decide⟩) 0 (⟨27797,26214400,by decide,by decide⟩ : ℚ) (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n227_0_0v (by simp) n227_0_0t9
private theorem n227_0_0j4 : SpanFeatureComponent (atomOwner ⟨227,by decide⟩) 0 (⟨27797,26214400,by decide,by decide⟩ : ℚ) (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue227_valid endpointValue228_valid endpointPass227_4
private theorem n227_0_0j10 : SpanFeatureComponent (atomOwner ⟨227,by decide⟩) 0 (⟨27797,26214400,by decide,by decide⟩ : ℚ) (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue227_valid endpointValue228_valid endpointPass227_10
theorem atomReplay227 : Numerics.SpanFeatureBounds (atomOwner ⟨227,by decide⟩) (atomSpan ⟨227,by decide⟩) (atomLeft ⟨227,by decide⟩) (atomRight ⟨227,by decide⟩) := by
  have hs : atomSpan ⟨227,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨227,by decide⟩ = (⟨27797,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨227,by decide⟩ = (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n227_0_0j0
  · exact n227_0_0j1
  · exact n227_0_0j2
  · exact n227_0_0j3
  · exact n227_0_0j4
  · exact n227_0_0j5
  · exact n227_0_0j6
  · exact n227_0_0j7
  · exact n227_0_0j8
  · exact n227_0_0j9
  · exact n227_0_0j10
private theorem n228_0_0j0 : SpanFeatureComponent (atomOwner ⟨228,by decide⟩) 0 (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) (⟨243869,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n228_0_0v (by simp) n228_0_0t0
private theorem n228_0_0j1 : SpanFeatureComponent (atomOwner ⟨228,by decide⟩) 0 (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) (⟨243869,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n228_0_0v (by simp) n228_0_0t1
private theorem n228_0_0j2 : SpanFeatureComponent (atomOwner ⟨228,by decide⟩) 0 (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) (⟨243869,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n228_0_0v (by simp) n228_0_0t2
private theorem n228_0_0j3 : SpanFeatureComponent (atomOwner ⟨228,by decide⟩) 0 (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) (⟨243869,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n228_0_0v (by simp) n228_0_0t3
private theorem n228_0_0j5 : SpanFeatureComponent (atomOwner ⟨228,by decide⟩) 0 (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) (⟨243869,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n228_0_0v (by simp) n228_0_0t5
private theorem n228_0_0j6 : SpanFeatureComponent (atomOwner ⟨228,by decide⟩) 0 (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) (⟨243869,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n228_0_0v (fun _ => activeSpan0) n228_0_0t6
private theorem n228_0_0j7 : SpanFeatureComponent (atomOwner ⟨228,by decide⟩) 0 (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) (⟨243869,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n228_0_0v (by simp) n228_0_0t7
private theorem n228_0_0j8 : SpanFeatureComponent (atomOwner ⟨228,by decide⟩) 0 (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) (⟨243869,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n228_0_0v (by simp) n228_0_0t8
private theorem n228_0_0j9 : SpanFeatureComponent (atomOwner ⟨228,by decide⟩) 0 (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) (⟨243869,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n228_0_0v (by simp) n228_0_0t9
private theorem n228_0_0j4 : SpanFeatureComponent (atomOwner ⟨228,by decide⟩) 0 (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) (⟨243869,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue228_valid endpointValue229_valid endpointPass228_4
private theorem n228_0_0j10 : SpanFeatureComponent (atomOwner ⟨228,by decide⟩) 0 (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) (⟨243869,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue228_valid endpointValue229_valid endpointPass228_10
theorem atomReplay228 : Numerics.SpanFeatureBounds (atomOwner ⟨228,by decide⟩) (atomSpan ⟨228,by decide⟩) (atomLeft ⟨228,by decide⟩) (atomRight ⟨228,by decide⟩) := by
  have hs : atomSpan ⟨228,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨228,by decide⟩ = (⟨48403043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨228,by decide⟩ = (⟨243869,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n228_0_0j0
  · exact n228_0_0j1
  · exact n228_0_0j2
  · exact n228_0_0j3
  · exact n228_0_0j4
  · exact n228_0_0j5
  · exact n228_0_0j6
  · exact n228_0_0j7
  · exact n228_0_0j8
  · exact n228_0_0j9
  · exact n228_0_0j10
private theorem n229_0_0j0 : SpanFeatureComponent (atomOwner ⟨229,by decide⟩) 0 (⟨243869,226492416,by decide,by decide⟩ : ℚ) (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n229_0_0v (by simp) n229_0_0t0
private theorem n229_0_0j1 : SpanFeatureComponent (atomOwner ⟨229,by decide⟩) 0 (⟨243869,226492416,by decide,by decide⟩ : ℚ) (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n229_0_0v (by simp) n229_0_0t1
private theorem n229_0_0j2 : SpanFeatureComponent (atomOwner ⟨229,by decide⟩) 0 (⟨243869,226492416,by decide,by decide⟩ : ℚ) (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n229_0_0v (by simp) n229_0_0t2
private theorem n229_0_0j3 : SpanFeatureComponent (atomOwner ⟨229,by decide⟩) 0 (⟨243869,226492416,by decide,by decide⟩ : ℚ) (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n229_0_0v (by simp) n229_0_0t3
private theorem n229_0_0j5 : SpanFeatureComponent (atomOwner ⟨229,by decide⟩) 0 (⟨243869,226492416,by decide,by decide⟩ : ℚ) (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n229_0_0v (by simp) n229_0_0t5
private theorem n229_0_0j6 : SpanFeatureComponent (atomOwner ⟨229,by decide⟩) 0 (⟨243869,226492416,by decide,by decide⟩ : ℚ) (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n229_0_0v (fun _ => activeSpan0) n229_0_0t6
private theorem n229_0_0j7 : SpanFeatureComponent (atomOwner ⟨229,by decide⟩) 0 (⟨243869,226492416,by decide,by decide⟩ : ℚ) (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n229_0_0v (by simp) n229_0_0t7
private theorem n229_0_0j8 : SpanFeatureComponent (atomOwner ⟨229,by decide⟩) 0 (⟨243869,226492416,by decide,by decide⟩ : ℚ) (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n229_0_0v (by simp) n229_0_0t8
private theorem n229_0_0j9 : SpanFeatureComponent (atomOwner ⟨229,by decide⟩) 0 (⟨243869,226492416,by decide,by decide⟩ : ℚ) (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n229_0_0v (by simp) n229_0_0t9
private theorem n229_0_0j4 : SpanFeatureComponent (atomOwner ⟨229,by decide⟩) 0 (⟨243869,226492416,by decide,by decide⟩ : ℚ) (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue229_valid endpointValue230_valid endpointPass229_4
private theorem n229_0_0j10 : SpanFeatureComponent (atomOwner ⟨229,by decide⟩) 0 (⟨243869,226492416,by decide,by decide⟩ : ℚ) (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue229_valid endpointValue230_valid endpointPass229_10
theorem atomReplay229 : Numerics.SpanFeatureBounds (atomOwner ⟨229,by decide⟩) (atomSpan ⟨229,by decide⟩) (atomLeft ⟨229,by decide⟩) (atomRight ⟨229,by decide⟩) := by
  have hs : atomSpan ⟨229,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨229,by decide⟩ = (⟨243869,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨229,by decide⟩ = (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n229_0_0j0
  · exact n229_0_0j1
  · exact n229_0_0j2
  · exact n229_0_0j3
  · exact n229_0_0j4
  · exact n229_0_0j5
  · exact n229_0_0j6
  · exact n229_0_0j7
  · exact n229_0_0j8
  · exact n229_0_0j9
  · exact n229_0_0j10
private theorem n230_0_0j0 : SpanFeatureComponent (atomOwner ⟨230,by decide⟩) 0 (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) (⟨19343,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n230_0_0v (by simp) n230_0_0t0
private theorem n230_0_0j1 : SpanFeatureComponent (atomOwner ⟨230,by decide⟩) 0 (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) (⟨19343,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n230_0_0v (by simp) n230_0_0t1
private theorem n230_0_0j2 : SpanFeatureComponent (atomOwner ⟨230,by decide⟩) 0 (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) (⟨19343,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n230_0_0v (by simp) n230_0_0t2
private theorem n230_0_0j3 : SpanFeatureComponent (atomOwner ⟨230,by decide⟩) 0 (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) (⟨19343,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n230_0_0v (by simp) n230_0_0t3
private theorem n230_0_0j5 : SpanFeatureComponent (atomOwner ⟨230,by decide⟩) 0 (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) (⟨19343,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n230_0_0v (by simp) n230_0_0t5
private theorem n230_0_0j6 : SpanFeatureComponent (atomOwner ⟨230,by decide⟩) 0 (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) (⟨19343,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n230_0_0v (fun _ => activeSpan0) n230_0_0t6
private theorem n230_0_0j7 : SpanFeatureComponent (atomOwner ⟨230,by decide⟩) 0 (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) (⟨19343,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n230_0_0v (by simp) n230_0_0t7
private theorem n230_0_0j8 : SpanFeatureComponent (atomOwner ⟨230,by decide⟩) 0 (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) (⟨19343,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n230_0_0v (by simp) n230_0_0t8
private theorem n230_0_0j9 : SpanFeatureComponent (atomOwner ⟨230,by decide⟩) 0 (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) (⟨19343,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n230_0_0v (by simp) n230_0_0t9
private theorem n230_0_0j4 : SpanFeatureComponent (atomOwner ⟨230,by decide⟩) 0 (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) (⟨19343,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue230_valid endpointValue231_valid endpointPass230_4
private theorem n230_0_0j10 : SpanFeatureComponent (atomOwner ⟨230,by decide⟩) 0 (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) (⟨19343,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue230_valid endpointValue231_valid endpointPass230_10
theorem atomReplay230 : Numerics.SpanFeatureBounds (atomOwner ⟨230,by decide⟩) (atomSpan ⟨230,by decide⟩) (atomLeft ⟨230,by decide⟩) (atomRight ⟨230,by decide⟩) := by
  have hs : atomSpan ⟨230,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨230,by decide⟩ = (⟨1820203,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨230,by decide⟩ = (⟨19343,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n230_0_0j0
  · exact n230_0_0j1
  · exact n230_0_0j2
  · exact n230_0_0j3
  · exact n230_0_0j4
  · exact n230_0_0j5
  · exact n230_0_0j6
  · exact n230_0_0j7
  · exact n230_0_0j8
  · exact n230_0_0j9
  · exact n230_0_0j10
private theorem n231_0_0j0 : SpanFeatureComponent (atomOwner ⟨231,by decide⟩) 0 (⟨19343,17694720,by decide,by decide⟩ : ℚ) (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n231_0_0v (by simp) n231_0_0t0
private theorem n231_0_0j1 : SpanFeatureComponent (atomOwner ⟨231,by decide⟩) 0 (⟨19343,17694720,by decide,by decide⟩ : ℚ) (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n231_0_0v (by simp) n231_0_0t1
private theorem n231_0_0j2 : SpanFeatureComponent (atomOwner ⟨231,by decide⟩) 0 (⟨19343,17694720,by decide,by decide⟩ : ℚ) (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n231_0_0v (by simp) n231_0_0t2
private theorem n231_0_0j3 : SpanFeatureComponent (atomOwner ⟨231,by decide⟩) 0 (⟨19343,17694720,by decide,by decide⟩ : ℚ) (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n231_0_0v (by simp) n231_0_0t3
private theorem n231_0_0j5 : SpanFeatureComponent (atomOwner ⟨231,by decide⟩) 0 (⟨19343,17694720,by decide,by decide⟩ : ℚ) (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n231_0_0v (by simp) n231_0_0t5
private theorem n231_0_0j6 : SpanFeatureComponent (atomOwner ⟨231,by decide⟩) 0 (⟨19343,17694720,by decide,by decide⟩ : ℚ) (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n231_0_0v (fun _ => activeSpan0) n231_0_0t6
private theorem n231_0_0j7 : SpanFeatureComponent (atomOwner ⟨231,by decide⟩) 0 (⟨19343,17694720,by decide,by decide⟩ : ℚ) (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n231_0_0v (by simp) n231_0_0t7
private theorem n231_0_0j8 : SpanFeatureComponent (atomOwner ⟨231,by decide⟩) 0 (⟨19343,17694720,by decide,by decide⟩ : ℚ) (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n231_0_0v (by simp) n231_0_0t8
private theorem n231_0_0j9 : SpanFeatureComponent (atomOwner ⟨231,by decide⟩) 0 (⟨19343,17694720,by decide,by decide⟩ : ℚ) (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n231_0_0v (by simp) n231_0_0t9
private theorem n231_0_0j4 : SpanFeatureComponent (atomOwner ⟨231,by decide⟩) 0 (⟨19343,17694720,by decide,by decide⟩ : ℚ) (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue231_valid endpointValue232_valid endpointPass231_4
private theorem n231_0_0j10 : SpanFeatureComponent (atomOwner ⟨231,by decide⟩) 0 (⟨19343,17694720,by decide,by decide⟩ : ℚ) (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue231_valid endpointValue232_valid endpointPass231_10
theorem atomReplay231 : Numerics.SpanFeatureBounds (atomOwner ⟨231,by decide⟩) (atomSpan ⟨231,by decide⟩) (atomLeft ⟨231,by decide⟩) (atomRight ⟨231,by decide⟩) := by
  have hs : atomSpan ⟨231,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨231,by decide⟩ = (⟨19343,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨231,by decide⟩ = (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n231_0_0j0
  · exact n231_0_0j1
  · exact n231_0_0j2
  · exact n231_0_0j3
  · exact n231_0_0j4
  · exact n231_0_0j5
  · exact n231_0_0j6
  · exact n231_0_0j7
  · exact n231_0_0j8
  · exact n231_0_0j9
  · exact n231_0_0j10
private theorem n232_0_0j0 : SpanFeatureComponent (atomOwner ⟨232,by decide⟩) 0 (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) (⟨232713,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n232_0_0v (by simp) n232_0_0t0
private theorem n232_0_0j1 : SpanFeatureComponent (atomOwner ⟨232,by decide⟩) 0 (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) (⟨232713,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n232_0_0v (by simp) n232_0_0t1
private theorem n232_0_0j2 : SpanFeatureComponent (atomOwner ⟨232,by decide⟩) 0 (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) (⟨232713,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n232_0_0v (by simp) n232_0_0t2
private theorem n232_0_0j3 : SpanFeatureComponent (atomOwner ⟨232,by decide⟩) 0 (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) (⟨232713,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n232_0_0v (by simp) n232_0_0t3
private theorem n232_0_0j5 : SpanFeatureComponent (atomOwner ⟨232,by decide⟩) 0 (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) (⟨232713,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n232_0_0v (by simp) n232_0_0t5
private theorem n232_0_0j6 : SpanFeatureComponent (atomOwner ⟨232,by decide⟩) 0 (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) (⟨232713,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n232_0_0v (fun _ => activeSpan0) n232_0_0t6
private theorem n232_0_0j7 : SpanFeatureComponent (atomOwner ⟨232,by decide⟩) 0 (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) (⟨232713,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n232_0_0v (by simp) n232_0_0t7
private theorem n232_0_0j8 : SpanFeatureComponent (atomOwner ⟨232,by decide⟩) 0 (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) (⟨232713,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n232_0_0v (by simp) n232_0_0t8
private theorem n232_0_0j9 : SpanFeatureComponent (atomOwner ⟨232,by decide⟩) 0 (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) (⟨232713,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n232_0_0v (by simp) n232_0_0t9
private theorem n232_0_0j4 : SpanFeatureComponent (atomOwner ⟨232,by decide⟩) 0 (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) (⟨232713,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue232_valid endpointValue233_valid endpointPass232_4
private theorem n232_0_0j10 : SpanFeatureComponent (atomOwner ⟨232,by decide⟩) 0 (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) (⟨232713,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue232_valid endpointValue233_valid endpointPass232_10
theorem atomReplay232 : Numerics.SpanFeatureBounds (atomOwner ⟨232,by decide⟩) (atomSpan ⟨232,by decide⟩) (atomLeft ⟨232,by decide⟩) (atomRight ⟨232,by decide⟩) := by
  have hs : atomSpan ⟨232,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨232,by decide⟩ = (⟨49891591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨232,by decide⟩ = (⟨232713,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n232_0_0j0
  · exact n232_0_0j1
  · exact n232_0_0j2
  · exact n232_0_0j3
  · exact n232_0_0j4
  · exact n232_0_0j5
  · exact n232_0_0j6
  · exact n232_0_0j7
  · exact n232_0_0j8
  · exact n232_0_0j9
  · exact n232_0_0j10
private theorem n233_0_0j0 : SpanFeatureComponent (atomOwner ⟨233,by decide⟩) 0 (⟨232713,209715200,by decide,by decide⟩ : ℚ) (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n233_0_0v (by simp) n233_0_0t0
private theorem n233_0_0j1 : SpanFeatureComponent (atomOwner ⟨233,by decide⟩) 0 (⟨232713,209715200,by decide,by decide⟩ : ℚ) (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n233_0_0v (by simp) n233_0_0t1
private theorem n233_0_0j2 : SpanFeatureComponent (atomOwner ⟨233,by decide⟩) 0 (⟨232713,209715200,by decide,by decide⟩ : ℚ) (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n233_0_0v (by simp) n233_0_0t2
private theorem n233_0_0j3 : SpanFeatureComponent (atomOwner ⟨233,by decide⟩) 0 (⟨232713,209715200,by decide,by decide⟩ : ℚ) (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n233_0_0v (by simp) n233_0_0t3
private theorem n233_0_0j5 : SpanFeatureComponent (atomOwner ⟨233,by decide⟩) 0 (⟨232713,209715200,by decide,by decide⟩ : ℚ) (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n233_0_0v (by simp) n233_0_0t5
private theorem n233_0_0j6 : SpanFeatureComponent (atomOwner ⟨233,by decide⟩) 0 (⟨232713,209715200,by decide,by decide⟩ : ℚ) (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n233_0_0v (fun _ => activeSpan0) n233_0_0t6
private theorem n233_0_0j7 : SpanFeatureComponent (atomOwner ⟨233,by decide⟩) 0 (⟨232713,209715200,by decide,by decide⟩ : ℚ) (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n233_0_0v (by simp) n233_0_0t7
private theorem n233_0_0j8 : SpanFeatureComponent (atomOwner ⟨233,by decide⟩) 0 (⟨232713,209715200,by decide,by decide⟩ : ℚ) (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n233_0_0v (by simp) n233_0_0t8
private theorem n233_0_0j9 : SpanFeatureComponent (atomOwner ⟨233,by decide⟩) 0 (⟨232713,209715200,by decide,by decide⟩ : ℚ) (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n233_0_0v (by simp) n233_0_0t9
private theorem n233_0_0j4 : SpanFeatureComponent (atomOwner ⟨233,by decide⟩) 0 (⟨232713,209715200,by decide,by decide⟩ : ℚ) (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue233_valid endpointValue234_valid endpointPass233_4
private theorem n233_0_0j10 : SpanFeatureComponent (atomOwner ⟨233,by decide⟩) 0 (⟨232713,209715200,by decide,by decide⟩ : ℚ) (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue233_valid endpointValue234_valid endpointPass233_10
theorem atomReplay233 : Numerics.SpanFeatureBounds (atomOwner ⟨233,by decide⟩) (atomSpan ⟨233,by decide⟩) (atomLeft ⟨233,by decide⟩) (atomRight ⟨233,by decide⟩) := by
  have hs : atomSpan ⟨233,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨233,by decide⟩ = (⟨232713,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨233,by decide⟩ = (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n233_0_0j0
  · exact n233_0_0j1
  · exact n233_0_0j2
  · exact n233_0_0j3
  · exact n233_0_0j4
  · exact n233_0_0j5
  · exact n233_0_0j6
  · exact n233_0_0j7
  · exact n233_0_0j8
  · exact n233_0_0j9
  · exact n233_0_0j10
private theorem n234_0_0j0 : SpanFeatureComponent (atomOwner ⟨234,by decide⟩) 0 (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) (⟨797149,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n234_0_0v (by simp) n234_0_0t0
private theorem n234_0_0j1 : SpanFeatureComponent (atomOwner ⟨234,by decide⟩) 0 (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) (⟨797149,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n234_0_0v (by simp) n234_0_0t1
private theorem n234_0_0j2 : SpanFeatureComponent (atomOwner ⟨234,by decide⟩) 0 (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) (⟨797149,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n234_0_0v (by simp) n234_0_0t2
private theorem n234_0_0j3 : SpanFeatureComponent (atomOwner ⟨234,by decide⟩) 0 (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) (⟨797149,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n234_0_0v (by simp) n234_0_0t3
private theorem n234_0_0j5 : SpanFeatureComponent (atomOwner ⟨234,by decide⟩) 0 (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) (⟨797149,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n234_0_0v (by simp) n234_0_0t5
private theorem n234_0_0j6 : SpanFeatureComponent (atomOwner ⟨234,by decide⟩) 0 (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) (⟨797149,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n234_0_0v (fun _ => activeSpan0) n234_0_0t6
private theorem n234_0_0j7 : SpanFeatureComponent (atomOwner ⟨234,by decide⟩) 0 (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) (⟨797149,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n234_0_0v (by simp) n234_0_0t7
private theorem n234_0_0j8 : SpanFeatureComponent (atomOwner ⟨234,by decide⟩) 0 (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) (⟨797149,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n234_0_0v (by simp) n234_0_0t8
private theorem n234_0_0j9 : SpanFeatureComponent (atomOwner ⟨234,by decide⟩) 0 (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) (⟨797149,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n234_0_0v (by simp) n234_0_0t9
private theorem n234_0_0j4 : SpanFeatureComponent (atomOwner ⟨234,by decide⟩) 0 (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) (⟨797149,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue234_valid endpointValue235_valid endpointPass234_4
private theorem n234_0_0j10 : SpanFeatureComponent (atomOwner ⟨234,by decide⟩) 0 (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) (⟨797149,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue234_valid endpointValue235_valid endpointPass234_10
theorem atomReplay234 : Numerics.SpanFeatureBounds (atomOwner ⟨234,by decide⟩) (atomSpan ⟨234,by decide⟩) (atomLeft ⟨234,by decide⟩) (atomRight ⟨234,by decide⟩) := by
  have hs : atomSpan ⟨234,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨234,by decide⟩ = (⟨2025653,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨234,by decide⟩ = (⟨797149,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n234_0_0j0
  · exact n234_0_0j1
  · exact n234_0_0j2
  · exact n234_0_0j3
  · exact n234_0_0j4
  · exact n234_0_0j5
  · exact n234_0_0j6
  · exact n234_0_0j7
  · exact n234_0_0j8
  · exact n234_0_0j9
  · exact n234_0_0j10
private theorem n235_0_0j0 : SpanFeatureComponent (atomOwner ⟨235,by decide⟩) 0 (⟨797149,707788800,by decide,by decide⟩ : ℚ) (⟨380701,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n235_0_0v (by simp) n235_0_0t0
private theorem n235_0_0j1 : SpanFeatureComponent (atomOwner ⟨235,by decide⟩) 0 (⟨797149,707788800,by decide,by decide⟩ : ℚ) (⟨380701,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n235_0_0v (by simp) n235_0_0t1
private theorem n235_0_0j2 : SpanFeatureComponent (atomOwner ⟨235,by decide⟩) 0 (⟨797149,707788800,by decide,by decide⟩ : ℚ) (⟨380701,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n235_0_0v (by simp) n235_0_0t2
private theorem n235_0_0j3 : SpanFeatureComponent (atomOwner ⟨235,by decide⟩) 0 (⟨797149,707788800,by decide,by decide⟩ : ℚ) (⟨380701,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n235_0_0v (by simp) n235_0_0t3
private theorem n235_0_0j5 : SpanFeatureComponent (atomOwner ⟨235,by decide⟩) 0 (⟨797149,707788800,by decide,by decide⟩ : ℚ) (⟨380701,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n235_0_0v (by simp) n235_0_0t5
private theorem n235_0_0j6 : SpanFeatureComponent (atomOwner ⟨235,by decide⟩) 0 (⟨797149,707788800,by decide,by decide⟩ : ℚ) (⟨380701,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n235_0_0v (fun _ => activeSpan0) n235_0_0t6
private theorem n235_0_0j7 : SpanFeatureComponent (atomOwner ⟨235,by decide⟩) 0 (⟨797149,707788800,by decide,by decide⟩ : ℚ) (⟨380701,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n235_0_0v (by simp) n235_0_0t7
private theorem n235_0_0j8 : SpanFeatureComponent (atomOwner ⟨235,by decide⟩) 0 (⟨797149,707788800,by decide,by decide⟩ : ℚ) (⟨380701,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n235_0_0v (by simp) n235_0_0t8
private theorem n235_0_0j9 : SpanFeatureComponent (atomOwner ⟨235,by decide⟩) 0 (⟨797149,707788800,by decide,by decide⟩ : ℚ) (⟨380701,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n235_0_0v (by simp) n235_0_0t9
private theorem n235_0_0j4 : SpanFeatureComponent (atomOwner ⟨235,by decide⟩) 0 (⟨797149,707788800,by decide,by decide⟩ : ℚ) (⟨380701,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue235_valid endpointValue236_valid endpointPass235_4
private theorem n235_0_0j10 : SpanFeatureComponent (atomOwner ⟨235,by decide⟩) 0 (⟨797149,707788800,by decide,by decide⟩ : ℚ) (⟨380701,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue235_valid endpointValue236_valid endpointPass235_10
theorem atomReplay235 : Numerics.SpanFeatureBounds (atomOwner ⟨235,by decide⟩) (atomSpan ⟨235,by decide⟩) (atomLeft ⟨235,by decide⟩) (atomRight ⟨235,by decide⟩) := by
  have hs : atomSpan ⟨235,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨235,by decide⟩ = (⟨797149,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨235,by decide⟩ = (⟨380701,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n235_0_0j0
  · exact n235_0_0j1
  · exact n235_0_0j2
  · exact n235_0_0j3
  · exact n235_0_0j4
  · exact n235_0_0j5
  · exact n235_0_0j6
  · exact n235_0_0j7
  · exact n235_0_0j8
  · exact n235_0_0j9
  · exact n235_0_0j10
private theorem n236_0_0j0 : SpanFeatureComponent (atomOwner ⟨236,by decide⟩) 0 (⟨380701,335544320,by decide,by decide⟩ : ℚ) (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n236_0_0v (by simp) n236_0_0t0
private theorem n236_0_0j1 : SpanFeatureComponent (atomOwner ⟨236,by decide⟩) 0 (⟨380701,335544320,by decide,by decide⟩ : ℚ) (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n236_0_0v (by simp) n236_0_0t1
private theorem n236_0_0j2 : SpanFeatureComponent (atomOwner ⟨236,by decide⟩) 0 (⟨380701,335544320,by decide,by decide⟩ : ℚ) (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n236_0_0v (by simp) n236_0_0t2
private theorem n236_0_0j3 : SpanFeatureComponent (atomOwner ⟨236,by decide⟩) 0 (⟨380701,335544320,by decide,by decide⟩ : ℚ) (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n236_0_0v (by simp) n236_0_0t3
private theorem n236_0_0j5 : SpanFeatureComponent (atomOwner ⟨236,by decide⟩) 0 (⟨380701,335544320,by decide,by decide⟩ : ℚ) (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n236_0_0v (by simp) n236_0_0t5
private theorem n236_0_0j6 : SpanFeatureComponent (atomOwner ⟨236,by decide⟩) 0 (⟨380701,335544320,by decide,by decide⟩ : ℚ) (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n236_0_0v (fun _ => activeSpan0) n236_0_0t6
private theorem n236_0_0j7 : SpanFeatureComponent (atomOwner ⟨236,by decide⟩) 0 (⟨380701,335544320,by decide,by decide⟩ : ℚ) (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n236_0_0v (by simp) n236_0_0t7
private theorem n236_0_0j8 : SpanFeatureComponent (atomOwner ⟨236,by decide⟩) 0 (⟨380701,335544320,by decide,by decide⟩ : ℚ) (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n236_0_0v (by simp) n236_0_0t8
private theorem n236_0_0j9 : SpanFeatureComponent (atomOwner ⟨236,by decide⟩) 0 (⟨380701,335544320,by decide,by decide⟩ : ℚ) (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n236_0_0v (by simp) n236_0_0t9
private theorem n236_0_0j4 : SpanFeatureComponent (atomOwner ⟨236,by decide⟩) 0 (⟨380701,335544320,by decide,by decide⟩ : ℚ) (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue236_valid endpointValue237_valid endpointPass236_4
private theorem n236_0_0j10 : SpanFeatureComponent (atomOwner ⟨236,by decide⟩) 0 (⟨380701,335544320,by decide,by decide⟩ : ℚ) (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue236_valid endpointValue237_valid endpointPass236_10
theorem atomReplay236 : Numerics.SpanFeatureBounds (atomOwner ⟨236,by decide⟩) (atomSpan ⟨236,by decide⟩) (atomLeft ⟨236,by decide⟩) (atomRight ⟨236,by decide⟩) := by
  have hs : atomSpan ⟨236,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨236,by decide⟩ = (⟨380701,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨236,by decide⟩ = (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n236_0_0j0
  · exact n236_0_0j1
  · exact n236_0_0j2
  · exact n236_0_0j3
  · exact n236_0_0j4
  · exact n236_0_0j5
  · exact n236_0_0j6
  · exact n236_0_0j7
  · exact n236_0_0j8
  · exact n236_0_0j9
  · exact n236_0_0j10
private theorem n237_0_0j0 : SpanFeatureComponent (atomOwner ⟨237,by decide⟩) 0 (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n237_0_0v (by simp) n237_0_0t0
private theorem n237_0_0j1 : SpanFeatureComponent (atomOwner ⟨237,by decide⟩) 0 (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n237_0_0v (by simp) n237_0_0t1
private theorem n237_0_0j2 : SpanFeatureComponent (atomOwner ⟨237,by decide⟩) 0 (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n237_0_0v (by simp) n237_0_0t2
private theorem n237_0_0j3 : SpanFeatureComponent (atomOwner ⟨237,by decide⟩) 0 (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n237_0_0v (by simp) n237_0_0t3
private theorem n237_0_0j5 : SpanFeatureComponent (atomOwner ⟨237,by decide⟩) 0 (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n237_0_0v (by simp) n237_0_0t5
private theorem n237_0_0j6 : SpanFeatureComponent (atomOwner ⟨237,by decide⟩) 0 (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n237_0_0v (fun _ => activeSpan0) n237_0_0t6
private theorem n237_0_0j7 : SpanFeatureComponent (atomOwner ⟨237,by decide⟩) 0 (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n237_0_0v (by simp) n237_0_0t7
private theorem n237_0_0j8 : SpanFeatureComponent (atomOwner ⟨237,by decide⟩) 0 (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n237_0_0v (by simp) n237_0_0t8
private theorem n237_0_0j9 : SpanFeatureComponent (atomOwner ⟨237,by decide⟩) 0 (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n237_0_0v (by simp) n237_0_0t9
private theorem n237_0_0j4 : SpanFeatureComponent (atomOwner ⟨237,by decide⟩) 0 (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue237_valid endpointValue238_valid endpointPass237_4
private theorem n237_0_0j10 : SpanFeatureComponent (atomOwner ⟨237,by decide⟩) 0 (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue237_valid endpointValue238_valid endpointPass237_10
theorem atomReplay237 : Numerics.SpanFeatureBounds (atomOwner ⟨237,by decide⟩) (atomSpan ⟨237,by decide⟩) (atomLeft ⟨237,by decide⟩) (atomRight ⟨237,by decide⟩) := by
  have hs : atomSpan ⟨237,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨237,by decide⟩ = (⟨6471577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨237,by decide⟩ = (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n237_0_0j0
  · exact n237_0_0j1
  · exact n237_0_0j2
  · exact n237_0_0j3
  · exact n237_0_0j4
  · exact n237_0_0j5
  · exact n237_0_0j6
  · exact n237_0_0j7
  · exact n237_0_0j8
  · exact n237_0_0j9
  · exact n237_0_0j10
private theorem n238_0_0j0 : SpanFeatureComponent (atomOwner ⟨238,by decide⟩) 0 (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) (⟨19,16384,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n238_0_0v (by simp) n238_0_0t0
private theorem n238_0_0j1 : SpanFeatureComponent (atomOwner ⟨238,by decide⟩) 0 (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) (⟨19,16384,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n238_0_0v (by simp) n238_0_0t1
private theorem n238_0_0j2 : SpanFeatureComponent (atomOwner ⟨238,by decide⟩) 0 (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) (⟨19,16384,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n238_0_0v (by simp) n238_0_0t2
private theorem n238_0_0j3 : SpanFeatureComponent (atomOwner ⟨238,by decide⟩) 0 (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) (⟨19,16384,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n238_0_0v (by simp) n238_0_0t3
private theorem n238_0_0j5 : SpanFeatureComponent (atomOwner ⟨238,by decide⟩) 0 (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) (⟨19,16384,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n238_0_0v (by simp) n238_0_0t5
private theorem n238_0_0j6 : SpanFeatureComponent (atomOwner ⟨238,by decide⟩) 0 (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) (⟨19,16384,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n238_0_0v (fun _ => activeSpan0) n238_0_0t6
private theorem n238_0_0j7 : SpanFeatureComponent (atomOwner ⟨238,by decide⟩) 0 (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) (⟨19,16384,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n238_0_0v (by simp) n238_0_0t7
private theorem n238_0_0j8 : SpanFeatureComponent (atomOwner ⟨238,by decide⟩) 0 (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) (⟨19,16384,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n238_0_0v (by simp) n238_0_0t8
private theorem n238_0_0j9 : SpanFeatureComponent (atomOwner ⟨238,by decide⟩) 0 (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) (⟨19,16384,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n238_0_0v (by simp) n238_0_0t9
private theorem n238_0_0j4 : SpanFeatureComponent (atomOwner ⟨238,by decide⟩) 0 (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) (⟨19,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue238_valid endpointValue239_valid endpointPass238_4
private theorem n238_0_0j10 : SpanFeatureComponent (atomOwner ⟨238,by decide⟩) 0 (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) (⟨19,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue238_valid endpointValue239_valid endpointPass238_10
theorem atomReplay238 : Numerics.SpanFeatureBounds (atomOwner ⟨238,by decide⟩) (atomSpan ⟨238,by decide⟩) (atomLeft ⟨238,by decide⟩) (atomRight ⟨238,by decide⟩) := by
  have hs : atomSpan ⟨238,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨238,by decide⟩ = (⟨52151473,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨238,by decide⟩ = (⟨19,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n238_0_0j0
  · exact n238_0_0j1
  · exact n238_0_0j2
  · exact n238_0_0j3
  · exact n238_0_0j4
  · exact n238_0_0j5
  · exact n238_0_0j6
  · exact n238_0_0j7
  · exact n238_0_0j8
  · exact n238_0_0j9
  · exact n238_0_0j10
private theorem n239_0_0j0 : SpanFeatureComponent (atomOwner ⟨239,by decide⟩) 0 (⟨19,16384,by decide,by decide⟩ : ℚ) (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n239_0_0v (by simp) n239_0_0t0
private theorem n239_0_0j1 : SpanFeatureComponent (atomOwner ⟨239,by decide⟩) 0 (⟨19,16384,by decide,by decide⟩ : ℚ) (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n239_0_0v (by simp) n239_0_0t1
private theorem n239_0_0j2 : SpanFeatureComponent (atomOwner ⟨239,by decide⟩) 0 (⟨19,16384,by decide,by decide⟩ : ℚ) (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n239_0_0v (by simp) n239_0_0t2
private theorem n239_0_0j3 : SpanFeatureComponent (atomOwner ⟨239,by decide⟩) 0 (⟨19,16384,by decide,by decide⟩ : ℚ) (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n239_0_0v (by simp) n239_0_0t3
private theorem n239_0_0j5 : SpanFeatureComponent (atomOwner ⟨239,by decide⟩) 0 (⟨19,16384,by decide,by decide⟩ : ℚ) (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n239_0_0v (by simp) n239_0_0t5
private theorem n239_0_0j6 : SpanFeatureComponent (atomOwner ⟨239,by decide⟩) 0 (⟨19,16384,by decide,by decide⟩ : ℚ) (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n239_0_0v (fun _ => activeSpan0) n239_0_0t6
private theorem n239_0_0j7 : SpanFeatureComponent (atomOwner ⟨239,by decide⟩) 0 (⟨19,16384,by decide,by decide⟩ : ℚ) (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n239_0_0v (by simp) n239_0_0t7
private theorem n239_0_0j8 : SpanFeatureComponent (atomOwner ⟨239,by decide⟩) 0 (⟨19,16384,by decide,by decide⟩ : ℚ) (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n239_0_0v (by simp) n239_0_0t8
private theorem n239_0_0j9 : SpanFeatureComponent (atomOwner ⟨239,by decide⟩) 0 (⟨19,16384,by decide,by decide⟩ : ℚ) (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n239_0_0v (by simp) n239_0_0t9
private theorem n239_0_0j4 : SpanFeatureComponent (atomOwner ⟨239,by decide⟩) 0 (⟨19,16384,by decide,by decide⟩ : ℚ) (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue239_valid endpointValue240_valid endpointPass239_4
private theorem n239_0_0j10 : SpanFeatureComponent (atomOwner ⟨239,by decide⟩) 0 (⟨19,16384,by decide,by decide⟩ : ℚ) (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue239_valid endpointValue240_valid endpointPass239_10
theorem atomReplay239 : Numerics.SpanFeatureBounds (atomOwner ⟨239,by decide⟩) (atomSpan ⟨239,by decide⟩) (atomLeft ⟨239,by decide⟩) (atomRight ⟨239,by decide⟩) := by
  have hs : atomSpan ⟨239,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨239,by decide⟩ = (⟨19,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨239,by decide⟩ = (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n239_0_0j0
  · exact n239_0_0j1
  · exact n239_0_0j2
  · exact n239_0_0j3
  · exact n239_0_0j4
  · exact n239_0_0j5
  · exact n239_0_0j6
  · exact n239_0_0j7
  · exact n239_0_0j8
  · exact n239_0_0j9
  · exact n239_0_0j10
private theorem n240_0_0j0 : SpanFeatureComponent (atomOwner ⟨240,by decide⟩) 0 (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n240_0_0v (by simp) n240_0_0t0
private theorem n240_0_0j1 : SpanFeatureComponent (atomOwner ⟨240,by decide⟩) 0 (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n240_0_0v (by simp) n240_0_0t1
private theorem n240_0_0j2 : SpanFeatureComponent (atomOwner ⟨240,by decide⟩) 0 (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n240_0_0v (by simp) n240_0_0t2
private theorem n240_0_0j3 : SpanFeatureComponent (atomOwner ⟨240,by decide⟩) 0 (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n240_0_0v (by simp) n240_0_0t3
private theorem n240_0_0j5 : SpanFeatureComponent (atomOwner ⟨240,by decide⟩) 0 (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n240_0_0v (by simp) n240_0_0t5
private theorem n240_0_0j6 : SpanFeatureComponent (atomOwner ⟨240,by decide⟩) 0 (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n240_0_0v (fun _ => activeSpan0) n240_0_0t6
private theorem n240_0_0j7 : SpanFeatureComponent (atomOwner ⟨240,by decide⟩) 0 (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n240_0_0v (by simp) n240_0_0t7
private theorem n240_0_0j8 : SpanFeatureComponent (atomOwner ⟨240,by decide⟩) 0 (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n240_0_0v (by simp) n240_0_0t8
private theorem n240_0_0j9 : SpanFeatureComponent (atomOwner ⟨240,by decide⟩) 0 (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n240_0_0v (by simp) n240_0_0t9
private theorem n240_0_0j4 : SpanFeatureComponent (atomOwner ⟨240,by decide⟩) 0 (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue240_valid endpointValue241_valid endpointPass240_4
private theorem n240_0_0j10 : SpanFeatureComponent (atomOwner ⟨240,by decide⟩) 0 (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue240_valid endpointValue241_valid endpointPass240_10
theorem atomReplay240 : Numerics.SpanFeatureBounds (atomOwner ⟨240,by decide⟩) (atomSpan ⟨240,by decide⟩) (atomLeft ⟨240,by decide⟩) (atomRight ⟨240,by decide⟩) := by
  have hs : atomSpan ⟨240,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨240,by decide⟩ = (⟨52911791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨240,by decide⟩ = (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n240_0_0j0
  · exact n240_0_0j1
  · exact n240_0_0j2
  · exact n240_0_0j3
  · exact n240_0_0j4
  · exact n240_0_0j5
  · exact n240_0_0j6
  · exact n240_0_0j7
  · exact n240_0_0j8
  · exact n240_0_0j9
  · exact n240_0_0j10
private theorem n241_0_0j0 : SpanFeatureComponent (atomOwner ⟨241,by decide⟩) 0 (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n241_0_0v (by simp) n241_0_0t0
private theorem n241_0_0j1 : SpanFeatureComponent (atomOwner ⟨241,by decide⟩) 0 (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n241_0_0v (by simp) n241_0_0t1
private theorem n241_0_0j2 : SpanFeatureComponent (atomOwner ⟨241,by decide⟩) 0 (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n241_0_0v (by simp) n241_0_0t2
private theorem n241_0_0j3 : SpanFeatureComponent (atomOwner ⟨241,by decide⟩) 0 (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n241_0_0v (by simp) n241_0_0t3
private theorem n241_0_0j5 : SpanFeatureComponent (atomOwner ⟨241,by decide⟩) 0 (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n241_0_0v (by simp) n241_0_0t5
private theorem n241_0_0j6 : SpanFeatureComponent (atomOwner ⟨241,by decide⟩) 0 (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n241_0_0v (fun _ => activeSpan0) n241_0_0t6
private theorem n241_0_0j7 : SpanFeatureComponent (atomOwner ⟨241,by decide⟩) 0 (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n241_0_0v (by simp) n241_0_0t7
private theorem n241_0_0j8 : SpanFeatureComponent (atomOwner ⟨241,by decide⟩) 0 (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n241_0_0v (by simp) n241_0_0t8
private theorem n241_0_0j9 : SpanFeatureComponent (atomOwner ⟨241,by decide⟩) 0 (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n241_0_0v (by simp) n241_0_0t9
private theorem n241_0_0j4 : SpanFeatureComponent (atomOwner ⟨241,by decide⟩) 0 (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue241_valid endpointValue242_valid endpointPass241_4
private theorem n241_0_0j10 : SpanFeatureComponent (atomOwner ⟨241,by decide⟩) 0 (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue241_valid endpointValue242_valid endpointPass241_10
theorem atomReplay241 : Numerics.SpanFeatureBounds (atomOwner ⟨241,by decide⟩) (atomSpan ⟨241,by decide⟩) (atomLeft ⟨241,by decide⟩) (atomRight ⟨241,by decide⟩) := by
  have hs : atomSpan ⟨241,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨241,by decide⟩ = (⟨1332331,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨241,by decide⟩ = (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n241_0_0j0
  · exact n241_0_0j1
  · exact n241_0_0j2
  · exact n241_0_0j3
  · exact n241_0_0j4
  · exact n241_0_0j5
  · exact n241_0_0j6
  · exact n241_0_0j7
  · exact n241_0_0j8
  · exact n241_0_0j9
  · exact n241_0_0j10
private theorem n242_0_0j0 : SpanFeatureComponent (atomOwner ⟨242,by decide⟩) 0 (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) (⟨844667,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n242_0_0v (by simp) n242_0_0t0
private theorem n242_0_0j1 : SpanFeatureComponent (atomOwner ⟨242,by decide⟩) 0 (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) (⟨844667,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n242_0_0v (by simp) n242_0_0t1
private theorem n242_0_0j2 : SpanFeatureComponent (atomOwner ⟨242,by decide⟩) 0 (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) (⟨844667,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n242_0_0v (by simp) n242_0_0t2
private theorem n242_0_0j3 : SpanFeatureComponent (atomOwner ⟨242,by decide⟩) 0 (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) (⟨844667,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n242_0_0v (by simp) n242_0_0t3
private theorem n242_0_0j5 : SpanFeatureComponent (atomOwner ⟨242,by decide⟩) 0 (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) (⟨844667,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n242_0_0v (by simp) n242_0_0t5
private theorem n242_0_0j6 : SpanFeatureComponent (atomOwner ⟨242,by decide⟩) 0 (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) (⟨844667,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n242_0_0v (fun _ => activeSpan0) n242_0_0t6
private theorem n242_0_0j7 : SpanFeatureComponent (atomOwner ⟨242,by decide⟩) 0 (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) (⟨844667,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n242_0_0v (by simp) n242_0_0t7
private theorem n242_0_0j8 : SpanFeatureComponent (atomOwner ⟨242,by decide⟩) 0 (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) (⟨844667,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n242_0_0v (by simp) n242_0_0t8
private theorem n242_0_0j9 : SpanFeatureComponent (atomOwner ⟨242,by decide⟩) 0 (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) (⟨844667,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n242_0_0v (by simp) n242_0_0t9
private theorem n242_0_0j4 : SpanFeatureComponent (atomOwner ⟨242,by decide⟩) 0 (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) (⟨844667,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue242_valid endpointValue243_valid endpointPass242_4
private theorem n242_0_0j10 : SpanFeatureComponent (atomOwner ⟨242,by decide⟩) 0 (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) (⟨844667,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue242_valid endpointValue243_valid endpointPass242_10
theorem atomReplay242 : Numerics.SpanFeatureBounds (atomOwner ⟨242,by decide⟩) (atomSpan ⟨242,by decide⟩) (atomLeft ⟨242,by decide⟩) (atomRight ⟨242,by decide⟩) := by
  have hs : atomSpan ⟨242,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨242,by decide⟩ = (⟨1987983,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨242,by decide⟩ = (⟨844667,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n242_0_0j0
  · exact n242_0_0j1
  · exact n242_0_0j2
  · exact n242_0_0j3
  · exact n242_0_0j4
  · exact n242_0_0j5
  · exact n242_0_0j6
  · exact n242_0_0j7
  · exact n242_0_0j8
  · exact n242_0_0j9
  · exact n242_0_0j10
private theorem n243_0_0j0 : SpanFeatureComponent (atomOwner ⟨243,by decide⟩) 0 (⟨844667,707788800,by decide,by decide⟩ : ℚ) (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n243_0_0v (by simp) n243_0_0t0
private theorem n243_0_0j1 : SpanFeatureComponent (atomOwner ⟨243,by decide⟩) 0 (⟨844667,707788800,by decide,by decide⟩ : ℚ) (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n243_0_0v (by simp) n243_0_0t1
private theorem n243_0_0j2 : SpanFeatureComponent (atomOwner ⟨243,by decide⟩) 0 (⟨844667,707788800,by decide,by decide⟩ : ℚ) (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n243_0_0v (by simp) n243_0_0t2
private theorem n243_0_0j3 : SpanFeatureComponent (atomOwner ⟨243,by decide⟩) 0 (⟨844667,707788800,by decide,by decide⟩ : ℚ) (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n243_0_0v (by simp) n243_0_0t3
private theorem n243_0_0j5 : SpanFeatureComponent (atomOwner ⟨243,by decide⟩) 0 (⟨844667,707788800,by decide,by decide⟩ : ℚ) (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n243_0_0v (by simp) n243_0_0t5
private theorem n243_0_0j6 : SpanFeatureComponent (atomOwner ⟨243,by decide⟩) 0 (⟨844667,707788800,by decide,by decide⟩ : ℚ) (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n243_0_0v (fun _ => activeSpan0) n243_0_0t6
private theorem n243_0_0j7 : SpanFeatureComponent (atomOwner ⟨243,by decide⟩) 0 (⟨844667,707788800,by decide,by decide⟩ : ℚ) (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n243_0_0v (by simp) n243_0_0t7
private theorem n243_0_0j8 : SpanFeatureComponent (atomOwner ⟨243,by decide⟩) 0 (⟨844667,707788800,by decide,by decide⟩ : ℚ) (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n243_0_0v (by simp) n243_0_0t8
private theorem n243_0_0j9 : SpanFeatureComponent (atomOwner ⟨243,by decide⟩) 0 (⟨844667,707788800,by decide,by decide⟩ : ℚ) (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n243_0_0v (by simp) n243_0_0t9
private theorem n243_0_0j4 : SpanFeatureComponent (atomOwner ⟨243,by decide⟩) 0 (⟨844667,707788800,by decide,by decide⟩ : ℚ) (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue243_valid endpointValue244_valid endpointPass243_4
private theorem n243_0_0j10 : SpanFeatureComponent (atomOwner ⟨243,by decide⟩) 0 (⟨844667,707788800,by decide,by decide⟩ : ℚ) (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue243_valid endpointValue244_valid endpointPass243_10
theorem atomReplay243 : Numerics.SpanFeatureBounds (atomOwner ⟨243,by decide⟩) (atomSpan ⟨243,by decide⟩) (atomLeft ⟨243,by decide⟩) (atomRight ⟨243,by decide⟩) := by
  have hs : atomSpan ⟨243,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨243,by decide⟩ = (⟨844667,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨243,by decide⟩ = (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n243_0_0j0
  · exact n243_0_0j1
  · exact n243_0_0j2
  · exact n243_0_0j3
  · exact n243_0_0j4
  · exact n243_0_0j5
  · exact n243_0_0j6
  · exact n243_0_0j7
  · exact n243_0_0j8
  · exact n243_0_0j9
  · exact n243_0_0j10
private theorem n244_0_0j0 : SpanFeatureComponent (atomOwner ⟨244,by decide⟩) 0 (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) (⟨253831,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n244_0_0v (by simp) n244_0_0t0
private theorem n244_0_0j1 : SpanFeatureComponent (atomOwner ⟨244,by decide⟩) 0 (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) (⟨253831,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n244_0_0v (by simp) n244_0_0t1
private theorem n244_0_0j2 : SpanFeatureComponent (atomOwner ⟨244,by decide⟩) 0 (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) (⟨253831,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n244_0_0v (by simp) n244_0_0t2
private theorem n244_0_0j3 : SpanFeatureComponent (atomOwner ⟨244,by decide⟩) 0 (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) (⟨253831,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n244_0_0v (by simp) n244_0_0t3
private theorem n244_0_0j5 : SpanFeatureComponent (atomOwner ⟨244,by decide⟩) 0 (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) (⟨253831,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n244_0_0v (by simp) n244_0_0t5
private theorem n244_0_0j6 : SpanFeatureComponent (atomOwner ⟨244,by decide⟩) 0 (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) (⟨253831,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n244_0_0v (fun _ => activeSpan0) n244_0_0t6
private theorem n244_0_0j7 : SpanFeatureComponent (atomOwner ⟨244,by decide⟩) 0 (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) (⟨253831,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n244_0_0v (by simp) n244_0_0t7
private theorem n244_0_0j8 : SpanFeatureComponent (atomOwner ⟨244,by decide⟩) 0 (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) (⟨253831,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n244_0_0v (by simp) n244_0_0t8
private theorem n244_0_0j9 : SpanFeatureComponent (atomOwner ⟨244,by decide⟩) 0 (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) (⟨253831,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n244_0_0v (by simp) n244_0_0t9
private theorem n244_0_0j4 : SpanFeatureComponent (atomOwner ⟨244,by decide⟩) 0 (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) (⟨253831,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue244_valid endpointValue245_valid endpointPass244_4
private theorem n244_0_0j10 : SpanFeatureComponent (atomOwner ⟨244,by decide⟩) 0 (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) (⟨253831,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue244_valid endpointValue245_valid endpointPass244_10
theorem atomReplay244 : Numerics.SpanFeatureBounds (atomOwner ⟨244,by decide⟩) (atomSpan ⟨244,by decide⟩) (atomLeft ⟨244,by decide⟩) (atomRight ⟨244,by decide⟩) := by
  have hs : atomSpan ⟨244,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨244,by decide⟩ = (⟨2177707,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨244,by decide⟩ = (⟨253831,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n244_0_0j0
  · exact n244_0_0j1
  · exact n244_0_0j2
  · exact n244_0_0j3
  · exact n244_0_0j4
  · exact n244_0_0j5
  · exact n244_0_0j6
  · exact n244_0_0j7
  · exact n244_0_0j8
  · exact n244_0_0j9
  · exact n244_0_0j10
private theorem n245_0_0j0 : SpanFeatureComponent (atomOwner ⟨245,by decide⟩) 0 (⟨253831,209715200,by decide,by decide⟩ : ℚ) (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n245_0_0v (by simp) n245_0_0t0
private theorem n245_0_0j1 : SpanFeatureComponent (atomOwner ⟨245,by decide⟩) 0 (⟨253831,209715200,by decide,by decide⟩ : ℚ) (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n245_0_0v (by simp) n245_0_0t1
private theorem n245_0_0j2 : SpanFeatureComponent (atomOwner ⟨245,by decide⟩) 0 (⟨253831,209715200,by decide,by decide⟩ : ℚ) (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n245_0_0v (by simp) n245_0_0t2
private theorem n245_0_0j3 : SpanFeatureComponent (atomOwner ⟨245,by decide⟩) 0 (⟨253831,209715200,by decide,by decide⟩ : ℚ) (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n245_0_0v (by simp) n245_0_0t3
private theorem n245_0_0j5 : SpanFeatureComponent (atomOwner ⟨245,by decide⟩) 0 (⟨253831,209715200,by decide,by decide⟩ : ℚ) (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n245_0_0v (by simp) n245_0_0t5
private theorem n245_0_0j6 : SpanFeatureComponent (atomOwner ⟨245,by decide⟩) 0 (⟨253831,209715200,by decide,by decide⟩ : ℚ) (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n245_0_0v (fun _ => activeSpan0) n245_0_0t6
private theorem n245_0_0j7 : SpanFeatureComponent (atomOwner ⟨245,by decide⟩) 0 (⟨253831,209715200,by decide,by decide⟩ : ℚ) (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n245_0_0v (by simp) n245_0_0t7
private theorem n245_0_0j8 : SpanFeatureComponent (atomOwner ⟨245,by decide⟩) 0 (⟨253831,209715200,by decide,by decide⟩ : ℚ) (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n245_0_0v (by simp) n245_0_0t8
private theorem n245_0_0j9 : SpanFeatureComponent (atomOwner ⟨245,by decide⟩) 0 (⟨253831,209715200,by decide,by decide⟩ : ℚ) (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n245_0_0v (by simp) n245_0_0t9
private theorem n245_0_0j4 : SpanFeatureComponent (atomOwner ⟨245,by decide⟩) 0 (⟨253831,209715200,by decide,by decide⟩ : ℚ) (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue245_valid endpointValue246_valid endpointPass245_4
private theorem n245_0_0j10 : SpanFeatureComponent (atomOwner ⟨245,by decide⟩) 0 (⟨253831,209715200,by decide,by decide⟩ : ℚ) (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue245_valid endpointValue246_valid endpointPass245_10
theorem atomReplay245 : Numerics.SpanFeatureBounds (atomOwner ⟨245,by decide⟩) (atomSpan ⟨245,by decide⟩) (atomLeft ⟨245,by decide⟩) (atomRight ⟨245,by decide⟩) := by
  have hs : atomSpan ⟨245,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨245,by decide⟩ = (⟨253831,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨245,by decide⟩ = (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n245_0_0j0
  · exact n245_0_0j1
  · exact n245_0_0j2
  · exact n245_0_0j3
  · exact n245_0_0j4
  · exact n245_0_0j5
  · exact n245_0_0j6
  · exact n245_0_0j7
  · exact n245_0_0j8
  · exact n245_0_0j9
  · exact n245_0_0j10
private theorem n246_0_0j0 : SpanFeatureComponent (atomOwner ⟨246,by decide⟩) 0 (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) (⟨108593,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n246_0_0v (by simp) n246_0_0t0
private theorem n246_0_0j1 : SpanFeatureComponent (atomOwner ⟨246,by decide⟩) 0 (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) (⟨108593,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n246_0_0v (by simp) n246_0_0t1
private theorem n246_0_0j2 : SpanFeatureComponent (atomOwner ⟨246,by decide⟩) 0 (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) (⟨108593,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n246_0_0v (by simp) n246_0_0t2
private theorem n246_0_0j3 : SpanFeatureComponent (atomOwner ⟨246,by decide⟩) 0 (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) (⟨108593,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n246_0_0v (by simp) n246_0_0t3
private theorem n246_0_0j5 : SpanFeatureComponent (atomOwner ⟨246,by decide⟩) 0 (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) (⟨108593,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n246_0_0v (by simp) n246_0_0t5
private theorem n246_0_0j6 : SpanFeatureComponent (atomOwner ⟨246,by decide⟩) 0 (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) (⟨108593,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n246_0_0v (fun _ => activeSpan0) n246_0_0t6
private theorem n246_0_0j7 : SpanFeatureComponent (atomOwner ⟨246,by decide⟩) 0 (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) (⟨108593,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n246_0_0v (by simp) n246_0_0t7
private theorem n246_0_0j8 : SpanFeatureComponent (atomOwner ⟨246,by decide⟩) 0 (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) (⟨108593,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n246_0_0v (by simp) n246_0_0t8
private theorem n246_0_0j9 : SpanFeatureComponent (atomOwner ⟨246,by decide⟩) 0 (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) (⟨108593,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n246_0_0v (by simp) n246_0_0t9
private theorem n246_0_0j4 : SpanFeatureComponent (atomOwner ⟨246,by decide⟩) 0 (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) (⟨108593,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue246_valid endpointValue247_valid endpointPass246_4
private theorem n246_0_0j10 : SpanFeatureComponent (atomOwner ⟨246,by decide⟩) 0 (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) (⟨108593,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue246_valid endpointValue247_valid endpointPass246_10
theorem atomReplay246 : Numerics.SpanFeatureBounds (atomOwner ⟨246,by decide⟩) (atomSpan ⟨246,by decide⟩) (atomLeft ⟨246,by decide⟩) (atomRight ⟨246,by decide⟩) := by
  have hs : atomSpan ⟨246,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨246,by decide⟩ = (⟨11042629,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨246,by decide⟩ = (⟨108593,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n246_0_0j0
  · exact n246_0_0j1
  · exact n246_0_0j2
  · exact n246_0_0j3
  · exact n246_0_0j4
  · exact n246_0_0j5
  · exact n246_0_0j6
  · exact n246_0_0j7
  · exact n246_0_0j8
  · exact n246_0_0j9
  · exact n246_0_0j10
private theorem n247_0_0j0 : SpanFeatureComponent (atomOwner ⟨247,by decide⟩) 0 (⟨108593,88473600,by decide,by decide⟩ : ℚ) (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n247_0_0v (by simp) n247_0_0t0
private theorem n247_0_0j1 : SpanFeatureComponent (atomOwner ⟨247,by decide⟩) 0 (⟨108593,88473600,by decide,by decide⟩ : ℚ) (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n247_0_0v (by simp) n247_0_0t1
private theorem n247_0_0j2 : SpanFeatureComponent (atomOwner ⟨247,by decide⟩) 0 (⟨108593,88473600,by decide,by decide⟩ : ℚ) (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n247_0_0v (by simp) n247_0_0t2
private theorem n247_0_0j3 : SpanFeatureComponent (atomOwner ⟨247,by decide⟩) 0 (⟨108593,88473600,by decide,by decide⟩ : ℚ) (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n247_0_0v (by simp) n247_0_0t3
private theorem n247_0_0j5 : SpanFeatureComponent (atomOwner ⟨247,by decide⟩) 0 (⟨108593,88473600,by decide,by decide⟩ : ℚ) (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n247_0_0v (by simp) n247_0_0t5
private theorem n247_0_0j6 : SpanFeatureComponent (atomOwner ⟨247,by decide⟩) 0 (⟨108593,88473600,by decide,by decide⟩ : ℚ) (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n247_0_0v (fun _ => activeSpan0) n247_0_0t6
private theorem n247_0_0j7 : SpanFeatureComponent (atomOwner ⟨247,by decide⟩) 0 (⟨108593,88473600,by decide,by decide⟩ : ℚ) (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n247_0_0v (by simp) n247_0_0t7
private theorem n247_0_0j8 : SpanFeatureComponent (atomOwner ⟨247,by decide⟩) 0 (⟨108593,88473600,by decide,by decide⟩ : ℚ) (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n247_0_0v (by simp) n247_0_0t8
private theorem n247_0_0j9 : SpanFeatureComponent (atomOwner ⟨247,by decide⟩) 0 (⟨108593,88473600,by decide,by decide⟩ : ℚ) (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n247_0_0v (by simp) n247_0_0t9
private theorem n247_0_0j4 : SpanFeatureComponent (atomOwner ⟨247,by decide⟩) 0 (⟨108593,88473600,by decide,by decide⟩ : ℚ) (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue247_valid endpointValue248_valid endpointPass247_4
private theorem n247_0_0j10 : SpanFeatureComponent (atomOwner ⟨247,by decide⟩) 0 (⟨108593,88473600,by decide,by decide⟩ : ℚ) (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue247_valid endpointValue248_valid endpointPass247_10
theorem atomReplay247 : Numerics.SpanFeatureBounds (atomOwner ⟨247,by decide⟩) (atomSpan ⟨247,by decide⟩) (atomLeft ⟨247,by decide⟩) (atomRight ⟨247,by decide⟩) := by
  have hs : atomSpan ⟨247,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨247,by decide⟩ = (⟨108593,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨247,by decide⟩ = (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n247_0_0j0
  · exact n247_0_0j1
  · exact n247_0_0j2
  · exact n247_0_0j3
  · exact n247_0_0j4
  · exact n247_0_0j5
  · exact n247_0_0j6
  · exact n247_0_0j7
  · exact n247_0_0j8
  · exact n247_0_0j9
  · exact n247_0_0j10
private theorem n248_0_0j0 : SpanFeatureComponent (atomOwner ⟨248,by decide⟩) 0 (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) (⟨281875,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n248_0_0v (by simp) n248_0_0t0
private theorem n248_0_0j1 : SpanFeatureComponent (atomOwner ⟨248,by decide⟩) 0 (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) (⟨281875,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n248_0_0v (by simp) n248_0_0t1
private theorem n248_0_0j2 : SpanFeatureComponent (atomOwner ⟨248,by decide⟩) 0 (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) (⟨281875,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n248_0_0v (by simp) n248_0_0t2
private theorem n248_0_0j3 : SpanFeatureComponent (atomOwner ⟨248,by decide⟩) 0 (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) (⟨281875,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n248_0_0v (by simp) n248_0_0t3
private theorem n248_0_0j5 : SpanFeatureComponent (atomOwner ⟨248,by decide⟩) 0 (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) (⟨281875,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n248_0_0v (by simp) n248_0_0t5
private theorem n248_0_0j6 : SpanFeatureComponent (atomOwner ⟨248,by decide⟩) 0 (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) (⟨281875,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n248_0_0v (fun _ => activeSpan0) n248_0_0t6
private theorem n248_0_0j7 : SpanFeatureComponent (atomOwner ⟨248,by decide⟩) 0 (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) (⟨281875,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n248_0_0v (by simp) n248_0_0t7
private theorem n248_0_0j8 : SpanFeatureComponent (atomOwner ⟨248,by decide⟩) 0 (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) (⟨281875,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n248_0_0v (by simp) n248_0_0t8
private theorem n248_0_0j9 : SpanFeatureComponent (atomOwner ⟨248,by decide⟩) 0 (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) (⟨281875,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n248_0_0v (by simp) n248_0_0t9
private theorem n248_0_0j4 : SpanFeatureComponent (atomOwner ⟨248,by decide⟩) 0 (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) (⟨281875,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue248_valid endpointValue249_valid endpointPass248_4
private theorem n248_0_0j10 : SpanFeatureComponent (atomOwner ⟨248,by decide⟩) 0 (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) (⟨281875,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue248_valid endpointValue249_valid endpointPass248_10
theorem atomReplay248 : Numerics.SpanFeatureBounds (atomOwner ⟨248,by decide⟩) (atomSpan ⟨248,by decide⟩) (atomLeft ⟨248,by decide⟩) (atomRight ⟨248,by decide⟩) := by
  have hs : atomSpan ⟨248,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨248,by decide⟩ = (⟨2073589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨248,by decide⟩ = (⟨281875,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n248_0_0j0
  · exact n248_0_0j1
  · exact n248_0_0j2
  · exact n248_0_0j3
  · exact n248_0_0j4
  · exact n248_0_0j5
  · exact n248_0_0j6
  · exact n248_0_0j7
  · exact n248_0_0j8
  · exact n248_0_0j9
  · exact n248_0_0j10
private theorem n249_0_0j0 : SpanFeatureComponent (atomOwner ⟨249,by decide⟩) 0 (⟨281875,226492416,by decide,by decide⟩ : ℚ) (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n249_0_0v (by simp) n249_0_0t0
private theorem n249_0_0j1 : SpanFeatureComponent (atomOwner ⟨249,by decide⟩) 0 (⟨281875,226492416,by decide,by decide⟩ : ℚ) (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n249_0_0v (by simp) n249_0_0t1
private theorem n249_0_0j2 : SpanFeatureComponent (atomOwner ⟨249,by decide⟩) 0 (⟨281875,226492416,by decide,by decide⟩ : ℚ) (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n249_0_0v (by simp) n249_0_0t2
private theorem n249_0_0j3 : SpanFeatureComponent (atomOwner ⟨249,by decide⟩) 0 (⟨281875,226492416,by decide,by decide⟩ : ℚ) (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n249_0_0v (by simp) n249_0_0t3
private theorem n249_0_0j4 : SpanFeatureComponent (atomOwner ⟨249,by decide⟩) 0 (⟨281875,226492416,by decide,by decide⟩ : ℚ) (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n249_0_0v (by simp) n249_0_0t4
private theorem n249_0_0j5 : SpanFeatureComponent (atomOwner ⟨249,by decide⟩) 0 (⟨281875,226492416,by decide,by decide⟩ : ℚ) (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n249_0_0v (by simp) n249_0_0t5
private theorem n249_0_0j6 : SpanFeatureComponent (atomOwner ⟨249,by decide⟩) 0 (⟨281875,226492416,by decide,by decide⟩ : ℚ) (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n249_0_0v (fun _ => activeSpan0) n249_0_0t6
private theorem n249_0_0j7 : SpanFeatureComponent (atomOwner ⟨249,by decide⟩) 0 (⟨281875,226492416,by decide,by decide⟩ : ℚ) (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n249_0_0v (by simp) n249_0_0t7
private theorem n249_0_0j8 : SpanFeatureComponent (atomOwner ⟨249,by decide⟩) 0 (⟨281875,226492416,by decide,by decide⟩ : ℚ) (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n249_0_0v (by simp) n249_0_0t8
private theorem n249_0_0j9 : SpanFeatureComponent (atomOwner ⟨249,by decide⟩) 0 (⟨281875,226492416,by decide,by decide⟩ : ℚ) (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n249_0_0v (by simp) n249_0_0t9
private theorem n249_0_0j10 : SpanFeatureComponent (atomOwner ⟨249,by decide⟩) 0 (⟨281875,226492416,by decide,by decide⟩ : ℚ) (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n249_0_0v (by simp) n249_0_0t10
theorem atomReplay249 : Numerics.SpanFeatureBounds (atomOwner ⟨249,by decide⟩) (atomSpan ⟨249,by decide⟩) (atomLeft ⟨249,by decide⟩) (atomRight ⟨249,by decide⟩) := by
  have hs : atomSpan ⟨249,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨249,by decide⟩ = (⟨281875,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨249,by decide⟩ = (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n249_0_0j0
  · exact n249_0_0j1
  · exact n249_0_0j2
  · exact n249_0_0j3
  · exact n249_0_0j4
  · exact n249_0_0j5
  · exact n249_0_0j6
  · exact n249_0_0j7
  · exact n249_0_0j8
  · exact n249_0_0j9
  · exact n249_0_0j10
private theorem n250_0_0j0 : SpanFeatureComponent (atomOwner ⟨250,by decide⟩) 0 (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) (⟨1323,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n250_0_0v (by simp) n250_0_0t0
private theorem n250_0_0j1 : SpanFeatureComponent (atomOwner ⟨250,by decide⟩) 0 (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) (⟨1323,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n250_0_0v (by simp) n250_0_0t1
private theorem n250_0_0j2 : SpanFeatureComponent (atomOwner ⟨250,by decide⟩) 0 (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) (⟨1323,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n250_0_0v (by simp) n250_0_0t2
private theorem n250_0_0j3 : SpanFeatureComponent (atomOwner ⟨250,by decide⟩) 0 (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) (⟨1323,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n250_0_0v (by simp) n250_0_0t3
private theorem n250_0_0j5 : SpanFeatureComponent (atomOwner ⟨250,by decide⟩) 0 (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) (⟨1323,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n250_0_0v (by simp) n250_0_0t5
private theorem n250_0_0j6 : SpanFeatureComponent (atomOwner ⟨250,by decide⟩) 0 (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) (⟨1323,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n250_0_0v (fun _ => activeSpan0) n250_0_0t6
private theorem n250_0_0j7 : SpanFeatureComponent (atomOwner ⟨250,by decide⟩) 0 (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) (⟨1323,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n250_0_0v (by simp) n250_0_0t7
private theorem n250_0_0j8 : SpanFeatureComponent (atomOwner ⟨250,by decide⟩) 0 (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) (⟨1323,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n250_0_0v (by simp) n250_0_0t8
private theorem n250_0_0j9 : SpanFeatureComponent (atomOwner ⟨250,by decide⟩) 0 (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) (⟨1323,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n250_0_0v (by simp) n250_0_0t9
private theorem n250_0_0j4 : SpanFeatureComponent (atomOwner ⟨250,by decide⟩) 0 (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) (⟨1323,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue250_valid endpointValue251_valid endpointPass250_4
private theorem n250_0_0j10 : SpanFeatureComponent (atomOwner ⟨250,by decide⟩) 0 (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) (⟨1323,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue250_valid endpointValue251_valid endpointPass250_10
theorem atomReplay250 : Numerics.SpanFeatureBounds (atomOwner ⟨250,by decide⟩) (atomSpan ⟨250,by decide⟩) (atomLeft ⟨250,by decide⟩) (atomRight ⟨250,by decide⟩) := by
  have hs : atomSpan ⟨250,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨250,by decide⟩ = (⟨56763901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨250,by decide⟩ = (⟨1323,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n250_0_0j0
  · exact n250_0_0j1
  · exact n250_0_0j2
  · exact n250_0_0j3
  · exact n250_0_0j4
  · exact n250_0_0j5
  · exact n250_0_0j6
  · exact n250_0_0j7
  · exact n250_0_0j8
  · exact n250_0_0j9
  · exact n250_0_0j10
private theorem n251_0_0j0 : SpanFeatureComponent (atomOwner ⟨251,by decide⟩) 0 (⟨1323,1048576,by decide,by decide⟩ : ℚ) (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n251_0_0v (by simp) n251_0_0t0
private theorem n251_0_0j1 : SpanFeatureComponent (atomOwner ⟨251,by decide⟩) 0 (⟨1323,1048576,by decide,by decide⟩ : ℚ) (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n251_0_0v (by simp) n251_0_0t1
private theorem n251_0_0j2 : SpanFeatureComponent (atomOwner ⟨251,by decide⟩) 0 (⟨1323,1048576,by decide,by decide⟩ : ℚ) (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n251_0_0v (by simp) n251_0_0t2
private theorem n251_0_0j3 : SpanFeatureComponent (atomOwner ⟨251,by decide⟩) 0 (⟨1323,1048576,by decide,by decide⟩ : ℚ) (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n251_0_0v (by simp) n251_0_0t3
private theorem n251_0_0j5 : SpanFeatureComponent (atomOwner ⟨251,by decide⟩) 0 (⟨1323,1048576,by decide,by decide⟩ : ℚ) (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n251_0_0v (by simp) n251_0_0t5
private theorem n251_0_0j6 : SpanFeatureComponent (atomOwner ⟨251,by decide⟩) 0 (⟨1323,1048576,by decide,by decide⟩ : ℚ) (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n251_0_0v (fun _ => activeSpan0) n251_0_0t6
private theorem n251_0_0j7 : SpanFeatureComponent (atomOwner ⟨251,by decide⟩) 0 (⟨1323,1048576,by decide,by decide⟩ : ℚ) (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n251_0_0v (by simp) n251_0_0t7
private theorem n251_0_0j8 : SpanFeatureComponent (atomOwner ⟨251,by decide⟩) 0 (⟨1323,1048576,by decide,by decide⟩ : ℚ) (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n251_0_0v (by simp) n251_0_0t8
private theorem n251_0_0j9 : SpanFeatureComponent (atomOwner ⟨251,by decide⟩) 0 (⟨1323,1048576,by decide,by decide⟩ : ℚ) (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n251_0_0v (by simp) n251_0_0t9
private theorem n251_0_0j4 : SpanFeatureComponent (atomOwner ⟨251,by decide⟩) 0 (⟨1323,1048576,by decide,by decide⟩ : ℚ) (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue251_valid endpointValue252_valid endpointPass251_4
private theorem n251_0_0j10 : SpanFeatureComponent (atomOwner ⟨251,by decide⟩) 0 (⟨1323,1048576,by decide,by decide⟩ : ℚ) (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue251_valid endpointValue252_valid endpointPass251_10
theorem atomReplay251 : Numerics.SpanFeatureBounds (atomOwner ⟨251,by decide⟩) (atomSpan ⟨251,by decide⟩) (atomLeft ⟨251,by decide⟩) (atomRight ⟨251,by decide⟩) := by
  have hs : atomSpan ⟨251,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨251,by decide⟩ = (⟨1323,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨251,by decide⟩ = (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n251_0_0j0
  · exact n251_0_0j1
  · exact n251_0_0j2
  · exact n251_0_0j3
  · exact n251_0_0j4
  · exact n251_0_0j5
  · exact n251_0_0j6
  · exact n251_0_0j7
  · exact n251_0_0j8
  · exact n251_0_0j9
  · exact n251_0_0j10
private theorem n252_0_0j0 : SpanFeatureComponent (atomOwner ⟨252,by decide⟩) 0 (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n252_0_0v (by simp) n252_0_0t0
private theorem n252_0_0j1 : SpanFeatureComponent (atomOwner ⟨252,by decide⟩) 0 (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n252_0_0v (by simp) n252_0_0t1
private theorem n252_0_0j2 : SpanFeatureComponent (atomOwner ⟨252,by decide⟩) 0 (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n252_0_0v (by simp) n252_0_0t2
private theorem n252_0_0j3 : SpanFeatureComponent (atomOwner ⟨252,by decide⟩) 0 (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n252_0_0v (by simp) n252_0_0t3
private theorem n252_0_0j5 : SpanFeatureComponent (atomOwner ⟨252,by decide⟩) 0 (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n252_0_0v (by simp) n252_0_0t5
private theorem n252_0_0j6 : SpanFeatureComponent (atomOwner ⟨252,by decide⟩) 0 (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n252_0_0v (fun _ => activeSpan0) n252_0_0t6
private theorem n252_0_0j7 : SpanFeatureComponent (atomOwner ⟨252,by decide⟩) 0 (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n252_0_0v (by simp) n252_0_0t7
private theorem n252_0_0j8 : SpanFeatureComponent (atomOwner ⟨252,by decide⟩) 0 (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n252_0_0v (by simp) n252_0_0t8
private theorem n252_0_0j9 : SpanFeatureComponent (atomOwner ⟨252,by decide⟩) 0 (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n252_0_0v (by simp) n252_0_0t9
private theorem n252_0_0j4 : SpanFeatureComponent (atomOwner ⟨252,by decide⟩) 0 (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue252_valid endpointValue253_valid endpointPass252_4
private theorem n252_0_0j10 : SpanFeatureComponent (atomOwner ⟨252,by decide⟩) 0 (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue252_valid endpointValue253_valid endpointPass252_10
theorem atomReplay252 : Numerics.SpanFeatureBounds (atomOwner ⟨252,by decide⟩) (atomSpan ⟨252,by decide⟩) (atomLeft ⟨252,by decide⟩) (atomRight ⟨252,by decide⟩) := by
  have hs : atomSpan ⟨252,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨252,by decide⟩ = (⟨57544091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨252,by decide⟩ = (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n252_0_0j0
  · exact n252_0_0j1
  · exact n252_0_0j2
  · exact n252_0_0j3
  · exact n252_0_0j4
  · exact n252_0_0j5
  · exact n252_0_0j6
  · exact n252_0_0j7
  · exact n252_0_0j8
  · exact n252_0_0j9
  · exact n252_0_0j10
private theorem n253_0_0j0 : SpanFeatureComponent (atomOwner ⟨253,by decide⟩) 0 (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) (⟨86411,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n253_0_0v (by simp) n253_0_0t0
private theorem n253_0_0j1 : SpanFeatureComponent (atomOwner ⟨253,by decide⟩) 0 (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) (⟨86411,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n253_0_0v (by simp) n253_0_0t1
private theorem n253_0_0j2 : SpanFeatureComponent (atomOwner ⟨253,by decide⟩) 0 (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) (⟨86411,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n253_0_0v (by simp) n253_0_0t2
private theorem n253_0_0j3 : SpanFeatureComponent (atomOwner ⟨253,by decide⟩) 0 (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) (⟨86411,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n253_0_0v (by simp) n253_0_0t3
private theorem n253_0_0j5 : SpanFeatureComponent (atomOwner ⟨253,by decide⟩) 0 (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) (⟨86411,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n253_0_0v (by simp) n253_0_0t5
private theorem n253_0_0j6 : SpanFeatureComponent (atomOwner ⟨253,by decide⟩) 0 (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) (⟨86411,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n253_0_0v (fun _ => activeSpan0) n253_0_0t6
private theorem n253_0_0j7 : SpanFeatureComponent (atomOwner ⟨253,by decide⟩) 0 (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) (⟨86411,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n253_0_0v (by simp) n253_0_0t7
private theorem n253_0_0j8 : SpanFeatureComponent (atomOwner ⟨253,by decide⟩) 0 (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) (⟨86411,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n253_0_0v (by simp) n253_0_0t8
private theorem n253_0_0j9 : SpanFeatureComponent (atomOwner ⟨253,by decide⟩) 0 (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) (⟨86411,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n253_0_0v (by simp) n253_0_0t9
private theorem n253_0_0j4 : SpanFeatureComponent (atomOwner ⟨253,by decide⟩) 0 (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) (⟨86411,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue253_valid endpointValue254_valid endpointPass253_4
private theorem n253_0_0j10 : SpanFeatureComponent (atomOwner ⟨253,by decide⟩) 0 (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) (⟨86411,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue253_valid endpointValue254_valid endpointPass253_10
theorem atomReplay253 : Numerics.SpanFeatureBounds (atomOwner ⟨253,by decide⟩) (atomSpan ⟨253,by decide⟩) (atomLeft ⟨253,by decide⟩) (atomRight ⟨253,by decide⟩) := by
  have hs : atomSpan ⟨253,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨253,by decide⟩ = (⟨7241921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨253,by decide⟩ = (⟨86411,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n253_0_0j0
  · exact n253_0_0j1
  · exact n253_0_0j2
  · exact n253_0_0j3
  · exact n253_0_0j4
  · exact n253_0_0j5
  · exact n253_0_0j6
  · exact n253_0_0j7
  · exact n253_0_0j8
  · exact n253_0_0j9
  · exact n253_0_0j10
private theorem n254_0_0j0 : SpanFeatureComponent (atomOwner ⟨254,by decide⟩) 0 (⟨86411,67108864,by decide,by decide⟩ : ℚ) (⟨7,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n254_0_0v (by simp) n254_0_0t0
private theorem n254_0_0j1 : SpanFeatureComponent (atomOwner ⟨254,by decide⟩) 0 (⟨86411,67108864,by decide,by decide⟩ : ℚ) (⟨7,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n254_0_0v (by simp) n254_0_0t1
private theorem n254_0_0j2 : SpanFeatureComponent (atomOwner ⟨254,by decide⟩) 0 (⟨86411,67108864,by decide,by decide⟩ : ℚ) (⟨7,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n254_0_0v (by simp) n254_0_0t2
private theorem n254_0_0j3 : SpanFeatureComponent (atomOwner ⟨254,by decide⟩) 0 (⟨86411,67108864,by decide,by decide⟩ : ℚ) (⟨7,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n254_0_0v (by simp) n254_0_0t3
private theorem n254_0_0j5 : SpanFeatureComponent (atomOwner ⟨254,by decide⟩) 0 (⟨86411,67108864,by decide,by decide⟩ : ℚ) (⟨7,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n254_0_0v (by simp) n254_0_0t5
private theorem n254_0_0j6 : SpanFeatureComponent (atomOwner ⟨254,by decide⟩) 0 (⟨86411,67108864,by decide,by decide⟩ : ℚ) (⟨7,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n254_0_0v (fun _ => activeSpan0) n254_0_0t6
private theorem n254_0_0j7 : SpanFeatureComponent (atomOwner ⟨254,by decide⟩) 0 (⟨86411,67108864,by decide,by decide⟩ : ℚ) (⟨7,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n254_0_0v (by simp) n254_0_0t7
private theorem n254_0_0j8 : SpanFeatureComponent (atomOwner ⟨254,by decide⟩) 0 (⟨86411,67108864,by decide,by decide⟩ : ℚ) (⟨7,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n254_0_0v (by simp) n254_0_0t8
private theorem n254_0_0j9 : SpanFeatureComponent (atomOwner ⟨254,by decide⟩) 0 (⟨86411,67108864,by decide,by decide⟩ : ℚ) (⟨7,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n254_0_0v (by simp) n254_0_0t9
private theorem n254_0_0j4 : SpanFeatureComponent (atomOwner ⟨254,by decide⟩) 0 (⟨86411,67108864,by decide,by decide⟩ : ℚ) (⟨7,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue254_valid endpointValue255_valid endpointPass254_4
private theorem n254_0_0j10 : SpanFeatureComponent (atomOwner ⟨254,by decide⟩) 0 (⟨86411,67108864,by decide,by decide⟩ : ℚ) (⟨7,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue254_valid endpointValue255_valid endpointPass254_10
theorem atomReplay254 : Numerics.SpanFeatureBounds (atomOwner ⟨254,by decide⟩) (atomSpan ⟨254,by decide⟩) (atomLeft ⟨254,by decide⟩) (atomRight ⟨254,by decide⟩) := by
  have hs : atomSpan ⟨254,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨254,by decide⟩ = (⟨86411,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨254,by decide⟩ = (⟨7,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n254_0_0j0
  · exact n254_0_0j1
  · exact n254_0_0j2
  · exact n254_0_0j3
  · exact n254_0_0j4
  · exact n254_0_0j5
  · exact n254_0_0j6
  · exact n254_0_0j7
  · exact n254_0_0j8
  · exact n254_0_0j9
  · exact n254_0_0j10
private theorem n255_0_0j0 : SpanFeatureComponent (atomOwner ⟨255,by decide⟩) 0 (⟨7,5400,by decide,by decide⟩ : ℚ) (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n255_0_0v (by simp) n255_0_0t0
private theorem n255_0_0j1 : SpanFeatureComponent (atomOwner ⟨255,by decide⟩) 0 (⟨7,5400,by decide,by decide⟩ : ℚ) (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n255_0_0v (by simp) n255_0_0t1
private theorem n255_0_0j2 : SpanFeatureComponent (atomOwner ⟨255,by decide⟩) 0 (⟨7,5400,by decide,by decide⟩ : ℚ) (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n255_0_0v (by simp) n255_0_0t2
private theorem n255_0_0j3 : SpanFeatureComponent (atomOwner ⟨255,by decide⟩) 0 (⟨7,5400,by decide,by decide⟩ : ℚ) (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n255_0_0v (by simp) n255_0_0t3
private theorem n255_0_0j5 : SpanFeatureComponent (atomOwner ⟨255,by decide⟩) 0 (⟨7,5400,by decide,by decide⟩ : ℚ) (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n255_0_0v (by simp) n255_0_0t5
private theorem n255_0_0j6 : SpanFeatureComponent (atomOwner ⟨255,by decide⟩) 0 (⟨7,5400,by decide,by decide⟩ : ℚ) (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n255_0_0v (fun _ => activeSpan0) n255_0_0t6
private theorem n255_0_0j7 : SpanFeatureComponent (atomOwner ⟨255,by decide⟩) 0 (⟨7,5400,by decide,by decide⟩ : ℚ) (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n255_0_0v (by simp) n255_0_0t7
private theorem n255_0_0j8 : SpanFeatureComponent (atomOwner ⟨255,by decide⟩) 0 (⟨7,5400,by decide,by decide⟩ : ℚ) (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n255_0_0v (by simp) n255_0_0t8
private theorem n255_0_0j9 : SpanFeatureComponent (atomOwner ⟨255,by decide⟩) 0 (⟨7,5400,by decide,by decide⟩ : ℚ) (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n255_0_0v (by simp) n255_0_0t9
private theorem n255_0_0j4 : SpanFeatureComponent (atomOwner ⟨255,by decide⟩) 0 (⟨7,5400,by decide,by decide⟩ : ℚ) (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue255_valid endpointValue256_valid endpointPass255_4
private theorem n255_0_0j10 : SpanFeatureComponent (atomOwner ⟨255,by decide⟩) 0 (⟨7,5400,by decide,by decide⟩ : ℚ) (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue255_valid endpointValue256_valid endpointPass255_10
theorem atomReplay255 : Numerics.SpanFeatureBounds (atomOwner ⟨255,by decide⟩) (atomSpan ⟨255,by decide⟩) (atomLeft ⟨255,by decide⟩) (atomRight ⟨255,by decide⟩) := by
  have hs : atomSpan ⟨255,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨255,by decide⟩ = (⟨7,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨255,by decide⟩ = (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n255_0_0j0
  · exact n255_0_0j1
  · exact n255_0_0j2
  · exact n255_0_0j3
  · exact n255_0_0j4
  · exact n255_0_0j5
  · exact n255_0_0j6
  · exact n255_0_0j7
  · exact n255_0_0j8
  · exact n255_0_0j9
  · exact n255_0_0j10

theorem replayPart7 : CoversIndices AtomReplayed 224 256 := by
  refine coversIndices_of_fin (P := AtomReplayed) 224 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay224
  · intro h
    exact atomReplay225
  · intro h
    exact atomReplay226
  · intro h
    exact atomReplay227
  · intro h
    exact atomReplay228
  · intro h
    exact atomReplay229
  · intro h
    exact atomReplay230
  · intro h
    exact atomReplay231
  · intro h
    exact atomReplay232
  · intro h
    exact atomReplay233
  · intro h
    exact atomReplay234
  · intro h
    exact atomReplay235
  · intro h
    exact atomReplay236
  · intro h
    exact atomReplay237
  · intro h
    exact atomReplay238
  · intro h
    exact atomReplay239
  · intro h
    exact atomReplay240
  · intro h
    exact atomReplay241
  · intro h
    exact atomReplay242
  · intro h
    exact atomReplay243
  · intro h
    exact atomReplay244
  · intro h
    exact atomReplay245
  · intro h
    exact atomReplay246
  · intro h
    exact atomReplay247
  · intro h
    exact atomReplay248
  · intro h
    exact atomReplay249
  · intro h
    exact atomReplay250
  · intro h
    exact atomReplay251
  · intro h
    exact atomReplay252
  · intro h
    exact atomReplay253
  · intro h
    exact atomReplay254
  · intro h
    exact atomReplay255
end Frankl.CertificateFeature
