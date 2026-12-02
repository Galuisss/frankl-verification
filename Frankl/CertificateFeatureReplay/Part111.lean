import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part111
import Frankl.CertificateFeatureReplay.Part109
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3552_0_0j0 : SpanFeatureComponent (atomOwner ⟨3552,by decide⟩) 125 (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) (⟨132000291,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3552_0_0v (by simp) n3552_0_0t0
private theorem n3552_0_0j1 : SpanFeatureComponent (atomOwner ⟨3552,by decide⟩) 125 (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) (⟨132000291,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3552_0_0v (by simp) n3552_0_0t1
private theorem n3552_0_0j2 : SpanFeatureComponent (atomOwner ⟨3552,by decide⟩) 125 (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) (⟨132000291,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3552_0_0v (by simp) n3552_0_0t2
private theorem n3552_0_0j3 : SpanFeatureComponent (atomOwner ⟨3552,by decide⟩) 125 (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) (⟨132000291,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3552_0_0v (by simp) n3552_0_0t3
private theorem n3552_0_0j5 : SpanFeatureComponent (atomOwner ⟨3552,by decide⟩) 125 (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) (⟨132000291,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3552_0_0v (by simp) n3552_0_0t5
private theorem n3552_0_0j6 : SpanFeatureComponent (atomOwner ⟨3552,by decide⟩) 125 (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) (⟨132000291,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3552_0_0v (fun _ => activeSpan125) n3552_0_0t6
private theorem n3552_0_0j7 : SpanFeatureComponent (atomOwner ⟨3552,by decide⟩) 125 (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) (⟨132000291,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3552_0_0v (by simp) n3552_0_0t7
private theorem n3552_0_0j8 : SpanFeatureComponent (atomOwner ⟨3552,by decide⟩) 125 (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) (⟨132000291,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3552_0_0v (by simp) n3552_0_0t8
private theorem n3552_0_0j9 : SpanFeatureComponent (atomOwner ⟨3552,by decide⟩) 125 (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) (⟨132000291,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3552_0_0v (by simp) n3552_0_0t9
private theorem n3552_0_0j4 : SpanFeatureComponent (atomOwner ⟨3552,by decide⟩) 125 (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) (⟨132000291,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3552_valid endpointValue3553_valid endpointPass3552_4
private theorem n3552_0_0j10 : SpanFeatureComponent (atomOwner ⟨3552,by decide⟩) 125 (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) (⟨132000291,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3552_valid endpointValue3553_valid endpointPass3552_10
theorem atomReplay3552 : Numerics.SpanFeatureBounds (atomOwner ⟨3552,by decide⟩) (atomSpan ⟨3552,by decide⟩) (atomLeft ⟨3552,by decide⟩) (atomRight ⟨3552,by decide⟩) := by
  have hs : atomSpan ⟨3552,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3552,by decide⟩ = (⟨1140470707,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3552,by decide⟩ = (⟨132000291,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3552_0_0j0
  · exact n3552_0_0j1
  · exact n3552_0_0j2
  · exact n3552_0_0j3
  · exact n3552_0_0j4
  · exact n3552_0_0j5
  · exact n3552_0_0j6
  · exact n3552_0_0j7
  · exact n3552_0_0j8
  · exact n3552_0_0j9
  · exact n3552_0_0j10
private theorem n3553_0_0j0 : SpanFeatureComponent (atomOwner ⟨3553,by decide⟩) 125 (⟨132000291,209715200,by decide,by decide⟩ : ℚ) (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3553_0_0v (by simp) n3553_0_0t0
private theorem n3553_0_0j1 : SpanFeatureComponent (atomOwner ⟨3553,by decide⟩) 125 (⟨132000291,209715200,by decide,by decide⟩ : ℚ) (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3553_0_0v (by simp) n3553_0_0t1
private theorem n3553_0_0j2 : SpanFeatureComponent (atomOwner ⟨3553,by decide⟩) 125 (⟨132000291,209715200,by decide,by decide⟩ : ℚ) (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3553_0_0v (by simp) n3553_0_0t2
private theorem n3553_0_0j3 : SpanFeatureComponent (atomOwner ⟨3553,by decide⟩) 125 (⟨132000291,209715200,by decide,by decide⟩ : ℚ) (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3553_0_0v (by simp) n3553_0_0t3
private theorem n3553_0_0j5 : SpanFeatureComponent (atomOwner ⟨3553,by decide⟩) 125 (⟨132000291,209715200,by decide,by decide⟩ : ℚ) (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3553_0_0v (by simp) n3553_0_0t5
private theorem n3553_0_0j6 : SpanFeatureComponent (atomOwner ⟨3553,by decide⟩) 125 (⟨132000291,209715200,by decide,by decide⟩ : ℚ) (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3553_0_0v (fun _ => activeSpan125) n3553_0_0t6
private theorem n3553_0_0j7 : SpanFeatureComponent (atomOwner ⟨3553,by decide⟩) 125 (⟨132000291,209715200,by decide,by decide⟩ : ℚ) (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3553_0_0v (by simp) n3553_0_0t7
private theorem n3553_0_0j8 : SpanFeatureComponent (atomOwner ⟨3553,by decide⟩) 125 (⟨132000291,209715200,by decide,by decide⟩ : ℚ) (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3553_0_0v (by simp) n3553_0_0t8
private theorem n3553_0_0j9 : SpanFeatureComponent (atomOwner ⟨3553,by decide⟩) 125 (⟨132000291,209715200,by decide,by decide⟩ : ℚ) (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3553_0_0v (by simp) n3553_0_0t9
private theorem n3553_0_0j4 : SpanFeatureComponent (atomOwner ⟨3553,by decide⟩) 125 (⟨132000291,209715200,by decide,by decide⟩ : ℚ) (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3553_valid endpointValue3554_valid endpointPass3553_4
private theorem n3553_0_0j10 : SpanFeatureComponent (atomOwner ⟨3553,by decide⟩) 125 (⟨132000291,209715200,by decide,by decide⟩ : ℚ) (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3553_valid endpointValue3554_valid endpointPass3553_10
theorem atomReplay3553 : Numerics.SpanFeatureBounds (atomOwner ⟨3553,by decide⟩) (atomSpan ⟨3553,by decide⟩) (atomLeft ⟨3553,by decide⟩) (atomRight ⟨3553,by decide⟩) := by
  have hs : atomSpan ⟨3553,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3553,by decide⟩ = (⟨132000291,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3553,by decide⟩ = (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3553_0_0j0
  · exact n3553_0_0j1
  · exact n3553_0_0j2
  · exact n3553_0_0j3
  · exact n3553_0_0j4
  · exact n3553_0_0j5
  · exact n3553_0_0j6
  · exact n3553_0_0j7
  · exact n3553_0_0j8
  · exact n3553_0_0j9
  · exact n3553_0_0j10
private theorem n3554_0_0j0 : SpanFeatureComponent (atomOwner ⟨3554,by decide⟩) 125 (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) (⟨870137,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3554_0_0v (by simp) n3554_0_0t0
private theorem n3554_0_0j1 : SpanFeatureComponent (atomOwner ⟨3554,by decide⟩) 125 (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) (⟨870137,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3554_0_0v (by simp) n3554_0_0t1
private theorem n3554_0_0j2 : SpanFeatureComponent (atomOwner ⟨3554,by decide⟩) 125 (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) (⟨870137,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3554_0_0v (by simp) n3554_0_0t2
private theorem n3554_0_0j3 : SpanFeatureComponent (atomOwner ⟨3554,by decide⟩) 125 (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) (⟨870137,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3554_0_0v (by simp) n3554_0_0t3
private theorem n3554_0_0j5 : SpanFeatureComponent (atomOwner ⟨3554,by decide⟩) 125 (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) (⟨870137,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3554_0_0v (by simp) n3554_0_0t5
private theorem n3554_0_0j6 : SpanFeatureComponent (atomOwner ⟨3554,by decide⟩) 125 (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) (⟨870137,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3554_0_0v (fun _ => activeSpan125) n3554_0_0t6
private theorem n3554_0_0j7 : SpanFeatureComponent (atomOwner ⟨3554,by decide⟩) 125 (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) (⟨870137,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3554_0_0v (by simp) n3554_0_0t7
private theorem n3554_0_0j8 : SpanFeatureComponent (atomOwner ⟨3554,by decide⟩) 125 (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) (⟨870137,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3554_0_0v (by simp) n3554_0_0t8
private theorem n3554_0_0j9 : SpanFeatureComponent (atomOwner ⟨3554,by decide⟩) 125 (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) (⟨870137,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3554_0_0v (by simp) n3554_0_0t9
private theorem n3554_0_0j4 : SpanFeatureComponent (atomOwner ⟨3554,by decide⟩) 125 (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) (⟨870137,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3554_valid endpointValue3555_valid endpointPass3554_4
private theorem n3554_0_0j10 : SpanFeatureComponent (atomOwner ⟨3554,by decide⟩) 125 (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) (⟨870137,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3554_valid endpointValue3555_valid endpointPass3554_10
theorem atomReplay3554 : Numerics.SpanFeatureBounds (atomOwner ⟨3554,by decide⟩) (atomSpan ⟨3554,by decide⟩) (atomLeft ⟨3554,by decide⟩) (atomRight ⟨3554,by decide⟩) := by
  have hs : atomSpan ⟨3554,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3554,by decide⟩ = (⟨5702471341,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3554,by decide⟩ = (⟨870137,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3554_0_0j0
  · exact n3554_0_0j1
  · exact n3554_0_0j2
  · exact n3554_0_0j3
  · exact n3554_0_0j4
  · exact n3554_0_0j5
  · exact n3554_0_0j6
  · exact n3554_0_0j7
  · exact n3554_0_0j8
  · exact n3554_0_0j9
  · exact n3554_0_0j10
private theorem n3555_0_0j0 : SpanFeatureComponent (atomOwner ⟨3555,by decide⟩) 125 (⟨870137,1382400,by decide,by decide⟩ : ℚ) (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3555_0_0v (by simp) n3555_0_0t0
private theorem n3555_0_0j1 : SpanFeatureComponent (atomOwner ⟨3555,by decide⟩) 125 (⟨870137,1382400,by decide,by decide⟩ : ℚ) (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3555_0_0v (by simp) n3555_0_0t1
private theorem n3555_0_0j2 : SpanFeatureComponent (atomOwner ⟨3555,by decide⟩) 125 (⟨870137,1382400,by decide,by decide⟩ : ℚ) (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3555_0_0v (by simp) n3555_0_0t2
private theorem n3555_0_0j3 : SpanFeatureComponent (atomOwner ⟨3555,by decide⟩) 125 (⟨870137,1382400,by decide,by decide⟩ : ℚ) (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3555_0_0v (by simp) n3555_0_0t3
private theorem n3555_0_0j5 : SpanFeatureComponent (atomOwner ⟨3555,by decide⟩) 125 (⟨870137,1382400,by decide,by decide⟩ : ℚ) (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3555_0_0v (by simp) n3555_0_0t5
private theorem n3555_0_0j6 : SpanFeatureComponent (atomOwner ⟨3555,by decide⟩) 125 (⟨870137,1382400,by decide,by decide⟩ : ℚ) (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3555_0_0v (fun _ => activeSpan125) n3555_0_0t6
private theorem n3555_0_0j7 : SpanFeatureComponent (atomOwner ⟨3555,by decide⟩) 125 (⟨870137,1382400,by decide,by decide⟩ : ℚ) (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3555_0_0v (by simp) n3555_0_0t7
private theorem n3555_0_0j8 : SpanFeatureComponent (atomOwner ⟨3555,by decide⟩) 125 (⟨870137,1382400,by decide,by decide⟩ : ℚ) (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3555_0_0v (by simp) n3555_0_0t8
private theorem n3555_0_0j9 : SpanFeatureComponent (atomOwner ⟨3555,by decide⟩) 125 (⟨870137,1382400,by decide,by decide⟩ : ℚ) (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3555_0_0v (by simp) n3555_0_0t9
private theorem n3555_0_0j4 : SpanFeatureComponent (atomOwner ⟨3555,by decide⟩) 125 (⟨870137,1382400,by decide,by decide⟩ : ℚ) (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3555_valid endpointValue3556_valid endpointPass3555_4
private theorem n3555_0_0j10 : SpanFeatureComponent (atomOwner ⟨3555,by decide⟩) 125 (⟨870137,1382400,by decide,by decide⟩ : ℚ) (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3555_valid endpointValue3556_valid endpointPass3555_10
theorem atomReplay3555 : Numerics.SpanFeatureBounds (atomOwner ⟨3555,by decide⟩) (atomSpan ⟨3555,by decide⟩) (atomLeft ⟨3555,by decide⟩) (atomRight ⟨3555,by decide⟩) := by
  have hs : atomSpan ⟨3555,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3555,by decide⟩ = (⟨870137,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3555,by decide⟩ = (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3555_0_0j0
  · exact n3555_0_0j1
  · exact n3555_0_0j2
  · exact n3555_0_0j3
  · exact n3555_0_0j4
  · exact n3555_0_0j5
  · exact n3555_0_0j6
  · exact n3555_0_0j7
  · exact n3555_0_0j8
  · exact n3555_0_0j9
  · exact n3555_0_0j10
private theorem n3556_0_0j0 : SpanFeatureComponent (atomOwner ⟨3556,by decide⟩) 125 (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) (⟨142566151,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3556_0_0v (by simp) n3556_0_0t0
private theorem n3556_0_0j1 : SpanFeatureComponent (atomOwner ⟨3556,by decide⟩) 125 (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) (⟨142566151,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3556_0_0v (by simp) n3556_0_0t1
private theorem n3556_0_0j2 : SpanFeatureComponent (atomOwner ⟨3556,by decide⟩) 125 (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) (⟨142566151,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3556_0_0v (by simp) n3556_0_0t2
private theorem n3556_0_0j3 : SpanFeatureComponent (atomOwner ⟨3556,by decide⟩) 125 (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) (⟨142566151,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3556_0_0v (by simp) n3556_0_0t3
private theorem n3556_0_0j5 : SpanFeatureComponent (atomOwner ⟨3556,by decide⟩) 125 (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) (⟨142566151,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3556_0_0v (by simp) n3556_0_0t5
private theorem n3556_0_0j6 : SpanFeatureComponent (atomOwner ⟨3556,by decide⟩) 125 (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) (⟨142566151,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3556_0_0v (fun _ => activeSpan125) n3556_0_0t6
private theorem n3556_0_0j7 : SpanFeatureComponent (atomOwner ⟨3556,by decide⟩) 125 (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) (⟨142566151,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3556_0_0v (by simp) n3556_0_0t7
private theorem n3556_0_0j8 : SpanFeatureComponent (atomOwner ⟨3556,by decide⟩) 125 (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) (⟨142566151,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3556_0_0v (by simp) n3556_0_0t8
private theorem n3556_0_0j9 : SpanFeatureComponent (atomOwner ⟨3556,by decide⟩) 125 (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) (⟨142566151,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3556_0_0v (by simp) n3556_0_0t9
private theorem n3556_0_0j4 : SpanFeatureComponent (atomOwner ⟨3556,by decide⟩) 125 (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) (⟨142566151,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3556_valid endpointValue3557_valid endpointPass3556_4
private theorem n3556_0_0j10 : SpanFeatureComponent (atomOwner ⟨3556,by decide⟩) 125 (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) (⟨142566151,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3556_valid endpointValue3557_valid endpointPass3556_10
theorem atomReplay3556 : Numerics.SpanFeatureBounds (atomOwner ⟨3556,by decide⟩) (atomSpan ⟨3556,by decide⟩) (atomLeft ⟨3556,by decide⟩) (atomRight ⟨3556,by decide⟩) := by
  have hs : atomSpan ⟨3556,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3556,by decide⟩ = (⟨1056034829,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3556,by decide⟩ = (⟨142566151,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3556_0_0j0
  · exact n3556_0_0j1
  · exact n3556_0_0j2
  · exact n3556_0_0j3
  · exact n3556_0_0j4
  · exact n3556_0_0j5
  · exact n3556_0_0j6
  · exact n3556_0_0j7
  · exact n3556_0_0j8
  · exact n3556_0_0j9
  · exact n3556_0_0j10
private theorem n3557_0_0j0 : SpanFeatureComponent (atomOwner ⟨3557,by decide⟩) 125 (⟨142566151,226492416,by decide,by decide⟩ : ℚ) (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3557_0_0v (by simp) n3557_0_0t0
private theorem n3557_0_0j1 : SpanFeatureComponent (atomOwner ⟨3557,by decide⟩) 125 (⟨142566151,226492416,by decide,by decide⟩ : ℚ) (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3557_0_0v (by simp) n3557_0_0t1
private theorem n3557_0_0j2 : SpanFeatureComponent (atomOwner ⟨3557,by decide⟩) 125 (⟨142566151,226492416,by decide,by decide⟩ : ℚ) (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3557_0_0v (by simp) n3557_0_0t2
private theorem n3557_0_0j3 : SpanFeatureComponent (atomOwner ⟨3557,by decide⟩) 125 (⟨142566151,226492416,by decide,by decide⟩ : ℚ) (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3557_0_0v (by simp) n3557_0_0t3
private theorem n3557_0_0j5 : SpanFeatureComponent (atomOwner ⟨3557,by decide⟩) 125 (⟨142566151,226492416,by decide,by decide⟩ : ℚ) (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3557_0_0v (by simp) n3557_0_0t5
private theorem n3557_0_0j6 : SpanFeatureComponent (atomOwner ⟨3557,by decide⟩) 125 (⟨142566151,226492416,by decide,by decide⟩ : ℚ) (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3557_0_0v (fun _ => activeSpan125) n3557_0_0t6
private theorem n3557_0_0j7 : SpanFeatureComponent (atomOwner ⟨3557,by decide⟩) 125 (⟨142566151,226492416,by decide,by decide⟩ : ℚ) (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3557_0_0v (by simp) n3557_0_0t7
private theorem n3557_0_0j8 : SpanFeatureComponent (atomOwner ⟨3557,by decide⟩) 125 (⟨142566151,226492416,by decide,by decide⟩ : ℚ) (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3557_0_0v (by simp) n3557_0_0t8
private theorem n3557_0_0j9 : SpanFeatureComponent (atomOwner ⟨3557,by decide⟩) 125 (⟨142566151,226492416,by decide,by decide⟩ : ℚ) (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3557_0_0v (by simp) n3557_0_0t9
private theorem n3557_0_0j4 : SpanFeatureComponent (atomOwner ⟨3557,by decide⟩) 125 (⟨142566151,226492416,by decide,by decide⟩ : ℚ) (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3557_valid endpointValue3558_valid endpointPass3557_4
private theorem n3557_0_0j10 : SpanFeatureComponent (atomOwner ⟨3557,by decide⟩) 125 (⟨142566151,226492416,by decide,by decide⟩ : ℚ) (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3557_valid endpointValue3558_valid endpointPass3557_10
theorem atomReplay3557 : Numerics.SpanFeatureBounds (atomOwner ⟨3557,by decide⟩) (atomSpan ⟨3557,by decide⟩) (atomLeft ⟨3557,by decide⟩) (atomRight ⟨3557,by decide⟩) := by
  have hs : atomSpan ⟨3557,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3557,by decide⟩ = (⟨142566151,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3557,by decide⟩ = (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3557_0_0j0
  · exact n3557_0_0j1
  · exact n3557_0_0j2
  · exact n3557_0_0j3
  · exact n3557_0_0j4
  · exact n3557_0_0j5
  · exact n3557_0_0j6
  · exact n3557_0_0j7
  · exact n3557_0_0j8
  · exact n3557_0_0j9
  · exact n3557_0_0j10
private theorem n3558_0_0j0 : SpanFeatureComponent (atomOwner ⟨3558,by decide⟩) 125 (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) (⟨3300209,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3558_0_0v (by simp) n3558_0_0t0
private theorem n3558_0_0j1 : SpanFeatureComponent (atomOwner ⟨3558,by decide⟩) 125 (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) (⟨3300209,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3558_0_0v (by simp) n3558_0_0t1
private theorem n3558_0_0j2 : SpanFeatureComponent (atomOwner ⟨3558,by decide⟩) 125 (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) (⟨3300209,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3558_0_0v (by simp) n3558_0_0t2
private theorem n3558_0_0j3 : SpanFeatureComponent (atomOwner ⟨3558,by decide⟩) 125 (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) (⟨3300209,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3558_0_0v (by simp) n3558_0_0t3
private theorem n3558_0_0j5 : SpanFeatureComponent (atomOwner ⟨3558,by decide⟩) 125 (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) (⟨3300209,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3558_0_0v (by simp) n3558_0_0t5
private theorem n3558_0_0j6 : SpanFeatureComponent (atomOwner ⟨3558,by decide⟩) 125 (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) (⟨3300209,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3558_0_0v (fun _ => activeSpan125) n3558_0_0t6
private theorem n3558_0_0j7 : SpanFeatureComponent (atomOwner ⟨3558,by decide⟩) 125 (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) (⟨3300209,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3558_0_0v (by simp) n3558_0_0t7
private theorem n3558_0_0j8 : SpanFeatureComponent (atomOwner ⟨3558,by decide⟩) 125 (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) (⟨3300209,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3558_0_0v (by simp) n3558_0_0t8
private theorem n3558_0_0j9 : SpanFeatureComponent (atomOwner ⟨3558,by decide⟩) 125 (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) (⟨3300209,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3558_0_0v (by simp) n3558_0_0t9
private theorem n3558_0_0j4 : SpanFeatureComponent (atomOwner ⟨3558,by decide⟩) 125 (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) (⟨3300209,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3558_valid endpointValue3559_valid endpointPass3558_4
private theorem n3558_0_0j10 : SpanFeatureComponent (atomOwner ⟨3558,by decide⟩) 125 (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) (⟨3300209,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3558_valid endpointValue3559_valid endpointPass3558_10
theorem atomReplay3558 : Numerics.SpanFeatureBounds (atomOwner ⟨3558,by decide⟩) (atomSpan ⟨3558,by decide⟩) (atomLeft ⟨3558,by decide⟩) (atomRight ⟨3558,by decide⟩) := by
  have hs : atomSpan ⟨3558,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3558,by decide⟩ = (⟨28513518661,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3558,by decide⟩ = (⟨3300209,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3558_0_0j0
  · exact n3558_0_0j1
  · exact n3558_0_0j2
  · exact n3558_0_0j3
  · exact n3558_0_0j4
  · exact n3558_0_0j5
  · exact n3558_0_0j6
  · exact n3558_0_0j7
  · exact n3558_0_0j8
  · exact n3558_0_0j9
  · exact n3558_0_0j10
private theorem n3559_0_0j0 : SpanFeatureComponent (atomOwner ⟨3559,by decide⟩) 125 (⟨3300209,5242880,by decide,by decide⟩ : ℚ) (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3559_0_0v (by simp) n3559_0_0t0
private theorem n3559_0_0j1 : SpanFeatureComponent (atomOwner ⟨3559,by decide⟩) 125 (⟨3300209,5242880,by decide,by decide⟩ : ℚ) (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3559_0_0v (by simp) n3559_0_0t1
private theorem n3559_0_0j2 : SpanFeatureComponent (atomOwner ⟨3559,by decide⟩) 125 (⟨3300209,5242880,by decide,by decide⟩ : ℚ) (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3559_0_0v (by simp) n3559_0_0t2
private theorem n3559_0_0j3 : SpanFeatureComponent (atomOwner ⟨3559,by decide⟩) 125 (⟨3300209,5242880,by decide,by decide⟩ : ℚ) (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3559_0_0v (by simp) n3559_0_0t3
private theorem n3559_0_0j5 : SpanFeatureComponent (atomOwner ⟨3559,by decide⟩) 125 (⟨3300209,5242880,by decide,by decide⟩ : ℚ) (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3559_0_0v (by simp) n3559_0_0t5
private theorem n3559_0_0j6 : SpanFeatureComponent (atomOwner ⟨3559,by decide⟩) 125 (⟨3300209,5242880,by decide,by decide⟩ : ℚ) (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3559_0_0v (fun _ => activeSpan125) n3559_0_0t6
private theorem n3559_0_0j7 : SpanFeatureComponent (atomOwner ⟨3559,by decide⟩) 125 (⟨3300209,5242880,by decide,by decide⟩ : ℚ) (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3559_0_0v (by simp) n3559_0_0t7
private theorem n3559_0_0j8 : SpanFeatureComponent (atomOwner ⟨3559,by decide⟩) 125 (⟨3300209,5242880,by decide,by decide⟩ : ℚ) (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3559_0_0v (by simp) n3559_0_0t8
private theorem n3559_0_0j9 : SpanFeatureComponent (atomOwner ⟨3559,by decide⟩) 125 (⟨3300209,5242880,by decide,by decide⟩ : ℚ) (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3559_0_0v (by simp) n3559_0_0t9
private theorem n3559_0_0j4 : SpanFeatureComponent (atomOwner ⟨3559,by decide⟩) 125 (⟨3300209,5242880,by decide,by decide⟩ : ℚ) (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3559_valid endpointValue3560_valid endpointPass3559_4
private theorem n3559_0_0j10 : SpanFeatureComponent (atomOwner ⟨3559,by decide⟩) 125 (⟨3300209,5242880,by decide,by decide⟩ : ℚ) (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3559_valid endpointValue3560_valid endpointPass3559_10
theorem atomReplay3559 : Numerics.SpanFeatureBounds (atomOwner ⟨3559,by decide⟩) (atomSpan ⟨3559,by decide⟩) (atomLeft ⟨3559,by decide⟩) (atomRight ⟨3559,by decide⟩) := by
  have hs : atomSpan ⟨3559,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3559,by decide⟩ = (⟨3300209,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3559,by decide⟩ = (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3559_0_0j0
  · exact n3559_0_0j1
  · exact n3559_0_0j2
  · exact n3559_0_0j3
  · exact n3559_0_0j4
  · exact n3559_0_0j5
  · exact n3559_0_0j6
  · exact n3559_0_0j7
  · exact n3559_0_0j8
  · exact n3559_0_0j9
  · exact n3559_0_0j10
private theorem n3560_0_0j0 : SpanFeatureComponent (atomOwner ⟨3560,by decide⟩) 125 (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3560_0_0v (by simp) n3560_0_0t0
private theorem n3560_0_0j1 : SpanFeatureComponent (atomOwner ⟨3560,by decide⟩) 125 (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3560_0_0v (by simp) n3560_0_0t1
private theorem n3560_0_0j2 : SpanFeatureComponent (atomOwner ⟨3560,by decide⟩) 125 (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3560_0_0v (by simp) n3560_0_0t2
private theorem n3560_0_0j3 : SpanFeatureComponent (atomOwner ⟨3560,by decide⟩) 125 (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3560_0_0v (by simp) n3560_0_0t3
private theorem n3560_0_0j5 : SpanFeatureComponent (atomOwner ⟨3560,by decide⟩) 125 (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3560_0_0v (by simp) n3560_0_0t5
private theorem n3560_0_0j6 : SpanFeatureComponent (atomOwner ⟨3560,by decide⟩) 125 (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3560_0_0v (fun _ => activeSpan125) n3560_0_0t6
private theorem n3560_0_0j7 : SpanFeatureComponent (atomOwner ⟨3560,by decide⟩) 125 (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3560_0_0v (by simp) n3560_0_0t7
private theorem n3560_0_0j8 : SpanFeatureComponent (atomOwner ⟨3560,by decide⟩) 125 (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3560_0_0v (by simp) n3560_0_0t8
private theorem n3560_0_0j9 : SpanFeatureComponent (atomOwner ⟨3560,by decide⟩) 125 (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3560_0_0v (by simp) n3560_0_0t9
private theorem n3560_0_0j4 : SpanFeatureComponent (atomOwner ⟨3560,by decide⟩) 125 (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3560_valid endpointValue3561_valid endpointPass3560_4
private theorem n3560_0_0j10 : SpanFeatureComponent (atomOwner ⟨3560,by decide⟩) 125 (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3560_valid endpointValue3561_valid endpointPass3560_10
theorem atomReplay3560 : Numerics.SpanFeatureBounds (atomOwner ⟨3560,by decide⟩) (atomSpan ⟨3560,by decide⟩) (atomLeft ⟨3560,by decide⟩) (atomRight ⟨3560,by decide⟩) := by
  have hs : atomSpan ⟨3560,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3560,by decide⟩ = (⟨28514091491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3560,by decide⟩ = (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3560_0_0j0
  · exact n3560_0_0j1
  · exact n3560_0_0j2
  · exact n3560_0_0j3
  · exact n3560_0_0j4
  · exact n3560_0_0j5
  · exact n3560_0_0j6
  · exact n3560_0_0j7
  · exact n3560_0_0j8
  · exact n3560_0_0j9
  · exact n3560_0_0j10
private theorem n3561_0_0j0 : SpanFeatureComponent (atomOwner ⟨3561,by decide⟩) 125 (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) (⟨42243939,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3561_0_0v (by simp) n3561_0_0t0
private theorem n3561_0_0j1 : SpanFeatureComponent (atomOwner ⟨3561,by decide⟩) 125 (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) (⟨42243939,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3561_0_0v (by simp) n3561_0_0t1
private theorem n3561_0_0j2 : SpanFeatureComponent (atomOwner ⟨3561,by decide⟩) 125 (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) (⟨42243939,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3561_0_0v (by simp) n3561_0_0t2
private theorem n3561_0_0j3 : SpanFeatureComponent (atomOwner ⟨3561,by decide⟩) 125 (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) (⟨42243939,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3561_0_0v (by simp) n3561_0_0t3
private theorem n3561_0_0j5 : SpanFeatureComponent (atomOwner ⟨3561,by decide⟩) 125 (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) (⟨42243939,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3561_0_0v (by simp) n3561_0_0t5
private theorem n3561_0_0j6 : SpanFeatureComponent (atomOwner ⟨3561,by decide⟩) 125 (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) (⟨42243939,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3561_0_0v (fun _ => activeSpan125) n3561_0_0t6
private theorem n3561_0_0j7 : SpanFeatureComponent (atomOwner ⟨3561,by decide⟩) 125 (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) (⟨42243939,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3561_0_0v (by simp) n3561_0_0t7
private theorem n3561_0_0j8 : SpanFeatureComponent (atomOwner ⟨3561,by decide⟩) 125 (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) (⟨42243939,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3561_0_0v (by simp) n3561_0_0t8
private theorem n3561_0_0j9 : SpanFeatureComponent (atomOwner ⟨3561,by decide⟩) 125 (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) (⟨42243939,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3561_0_0v (by simp) n3561_0_0t9
private theorem n3561_0_0j4 : SpanFeatureComponent (atomOwner ⟨3561,by decide⟩) 125 (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) (⟨42243939,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3561_valid endpointValue3562_valid endpointPass3561_4
private theorem n3561_0_0j10 : SpanFeatureComponent (atomOwner ⟨3561,by decide⟩) 125 (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) (⟨42243939,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3561_valid endpointValue3562_valid endpointPass3561_10
theorem atomReplay3561 : Numerics.SpanFeatureBounds (atomOwner ⟨3561,by decide⟩) (atomSpan ⟨3561,by decide⟩) (atomLeft ⟨3561,by decide⟩) (atomRight ⟨3561,by decide⟩) := by
  have hs : atomSpan ⟨3561,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3561,by decide⟩ = (⟨3564296981,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3561,by decide⟩ = (⟨42243939,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3561_0_0j0
  · exact n3561_0_0j1
  · exact n3561_0_0j2
  · exact n3561_0_0j3
  · exact n3561_0_0j4
  · exact n3561_0_0j5
  · exact n3561_0_0j6
  · exact n3561_0_0j7
  · exact n3561_0_0j8
  · exact n3561_0_0j9
  · exact n3561_0_0j10
private theorem n3562_0_0j0 : SpanFeatureComponent (atomOwner ⟨3562,by decide⟩) 125 (⟨42243939,67108864,by decide,by decide⟩ : ℚ) (⟨55693243,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3562_0_0v (by simp) n3562_0_0t0
private theorem n3562_0_0j1 : SpanFeatureComponent (atomOwner ⟨3562,by decide⟩) 125 (⟨42243939,67108864,by decide,by decide⟩ : ℚ) (⟨55693243,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3562_0_0v (by simp) n3562_0_0t1
private theorem n3562_0_0j2 : SpanFeatureComponent (atomOwner ⟨3562,by decide⟩) 125 (⟨42243939,67108864,by decide,by decide⟩ : ℚ) (⟨55693243,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3562_0_0v (by simp) n3562_0_0t2
private theorem n3562_0_0j3 : SpanFeatureComponent (atomOwner ⟨3562,by decide⟩) 125 (⟨42243939,67108864,by decide,by decide⟩ : ℚ) (⟨55693243,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3562_0_0v (by simp) n3562_0_0t3
private theorem n3562_0_0j5 : SpanFeatureComponent (atomOwner ⟨3562,by decide⟩) 125 (⟨42243939,67108864,by decide,by decide⟩ : ℚ) (⟨55693243,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3562_0_0v (by simp) n3562_0_0t5
private theorem n3562_0_0j6 : SpanFeatureComponent (atomOwner ⟨3562,by decide⟩) 125 (⟨42243939,67108864,by decide,by decide⟩ : ℚ) (⟨55693243,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3562_0_0v (fun _ => activeSpan125) n3562_0_0t6
private theorem n3562_0_0j7 : SpanFeatureComponent (atomOwner ⟨3562,by decide⟩) 125 (⟨42243939,67108864,by decide,by decide⟩ : ℚ) (⟨55693243,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3562_0_0v (by simp) n3562_0_0t7
private theorem n3562_0_0j8 : SpanFeatureComponent (atomOwner ⟨3562,by decide⟩) 125 (⟨42243939,67108864,by decide,by decide⟩ : ℚ) (⟨55693243,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3562_0_0v (by simp) n3562_0_0t8
private theorem n3562_0_0j9 : SpanFeatureComponent (atomOwner ⟨3562,by decide⟩) 125 (⟨42243939,67108864,by decide,by decide⟩ : ℚ) (⟨55693243,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3562_0_0v (by simp) n3562_0_0t9
private theorem n3562_0_0j4 : SpanFeatureComponent (atomOwner ⟨3562,by decide⟩) 125 (⟨42243939,67108864,by decide,by decide⟩ : ℚ) (⟨55693243,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3562_valid endpointValue3563_valid endpointPass3562_4
private theorem n3562_0_0j10 : SpanFeatureComponent (atomOwner ⟨3562,by decide⟩) 125 (⟨42243939,67108864,by decide,by decide⟩ : ℚ) (⟨55693243,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3562_valid endpointValue3563_valid endpointPass3562_10
theorem atomReplay3562 : Numerics.SpanFeatureBounds (atomOwner ⟨3562,by decide⟩) (atomSpan ⟨3562,by decide⟩) (atomLeft ⟨3562,by decide⟩) (atomRight ⟨3562,by decide⟩) := by
  have hs : atomSpan ⟨3562,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3562,by decide⟩ = (⟨42243939,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3562,by decide⟩ = (⟨55693243,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3562_0_0j0
  · exact n3562_0_0j1
  · exact n3562_0_0j2
  · exact n3562_0_0j3
  · exact n3562_0_0j4
  · exact n3562_0_0j5
  · exact n3562_0_0j6
  · exact n3562_0_0j7
  · exact n3562_0_0j8
  · exact n3562_0_0j9
  · exact n3562_0_0j10
private theorem n3563_0_0j0 : SpanFeatureComponent (atomOwner ⟨3563,by decide⟩) 125 (⟨55693243,88473600,by decide,by decide⟩ : ℚ) (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3563_0_0v (by simp) n3563_0_0t0
private theorem n3563_0_0j1 : SpanFeatureComponent (atomOwner ⟨3563,by decide⟩) 125 (⟨55693243,88473600,by decide,by decide⟩ : ℚ) (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3563_0_0v (by simp) n3563_0_0t1
private theorem n3563_0_0j2 : SpanFeatureComponent (atomOwner ⟨3563,by decide⟩) 125 (⟨55693243,88473600,by decide,by decide⟩ : ℚ) (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3563_0_0v (by simp) n3563_0_0t2
private theorem n3563_0_0j3 : SpanFeatureComponent (atomOwner ⟨3563,by decide⟩) 125 (⟨55693243,88473600,by decide,by decide⟩ : ℚ) (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3563_0_0v (by simp) n3563_0_0t3
private theorem n3563_0_0j5 : SpanFeatureComponent (atomOwner ⟨3563,by decide⟩) 125 (⟨55693243,88473600,by decide,by decide⟩ : ℚ) (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3563_0_0v (by simp) n3563_0_0t5
private theorem n3563_0_0j6 : SpanFeatureComponent (atomOwner ⟨3563,by decide⟩) 125 (⟨55693243,88473600,by decide,by decide⟩ : ℚ) (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3563_0_0v (fun _ => activeSpan125) n3563_0_0t6
private theorem n3563_0_0j7 : SpanFeatureComponent (atomOwner ⟨3563,by decide⟩) 125 (⟨55693243,88473600,by decide,by decide⟩ : ℚ) (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3563_0_0v (by simp) n3563_0_0t7
private theorem n3563_0_0j8 : SpanFeatureComponent (atomOwner ⟨3563,by decide⟩) 125 (⟨55693243,88473600,by decide,by decide⟩ : ℚ) (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3563_0_0v (by simp) n3563_0_0t8
private theorem n3563_0_0j9 : SpanFeatureComponent (atomOwner ⟨3563,by decide⟩) 125 (⟨55693243,88473600,by decide,by decide⟩ : ℚ) (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3563_0_0v (by simp) n3563_0_0t9
private theorem n3563_0_0j4 : SpanFeatureComponent (atomOwner ⟨3563,by decide⟩) 125 (⟨55693243,88473600,by decide,by decide⟩ : ℚ) (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3563_valid endpointValue3564_valid endpointPass3563_4
private theorem n3563_0_0j10 : SpanFeatureComponent (atomOwner ⟨3563,by decide⟩) 125 (⟨55693243,88473600,by decide,by decide⟩ : ℚ) (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3563_valid endpointValue3564_valid endpointPass3563_10
theorem atomReplay3563 : Numerics.SpanFeatureBounds (atomOwner ⟨3563,by decide⟩) (atomSpan ⟨3563,by decide⟩) (atomLeft ⟨3563,by decide⟩) (atomRight ⟨3563,by decide⟩) := by
  have hs : atomSpan ⟨3563,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3563,by decide⟩ = (⟨55693243,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3563,by decide⟩ = (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3563_0_0j0
  · exact n3563_0_0j1
  · exact n3563_0_0j2
  · exact n3563_0_0j3
  · exact n3563_0_0j4
  · exact n3563_0_0j5
  · exact n3563_0_0j6
  · exact n3563_0_0j7
  · exact n3563_0_0j8
  · exact n3563_0_0j9
  · exact n3563_0_0j10
private theorem n3564_0_0j0 : SpanFeatureComponent (atomOwner ⟨3564,by decide⟩) 125 (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) (⟨132016201,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3564_0_0v (by simp) n3564_0_0t0
private theorem n3564_0_0j1 : SpanFeatureComponent (atomOwner ⟨3564,by decide⟩) 125 (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) (⟨132016201,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3564_0_0v (by simp) n3564_0_0t1
private theorem n3564_0_0j2 : SpanFeatureComponent (atomOwner ⟨3564,by decide⟩) 125 (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) (⟨132016201,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3564_0_0v (by simp) n3564_0_0t2
private theorem n3564_0_0j3 : SpanFeatureComponent (atomOwner ⟨3564,by decide⟩) 125 (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) (⟨132016201,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3564_0_0v (by simp) n3564_0_0t3
private theorem n3564_0_0j5 : SpanFeatureComponent (atomOwner ⟨3564,by decide⟩) 125 (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) (⟨132016201,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3564_0_0v (by simp) n3564_0_0t5
private theorem n3564_0_0j6 : SpanFeatureComponent (atomOwner ⟨3564,by decide⟩) 125 (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) (⟨132016201,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3564_0_0v (fun _ => activeSpan125) n3564_0_0t6
private theorem n3564_0_0j7 : SpanFeatureComponent (atomOwner ⟨3564,by decide⟩) 125 (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) (⟨132016201,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3564_0_0v (by simp) n3564_0_0t7
private theorem n3564_0_0j8 : SpanFeatureComponent (atomOwner ⟨3564,by decide⟩) 125 (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) (⟨132016201,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3564_0_0v (by simp) n3564_0_0t8
private theorem n3564_0_0j9 : SpanFeatureComponent (atomOwner ⟨3564,by decide⟩) 125 (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) (⟨132016201,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3564_0_0v (by simp) n3564_0_0t9
private theorem n3564_0_0j4 : SpanFeatureComponent (atomOwner ⟨3564,by decide⟩) 125 (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) (⟨132016201,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3564_valid endpointValue3565_valid endpointPass3564_4
private theorem n3564_0_0j10 : SpanFeatureComponent (atomOwner ⟨3564,by decide⟩) 125 (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) (⟨132016201,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3564_valid endpointValue3565_valid endpointPass3564_10
theorem atomReplay3564 : Numerics.SpanFeatureBounds (atomOwner ⟨3564,by decide⟩) (atomSpan ⟨3564,by decide⟩) (atomLeft ⟨3564,by decide⟩) (atomRight ⟨3564,by decide⟩) := by
  have hs : atomSpan ⟨3564,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3564,by decide⟩ = (⟨5703044123,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3564,by decide⟩ = (⟨132016201,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3564_0_0j0
  · exact n3564_0_0j1
  · exact n3564_0_0j2
  · exact n3564_0_0j3
  · exact n3564_0_0j4
  · exact n3564_0_0j5
  · exact n3564_0_0j6
  · exact n3564_0_0j7
  · exact n3564_0_0j8
  · exact n3564_0_0j9
  · exact n3564_0_0j10
private theorem n3565_0_0j0 : SpanFeatureComponent (atomOwner ⟨3565,by decide⟩) 125 (⟨132016201,209715200,by decide,by decide⟩ : ℚ) (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3565_0_0v (by simp) n3565_0_0t0
private theorem n3565_0_0j1 : SpanFeatureComponent (atomOwner ⟨3565,by decide⟩) 125 (⟨132016201,209715200,by decide,by decide⟩ : ℚ) (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3565_0_0v (by simp) n3565_0_0t1
private theorem n3565_0_0j2 : SpanFeatureComponent (atomOwner ⟨3565,by decide⟩) 125 (⟨132016201,209715200,by decide,by decide⟩ : ℚ) (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3565_0_0v (by simp) n3565_0_0t2
private theorem n3565_0_0j3 : SpanFeatureComponent (atomOwner ⟨3565,by decide⟩) 125 (⟨132016201,209715200,by decide,by decide⟩ : ℚ) (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3565_0_0v (by simp) n3565_0_0t3
private theorem n3565_0_0j5 : SpanFeatureComponent (atomOwner ⟨3565,by decide⟩) 125 (⟨132016201,209715200,by decide,by decide⟩ : ℚ) (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3565_0_0v (by simp) n3565_0_0t5
private theorem n3565_0_0j6 : SpanFeatureComponent (atomOwner ⟨3565,by decide⟩) 125 (⟨132016201,209715200,by decide,by decide⟩ : ℚ) (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3565_0_0v (fun _ => activeSpan125) n3565_0_0t6
private theorem n3565_0_0j7 : SpanFeatureComponent (atomOwner ⟨3565,by decide⟩) 125 (⟨132016201,209715200,by decide,by decide⟩ : ℚ) (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3565_0_0v (by simp) n3565_0_0t7
private theorem n3565_0_0j8 : SpanFeatureComponent (atomOwner ⟨3565,by decide⟩) 125 (⟨132016201,209715200,by decide,by decide⟩ : ℚ) (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3565_0_0v (by simp) n3565_0_0t8
private theorem n3565_0_0j9 : SpanFeatureComponent (atomOwner ⟨3565,by decide⟩) 125 (⟨132016201,209715200,by decide,by decide⟩ : ℚ) (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3565_0_0v (by simp) n3565_0_0t9
private theorem n3565_0_0j4 : SpanFeatureComponent (atomOwner ⟨3565,by decide⟩) 125 (⟨132016201,209715200,by decide,by decide⟩ : ℚ) (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3565_valid endpointValue3566_valid endpointPass3565_4
private theorem n3565_0_0j10 : SpanFeatureComponent (atomOwner ⟨3565,by decide⟩) 125 (⟨132016201,209715200,by decide,by decide⟩ : ℚ) (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3565_valid endpointValue3566_valid endpointPass3565_10
theorem atomReplay3565 : Numerics.SpanFeatureBounds (atomOwner ⟨3565,by decide⟩) (atomSpan ⟨3565,by decide⟩) (atomLeft ⟨3565,by decide⟩) (atomRight ⟨3565,by decide⟩) := by
  have hs : atomSpan ⟨3565,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3565,by decide⟩ = (⟨132016201,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3565,by decide⟩ = (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3565_0_0j0
  · exact n3565_0_0j1
  · exact n3565_0_0j2
  · exact n3565_0_0j3
  · exact n3565_0_0j4
  · exact n3565_0_0j5
  · exact n3565_0_0j6
  · exact n3565_0_0j7
  · exact n3565_0_0j8
  · exact n3565_0_0j9
  · exact n3565_0_0j10
private theorem n3566_0_0j0 : SpanFeatureComponent (atomOwner ⟨3566,by decide⟩) 125 (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) (⟨17822533,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3566_0_0v (by simp) n3566_0_0t0
private theorem n3566_0_0j1 : SpanFeatureComponent (atomOwner ⟨3566,by decide⟩) 125 (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) (⟨17822533,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3566_0_0v (by simp) n3566_0_0t1
private theorem n3566_0_0j2 : SpanFeatureComponent (atomOwner ⟨3566,by decide⟩) 125 (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) (⟨17822533,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3566_0_0v (by simp) n3566_0_0t2
private theorem n3566_0_0j3 : SpanFeatureComponent (atomOwner ⟨3566,by decide⟩) 125 (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) (⟨17822533,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3566_0_0v (by simp) n3566_0_0t3
private theorem n3566_0_0j5 : SpanFeatureComponent (atomOwner ⟨3566,by decide⟩) 125 (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) (⟨17822533,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3566_0_0v (by simp) n3566_0_0t5
private theorem n3566_0_0j6 : SpanFeatureComponent (atomOwner ⟨3566,by decide⟩) 125 (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) (⟨17822533,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3566_0_0v (fun _ => activeSpan125) n3566_0_0t6
private theorem n3566_0_0j7 : SpanFeatureComponent (atomOwner ⟨3566,by decide⟩) 125 (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) (⟨17822533,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3566_0_0v (by simp) n3566_0_0t7
private theorem n3566_0_0j8 : SpanFeatureComponent (atomOwner ⟨3566,by decide⟩) 125 (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) (⟨17822533,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3566_0_0v (by simp) n3566_0_0t8
private theorem n3566_0_0j9 : SpanFeatureComponent (atomOwner ⟨3566,by decide⟩) 125 (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) (⟨17822533,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3566_0_0v (by simp) n3566_0_0t9
private theorem n3566_0_0j4 : SpanFeatureComponent (atomOwner ⟨3566,by decide⟩) 125 (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) (⟨17822533,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3566_valid endpointValue3567_valid endpointPass3566_4
private theorem n3566_0_0j10 : SpanFeatureComponent (atomOwner ⟨3566,by decide⟩) 125 (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) (⟨17822533,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3566_valid endpointValue3567_valid endpointPass3566_10
theorem atomReplay3566 : Numerics.SpanFeatureBounds (atomOwner ⟨3566,by decide⟩) (atomSpan ⟨3566,by decide⟩) (atomLeft ⟨3566,by decide⟩) (atomRight ⟨3566,by decide⟩) := by
  have hs : atomSpan ⟨3566,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3566,by decide⟩ = (⟨28515776813,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3566,by decide⟩ = (⟨17822533,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3566_0_0j0
  · exact n3566_0_0j1
  · exact n3566_0_0j2
  · exact n3566_0_0j3
  · exact n3566_0_0j4
  · exact n3566_0_0j5
  · exact n3566_0_0j6
  · exact n3566_0_0j7
  · exact n3566_0_0j8
  · exact n3566_0_0j9
  · exact n3566_0_0j10
private theorem n3567_0_0j0 : SpanFeatureComponent (atomOwner ⟨3567,by decide⟩) 125 (⟨17822533,28311552,by decide,by decide⟩ : ℚ) (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3567_0_0v (by simp) n3567_0_0t0
private theorem n3567_0_0j1 : SpanFeatureComponent (atomOwner ⟨3567,by decide⟩) 125 (⟨17822533,28311552,by decide,by decide⟩ : ℚ) (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3567_0_0v (by simp) n3567_0_0t1
private theorem n3567_0_0j2 : SpanFeatureComponent (atomOwner ⟨3567,by decide⟩) 125 (⟨17822533,28311552,by decide,by decide⟩ : ℚ) (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3567_0_0v (by simp) n3567_0_0t2
private theorem n3567_0_0j3 : SpanFeatureComponent (atomOwner ⟨3567,by decide⟩) 125 (⟨17822533,28311552,by decide,by decide⟩ : ℚ) (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3567_0_0v (by simp) n3567_0_0t3
private theorem n3567_0_0j5 : SpanFeatureComponent (atomOwner ⟨3567,by decide⟩) 125 (⟨17822533,28311552,by decide,by decide⟩ : ℚ) (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3567_0_0v (by simp) n3567_0_0t5
private theorem n3567_0_0j6 : SpanFeatureComponent (atomOwner ⟨3567,by decide⟩) 125 (⟨17822533,28311552,by decide,by decide⟩ : ℚ) (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3567_0_0v (fun _ => activeSpan125) n3567_0_0t6
private theorem n3567_0_0j7 : SpanFeatureComponent (atomOwner ⟨3567,by decide⟩) 125 (⟨17822533,28311552,by decide,by decide⟩ : ℚ) (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3567_0_0v (by simp) n3567_0_0t7
private theorem n3567_0_0j8 : SpanFeatureComponent (atomOwner ⟨3567,by decide⟩) 125 (⟨17822533,28311552,by decide,by decide⟩ : ℚ) (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3567_0_0v (by simp) n3567_0_0t8
private theorem n3567_0_0j9 : SpanFeatureComponent (atomOwner ⟨3567,by decide⟩) 125 (⟨17822533,28311552,by decide,by decide⟩ : ℚ) (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3567_0_0v (by simp) n3567_0_0t9
private theorem n3567_0_0j4 : SpanFeatureComponent (atomOwner ⟨3567,by decide⟩) 125 (⟨17822533,28311552,by decide,by decide⟩ : ℚ) (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3567_valid endpointValue3568_valid endpointPass3567_4
private theorem n3567_0_0j10 : SpanFeatureComponent (atomOwner ⟨3567,by decide⟩) 125 (⟨17822533,28311552,by decide,by decide⟩ : ℚ) (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3567_valid endpointValue3568_valid endpointPass3567_10
theorem atomReplay3567 : Numerics.SpanFeatureBounds (atomOwner ⟨3567,by decide⟩) (atomSpan ⟨3567,by decide⟩) (atomLeft ⟨3567,by decide⟩) (atomRight ⟨3567,by decide⟩) := by
  have hs : atomSpan ⟨3567,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3567,by decide⟩ = (⟨17822533,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3567,by decide⟩ = (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3567_0_0j0
  · exact n3567_0_0j1
  · exact n3567_0_0j2
  · exact n3567_0_0j3
  · exact n3567_0_0j4
  · exact n3567_0_0j5
  · exact n3567_0_0j6
  · exact n3567_0_0j7
  · exact n3567_0_0j8
  · exact n3567_0_0j9
  · exact n3567_0_0j10
private theorem n3568_0_0j0 : SpanFeatureComponent (atomOwner ⟨3568,by decide⟩) 125 (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) (⟨257859,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3568_0_0v (by simp) n3568_0_0t0
private theorem n3568_0_0j1 : SpanFeatureComponent (atomOwner ⟨3568,by decide⟩) 125 (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) (⟨257859,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3568_0_0v (by simp) n3568_0_0t1
private theorem n3568_0_0j2 : SpanFeatureComponent (atomOwner ⟨3568,by decide⟩) 125 (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) (⟨257859,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3568_0_0v (by simp) n3568_0_0t2
private theorem n3568_0_0j3 : SpanFeatureComponent (atomOwner ⟨3568,by decide⟩) 125 (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) (⟨257859,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3568_0_0v (by simp) n3568_0_0t3
private theorem n3568_0_0j5 : SpanFeatureComponent (atomOwner ⟨3568,by decide⟩) 125 (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) (⟨257859,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3568_0_0v (by simp) n3568_0_0t5
private theorem n3568_0_0j6 : SpanFeatureComponent (atomOwner ⟨3568,by decide⟩) 125 (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) (⟨257859,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3568_0_0v (fun _ => activeSpan125) n3568_0_0t6
private theorem n3568_0_0j7 : SpanFeatureComponent (atomOwner ⟨3568,by decide⟩) 125 (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) (⟨257859,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3568_0_0v (by simp) n3568_0_0t7
private theorem n3568_0_0j8 : SpanFeatureComponent (atomOwner ⟨3568,by decide⟩) 125 (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) (⟨257859,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3568_0_0v (by simp) n3568_0_0t8
private theorem n3568_0_0j9 : SpanFeatureComponent (atomOwner ⟨3568,by decide⟩) 125 (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) (⟨257859,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3568_0_0v (by simp) n3568_0_0t9
private theorem n3568_0_0j4 : SpanFeatureComponent (atomOwner ⟨3568,by decide⟩) 125 (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) (⟨257859,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3568_valid endpointValue3569_valid endpointPass3568_4
private theorem n3568_0_0j10 : SpanFeatureComponent (atomOwner ⟨3568,by decide⟩) 125 (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) (⟨257859,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3568_valid endpointValue3569_valid endpointPass3568_10
theorem atomReplay3568 : Numerics.SpanFeatureBounds (atomOwner ⟨3568,by decide⟩) (atomSpan ⟨3568,by decide⟩) (atomLeft ⟨3568,by decide⟩) (atomRight ⟨3568,by decide⟩) := by
  have hs : atomSpan ⟨3568,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3568,by decide⟩ = (⟨712915013,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3568,by decide⟩ = (⟨257859,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3568_0_0j0
  · exact n3568_0_0j1
  · exact n3568_0_0j2
  · exact n3568_0_0j3
  · exact n3568_0_0j4
  · exact n3568_0_0j5
  · exact n3568_0_0j6
  · exact n3568_0_0j7
  · exact n3568_0_0j8
  · exact n3568_0_0j9
  · exact n3568_0_0j10
private theorem n3569_0_0j0 : SpanFeatureComponent (atomOwner ⟨3569,by decide⟩) 125 (⟨257859,409600,by decide,by decide⟩ : ℚ) (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3569_0_0v (by simp) n3569_0_0t0
private theorem n3569_0_0j1 : SpanFeatureComponent (atomOwner ⟨3569,by decide⟩) 125 (⟨257859,409600,by decide,by decide⟩ : ℚ) (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3569_0_0v (by simp) n3569_0_0t1
private theorem n3569_0_0j2 : SpanFeatureComponent (atomOwner ⟨3569,by decide⟩) 125 (⟨257859,409600,by decide,by decide⟩ : ℚ) (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3569_0_0v (by simp) n3569_0_0t2
private theorem n3569_0_0j3 : SpanFeatureComponent (atomOwner ⟨3569,by decide⟩) 125 (⟨257859,409600,by decide,by decide⟩ : ℚ) (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3569_0_0v (by simp) n3569_0_0t3
private theorem n3569_0_0j5 : SpanFeatureComponent (atomOwner ⟨3569,by decide⟩) 125 (⟨257859,409600,by decide,by decide⟩ : ℚ) (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3569_0_0v (by simp) n3569_0_0t5
private theorem n3569_0_0j6 : SpanFeatureComponent (atomOwner ⟨3569,by decide⟩) 125 (⟨257859,409600,by decide,by decide⟩ : ℚ) (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3569_0_0v (fun _ => activeSpan125) n3569_0_0t6
private theorem n3569_0_0j7 : SpanFeatureComponent (atomOwner ⟨3569,by decide⟩) 125 (⟨257859,409600,by decide,by decide⟩ : ℚ) (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3569_0_0v (by simp) n3569_0_0t7
private theorem n3569_0_0j8 : SpanFeatureComponent (atomOwner ⟨3569,by decide⟩) 125 (⟨257859,409600,by decide,by decide⟩ : ℚ) (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3569_0_0v (by simp) n3569_0_0t8
private theorem n3569_0_0j9 : SpanFeatureComponent (atomOwner ⟨3569,by decide⟩) 125 (⟨257859,409600,by decide,by decide⟩ : ℚ) (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3569_0_0v (by simp) n3569_0_0t9
private theorem n3569_0_0j4 : SpanFeatureComponent (atomOwner ⟨3569,by decide⟩) 125 (⟨257859,409600,by decide,by decide⟩ : ℚ) (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3569_valid endpointValue3570_valid endpointPass3569_4
private theorem n3569_0_0j10 : SpanFeatureComponent (atomOwner ⟨3569,by decide⟩) 125 (⟨257859,409600,by decide,by decide⟩ : ℚ) (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3569_valid endpointValue3570_valid endpointPass3569_10
theorem atomReplay3569 : Numerics.SpanFeatureBounds (atomOwner ⟨3569,by decide⟩) (atomSpan ⟨3569,by decide⟩) (atomLeft ⟨3569,by decide⟩) (atomRight ⟨3569,by decide⟩) := by
  have hs : atomSpan ⟨3569,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3569,by decide⟩ = (⟨257859,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3569,by decide⟩ = (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3569_0_0j0
  · exact n3569_0_0j1
  · exact n3569_0_0j2
  · exact n3569_0_0j3
  · exact n3569_0_0j4
  · exact n3569_0_0j5
  · exact n3569_0_0j6
  · exact n3569_0_0j7
  · exact n3569_0_0j8
  · exact n3569_0_0j9
  · exact n3569_0_0j10
private theorem n3570_0_0j0 : SpanFeatureComponent (atomOwner ⟨3570,by decide⟩) 125 (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) (⟨445597019,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3570_0_0v (by simp) n3570_0_0t0
private theorem n3570_0_0j1 : SpanFeatureComponent (atomOwner ⟨3570,by decide⟩) 125 (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) (⟨445597019,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3570_0_0v (by simp) n3570_0_0t1
private theorem n3570_0_0j2 : SpanFeatureComponent (atomOwner ⟨3570,by decide⟩) 125 (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) (⟨445597019,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3570_0_0v (by simp) n3570_0_0t2
private theorem n3570_0_0j3 : SpanFeatureComponent (atomOwner ⟨3570,by decide⟩) 125 (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) (⟨445597019,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3570_0_0v (by simp) n3570_0_0t3
private theorem n3570_0_0j5 : SpanFeatureComponent (atomOwner ⟨3570,by decide⟩) 125 (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) (⟨445597019,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3570_0_0v (by simp) n3570_0_0t5
private theorem n3570_0_0j6 : SpanFeatureComponent (atomOwner ⟨3570,by decide⟩) 125 (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) (⟨445597019,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3570_0_0v (fun _ => activeSpan125) n3570_0_0t6
private theorem n3570_0_0j7 : SpanFeatureComponent (atomOwner ⟨3570,by decide⟩) 125 (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) (⟨445597019,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3570_0_0v (by simp) n3570_0_0t7
private theorem n3570_0_0j8 : SpanFeatureComponent (atomOwner ⟨3570,by decide⟩) 125 (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) (⟨445597019,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3570_0_0v (by simp) n3570_0_0t8
private theorem n3570_0_0j9 : SpanFeatureComponent (atomOwner ⟨3570,by decide⟩) 125 (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) (⟨445597019,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3570_0_0v (by simp) n3570_0_0t9
private theorem n3570_0_0j4 : SpanFeatureComponent (atomOwner ⟨3570,by decide⟩) 125 (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) (⟨445597019,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3570_valid endpointValue3571_valid endpointPass3570_4
private theorem n3570_0_0j10 : SpanFeatureComponent (atomOwner ⟨3570,by decide⟩) 125 (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) (⟨445597019,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3570_valid endpointValue3571_valid endpointPass3570_10
theorem atomReplay3570 : Numerics.SpanFeatureBounds (atomOwner ⟨3570,by decide⟩) (atomSpan ⟨3570,by decide⟩) (atomLeft ⟨3570,by decide⟩) (atomRight ⟨3570,by decide⟩) := by
  have hs : atomSpan ⟨3570,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3570,by decide⟩ = (⟨3564709847,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3570,by decide⟩ = (⟨445597019,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3570_0_0j0
  · exact n3570_0_0j1
  · exact n3570_0_0j2
  · exact n3570_0_0j3
  · exact n3570_0_0j4
  · exact n3570_0_0j5
  · exact n3570_0_0j6
  · exact n3570_0_0j7
  · exact n3570_0_0j8
  · exact n3570_0_0j9
  · exact n3570_0_0j10
private theorem n3571_0_0j0 : SpanFeatureComponent (atomOwner ⟨3571,by decide⟩) 125 (⟨445597019,707788800,by decide,by decide⟩ : ℚ) (⟨5281247,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3571_0_0v (by simp) n3571_0_0t0
private theorem n3571_0_0j1 : SpanFeatureComponent (atomOwner ⟨3571,by decide⟩) 125 (⟨445597019,707788800,by decide,by decide⟩ : ℚ) (⟨5281247,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3571_0_0v (by simp) n3571_0_0t1
private theorem n3571_0_0j2 : SpanFeatureComponent (atomOwner ⟨3571,by decide⟩) 125 (⟨445597019,707788800,by decide,by decide⟩ : ℚ) (⟨5281247,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3571_0_0v (by simp) n3571_0_0t2
private theorem n3571_0_0j3 : SpanFeatureComponent (atomOwner ⟨3571,by decide⟩) 125 (⟨445597019,707788800,by decide,by decide⟩ : ℚ) (⟨5281247,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3571_0_0v (by simp) n3571_0_0t3
private theorem n3571_0_0j5 : SpanFeatureComponent (atomOwner ⟨3571,by decide⟩) 125 (⟨445597019,707788800,by decide,by decide⟩ : ℚ) (⟨5281247,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3571_0_0v (by simp) n3571_0_0t5
private theorem n3571_0_0j6 : SpanFeatureComponent (atomOwner ⟨3571,by decide⟩) 125 (⟨445597019,707788800,by decide,by decide⟩ : ℚ) (⟨5281247,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3571_0_0v (fun _ => activeSpan125) n3571_0_0t6
private theorem n3571_0_0j7 : SpanFeatureComponent (atomOwner ⟨3571,by decide⟩) 125 (⟨445597019,707788800,by decide,by decide⟩ : ℚ) (⟨5281247,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3571_0_0v (by simp) n3571_0_0t7
private theorem n3571_0_0j8 : SpanFeatureComponent (atomOwner ⟨3571,by decide⟩) 125 (⟨445597019,707788800,by decide,by decide⟩ : ℚ) (⟨5281247,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3571_0_0v (by simp) n3571_0_0t8
private theorem n3571_0_0j9 : SpanFeatureComponent (atomOwner ⟨3571,by decide⟩) 125 (⟨445597019,707788800,by decide,by decide⟩ : ℚ) (⟨5281247,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3571_0_0v (by simp) n3571_0_0t9
private theorem n3571_0_0j4 : SpanFeatureComponent (atomOwner ⟨3571,by decide⟩) 125 (⟨445597019,707788800,by decide,by decide⟩ : ℚ) (⟨5281247,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3571_valid endpointValue3572_valid endpointPass3571_4
private theorem n3571_0_0j10 : SpanFeatureComponent (atomOwner ⟨3571,by decide⟩) 125 (⟨445597019,707788800,by decide,by decide⟩ : ℚ) (⟨5281247,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3571_valid endpointValue3572_valid endpointPass3571_10
theorem atomReplay3571 : Numerics.SpanFeatureBounds (atomOwner ⟨3571,by decide⟩) (atomSpan ⟨3571,by decide⟩) (atomLeft ⟨3571,by decide⟩) (atomRight ⟨3571,by decide⟩) := by
  have hs : atomSpan ⟨3571,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3571,by decide⟩ = (⟨445597019,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3571,by decide⟩ = (⟨5281247,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3571_0_0j0
  · exact n3571_0_0j1
  · exact n3571_0_0j2
  · exact n3571_0_0j3
  · exact n3571_0_0j4
  · exact n3571_0_0j5
  · exact n3571_0_0j6
  · exact n3571_0_0j7
  · exact n3571_0_0j8
  · exact n3571_0_0j9
  · exact n3571_0_0j10
private theorem n3572_0_0j0 : SpanFeatureComponent (atomOwner ⟨3572,by decide⟩) 125 (⟨5281247,8388608,by decide,by decide⟩ : ℚ) (⟨11140333,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3572_0_0v (by simp) n3572_0_0t0
private theorem n3572_0_0j1 : SpanFeatureComponent (atomOwner ⟨3572,by decide⟩) 125 (⟨5281247,8388608,by decide,by decide⟩ : ℚ) (⟨11140333,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3572_0_0v (by simp) n3572_0_0t1
private theorem n3572_0_0j2 : SpanFeatureComponent (atomOwner ⟨3572,by decide⟩) 125 (⟨5281247,8388608,by decide,by decide⟩ : ℚ) (⟨11140333,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3572_0_0v (by simp) n3572_0_0t2
private theorem n3572_0_0j3 : SpanFeatureComponent (atomOwner ⟨3572,by decide⟩) 125 (⟨5281247,8388608,by decide,by decide⟩ : ℚ) (⟨11140333,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3572_0_0v (by simp) n3572_0_0t3
private theorem n3572_0_0j5 : SpanFeatureComponent (atomOwner ⟨3572,by decide⟩) 125 (⟨5281247,8388608,by decide,by decide⟩ : ℚ) (⟨11140333,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3572_0_0v (by simp) n3572_0_0t5
private theorem n3572_0_0j6 : SpanFeatureComponent (atomOwner ⟨3572,by decide⟩) 125 (⟨5281247,8388608,by decide,by decide⟩ : ℚ) (⟨11140333,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3572_0_0v (fun _ => activeSpan125) n3572_0_0t6
private theorem n3572_0_0j7 : SpanFeatureComponent (atomOwner ⟨3572,by decide⟩) 125 (⟨5281247,8388608,by decide,by decide⟩ : ℚ) (⟨11140333,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3572_0_0v (by simp) n3572_0_0t7
private theorem n3572_0_0j8 : SpanFeatureComponent (atomOwner ⟨3572,by decide⟩) 125 (⟨5281247,8388608,by decide,by decide⟩ : ℚ) (⟨11140333,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3572_0_0v (by simp) n3572_0_0t8
private theorem n3572_0_0j9 : SpanFeatureComponent (atomOwner ⟨3572,by decide⟩) 125 (⟨5281247,8388608,by decide,by decide⟩ : ℚ) (⟨11140333,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3572_0_0v (by simp) n3572_0_0t9
private theorem n3572_0_0j4 : SpanFeatureComponent (atomOwner ⟨3572,by decide⟩) 125 (⟨5281247,8388608,by decide,by decide⟩ : ℚ) (⟨11140333,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3572_valid endpointValue3573_valid endpointPass3572_4
private theorem n3572_0_0j10 : SpanFeatureComponent (atomOwner ⟨3572,by decide⟩) 125 (⟨5281247,8388608,by decide,by decide⟩ : ℚ) (⟨11140333,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3572_valid endpointValue3573_valid endpointPass3572_10
theorem atomReplay3572 : Numerics.SpanFeatureBounds (atomOwner ⟨3572,by decide⟩) (atomSpan ⟨3572,by decide⟩) (atomLeft ⟨3572,by decide⟩) (atomRight ⟨3572,by decide⟩) := by
  have hs : atomSpan ⟨3572,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3572,by decide⟩ = (⟨5281247,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3572,by decide⟩ = (⟨11140333,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3572_0_0j0
  · exact n3572_0_0j1
  · exact n3572_0_0j2
  · exact n3572_0_0j3
  · exact n3572_0_0j4
  · exact n3572_0_0j5
  · exact n3572_0_0j6
  · exact n3572_0_0j7
  · exact n3572_0_0j8
  · exact n3572_0_0j9
  · exact n3572_0_0j10
private theorem n3573_0_0j0 : SpanFeatureComponent (atomOwner ⟨3573,by decide⟩) 125 (⟨11140333,17694720,by decide,by decide⟩ : ℚ) (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3573_0_0v (by simp) n3573_0_0t0
private theorem n3573_0_0j1 : SpanFeatureComponent (atomOwner ⟨3573,by decide⟩) 125 (⟨11140333,17694720,by decide,by decide⟩ : ℚ) (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3573_0_0v (by simp) n3573_0_0t1
private theorem n3573_0_0j2 : SpanFeatureComponent (atomOwner ⟨3573,by decide⟩) 125 (⟨11140333,17694720,by decide,by decide⟩ : ℚ) (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3573_0_0v (by simp) n3573_0_0t2
private theorem n3573_0_0j3 : SpanFeatureComponent (atomOwner ⟨3573,by decide⟩) 125 (⟨11140333,17694720,by decide,by decide⟩ : ℚ) (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3573_0_0v (by simp) n3573_0_0t3
private theorem n3573_0_0j5 : SpanFeatureComponent (atomOwner ⟨3573,by decide⟩) 125 (⟨11140333,17694720,by decide,by decide⟩ : ℚ) (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3573_0_0v (by simp) n3573_0_0t5
private theorem n3573_0_0j6 : SpanFeatureComponent (atomOwner ⟨3573,by decide⟩) 125 (⟨11140333,17694720,by decide,by decide⟩ : ℚ) (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3573_0_0v (fun _ => activeSpan125) n3573_0_0t6
private theorem n3573_0_0j7 : SpanFeatureComponent (atomOwner ⟨3573,by decide⟩) 125 (⟨11140333,17694720,by decide,by decide⟩ : ℚ) (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3573_0_0v (by simp) n3573_0_0t7
private theorem n3573_0_0j8 : SpanFeatureComponent (atomOwner ⟨3573,by decide⟩) 125 (⟨11140333,17694720,by decide,by decide⟩ : ℚ) (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3573_0_0v (by simp) n3573_0_0t8
private theorem n3573_0_0j9 : SpanFeatureComponent (atomOwner ⟨3573,by decide⟩) 125 (⟨11140333,17694720,by decide,by decide⟩ : ℚ) (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3573_0_0v (by simp) n3573_0_0t9
private theorem n3573_0_0j4 : SpanFeatureComponent (atomOwner ⟨3573,by decide⟩) 125 (⟨11140333,17694720,by decide,by decide⟩ : ℚ) (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3573_valid endpointValue3574_valid endpointPass3573_4
private theorem n3573_0_0j10 : SpanFeatureComponent (atomOwner ⟨3573,by decide⟩) 125 (⟨11140333,17694720,by decide,by decide⟩ : ℚ) (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3573_valid endpointValue3574_valid endpointPass3573_10
theorem atomReplay3573 : Numerics.SpanFeatureBounds (atomOwner ⟨3573,by decide⟩) (atomSpan ⟨3573,by decide⟩) (atomLeft ⟨3573,by decide⟩) (atomRight ⟨3573,by decide⟩) := by
  have hs : atomSpan ⟨3573,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3573,by decide⟩ = (⟨11140333,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3573,by decide⟩ = (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3573_0_0j0
  · exact n3573_0_0j1
  · exact n3573_0_0j2
  · exact n3573_0_0j3
  · exact n3573_0_0j4
  · exact n3573_0_0j5
  · exact n3573_0_0j6
  · exact n3573_0_0j7
  · exact n3573_0_0j8
  · exact n3573_0_0j9
  · exact n3573_0_0j10
private theorem n3574_0_0j0 : SpanFeatureComponent (atomOwner ⟨3574,by decide⟩) 125 (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) (⟨16504787,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3574_0_0v (by simp) n3574_0_0t0
private theorem n3574_0_0j1 : SpanFeatureComponent (atomOwner ⟨3574,by decide⟩) 125 (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) (⟨16504787,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3574_0_0v (by simp) n3574_0_0t1
private theorem n3574_0_0j2 : SpanFeatureComponent (atomOwner ⟨3574,by decide⟩) 125 (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) (⟨16504787,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3574_0_0v (by simp) n3574_0_0t2
private theorem n3574_0_0j3 : SpanFeatureComponent (atomOwner ⟨3574,by decide⟩) 125 (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) (⟨16504787,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3574_0_0v (by simp) n3574_0_0t3
private theorem n3574_0_0j5 : SpanFeatureComponent (atomOwner ⟨3574,by decide⟩) 125 (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) (⟨16504787,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3574_0_0v (by simp) n3574_0_0t5
private theorem n3574_0_0j6 : SpanFeatureComponent (atomOwner ⟨3574,by decide⟩) 125 (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) (⟨16504787,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3574_0_0v (fun _ => activeSpan125) n3574_0_0t6
private theorem n3574_0_0j7 : SpanFeatureComponent (atomOwner ⟨3574,by decide⟩) 125 (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) (⟨16504787,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3574_0_0v (by simp) n3574_0_0t7
private theorem n3574_0_0j8 : SpanFeatureComponent (atomOwner ⟨3574,by decide⟩) 125 (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) (⟨16504787,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3574_0_0v (by simp) n3574_0_0t8
private theorem n3574_0_0j9 : SpanFeatureComponent (atomOwner ⟨3574,by decide⟩) 125 (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) (⟨16504787,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3574_0_0v (by simp) n3574_0_0t9
private theorem n3574_0_0j4 : SpanFeatureComponent (atomOwner ⟨3574,by decide⟩) 125 (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) (⟨16504787,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3574_valid endpointValue3575_valid endpointPass3574_4
private theorem n3574_0_0j10 : SpanFeatureComponent (atomOwner ⟨3574,by decide⟩) 125 (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) (⟨16504787,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3574_valid endpointValue3575_valid endpointPass3574_10
theorem atomReplay3574 : Numerics.SpanFeatureBounds (atomOwner ⟨3574,by decide⟩) (atomSpan ⟨3574,by decide⟩) (atomLeft ⟨3574,by decide⟩) (atomRight ⟨3574,by decide⟩) := by
  have hs : atomSpan ⟨3574,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3574,by decide⟩ = (⟨3564970651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3574,by decide⟩ = (⟨16504787,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3574_0_0j0
  · exact n3574_0_0j1
  · exact n3574_0_0j2
  · exact n3574_0_0j3
  · exact n3574_0_0j4
  · exact n3574_0_0j5
  · exact n3574_0_0j6
  · exact n3574_0_0j7
  · exact n3574_0_0j8
  · exact n3574_0_0j9
  · exact n3574_0_0j10
private theorem n3575_0_0j0 : SpanFeatureComponent (atomOwner ⟨3575,by decide⟩) 125 (⟨16504787,26214400,by decide,by decide⟩ : ℚ) (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3575_0_0v (by simp) n3575_0_0t0
private theorem n3575_0_0j1 : SpanFeatureComponent (atomOwner ⟨3575,by decide⟩) 125 (⟨16504787,26214400,by decide,by decide⟩ : ℚ) (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3575_0_0v (by simp) n3575_0_0t1
private theorem n3575_0_0j2 : SpanFeatureComponent (atomOwner ⟨3575,by decide⟩) 125 (⟨16504787,26214400,by decide,by decide⟩ : ℚ) (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3575_0_0v (by simp) n3575_0_0t2
private theorem n3575_0_0j3 : SpanFeatureComponent (atomOwner ⟨3575,by decide⟩) 125 (⟨16504787,26214400,by decide,by decide⟩ : ℚ) (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3575_0_0v (by simp) n3575_0_0t3
private theorem n3575_0_0j5 : SpanFeatureComponent (atomOwner ⟨3575,by decide⟩) 125 (⟨16504787,26214400,by decide,by decide⟩ : ℚ) (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3575_0_0v (by simp) n3575_0_0t5
private theorem n3575_0_0j6 : SpanFeatureComponent (atomOwner ⟨3575,by decide⟩) 125 (⟨16504787,26214400,by decide,by decide⟩ : ℚ) (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3575_0_0v (fun _ => activeSpan125) n3575_0_0t6
private theorem n3575_0_0j7 : SpanFeatureComponent (atomOwner ⟨3575,by decide⟩) 125 (⟨16504787,26214400,by decide,by decide⟩ : ℚ) (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3575_0_0v (by simp) n3575_0_0t7
private theorem n3575_0_0j8 : SpanFeatureComponent (atomOwner ⟨3575,by decide⟩) 125 (⟨16504787,26214400,by decide,by decide⟩ : ℚ) (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3575_0_0v (by simp) n3575_0_0t8
private theorem n3575_0_0j9 : SpanFeatureComponent (atomOwner ⟨3575,by decide⟩) 125 (⟨16504787,26214400,by decide,by decide⟩ : ℚ) (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3575_0_0v (by simp) n3575_0_0t9
private theorem n3575_0_0j4 : SpanFeatureComponent (atomOwner ⟨3575,by decide⟩) 125 (⟨16504787,26214400,by decide,by decide⟩ : ℚ) (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3575_valid endpointValue3576_valid endpointPass3575_4
private theorem n3575_0_0j10 : SpanFeatureComponent (atomOwner ⟨3575,by decide⟩) 125 (⟨16504787,26214400,by decide,by decide⟩ : ℚ) (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3575_valid endpointValue3576_valid endpointPass3575_10
theorem atomReplay3575 : Numerics.SpanFeatureBounds (atomOwner ⟨3575,by decide⟩) (atomSpan ⟨3575,by decide⟩) (atomLeft ⟨3575,by decide⟩) (atomRight ⟨3575,by decide⟩) := by
  have hs : atomSpan ⟨3575,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3575,by decide⟩ = (⟨16504787,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3575,by decide⟩ = (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3575_0_0j0
  · exact n3575_0_0j1
  · exact n3575_0_0j2
  · exact n3575_0_0j3
  · exact n3575_0_0j4
  · exact n3575_0_0j5
  · exact n3575_0_0j6
  · exact n3575_0_0j7
  · exact n3575_0_0j8
  · exact n3575_0_0j9
  · exact n3575_0_0j10
private theorem n3576_0_0j0 : SpanFeatureComponent (atomOwner ⟨3576,by decide⟩) 125 (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) (⟨17,27,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3576_0_0v (by simp) n3576_0_0t0
private theorem n3576_0_0j1 : SpanFeatureComponent (atomOwner ⟨3576,by decide⟩) 125 (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) (⟨17,27,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3576_0_0v (by simp) n3576_0_0t1
private theorem n3576_0_0j2 : SpanFeatureComponent (atomOwner ⟨3576,by decide⟩) 125 (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) (⟨17,27,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3576_0_0v (by simp) n3576_0_0t2
private theorem n3576_0_0j3 : SpanFeatureComponent (atomOwner ⟨3576,by decide⟩) 125 (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) (⟨17,27,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3576_0_0v (by simp) n3576_0_0t3
private theorem n3576_0_0j5 : SpanFeatureComponent (atomOwner ⟨3576,by decide⟩) 125 (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) (⟨17,27,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3576_0_0v (by simp) n3576_0_0t5
private theorem n3576_0_0j6 : SpanFeatureComponent (atomOwner ⟨3576,by decide⟩) 125 (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) (⟨17,27,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3576_0_0v (fun _ => activeSpan125) n3576_0_0t6
private theorem n3576_0_0j7 : SpanFeatureComponent (atomOwner ⟨3576,by decide⟩) 125 (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) (⟨17,27,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3576_0_0v (by simp) n3576_0_0t7
private theorem n3576_0_0j8 : SpanFeatureComponent (atomOwner ⟨3576,by decide⟩) 125 (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) (⟨17,27,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3576_0_0v (by simp) n3576_0_0t8
private theorem n3576_0_0j9 : SpanFeatureComponent (atomOwner ⟨3576,by decide⟩) 125 (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) (⟨17,27,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3576_0_0v (by simp) n3576_0_0t9
private theorem n3576_0_0j4 : SpanFeatureComponent (atomOwner ⟨3576,by decide⟩) 125 (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) (⟨17,27,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3576_valid endpointValue3577_valid endpointPass3576_4
private theorem n3576_0_0j10 : SpanFeatureComponent (atomOwner ⟨3576,by decide⟩) 125 (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) (⟨17,27,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3576_valid endpointValue3577_valid endpointPass3576_10
theorem atomReplay3576 : Numerics.SpanFeatureBounds (atomOwner ⟨3576,by decide⟩) (atomSpan ⟨3576,by decide⟩) (atomLeft ⟨3576,by decide⟩) (atomRight ⟨3576,by decide⟩) := by
  have hs : atomSpan ⟨3576,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3576,by decide⟩ = (⟨3565096577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3576,by decide⟩ = (⟨17,27,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3576_0_0j0
  · exact n3576_0_0j1
  · exact n3576_0_0j2
  · exact n3576_0_0j3
  · exact n3576_0_0j4
  · exact n3576_0_0j5
  · exact n3576_0_0j6
  · exact n3576_0_0j7
  · exact n3576_0_0j8
  · exact n3576_0_0j9
  · exact n3576_0_0j10
private theorem n3577_0_0j0 : SpanFeatureComponent (atomOwner ⟨3577,by decide⟩) 125 (⟨17,27,by decide,by decide⟩ : ℚ) (⟨26409033,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3577_0_0v (by simp) n3577_0_0t0
private theorem n3577_0_0j1 : SpanFeatureComponent (atomOwner ⟨3577,by decide⟩) 125 (⟨17,27,by decide,by decide⟩ : ℚ) (⟨26409033,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3577_0_0v (by simp) n3577_0_0t1
private theorem n3577_0_0j2 : SpanFeatureComponent (atomOwner ⟨3577,by decide⟩) 125 (⟨17,27,by decide,by decide⟩ : ℚ) (⟨26409033,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3577_0_0v (by simp) n3577_0_0t2
private theorem n3577_0_0j3 : SpanFeatureComponent (atomOwner ⟨3577,by decide⟩) 125 (⟨17,27,by decide,by decide⟩ : ℚ) (⟨26409033,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3577_0_0v (by simp) n3577_0_0t3
private theorem n3577_0_0j5 : SpanFeatureComponent (atomOwner ⟨3577,by decide⟩) 125 (⟨17,27,by decide,by decide⟩ : ℚ) (⟨26409033,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3577_0_0v (by simp) n3577_0_0t5
private theorem n3577_0_0j6 : SpanFeatureComponent (atomOwner ⟨3577,by decide⟩) 125 (⟨17,27,by decide,by decide⟩ : ℚ) (⟨26409033,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3577_0_0v (fun _ => activeSpan125) n3577_0_0t6
private theorem n3577_0_0j7 : SpanFeatureComponent (atomOwner ⟨3577,by decide⟩) 125 (⟨17,27,by decide,by decide⟩ : ℚ) (⟨26409033,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3577_0_0v (by simp) n3577_0_0t7
private theorem n3577_0_0j8 : SpanFeatureComponent (atomOwner ⟨3577,by decide⟩) 125 (⟨17,27,by decide,by decide⟩ : ℚ) (⟨26409033,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3577_0_0v (by simp) n3577_0_0t8
private theorem n3577_0_0j9 : SpanFeatureComponent (atomOwner ⟨3577,by decide⟩) 125 (⟨17,27,by decide,by decide⟩ : ℚ) (⟨26409033,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3577_0_0v (by simp) n3577_0_0t9
private theorem n3577_0_0j4 : SpanFeatureComponent (atomOwner ⟨3577,by decide⟩) 125 (⟨17,27,by decide,by decide⟩ : ℚ) (⟨26409033,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3577_valid endpointValue3578_valid endpointPass3577_4
private theorem n3577_0_0j10 : SpanFeatureComponent (atomOwner ⟨3577,by decide⟩) 125 (⟨17,27,by decide,by decide⟩ : ℚ) (⟨26409033,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3577_valid endpointValue3578_valid endpointPass3577_10
theorem atomReplay3577 : Numerics.SpanFeatureBounds (atomOwner ⟨3577,by decide⟩) (atomSpan ⟨3577,by decide⟩) (atomLeft ⟨3577,by decide⟩) (atomRight ⟨3577,by decide⟩) := by
  have hs : atomSpan ⟨3577,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3577,by decide⟩ = (⟨17,27,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3577,by decide⟩ = (⟨26409033,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3577_0_0j0
  · exact n3577_0_0j1
  · exact n3577_0_0j2
  · exact n3577_0_0j3
  · exact n3577_0_0j4
  · exact n3577_0_0j5
  · exact n3577_0_0j6
  · exact n3577_0_0j7
  · exact n3577_0_0j8
  · exact n3577_0_0j9
  · exact n3577_0_0j10
private theorem n3578_0_0j0 : SpanFeatureComponent (atomOwner ⟨3578,by decide⟩) 125 (⟨26409033,41943040,by decide,by decide⟩ : ℚ) (⟨445659967,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3578_0_0v (by simp) n3578_0_0t0
private theorem n3578_0_0j1 : SpanFeatureComponent (atomOwner ⟨3578,by decide⟩) 125 (⟨26409033,41943040,by decide,by decide⟩ : ℚ) (⟨445659967,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3578_0_0v (by simp) n3578_0_0t1
private theorem n3578_0_0j2 : SpanFeatureComponent (atomOwner ⟨3578,by decide⟩) 125 (⟨26409033,41943040,by decide,by decide⟩ : ℚ) (⟨445659967,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3578_0_0v (by simp) n3578_0_0t2
private theorem n3578_0_0j3 : SpanFeatureComponent (atomOwner ⟨3578,by decide⟩) 125 (⟨26409033,41943040,by decide,by decide⟩ : ℚ) (⟨445659967,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3578_0_0v (by simp) n3578_0_0t3
private theorem n3578_0_0j5 : SpanFeatureComponent (atomOwner ⟨3578,by decide⟩) 125 (⟨26409033,41943040,by decide,by decide⟩ : ℚ) (⟨445659967,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3578_0_0v (by simp) n3578_0_0t5
private theorem n3578_0_0j6 : SpanFeatureComponent (atomOwner ⟨3578,by decide⟩) 125 (⟨26409033,41943040,by decide,by decide⟩ : ℚ) (⟨445659967,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3578_0_0v (fun _ => activeSpan125) n3578_0_0t6
private theorem n3578_0_0j7 : SpanFeatureComponent (atomOwner ⟨3578,by decide⟩) 125 (⟨26409033,41943040,by decide,by decide⟩ : ℚ) (⟨445659967,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3578_0_0v (by simp) n3578_0_0t7
private theorem n3578_0_0j8 : SpanFeatureComponent (atomOwner ⟨3578,by decide⟩) 125 (⟨26409033,41943040,by decide,by decide⟩ : ℚ) (⟨445659967,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3578_0_0v (by simp) n3578_0_0t8
private theorem n3578_0_0j9 : SpanFeatureComponent (atomOwner ⟨3578,by decide⟩) 125 (⟨26409033,41943040,by decide,by decide⟩ : ℚ) (⟨445659967,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3578_0_0v (by simp) n3578_0_0t9
private theorem n3578_0_0j4 : SpanFeatureComponent (atomOwner ⟨3578,by decide⟩) 125 (⟨26409033,41943040,by decide,by decide⟩ : ℚ) (⟨445659967,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3578_valid endpointValue3579_valid endpointPass3578_4
private theorem n3578_0_0j10 : SpanFeatureComponent (atomOwner ⟨3578,by decide⟩) 125 (⟨26409033,41943040,by decide,by decide⟩ : ℚ) (⟨445659967,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3578_valid endpointValue3579_valid endpointPass3578_10
theorem atomReplay3578 : Numerics.SpanFeatureBounds (atomOwner ⟨3578,by decide⟩) (atomSpan ⟨3578,by decide⟩) (atomLeft ⟨3578,by decide⟩) (atomRight ⟨3578,by decide⟩) := by
  have hs : atomSpan ⟨3578,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3578,by decide⟩ = (⟨26409033,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3578,by decide⟩ = (⟨445659967,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3578_0_0j0
  · exact n3578_0_0j1
  · exact n3578_0_0j2
  · exact n3578_0_0j3
  · exact n3578_0_0j4
  · exact n3578_0_0j5
  · exact n3578_0_0j6
  · exact n3578_0_0j7
  · exact n3578_0_0j8
  · exact n3578_0_0j9
  · exact n3578_0_0j10
private theorem n3579_0_0j0 : SpanFeatureComponent (atomOwner ⟨3579,by decide⟩) 125 (⟨445659967,707788800,by decide,by decide⟩ : ℚ) (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3579_0_0v (by simp) n3579_0_0t0
private theorem n3579_0_0j1 : SpanFeatureComponent (atomOwner ⟨3579,by decide⟩) 125 (⟨445659967,707788800,by decide,by decide⟩ : ℚ) (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3579_0_0v (by simp) n3579_0_0t1
private theorem n3579_0_0j2 : SpanFeatureComponent (atomOwner ⟨3579,by decide⟩) 125 (⟨445659967,707788800,by decide,by decide⟩ : ℚ) (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3579_0_0v (by simp) n3579_0_0t2
private theorem n3579_0_0j3 : SpanFeatureComponent (atomOwner ⟨3579,by decide⟩) 125 (⟨445659967,707788800,by decide,by decide⟩ : ℚ) (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3579_0_0v (by simp) n3579_0_0t3
private theorem n3579_0_0j5 : SpanFeatureComponent (atomOwner ⟨3579,by decide⟩) 125 (⟨445659967,707788800,by decide,by decide⟩ : ℚ) (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3579_0_0v (by simp) n3579_0_0t5
private theorem n3579_0_0j6 : SpanFeatureComponent (atomOwner ⟨3579,by decide⟩) 125 (⟨445659967,707788800,by decide,by decide⟩ : ℚ) (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3579_0_0v (fun _ => activeSpan125) n3579_0_0t6
private theorem n3579_0_0j7 : SpanFeatureComponent (atomOwner ⟨3579,by decide⟩) 125 (⟨445659967,707788800,by decide,by decide⟩ : ℚ) (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3579_0_0v (by simp) n3579_0_0t7
private theorem n3579_0_0j8 : SpanFeatureComponent (atomOwner ⟨3579,by decide⟩) 125 (⟨445659967,707788800,by decide,by decide⟩ : ℚ) (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3579_0_0v (by simp) n3579_0_0t8
private theorem n3579_0_0j9 : SpanFeatureComponent (atomOwner ⟨3579,by decide⟩) 125 (⟨445659967,707788800,by decide,by decide⟩ : ℚ) (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3579_0_0v (by simp) n3579_0_0t9
private theorem n3579_0_0j4 : SpanFeatureComponent (atomOwner ⟨3579,by decide⟩) 125 (⟨445659967,707788800,by decide,by decide⟩ : ℚ) (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3579_valid endpointValue3580_valid endpointPass3579_4
private theorem n3579_0_0j10 : SpanFeatureComponent (atomOwner ⟨3579,by decide⟩) 125 (⟨445659967,707788800,by decide,by decide⟩ : ℚ) (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3579_valid endpointValue3580_valid endpointPass3579_10
theorem atomReplay3579 : Numerics.SpanFeatureBounds (atomOwner ⟨3579,by decide⟩) (atomSpan ⟨3579,by decide⟩) (atomLeft ⟨3579,by decide⟩) (atomRight ⟨3579,by decide⟩) := by
  have hs : atomSpan ⟨3579,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3579,by decide⟩ = (⟨445659967,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3579,by decide⟩ = (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3579_0_0j0
  · exact n3579_0_0j1
  · exact n3579_0_0j2
  · exact n3579_0_0j3
  · exact n3579_0_0j4
  · exact n3579_0_0j5
  · exact n3579_0_0j6
  · exact n3579_0_0j7
  · exact n3579_0_0j8
  · exact n3579_0_0j9
  · exact n3579_0_0j10
private theorem n3580_0_0j0 : SpanFeatureComponent (atomOwner ⟨3580,by decide⟩) 125 (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) (⟨2063309,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3580_0_0v (by simp) n3580_0_0t0
private theorem n3580_0_0j1 : SpanFeatureComponent (atomOwner ⟨3580,by decide⟩) 125 (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) (⟨2063309,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3580_0_0v (by simp) n3580_0_0t1
private theorem n3580_0_0j2 : SpanFeatureComponent (atomOwner ⟨3580,by decide⟩) 125 (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) (⟨2063309,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3580_0_0v (by simp) n3580_0_0t2
private theorem n3580_0_0j3 : SpanFeatureComponent (atomOwner ⟨3580,by decide⟩) 125 (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) (⟨2063309,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3580_0_0v (by simp) n3580_0_0t3
private theorem n3580_0_0j5 : SpanFeatureComponent (atomOwner ⟨3580,by decide⟩) 125 (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) (⟨2063309,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3580_0_0v (by simp) n3580_0_0t5
private theorem n3580_0_0j6 : SpanFeatureComponent (atomOwner ⟨3580,by decide⟩) 125 (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) (⟨2063309,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3580_0_0v (fun _ => activeSpan125) n3580_0_0t6
private theorem n3580_0_0j7 : SpanFeatureComponent (atomOwner ⟨3580,by decide⟩) 125 (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) (⟨2063309,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3580_0_0v (by simp) n3580_0_0t7
private theorem n3580_0_0j8 : SpanFeatureComponent (atomOwner ⟨3580,by decide⟩) 125 (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) (⟨2063309,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3580_0_0v (by simp) n3580_0_0t8
private theorem n3580_0_0j9 : SpanFeatureComponent (atomOwner ⟨3580,by decide⟩) 125 (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) (⟨2063309,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3580_0_0v (by simp) n3580_0_0t9
private theorem n3580_0_0j4 : SpanFeatureComponent (atomOwner ⟨3580,by decide⟩) 125 (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) (⟨2063309,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3580_valid endpointValue3581_valid endpointPass3580_4
private theorem n3580_0_0j10 : SpanFeatureComponent (atomOwner ⟨3580,by decide⟩) 125 (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) (⟨2063309,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3580_valid endpointValue3581_valid endpointPass3580_10
theorem atomReplay3580 : Numerics.SpanFeatureBounds (atomOwner ⟨3580,by decide⟩) (atomSpan ⟨3580,by decide⟩) (atomLeft ⟨3580,by decide⟩) (atomRight ⟨3580,by decide⟩) := by
  have hs : atomSpan ⟨3580,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3580,by decide⟩ = (⟨3565339237,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3580,by decide⟩ = (⟨2063309,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3580_0_0j0
  · exact n3580_0_0j1
  · exact n3580_0_0j2
  · exact n3580_0_0j3
  · exact n3580_0_0j4
  · exact n3580_0_0j5
  · exact n3580_0_0j6
  · exact n3580_0_0j7
  · exact n3580_0_0j8
  · exact n3580_0_0j9
  · exact n3580_0_0j10
private theorem n3581_0_0j0 : SpanFeatureComponent (atomOwner ⟨3581,by decide⟩) 125 (⟨2063309,3276800,by decide,by decide⟩ : ℚ) (⟨142618235,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3581_0_0v (by simp) n3581_0_0t0
private theorem n3581_0_0j1 : SpanFeatureComponent (atomOwner ⟨3581,by decide⟩) 125 (⟨2063309,3276800,by decide,by decide⟩ : ℚ) (⟨142618235,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3581_0_0v (by simp) n3581_0_0t1
private theorem n3581_0_0j2 : SpanFeatureComponent (atomOwner ⟨3581,by decide⟩) 125 (⟨2063309,3276800,by decide,by decide⟩ : ℚ) (⟨142618235,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3581_0_0v (by simp) n3581_0_0t2
private theorem n3581_0_0j3 : SpanFeatureComponent (atomOwner ⟨3581,by decide⟩) 125 (⟨2063309,3276800,by decide,by decide⟩ : ℚ) (⟨142618235,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3581_0_0v (by simp) n3581_0_0t3
private theorem n3581_0_0j5 : SpanFeatureComponent (atomOwner ⟨3581,by decide⟩) 125 (⟨2063309,3276800,by decide,by decide⟩ : ℚ) (⟨142618235,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3581_0_0v (by simp) n3581_0_0t5
private theorem n3581_0_0j6 : SpanFeatureComponent (atomOwner ⟨3581,by decide⟩) 125 (⟨2063309,3276800,by decide,by decide⟩ : ℚ) (⟨142618235,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3581_0_0v (fun _ => activeSpan125) n3581_0_0t6
private theorem n3581_0_0j7 : SpanFeatureComponent (atomOwner ⟨3581,by decide⟩) 125 (⟨2063309,3276800,by decide,by decide⟩ : ℚ) (⟨142618235,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3581_0_0v (by simp) n3581_0_0t7
private theorem n3581_0_0j8 : SpanFeatureComponent (atomOwner ⟨3581,by decide⟩) 125 (⟨2063309,3276800,by decide,by decide⟩ : ℚ) (⟨142618235,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3581_0_0v (by simp) n3581_0_0t8
private theorem n3581_0_0j9 : SpanFeatureComponent (atomOwner ⟨3581,by decide⟩) 125 (⟨2063309,3276800,by decide,by decide⟩ : ℚ) (⟨142618235,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3581_0_0v (by simp) n3581_0_0t9
private theorem n3581_0_0j4 : SpanFeatureComponent (atomOwner ⟨3581,by decide⟩) 125 (⟨2063309,3276800,by decide,by decide⟩ : ℚ) (⟨142618235,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3581_valid endpointValue3582_valid endpointPass3581_4
private theorem n3581_0_0j10 : SpanFeatureComponent (atomOwner ⟨3581,by decide⟩) 125 (⟨2063309,3276800,by decide,by decide⟩ : ℚ) (⟨142618235,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3581_valid endpointValue3582_valid endpointPass3581_10
theorem atomReplay3581 : Numerics.SpanFeatureBounds (atomOwner ⟨3581,by decide⟩) (atomSpan ⟨3581,by decide⟩) (atomLeft ⟨3581,by decide⟩) (atomRight ⟨3581,by decide⟩) := by
  have hs : atomSpan ⟨3581,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3581,by decide⟩ = (⟨2063309,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3581,by decide⟩ = (⟨142618235,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3581_0_0j0
  · exact n3581_0_0j1
  · exact n3581_0_0j2
  · exact n3581_0_0j3
  · exact n3581_0_0j4
  · exact n3581_0_0j5
  · exact n3581_0_0j6
  · exact n3581_0_0j7
  · exact n3581_0_0j8
  · exact n3581_0_0j9
  · exact n3581_0_0j10
private theorem n3582_0_0j0 : SpanFeatureComponent (atomOwner ⟨3582,by decide⟩) 125 (⟨142618235,226492416,by decide,by decide⟩ : ℚ) (⟨17827565,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3582_0_0v (by simp) n3582_0_0t0
private theorem n3582_0_0j1 : SpanFeatureComponent (atomOwner ⟨3582,by decide⟩) 125 (⟨142618235,226492416,by decide,by decide⟩ : ℚ) (⟨17827565,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3582_0_0v (by simp) n3582_0_0t1
private theorem n3582_0_0j2 : SpanFeatureComponent (atomOwner ⟨3582,by decide⟩) 125 (⟨142618235,226492416,by decide,by decide⟩ : ℚ) (⟨17827565,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3582_0_0v (by simp) n3582_0_0t2
private theorem n3582_0_0j3 : SpanFeatureComponent (atomOwner ⟨3582,by decide⟩) 125 (⟨142618235,226492416,by decide,by decide⟩ : ℚ) (⟨17827565,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3582_0_0v (by simp) n3582_0_0t3
private theorem n3582_0_0j5 : SpanFeatureComponent (atomOwner ⟨3582,by decide⟩) 125 (⟨142618235,226492416,by decide,by decide⟩ : ℚ) (⟨17827565,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3582_0_0v (by simp) n3582_0_0t5
private theorem n3582_0_0j6 : SpanFeatureComponent (atomOwner ⟨3582,by decide⟩) 125 (⟨142618235,226492416,by decide,by decide⟩ : ℚ) (⟨17827565,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3582_0_0v (fun _ => activeSpan125) n3582_0_0t6
private theorem n3582_0_0j7 : SpanFeatureComponent (atomOwner ⟨3582,by decide⟩) 125 (⟨142618235,226492416,by decide,by decide⟩ : ℚ) (⟨17827565,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3582_0_0v (by simp) n3582_0_0t7
private theorem n3582_0_0j8 : SpanFeatureComponent (atomOwner ⟨3582,by decide⟩) 125 (⟨142618235,226492416,by decide,by decide⟩ : ℚ) (⟨17827565,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3582_0_0v (by simp) n3582_0_0t8
private theorem n3582_0_0j9 : SpanFeatureComponent (atomOwner ⟨3582,by decide⟩) 125 (⟨142618235,226492416,by decide,by decide⟩ : ℚ) (⟨17827565,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3582_0_0v (by simp) n3582_0_0t9
private theorem n3582_0_0j4 : SpanFeatureComponent (atomOwner ⟨3582,by decide⟩) 125 (⟨142618235,226492416,by decide,by decide⟩ : ℚ) (⟨17827565,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3582_valid endpointValue3583_valid endpointPass3582_4
private theorem n3582_0_0j10 : SpanFeatureComponent (atomOwner ⟨3582,by decide⟩) 125 (⟨142618235,226492416,by decide,by decide⟩ : ℚ) (⟨17827565,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3582_valid endpointValue3583_valid endpointPass3582_10
theorem atomReplay3582 : Numerics.SpanFeatureBounds (atomOwner ⟨3582,by decide⟩) (atomSpan ⟨3582,by decide⟩) (atomLeft ⟨3582,by decide⟩) (atomRight ⟨3582,by decide⟩) := by
  have hs : atomSpan ⟨3582,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3582,by decide⟩ = (⟨142618235,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3582,by decide⟩ = (⟨17827565,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3582_0_0j0
  · exact n3582_0_0j1
  · exact n3582_0_0j2
  · exact n3582_0_0j3
  · exact n3582_0_0j4
  · exact n3582_0_0j5
  · exact n3582_0_0j6
  · exact n3582_0_0j7
  · exact n3582_0_0j8
  · exact n3582_0_0j9
  · exact n3582_0_0j10
private theorem n3583_0_0j0 : SpanFeatureComponent (atomOwner ⟨3583,by decide⟩) 125 (⟨17827565,28311552,by decide,by decide⟩ : ℚ) (⟨132058123,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3583_0_0v (by simp) n3583_0_0t0
private theorem n3583_0_0j1 : SpanFeatureComponent (atomOwner ⟨3583,by decide⟩) 125 (⟨17827565,28311552,by decide,by decide⟩ : ℚ) (⟨132058123,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3583_0_0v (by simp) n3583_0_0t1
private theorem n3583_0_0j2 : SpanFeatureComponent (atomOwner ⟨3583,by decide⟩) 125 (⟨17827565,28311552,by decide,by decide⟩ : ℚ) (⟨132058123,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3583_0_0v (by simp) n3583_0_0t2
private theorem n3583_0_0j3 : SpanFeatureComponent (atomOwner ⟨3583,by decide⟩) 125 (⟨17827565,28311552,by decide,by decide⟩ : ℚ) (⟨132058123,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3583_0_0v (by simp) n3583_0_0t3
private theorem n3583_0_0j5 : SpanFeatureComponent (atomOwner ⟨3583,by decide⟩) 125 (⟨17827565,28311552,by decide,by decide⟩ : ℚ) (⟨132058123,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3583_0_0v (by simp) n3583_0_0t5
private theorem n3583_0_0j6 : SpanFeatureComponent (atomOwner ⟨3583,by decide⟩) 125 (⟨17827565,28311552,by decide,by decide⟩ : ℚ) (⟨132058123,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3583_0_0v (fun _ => activeSpan125) n3583_0_0t6
private theorem n3583_0_0j7 : SpanFeatureComponent (atomOwner ⟨3583,by decide⟩) 125 (⟨17827565,28311552,by decide,by decide⟩ : ℚ) (⟨132058123,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3583_0_0v (by simp) n3583_0_0t7
private theorem n3583_0_0j8 : SpanFeatureComponent (atomOwner ⟨3583,by decide⟩) 125 (⟨17827565,28311552,by decide,by decide⟩ : ℚ) (⟨132058123,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3583_0_0v (by simp) n3583_0_0t8
private theorem n3583_0_0j9 : SpanFeatureComponent (atomOwner ⟨3583,by decide⟩) 125 (⟨17827565,28311552,by decide,by decide⟩ : ℚ) (⟨132058123,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3583_0_0v (by simp) n3583_0_0t9
private theorem n3583_0_0j4 : SpanFeatureComponent (atomOwner ⟨3583,by decide⟩) 125 (⟨17827565,28311552,by decide,by decide⟩ : ℚ) (⟨132058123,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3583_valid endpointValue3584_valid endpointPass3583_4
private theorem n3583_0_0j10 : SpanFeatureComponent (atomOwner ⟨3583,by decide⟩) 125 (⟨17827565,28311552,by decide,by decide⟩ : ℚ) (⟨132058123,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3583_valid endpointValue3584_valid endpointPass3583_10
theorem atomReplay3583 : Numerics.SpanFeatureBounds (atomOwner ⟨3583,by decide⟩) (atomSpan ⟨3583,by decide⟩) (atomLeft ⟨3583,by decide⟩) (atomRight ⟨3583,by decide⟩) := by
  have hs : atomSpan ⟨3583,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3583,by decide⟩ = (⟨17827565,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3583,by decide⟩ = (⟨132058123,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3583_0_0j0
  · exact n3583_0_0j1
  · exact n3583_0_0j2
  · exact n3583_0_0j3
  · exact n3583_0_0j4
  · exact n3583_0_0j5
  · exact n3583_0_0j6
  · exact n3583_0_0j7
  · exact n3583_0_0j8
  · exact n3583_0_0j9
  · exact n3583_0_0j10

theorem replayPart111 : CoversIndices AtomReplayed 3552 3584 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3552 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3552
  · intro h
    exact atomReplay3553
  · intro h
    exact atomReplay3554
  · intro h
    exact atomReplay3555
  · intro h
    exact atomReplay3556
  · intro h
    exact atomReplay3557
  · intro h
    exact atomReplay3558
  · intro h
    exact atomReplay3559
  · intro h
    exact atomReplay3560
  · intro h
    exact atomReplay3561
  · intro h
    exact atomReplay3562
  · intro h
    exact atomReplay3563
  · intro h
    exact atomReplay3564
  · intro h
    exact atomReplay3565
  · intro h
    exact atomReplay3566
  · intro h
    exact atomReplay3567
  · intro h
    exact atomReplay3568
  · intro h
    exact atomReplay3569
  · intro h
    exact atomReplay3570
  · intro h
    exact atomReplay3571
  · intro h
    exact atomReplay3572
  · intro h
    exact atomReplay3573
  · intro h
    exact atomReplay3574
  · intro h
    exact atomReplay3575
  · intro h
    exact atomReplay3576
  · intro h
    exact atomReplay3577
  · intro h
    exact atomReplay3578
  · intro h
    exact atomReplay3579
  · intro h
    exact atomReplay3580
  · intro h
    exact atomReplay3581
  · intro h
    exact atomReplay3582
  · intro h
    exact atomReplay3583
end Frankl.CertificateFeature
