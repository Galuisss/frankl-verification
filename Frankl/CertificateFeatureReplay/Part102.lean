import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part102
import Frankl.CertificateFeatureReplay.Part100
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3264_0_0j0 : SpanFeatureComponent (atomOwner ⟨3264,by decide⟩) 125 (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) (⟨131462451,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3264_0_0v (by simp) n3264_0_0t0
private theorem n3264_0_0j1 : SpanFeatureComponent (atomOwner ⟨3264,by decide⟩) 125 (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) (⟨131462451,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3264_0_0v (by simp) n3264_0_0t1
private theorem n3264_0_0j2 : SpanFeatureComponent (atomOwner ⟨3264,by decide⟩) 125 (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) (⟨131462451,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3264_0_0v (by simp) n3264_0_0t2
private theorem n3264_0_0j3 : SpanFeatureComponent (atomOwner ⟨3264,by decide⟩) 125 (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) (⟨131462451,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3264_0_0v (by simp) n3264_0_0t3
private theorem n3264_0_0j5 : SpanFeatureComponent (atomOwner ⟨3264,by decide⟩) 125 (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) (⟨131462451,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3264_0_0v (by simp) n3264_0_0t5
private theorem n3264_0_0j6 : SpanFeatureComponent (atomOwner ⟨3264,by decide⟩) 125 (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) (⟨131462451,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3264_0_0v (fun _ => activeSpan125) n3264_0_0t6
private theorem n3264_0_0j7 : SpanFeatureComponent (atomOwner ⟨3264,by decide⟩) 125 (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) (⟨131462451,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3264_0_0v (by simp) n3264_0_0t7
private theorem n3264_0_0j8 : SpanFeatureComponent (atomOwner ⟨3264,by decide⟩) 125 (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) (⟨131462451,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3264_0_0v (by simp) n3264_0_0t8
private theorem n3264_0_0j9 : SpanFeatureComponent (atomOwner ⟨3264,by decide⟩) 125 (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) (⟨131462451,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3264_0_0v (by simp) n3264_0_0t9
private theorem n3264_0_0j4 : SpanFeatureComponent (atomOwner ⟨3264,by decide⟩) 125 (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) (⟨131462451,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3264_valid endpointValue3265_valid endpointPass3264_4
private theorem n3264_0_0j10 : SpanFeatureComponent (atomOwner ⟨3264,by decide⟩) 125 (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) (⟨131462451,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3264_valid endpointValue3265_valid endpointPass3264_10
theorem atomReplay3264 : Numerics.SpanFeatureBounds (atomOwner ⟨3264,by decide⟩) (atomSpan ⟨3264,by decide⟩) (atomLeft ⟨3264,by decide⟩) (atomRight ⟨3264,by decide⟩) := by
  have hs : atomSpan ⟨3264,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3264,by decide⟩ = (⟨5679092063,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3264,by decide⟩ = (⟨131462451,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3264_0_0j0
  · exact n3264_0_0j1
  · exact n3264_0_0j2
  · exact n3264_0_0j3
  · exact n3264_0_0j4
  · exact n3264_0_0j5
  · exact n3264_0_0j6
  · exact n3264_0_0j7
  · exact n3264_0_0j8
  · exact n3264_0_0j9
  · exact n3264_0_0j10
private theorem n3265_0_0j0 : SpanFeatureComponent (atomOwner ⟨3265,by decide⟩) 125 (⟨131462451,209715200,by decide,by decide⟩ : ℚ) (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3265_0_0v (by simp) n3265_0_0t0
private theorem n3265_0_0j1 : SpanFeatureComponent (atomOwner ⟨3265,by decide⟩) 125 (⟨131462451,209715200,by decide,by decide⟩ : ℚ) (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3265_0_0v (by simp) n3265_0_0t1
private theorem n3265_0_0j2 : SpanFeatureComponent (atomOwner ⟨3265,by decide⟩) 125 (⟨131462451,209715200,by decide,by decide⟩ : ℚ) (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3265_0_0v (by simp) n3265_0_0t2
private theorem n3265_0_0j3 : SpanFeatureComponent (atomOwner ⟨3265,by decide⟩) 125 (⟨131462451,209715200,by decide,by decide⟩ : ℚ) (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3265_0_0v (by simp) n3265_0_0t3
private theorem n3265_0_0j5 : SpanFeatureComponent (atomOwner ⟨3265,by decide⟩) 125 (⟨131462451,209715200,by decide,by decide⟩ : ℚ) (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3265_0_0v (by simp) n3265_0_0t5
private theorem n3265_0_0j6 : SpanFeatureComponent (atomOwner ⟨3265,by decide⟩) 125 (⟨131462451,209715200,by decide,by decide⟩ : ℚ) (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3265_0_0v (fun _ => activeSpan125) n3265_0_0t6
private theorem n3265_0_0j7 : SpanFeatureComponent (atomOwner ⟨3265,by decide⟩) 125 (⟨131462451,209715200,by decide,by decide⟩ : ℚ) (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3265_0_0v (by simp) n3265_0_0t7
private theorem n3265_0_0j8 : SpanFeatureComponent (atomOwner ⟨3265,by decide⟩) 125 (⟨131462451,209715200,by decide,by decide⟩ : ℚ) (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3265_0_0v (by simp) n3265_0_0t8
private theorem n3265_0_0j9 : SpanFeatureComponent (atomOwner ⟨3265,by decide⟩) 125 (⟨131462451,209715200,by decide,by decide⟩ : ℚ) (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3265_0_0v (by simp) n3265_0_0t9
private theorem n3265_0_0j4 : SpanFeatureComponent (atomOwner ⟨3265,by decide⟩) 125 (⟨131462451,209715200,by decide,by decide⟩ : ℚ) (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3265_valid endpointValue3266_valid endpointPass3265_4
private theorem n3265_0_0j10 : SpanFeatureComponent (atomOwner ⟨3265,by decide⟩) 125 (⟨131462451,209715200,by decide,by decide⟩ : ℚ) (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3265_valid endpointValue3266_valid endpointPass3265_10
theorem atomReplay3265 : Numerics.SpanFeatureBounds (atomOwner ⟨3265,by decide⟩) (atomSpan ⟨3265,by decide⟩) (atomLeft ⟨3265,by decide⟩) (atomRight ⟨3265,by decide⟩) := by
  have hs : atomSpan ⟨3265,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3265,by decide⟩ = (⟨131462451,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3265,by decide⟩ = (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3265_0_0j0
  · exact n3265_0_0j1
  · exact n3265_0_0j2
  · exact n3265_0_0j3
  · exact n3265_0_0j4
  · exact n3265_0_0j5
  · exact n3265_0_0j6
  · exact n3265_0_0j7
  · exact n3265_0_0j8
  · exact n3265_0_0j9
  · exact n3265_0_0j10
private theorem n3266_0_0j0 : SpanFeatureComponent (atomOwner ⟨3266,by decide⟩) 125 (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) (⟨4333,6912,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3266_0_0v (by simp) n3266_0_0t0
private theorem n3266_0_0j1 : SpanFeatureComponent (atomOwner ⟨3266,by decide⟩) 125 (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) (⟨4333,6912,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3266_0_0v (by simp) n3266_0_0t1
private theorem n3266_0_0j2 : SpanFeatureComponent (atomOwner ⟨3266,by decide⟩) 125 (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) (⟨4333,6912,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3266_0_0v (by simp) n3266_0_0t2
private theorem n3266_0_0j3 : SpanFeatureComponent (atomOwner ⟨3266,by decide⟩) 125 (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) (⟨4333,6912,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3266_0_0v (by simp) n3266_0_0t3
private theorem n3266_0_0j5 : SpanFeatureComponent (atomOwner ⟨3266,by decide⟩) 125 (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) (⟨4333,6912,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3266_0_0v (by simp) n3266_0_0t5
private theorem n3266_0_0j6 : SpanFeatureComponent (atomOwner ⟨3266,by decide⟩) 125 (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) (⟨4333,6912,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3266_0_0v (fun _ => activeSpan125) n3266_0_0t6
private theorem n3266_0_0j7 : SpanFeatureComponent (atomOwner ⟨3266,by decide⟩) 125 (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) (⟨4333,6912,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3266_0_0v (by simp) n3266_0_0t7
private theorem n3266_0_0j8 : SpanFeatureComponent (atomOwner ⟨3266,by decide⟩) 125 (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) (⟨4333,6912,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3266_0_0v (by simp) n3266_0_0t8
private theorem n3266_0_0j9 : SpanFeatureComponent (atomOwner ⟨3266,by decide⟩) 125 (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) (⟨4333,6912,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3266_0_0v (by simp) n3266_0_0t9
private theorem n3266_0_0j4 : SpanFeatureComponent (atomOwner ⟨3266,by decide⟩) 125 (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) (⟨4333,6912,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3266_valid endpointValue3267_valid endpointPass3266_4
private theorem n3266_0_0j10 : SpanFeatureComponent (atomOwner ⟨3266,by decide⟩) 125 (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) (⟨4333,6912,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3266_valid endpointValue3267_valid endpointPass3266_10
theorem atomReplay3266 : Numerics.SpanFeatureBounds (atomOwner ⟨3266,by decide⟩) (atomSpan ⟨3266,by decide⟩) (atomLeft ⟨3266,by decide⟩) (atomRight ⟨3266,by decide⟩) := by
  have hs : atomSpan ⟨3266,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3266,by decide⟩ = (⟨28396318913,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3266,by decide⟩ = (⟨4333,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3266_0_0j0
  · exact n3266_0_0j1
  · exact n3266_0_0j2
  · exact n3266_0_0j3
  · exact n3266_0_0j4
  · exact n3266_0_0j5
  · exact n3266_0_0j6
  · exact n3266_0_0j7
  · exact n3266_0_0j8
  · exact n3266_0_0j9
  · exact n3266_0_0j10
private theorem n3267_0_0j0 : SpanFeatureComponent (atomOwner ⟨3267,by decide⟩) 125 (⟨4333,6912,by decide,by decide⟩ : ℚ) (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3267_0_0v (by simp) n3267_0_0t0
private theorem n3267_0_0j1 : SpanFeatureComponent (atomOwner ⟨3267,by decide⟩) 125 (⟨4333,6912,by decide,by decide⟩ : ℚ) (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3267_0_0v (by simp) n3267_0_0t1
private theorem n3267_0_0j2 : SpanFeatureComponent (atomOwner ⟨3267,by decide⟩) 125 (⟨4333,6912,by decide,by decide⟩ : ℚ) (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3267_0_0v (by simp) n3267_0_0t2
private theorem n3267_0_0j3 : SpanFeatureComponent (atomOwner ⟨3267,by decide⟩) 125 (⟨4333,6912,by decide,by decide⟩ : ℚ) (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3267_0_0v (by simp) n3267_0_0t3
private theorem n3267_0_0j5 : SpanFeatureComponent (atomOwner ⟨3267,by decide⟩) 125 (⟨4333,6912,by decide,by decide⟩ : ℚ) (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3267_0_0v (by simp) n3267_0_0t5
private theorem n3267_0_0j6 : SpanFeatureComponent (atomOwner ⟨3267,by decide⟩) 125 (⟨4333,6912,by decide,by decide⟩ : ℚ) (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3267_0_0v (fun _ => activeSpan125) n3267_0_0t6
private theorem n3267_0_0j7 : SpanFeatureComponent (atomOwner ⟨3267,by decide⟩) 125 (⟨4333,6912,by decide,by decide⟩ : ℚ) (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3267_0_0v (by simp) n3267_0_0t7
private theorem n3267_0_0j8 : SpanFeatureComponent (atomOwner ⟨3267,by decide⟩) 125 (⟨4333,6912,by decide,by decide⟩ : ℚ) (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3267_0_0v (by simp) n3267_0_0t8
private theorem n3267_0_0j9 : SpanFeatureComponent (atomOwner ⟨3267,by decide⟩) 125 (⟨4333,6912,by decide,by decide⟩ : ℚ) (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3267_0_0v (by simp) n3267_0_0t9
private theorem n3267_0_0j4 : SpanFeatureComponent (atomOwner ⟨3267,by decide⟩) 125 (⟨4333,6912,by decide,by decide⟩ : ℚ) (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3267_valid endpointValue3268_valid endpointPass3267_4
private theorem n3267_0_0j10 : SpanFeatureComponent (atomOwner ⟨3267,by decide⟩) 125 (⟨4333,6912,by decide,by decide⟩ : ℚ) (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3267_valid endpointValue3268_valid endpointPass3267_10
theorem atomReplay3267 : Numerics.SpanFeatureBounds (atomOwner ⟨3267,by decide⟩) (atomSpan ⟨3267,by decide⟩) (atomLeft ⟨3267,by decide⟩) (atomRight ⟨3267,by decide⟩) := by
  have hs : atomSpan ⟨3267,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3267,by decide⟩ = (⟨4333,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3267,by decide⟩ = (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3267_0_0j0
  · exact n3267_0_0j1
  · exact n3267_0_0j2
  · exact n3267_0_0j3
  · exact n3267_0_0j4
  · exact n3267_0_0j5
  · exact n3267_0_0j6
  · exact n3267_0_0j7
  · exact n3267_0_0j8
  · exact n3267_0_0j9
  · exact n3267_0_0j10
private theorem n3268_0_0j0 : SpanFeatureComponent (atomOwner ⟨3268,by decide⟩) 125 (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3268_0_0v (by simp) n3268_0_0t0
private theorem n3268_0_0j1 : SpanFeatureComponent (atomOwner ⟨3268,by decide⟩) 125 (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3268_0_0v (by simp) n3268_0_0t1
private theorem n3268_0_0j2 : SpanFeatureComponent (atomOwner ⟨3268,by decide⟩) 125 (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3268_0_0v (by simp) n3268_0_0t2
private theorem n3268_0_0j3 : SpanFeatureComponent (atomOwner ⟨3268,by decide⟩) 125 (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3268_0_0v (by simp) n3268_0_0t3
private theorem n3268_0_0j5 : SpanFeatureComponent (atomOwner ⟨3268,by decide⟩) 125 (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3268_0_0v (by simp) n3268_0_0t5
private theorem n3268_0_0j6 : SpanFeatureComponent (atomOwner ⟨3268,by decide⟩) 125 (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3268_0_0v (fun _ => activeSpan125) n3268_0_0t6
private theorem n3268_0_0j7 : SpanFeatureComponent (atomOwner ⟨3268,by decide⟩) 125 (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3268_0_0v (by simp) n3268_0_0t7
private theorem n3268_0_0j8 : SpanFeatureComponent (atomOwner ⟨3268,by decide⟩) 125 (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3268_0_0v (by simp) n3268_0_0t8
private theorem n3268_0_0j9 : SpanFeatureComponent (atomOwner ⟨3268,by decide⟩) 125 (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3268_0_0v (by simp) n3268_0_0t9
private theorem n3268_0_0j4 : SpanFeatureComponent (atomOwner ⟨3268,by decide⟩) 125 (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3268_valid endpointValue3269_valid endpointPass3268_4
private theorem n3268_0_0j10 : SpanFeatureComponent (atomOwner ⟨3268,by decide⟩) 125 (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3268_valid endpointValue3269_valid endpointPass3268_10
theorem atomReplay3268 : Numerics.SpanFeatureBounds (atomOwner ⟨3268,by decide⟩) (atomSpan ⟨3268,by decide⟩) (atomLeft ⟨3268,by decide⟩) (atomRight ⟨3268,by decide⟩) := by
  have hs : atomSpan ⟨3268,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3268,by decide⟩ = (⟨1051747373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3268,by decide⟩ = (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3268_0_0j0
  · exact n3268_0_0j1
  · exact n3268_0_0j2
  · exact n3268_0_0j3
  · exact n3268_0_0j4
  · exact n3268_0_0j5
  · exact n3268_0_0j6
  · exact n3268_0_0j7
  · exact n3268_0_0j8
  · exact n3268_0_0j9
  · exact n3268_0_0j10
private theorem n3269_0_0j0 : SpanFeatureComponent (atomOwner ⟨3269,by decide⟩) 125 (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3269_0_0v (by simp) n3269_0_0t0
private theorem n3269_0_0j1 : SpanFeatureComponent (atomOwner ⟨3269,by decide⟩) 125 (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3269_0_0v (by simp) n3269_0_0t1
private theorem n3269_0_0j2 : SpanFeatureComponent (atomOwner ⟨3269,by decide⟩) 125 (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3269_0_0v (by simp) n3269_0_0t2
private theorem n3269_0_0j3 : SpanFeatureComponent (atomOwner ⟨3269,by decide⟩) 125 (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3269_0_0v (by simp) n3269_0_0t3
private theorem n3269_0_0j5 : SpanFeatureComponent (atomOwner ⟨3269,by decide⟩) 125 (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3269_0_0v (by simp) n3269_0_0t5
private theorem n3269_0_0j6 : SpanFeatureComponent (atomOwner ⟨3269,by decide⟩) 125 (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3269_0_0v (fun _ => activeSpan125) n3269_0_0t6
private theorem n3269_0_0j7 : SpanFeatureComponent (atomOwner ⟨3269,by decide⟩) 125 (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3269_0_0v (by simp) n3269_0_0t7
private theorem n3269_0_0j8 : SpanFeatureComponent (atomOwner ⟨3269,by decide⟩) 125 (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3269_0_0v (by simp) n3269_0_0t8
private theorem n3269_0_0j9 : SpanFeatureComponent (atomOwner ⟨3269,by decide⟩) 125 (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3269_0_0v (by simp) n3269_0_0t9
private theorem n3269_0_0j4 : SpanFeatureComponent (atomOwner ⟨3269,by decide⟩) 125 (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3269_valid endpointValue3270_valid endpointPass3269_4
private theorem n3269_0_0j10 : SpanFeatureComponent (atomOwner ⟨3269,by decide⟩) 125 (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3269_valid endpointValue3270_valid endpointPass3269_10
theorem atomReplay3269 : Numerics.SpanFeatureBounds (atomOwner ⟨3269,by decide⟩) (atomSpan ⟨3269,by decide⟩) (atomLeft ⟨3269,by decide⟩) (atomRight ⟨3269,by decide⟩) := by
  have hs : atomSpan ⟨3269,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3269,by decide⟩ = (⟨709940243,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3269,by decide⟩ = (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3269_0_0j0
  · exact n3269_0_0j1
  · exact n3269_0_0j2
  · exact n3269_0_0j3
  · exact n3269_0_0j4
  · exact n3269_0_0j5
  · exact n3269_0_0j6
  · exact n3269_0_0j7
  · exact n3269_0_0j8
  · exact n3269_0_0j9
  · exact n3269_0_0j10
private theorem n3270_0_0j0 : SpanFeatureComponent (atomOwner ⟨3270,by decide⟩) 125 (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) (⟨16434301,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3270_0_0v (by simp) n3270_0_0t0
private theorem n3270_0_0j1 : SpanFeatureComponent (atomOwner ⟨3270,by decide⟩) 125 (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) (⟨16434301,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3270_0_0v (by simp) n3270_0_0t1
private theorem n3270_0_0j2 : SpanFeatureComponent (atomOwner ⟨3270,by decide⟩) 125 (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) (⟨16434301,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3270_0_0v (by simp) n3270_0_0t2
private theorem n3270_0_0j3 : SpanFeatureComponent (atomOwner ⟨3270,by decide⟩) 125 (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) (⟨16434301,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3270_0_0v (by simp) n3270_0_0t3
private theorem n3270_0_0j5 : SpanFeatureComponent (atomOwner ⟨3270,by decide⟩) 125 (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) (⟨16434301,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3270_0_0v (by simp) n3270_0_0t5
private theorem n3270_0_0j6 : SpanFeatureComponent (atomOwner ⟨3270,by decide⟩) 125 (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) (⟨16434301,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3270_0_0v (fun _ => activeSpan125) n3270_0_0t6
private theorem n3270_0_0j7 : SpanFeatureComponent (atomOwner ⟨3270,by decide⟩) 125 (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) (⟨16434301,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3270_0_0v (by simp) n3270_0_0t7
private theorem n3270_0_0j8 : SpanFeatureComponent (atomOwner ⟨3270,by decide⟩) 125 (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) (⟨16434301,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3270_0_0v (by simp) n3270_0_0t8
private theorem n3270_0_0j9 : SpanFeatureComponent (atomOwner ⟨3270,by decide⟩) 125 (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) (⟨16434301,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3270_0_0v (by simp) n3270_0_0t9
private theorem n3270_0_0j4 : SpanFeatureComponent (atomOwner ⟨3270,by decide⟩) 125 (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) (⟨16434301,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3270_valid endpointValue3271_valid endpointPass3270_4
private theorem n3270_0_0j10 : SpanFeatureComponent (atomOwner ⟨3270,by decide⟩) 125 (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) (⟨16434301,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3270_valid endpointValue3271_valid endpointPass3270_10
theorem atomReplay3270 : Numerics.SpanFeatureBounds (atomOwner ⟨3270,by decide⟩) (atomSpan ⟨3270,by decide⟩) (atomLeft ⟨3270,by decide⟩) (atomRight ⟨3270,by decide⟩) := by
  have hs : atomSpan ⟨3270,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3270,by decide⟩ = (⟨28398040741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3270,by decide⟩ = (⟨16434301,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3270_0_0j0
  · exact n3270_0_0j1
  · exact n3270_0_0j2
  · exact n3270_0_0j3
  · exact n3270_0_0j4
  · exact n3270_0_0j5
  · exact n3270_0_0j6
  · exact n3270_0_0j7
  · exact n3270_0_0j8
  · exact n3270_0_0j9
  · exact n3270_0_0j10
private theorem n3271_0_0j0 : SpanFeatureComponent (atomOwner ⟨3271,by decide⟩) 125 (⟨16434301,26214400,by decide,by decide⟩ : ℚ) (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3271_0_0v (by simp) n3271_0_0t0
private theorem n3271_0_0j1 : SpanFeatureComponent (atomOwner ⟨3271,by decide⟩) 125 (⟨16434301,26214400,by decide,by decide⟩ : ℚ) (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3271_0_0v (by simp) n3271_0_0t1
private theorem n3271_0_0j2 : SpanFeatureComponent (atomOwner ⟨3271,by decide⟩) 125 (⟨16434301,26214400,by decide,by decide⟩ : ℚ) (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3271_0_0v (by simp) n3271_0_0t2
private theorem n3271_0_0j3 : SpanFeatureComponent (atomOwner ⟨3271,by decide⟩) 125 (⟨16434301,26214400,by decide,by decide⟩ : ℚ) (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3271_0_0v (by simp) n3271_0_0t3
private theorem n3271_0_0j5 : SpanFeatureComponent (atomOwner ⟨3271,by decide⟩) 125 (⟨16434301,26214400,by decide,by decide⟩ : ℚ) (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3271_0_0v (by simp) n3271_0_0t5
private theorem n3271_0_0j6 : SpanFeatureComponent (atomOwner ⟨3271,by decide⟩) 125 (⟨16434301,26214400,by decide,by decide⟩ : ℚ) (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3271_0_0v (fun _ => activeSpan125) n3271_0_0t6
private theorem n3271_0_0j7 : SpanFeatureComponent (atomOwner ⟨3271,by decide⟩) 125 (⟨16434301,26214400,by decide,by decide⟩ : ℚ) (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3271_0_0v (by simp) n3271_0_0t7
private theorem n3271_0_0j8 : SpanFeatureComponent (atomOwner ⟨3271,by decide⟩) 125 (⟨16434301,26214400,by decide,by decide⟩ : ℚ) (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3271_0_0v (by simp) n3271_0_0t8
private theorem n3271_0_0j9 : SpanFeatureComponent (atomOwner ⟨3271,by decide⟩) 125 (⟨16434301,26214400,by decide,by decide⟩ : ℚ) (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3271_0_0v (by simp) n3271_0_0t9
private theorem n3271_0_0j4 : SpanFeatureComponent (atomOwner ⟨3271,by decide⟩) 125 (⟨16434301,26214400,by decide,by decide⟩ : ℚ) (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3271_valid endpointValue3272_valid endpointPass3271_4
private theorem n3271_0_0j10 : SpanFeatureComponent (atomOwner ⟨3271,by decide⟩) 125 (⟨16434301,26214400,by decide,by decide⟩ : ℚ) (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3271_valid endpointValue3272_valid endpointPass3271_10
theorem atomReplay3271 : Numerics.SpanFeatureBounds (atomOwner ⟨3271,by decide⟩) (atomSpan ⟨3271,by decide⟩) (atomLeft ⟨3271,by decide⟩) (atomRight ⟨3271,by decide⟩) := by
  have hs : atomSpan ⟨3271,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3271,by decide⟩ = (⟨16434301,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3271,by decide⟩ = (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3271_0_0j0
  · exact n3271_0_0j1
  · exact n3271_0_0j2
  · exact n3271_0_0j3
  · exact n3271_0_0j4
  · exact n3271_0_0j5
  · exact n3271_0_0j6
  · exact n3271_0_0j7
  · exact n3271_0_0j8
  · exact n3271_0_0j9
  · exact n3271_0_0j10
private theorem n3272_0_0j0 : SpanFeatureComponent (atomOwner ⟨3272,by decide⟩) 125 (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3272_0_0v (by simp) n3272_0_0t0
private theorem n3272_0_0j1 : SpanFeatureComponent (atomOwner ⟨3272,by decide⟩) 125 (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3272_0_0v (by simp) n3272_0_0t1
private theorem n3272_0_0j2 : SpanFeatureComponent (atomOwner ⟨3272,by decide⟩) 125 (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3272_0_0v (by simp) n3272_0_0t2
private theorem n3272_0_0j3 : SpanFeatureComponent (atomOwner ⟨3272,by decide⟩) 125 (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3272_0_0v (by simp) n3272_0_0t3
private theorem n3272_0_0j5 : SpanFeatureComponent (atomOwner ⟨3272,by decide⟩) 125 (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3272_0_0v (by simp) n3272_0_0t5
private theorem n3272_0_0j6 : SpanFeatureComponent (atomOwner ⟨3272,by decide⟩) 125 (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3272_0_0v (fun _ => activeSpan125) n3272_0_0t6
private theorem n3272_0_0j7 : SpanFeatureComponent (atomOwner ⟨3272,by decide⟩) 125 (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3272_0_0v (by simp) n3272_0_0t7
private theorem n3272_0_0j8 : SpanFeatureComponent (atomOwner ⟨3272,by decide⟩) 125 (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3272_0_0v (by simp) n3272_0_0t8
private theorem n3272_0_0j9 : SpanFeatureComponent (atomOwner ⟨3272,by decide⟩) 125 (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3272_0_0v (by simp) n3272_0_0t9
private theorem n3272_0_0j4 : SpanFeatureComponent (atomOwner ⟨3272,by decide⟩) 125 (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3272_valid endpointValue3273_valid endpointPass3272_4
private theorem n3272_0_0j10 : SpanFeatureComponent (atomOwner ⟨3272,by decide⟩) 125 (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3272_valid endpointValue3273_valid endpointPass3272_10
theorem atomReplay3272 : Numerics.SpanFeatureBounds (atomOwner ⟨3272,by decide⟩) (atomSpan ⟨3272,by decide⟩) (atomLeft ⟨3272,by decide⟩) (atomRight ⟨3272,by decide⟩) := by
  have hs : atomSpan ⟨3272,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3272,by decide⟩ = (⟨1135956155,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3272,by decide⟩ = (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3272_0_0j0
  · exact n3272_0_0j1
  · exact n3272_0_0j2
  · exact n3272_0_0j3
  · exact n3272_0_0j4
  · exact n3272_0_0j5
  · exact n3272_0_0j6
  · exact n3272_0_0j7
  · exact n3272_0_0j8
  · exact n3272_0_0j9
  · exact n3272_0_0j10
private theorem n3273_0_0j0 : SpanFeatureComponent (atomOwner ⟨3273,by decide⟩) 125 (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) (⟨42073731,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3273_0_0v (by simp) n3273_0_0t0
private theorem n3273_0_0j1 : SpanFeatureComponent (atomOwner ⟨3273,by decide⟩) 125 (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) (⟨42073731,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3273_0_0v (by simp) n3273_0_0t1
private theorem n3273_0_0j2 : SpanFeatureComponent (atomOwner ⟨3273,by decide⟩) 125 (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) (⟨42073731,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3273_0_0v (by simp) n3273_0_0t2
private theorem n3273_0_0j3 : SpanFeatureComponent (atomOwner ⟨3273,by decide⟩) 125 (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) (⟨42073731,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3273_0_0v (by simp) n3273_0_0t3
private theorem n3273_0_0j5 : SpanFeatureComponent (atomOwner ⟨3273,by decide⟩) 125 (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) (⟨42073731,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3273_0_0v (by simp) n3273_0_0t5
private theorem n3273_0_0j6 : SpanFeatureComponent (atomOwner ⟨3273,by decide⟩) 125 (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) (⟨42073731,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3273_0_0v (fun _ => activeSpan125) n3273_0_0t6
private theorem n3273_0_0j7 : SpanFeatureComponent (atomOwner ⟨3273,by decide⟩) 125 (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) (⟨42073731,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3273_0_0v (by simp) n3273_0_0t7
private theorem n3273_0_0j8 : SpanFeatureComponent (atomOwner ⟨3273,by decide⟩) 125 (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) (⟨42073731,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3273_0_0v (by simp) n3273_0_0t8
private theorem n3273_0_0j9 : SpanFeatureComponent (atomOwner ⟨3273,by decide⟩) 125 (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) (⟨42073731,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3273_0_0v (by simp) n3273_0_0t9
private theorem n3273_0_0j4 : SpanFeatureComponent (atomOwner ⟨3273,by decide⟩) 125 (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) (⟨42073731,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3273_valid endpointValue3274_valid endpointPass3273_4
private theorem n3273_0_0j10 : SpanFeatureComponent (atomOwner ⟨3273,by decide⟩) 125 (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) (⟨42073731,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3273_valid endpointValue3274_valid endpointPass3273_10
theorem atomReplay3273 : Numerics.SpanFeatureBounds (atomOwner ⟨3273,by decide⟩) (atomSpan ⟨3273,by decide⟩) (atomLeft ⟨3273,by decide⟩) (atomRight ⟨3273,by decide⟩) := by
  have hs : atomSpan ⟨3273,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3273,by decide⟩ = (⟨3549916997,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3273,by decide⟩ = (⟨42073731,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3273_0_0j0
  · exact n3273_0_0j1
  · exact n3273_0_0j2
  · exact n3273_0_0j3
  · exact n3273_0_0j4
  · exact n3273_0_0j5
  · exact n3273_0_0j6
  · exact n3273_0_0j7
  · exact n3273_0_0j8
  · exact n3273_0_0j9
  · exact n3273_0_0j10
private theorem n3274_0_0j0 : SpanFeatureComponent (atomOwner ⟨3274,by decide⟩) 125 (⟨42073731,67108864,by decide,by decide⟩ : ℚ) (⟨55469143,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3274_0_0v (by simp) n3274_0_0t0
private theorem n3274_0_0j1 : SpanFeatureComponent (atomOwner ⟨3274,by decide⟩) 125 (⟨42073731,67108864,by decide,by decide⟩ : ℚ) (⟨55469143,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3274_0_0v (by simp) n3274_0_0t1
private theorem n3274_0_0j2 : SpanFeatureComponent (atomOwner ⟨3274,by decide⟩) 125 (⟨42073731,67108864,by decide,by decide⟩ : ℚ) (⟨55469143,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3274_0_0v (by simp) n3274_0_0t2
private theorem n3274_0_0j3 : SpanFeatureComponent (atomOwner ⟨3274,by decide⟩) 125 (⟨42073731,67108864,by decide,by decide⟩ : ℚ) (⟨55469143,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3274_0_0v (by simp) n3274_0_0t3
private theorem n3274_0_0j5 : SpanFeatureComponent (atomOwner ⟨3274,by decide⟩) 125 (⟨42073731,67108864,by decide,by decide⟩ : ℚ) (⟨55469143,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3274_0_0v (by simp) n3274_0_0t5
private theorem n3274_0_0j6 : SpanFeatureComponent (atomOwner ⟨3274,by decide⟩) 125 (⟨42073731,67108864,by decide,by decide⟩ : ℚ) (⟨55469143,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3274_0_0v (fun _ => activeSpan125) n3274_0_0t6
private theorem n3274_0_0j7 : SpanFeatureComponent (atomOwner ⟨3274,by decide⟩) 125 (⟨42073731,67108864,by decide,by decide⟩ : ℚ) (⟨55469143,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3274_0_0v (by simp) n3274_0_0t7
private theorem n3274_0_0j8 : SpanFeatureComponent (atomOwner ⟨3274,by decide⟩) 125 (⟨42073731,67108864,by decide,by decide⟩ : ℚ) (⟨55469143,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3274_0_0v (by simp) n3274_0_0t8
private theorem n3274_0_0j9 : SpanFeatureComponent (atomOwner ⟨3274,by decide⟩) 125 (⟨42073731,67108864,by decide,by decide⟩ : ℚ) (⟨55469143,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3274_0_0v (by simp) n3274_0_0t9
private theorem n3274_0_0j4 : SpanFeatureComponent (atomOwner ⟨3274,by decide⟩) 125 (⟨42073731,67108864,by decide,by decide⟩ : ℚ) (⟨55469143,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3274_valid endpointValue3275_valid endpointPass3274_4
private theorem n3274_0_0j10 : SpanFeatureComponent (atomOwner ⟨3274,by decide⟩) 125 (⟨42073731,67108864,by decide,by decide⟩ : ℚ) (⟨55469143,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3274_valid endpointValue3275_valid endpointPass3274_10
theorem atomReplay3274 : Numerics.SpanFeatureBounds (atomOwner ⟨3274,by decide⟩) (atomSpan ⟨3274,by decide⟩) (atomLeft ⟨3274,by decide⟩) (atomRight ⟨3274,by decide⟩) := by
  have hs : atomSpan ⟨3274,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3274,by decide⟩ = (⟨42073731,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3274,by decide⟩ = (⟨55469143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3274_0_0j0
  · exact n3274_0_0j1
  · exact n3274_0_0j2
  · exact n3274_0_0j3
  · exact n3274_0_0j4
  · exact n3274_0_0j5
  · exact n3274_0_0j6
  · exact n3274_0_0j7
  · exact n3274_0_0j8
  · exact n3274_0_0j9
  · exact n3274_0_0j10
private theorem n3275_0_0j0 : SpanFeatureComponent (atomOwner ⟨3275,by decide⟩) 125 (⟨55469143,88473600,by decide,by decide⟩ : ℚ) (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3275_0_0v (by simp) n3275_0_0t0
private theorem n3275_0_0j1 : SpanFeatureComponent (atomOwner ⟨3275,by decide⟩) 125 (⟨55469143,88473600,by decide,by decide⟩ : ℚ) (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3275_0_0v (by simp) n3275_0_0t1
private theorem n3275_0_0j2 : SpanFeatureComponent (atomOwner ⟨3275,by decide⟩) 125 (⟨55469143,88473600,by decide,by decide⟩ : ℚ) (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3275_0_0v (by simp) n3275_0_0t2
private theorem n3275_0_0j3 : SpanFeatureComponent (atomOwner ⟨3275,by decide⟩) 125 (⟨55469143,88473600,by decide,by decide⟩ : ℚ) (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3275_0_0v (by simp) n3275_0_0t3
private theorem n3275_0_0j5 : SpanFeatureComponent (atomOwner ⟨3275,by decide⟩) 125 (⟨55469143,88473600,by decide,by decide⟩ : ℚ) (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3275_0_0v (by simp) n3275_0_0t5
private theorem n3275_0_0j6 : SpanFeatureComponent (atomOwner ⟨3275,by decide⟩) 125 (⟨55469143,88473600,by decide,by decide⟩ : ℚ) (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3275_0_0v (fun _ => activeSpan125) n3275_0_0t6
private theorem n3275_0_0j7 : SpanFeatureComponent (atomOwner ⟨3275,by decide⟩) 125 (⟨55469143,88473600,by decide,by decide⟩ : ℚ) (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3275_0_0v (by simp) n3275_0_0t7
private theorem n3275_0_0j8 : SpanFeatureComponent (atomOwner ⟨3275,by decide⟩) 125 (⟨55469143,88473600,by decide,by decide⟩ : ℚ) (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3275_0_0v (by simp) n3275_0_0t8
private theorem n3275_0_0j9 : SpanFeatureComponent (atomOwner ⟨3275,by decide⟩) 125 (⟨55469143,88473600,by decide,by decide⟩ : ℚ) (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3275_0_0v (by simp) n3275_0_0t9
private theorem n3275_0_0j4 : SpanFeatureComponent (atomOwner ⟨3275,by decide⟩) 125 (⟨55469143,88473600,by decide,by decide⟩ : ℚ) (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3275_valid endpointValue3276_valid endpointPass3275_4
private theorem n3275_0_0j10 : SpanFeatureComponent (atomOwner ⟨3275,by decide⟩) 125 (⟨55469143,88473600,by decide,by decide⟩ : ℚ) (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3275_valid endpointValue3276_valid endpointPass3275_10
theorem atomReplay3275 : Numerics.SpanFeatureBounds (atomOwner ⟨3275,by decide⟩) (atomSpan ⟨3275,by decide⟩) (atomLeft ⟨3275,by decide⟩) (atomRight ⟨3275,by decide⟩) := by
  have hs : atomSpan ⟨3275,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3275,by decide⟩ = (⟨55469143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3275,by decide⟩ = (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3275_0_0j0
  · exact n3275_0_0j1
  · exact n3275_0_0j2
  · exact n3275_0_0j3
  · exact n3275_0_0j4
  · exact n3275_0_0j5
  · exact n3275_0_0j6
  · exact n3275_0_0j7
  · exact n3275_0_0j8
  · exact n3275_0_0j9
  · exact n3275_0_0j10
private theorem n3276_0_0j0 : SpanFeatureComponent (atomOwner ⟨3276,by decide⟩) 125 (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) (⟨5259457,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3276_0_0v (by simp) n3276_0_0t0
private theorem n3276_0_0j1 : SpanFeatureComponent (atomOwner ⟨3276,by decide⟩) 125 (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) (⟨5259457,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3276_0_0v (by simp) n3276_0_0t1
private theorem n3276_0_0j2 : SpanFeatureComponent (atomOwner ⟨3276,by decide⟩) 125 (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) (⟨5259457,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3276_0_0v (by simp) n3276_0_0t2
private theorem n3276_0_0j3 : SpanFeatureComponent (atomOwner ⟨3276,by decide⟩) 125 (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) (⟨5259457,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3276_0_0v (by simp) n3276_0_0t3
private theorem n3276_0_0j5 : SpanFeatureComponent (atomOwner ⟨3276,by decide⟩) 125 (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) (⟨5259457,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3276_0_0v (by simp) n3276_0_0t5
private theorem n3276_0_0j6 : SpanFeatureComponent (atomOwner ⟨3276,by decide⟩) 125 (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) (⟨5259457,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3276_0_0v (fun _ => activeSpan125) n3276_0_0t6
private theorem n3276_0_0j7 : SpanFeatureComponent (atomOwner ⟨3276,by decide⟩) 125 (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) (⟨5259457,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3276_0_0v (by simp) n3276_0_0t7
private theorem n3276_0_0j8 : SpanFeatureComponent (atomOwner ⟨3276,by decide⟩) 125 (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) (⟨5259457,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3276_0_0v (by simp) n3276_0_0t8
private theorem n3276_0_0j9 : SpanFeatureComponent (atomOwner ⟨3276,by decide⟩) 125 (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) (⟨5259457,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3276_0_0v (by simp) n3276_0_0t9
private theorem n3276_0_0j4 : SpanFeatureComponent (atomOwner ⟨3276,by decide⟩) 125 (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) (⟨5259457,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3276_valid endpointValue3277_valid endpointPass3276_4
private theorem n3276_0_0j10 : SpanFeatureComponent (atomOwner ⟨3276,by decide⟩) 125 (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) (⟨5259457,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3276_valid endpointValue3277_valid endpointPass3276_10
theorem atomReplay3276 : Numerics.SpanFeatureBounds (atomOwner ⟨3276,by decide⟩) (atomSpan ⟨3276,by decide⟩) (atomLeft ⟨3276,by decide⟩) (atomRight ⟨3276,by decide⟩) := by
  have hs : atomSpan ⟨3276,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3276,by decide⟩ = (⟨28400634343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3276,by decide⟩ = (⟨5259457,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3276_0_0j0
  · exact n3276_0_0j1
  · exact n3276_0_0j2
  · exact n3276_0_0j3
  · exact n3276_0_0j4
  · exact n3276_0_0j5
  · exact n3276_0_0j6
  · exact n3276_0_0j7
  · exact n3276_0_0j8
  · exact n3276_0_0j9
  · exact n3276_0_0j10
private theorem n3277_0_0j0 : SpanFeatureComponent (atomOwner ⟨3277,by decide⟩) 125 (⟨5259457,8388608,by decide,by decide⟩ : ℚ) (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3277_0_0v (by simp) n3277_0_0t0
private theorem n3277_0_0j1 : SpanFeatureComponent (atomOwner ⟨3277,by decide⟩) 125 (⟨5259457,8388608,by decide,by decide⟩ : ℚ) (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3277_0_0v (by simp) n3277_0_0t1
private theorem n3277_0_0j2 : SpanFeatureComponent (atomOwner ⟨3277,by decide⟩) 125 (⟨5259457,8388608,by decide,by decide⟩ : ℚ) (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3277_0_0v (by simp) n3277_0_0t2
private theorem n3277_0_0j3 : SpanFeatureComponent (atomOwner ⟨3277,by decide⟩) 125 (⟨5259457,8388608,by decide,by decide⟩ : ℚ) (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3277_0_0v (by simp) n3277_0_0t3
private theorem n3277_0_0j5 : SpanFeatureComponent (atomOwner ⟨3277,by decide⟩) 125 (⟨5259457,8388608,by decide,by decide⟩ : ℚ) (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3277_0_0v (by simp) n3277_0_0t5
private theorem n3277_0_0j6 : SpanFeatureComponent (atomOwner ⟨3277,by decide⟩) 125 (⟨5259457,8388608,by decide,by decide⟩ : ℚ) (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3277_0_0v (fun _ => activeSpan125) n3277_0_0t6
private theorem n3277_0_0j7 : SpanFeatureComponent (atomOwner ⟨3277,by decide⟩) 125 (⟨5259457,8388608,by decide,by decide⟩ : ℚ) (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3277_0_0v (by simp) n3277_0_0t7
private theorem n3277_0_0j8 : SpanFeatureComponent (atomOwner ⟨3277,by decide⟩) 125 (⟨5259457,8388608,by decide,by decide⟩ : ℚ) (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3277_0_0v (by simp) n3277_0_0t8
private theorem n3277_0_0j9 : SpanFeatureComponent (atomOwner ⟨3277,by decide⟩) 125 (⟨5259457,8388608,by decide,by decide⟩ : ℚ) (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3277_0_0v (by simp) n3277_0_0t9
private theorem n3277_0_0j4 : SpanFeatureComponent (atomOwner ⟨3277,by decide⟩) 125 (⟨5259457,8388608,by decide,by decide⟩ : ℚ) (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3277_valid endpointValue3278_valid endpointPass3277_4
private theorem n3277_0_0j10 : SpanFeatureComponent (atomOwner ⟨3277,by decide⟩) 125 (⟨5259457,8388608,by decide,by decide⟩ : ℚ) (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3277_valid endpointValue3278_valid endpointPass3277_10
theorem atomReplay3277 : Numerics.SpanFeatureBounds (atomOwner ⟨3277,by decide⟩) (atomSpan ⟨3277,by decide⟩) (atomLeft ⟨3277,by decide⟩) (atomRight ⟨3277,by decide⟩) := by
  have hs : atomSpan ⟨3277,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3277,by decide⟩ = (⟨5259457,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3277,by decide⟩ = (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3277_0_0j0
  · exact n3277_0_0j1
  · exact n3277_0_0j2
  · exact n3277_0_0j3
  · exact n3277_0_0j4
  · exact n3277_0_0j5
  · exact n3277_0_0j6
  · exact n3277_0_0j7
  · exact n3277_0_0j8
  · exact n3277_0_0j9
  · exact n3277_0_0j10
private theorem n3278_0_0j0 : SpanFeatureComponent (atomOwner ⟨3278,by decide⟩) 125 (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) (⟨88756049,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3278_0_0v (by simp) n3278_0_0t0
private theorem n3278_0_0j1 : SpanFeatureComponent (atomOwner ⟨3278,by decide⟩) 125 (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) (⟨88756049,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3278_0_0v (by simp) n3278_0_0t1
private theorem n3278_0_0j2 : SpanFeatureComponent (atomOwner ⟨3278,by decide⟩) 125 (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) (⟨88756049,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3278_0_0v (by simp) n3278_0_0t2
private theorem n3278_0_0j3 : SpanFeatureComponent (atomOwner ⟨3278,by decide⟩) 125 (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) (⟨88756049,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3278_0_0v (by simp) n3278_0_0t3
private theorem n3278_0_0j5 : SpanFeatureComponent (atomOwner ⟨3278,by decide⟩) 125 (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) (⟨88756049,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3278_0_0v (by simp) n3278_0_0t5
private theorem n3278_0_0j6 : SpanFeatureComponent (atomOwner ⟨3278,by decide⟩) 125 (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) (⟨88756049,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3278_0_0v (fun _ => activeSpan125) n3278_0_0t6
private theorem n3278_0_0j7 : SpanFeatureComponent (atomOwner ⟨3278,by decide⟩) 125 (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) (⟨88756049,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3278_0_0v (by simp) n3278_0_0t7
private theorem n3278_0_0j8 : SpanFeatureComponent (atomOwner ⟨3278,by decide⟩) 125 (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) (⟨88756049,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3278_0_0v (by simp) n3278_0_0t8
private theorem n3278_0_0j9 : SpanFeatureComponent (atomOwner ⟨3278,by decide⟩) 125 (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) (⟨88756049,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3278_0_0v (by simp) n3278_0_0t9
private theorem n3278_0_0j4 : SpanFeatureComponent (atomOwner ⟨3278,by decide⟩) 125 (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) (⟨88756049,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3278_valid endpointValue3279_valid endpointPass3278_4
private theorem n3278_0_0j10 : SpanFeatureComponent (atomOwner ⟨3278,by decide⟩) 125 (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) (⟨88756049,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3278_valid endpointValue3279_valid endpointPass3278_10
theorem atomReplay3278 : Numerics.SpanFeatureBounds (atomOwner ⟨3278,by decide⟩) (atomSpan ⟨3278,by decide⟩) (atomLeft ⟨3278,by decide⟩) (atomRight ⟨3278,by decide⟩) := by
  have hs : atomSpan ⟨3278,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3278,by decide⟩ = (⟨28401501581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3278,by decide⟩ = (⟨88756049,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3278_0_0j0
  · exact n3278_0_0j1
  · exact n3278_0_0j2
  · exact n3278_0_0j3
  · exact n3278_0_0j4
  · exact n3278_0_0j5
  · exact n3278_0_0j6
  · exact n3278_0_0j7
  · exact n3278_0_0j8
  · exact n3278_0_0j9
  · exact n3278_0_0j10
private theorem n3279_0_0j0 : SpanFeatureComponent (atomOwner ⟨3279,by decide⟩) 125 (⟨88756049,141557760,by decide,by decide⟩ : ℚ) (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3279_0_0v (by simp) n3279_0_0t0
private theorem n3279_0_0j1 : SpanFeatureComponent (atomOwner ⟨3279,by decide⟩) 125 (⟨88756049,141557760,by decide,by decide⟩ : ℚ) (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3279_0_0v (by simp) n3279_0_0t1
private theorem n3279_0_0j2 : SpanFeatureComponent (atomOwner ⟨3279,by decide⟩) 125 (⟨88756049,141557760,by decide,by decide⟩ : ℚ) (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3279_0_0v (by simp) n3279_0_0t2
private theorem n3279_0_0j3 : SpanFeatureComponent (atomOwner ⟨3279,by decide⟩) 125 (⟨88756049,141557760,by decide,by decide⟩ : ℚ) (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3279_0_0v (by simp) n3279_0_0t3
private theorem n3279_0_0j5 : SpanFeatureComponent (atomOwner ⟨3279,by decide⟩) 125 (⟨88756049,141557760,by decide,by decide⟩ : ℚ) (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3279_0_0v (by simp) n3279_0_0t5
private theorem n3279_0_0j6 : SpanFeatureComponent (atomOwner ⟨3279,by decide⟩) 125 (⟨88756049,141557760,by decide,by decide⟩ : ℚ) (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3279_0_0v (fun _ => activeSpan125) n3279_0_0t6
private theorem n3279_0_0j7 : SpanFeatureComponent (atomOwner ⟨3279,by decide⟩) 125 (⟨88756049,141557760,by decide,by decide⟩ : ℚ) (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3279_0_0v (by simp) n3279_0_0t7
private theorem n3279_0_0j8 : SpanFeatureComponent (atomOwner ⟨3279,by decide⟩) 125 (⟨88756049,141557760,by decide,by decide⟩ : ℚ) (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3279_0_0v (by simp) n3279_0_0t8
private theorem n3279_0_0j9 : SpanFeatureComponent (atomOwner ⟨3279,by decide⟩) 125 (⟨88756049,141557760,by decide,by decide⟩ : ℚ) (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3279_0_0v (by simp) n3279_0_0t9
private theorem n3279_0_0j4 : SpanFeatureComponent (atomOwner ⟨3279,by decide⟩) 125 (⟨88756049,141557760,by decide,by decide⟩ : ℚ) (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3279_valid endpointValue3280_valid endpointPass3279_4
private theorem n3279_0_0j10 : SpanFeatureComponent (atomOwner ⟨3279,by decide⟩) 125 (⟨88756049,141557760,by decide,by decide⟩ : ℚ) (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3279_valid endpointValue3280_valid endpointPass3279_10
theorem atomReplay3279 : Numerics.SpanFeatureBounds (atomOwner ⟨3279,by decide⟩) (atomSpan ⟨3279,by decide⟩) (atomLeft ⟨3279,by decide⟩) (atomRight ⟨3279,by decide⟩) := by
  have hs : atomSpan ⟨3279,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3279,by decide⟩ = (⟨88756049,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3279,by decide⟩ = (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3279_0_0j0
  · exact n3279_0_0j1
  · exact n3279_0_0j2
  · exact n3279_0_0j3
  · exact n3279_0_0j4
  · exact n3279_0_0j5
  · exact n3279_0_0j6
  · exact n3279_0_0j7
  · exact n3279_0_0j8
  · exact n3279_0_0j9
  · exact n3279_0_0j10
private theorem n3280_0_0j0 : SpanFeatureComponent (atomOwner ⟨3280,by decide⟩) 125 (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3280_0_0v (by simp) n3280_0_0t0
private theorem n3280_0_0j1 : SpanFeatureComponent (atomOwner ⟨3280,by decide⟩) 125 (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3280_0_0v (by simp) n3280_0_0t1
private theorem n3280_0_0j2 : SpanFeatureComponent (atomOwner ⟨3280,by decide⟩) 125 (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3280_0_0v (by simp) n3280_0_0t2
private theorem n3280_0_0j3 : SpanFeatureComponent (atomOwner ⟨3280,by decide⟩) 125 (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3280_0_0v (by simp) n3280_0_0t3
private theorem n3280_0_0j5 : SpanFeatureComponent (atomOwner ⟨3280,by decide⟩) 125 (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3280_0_0v (by simp) n3280_0_0t5
private theorem n3280_0_0j6 : SpanFeatureComponent (atomOwner ⟨3280,by decide⟩) 125 (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3280_0_0v (fun _ => activeSpan125) n3280_0_0t6
private theorem n3280_0_0j7 : SpanFeatureComponent (atomOwner ⟨3280,by decide⟩) 125 (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3280_0_0v (by simp) n3280_0_0t7
private theorem n3280_0_0j8 : SpanFeatureComponent (atomOwner ⟨3280,by decide⟩) 125 (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3280_0_0v (by simp) n3280_0_0t8
private theorem n3280_0_0j9 : SpanFeatureComponent (atomOwner ⟨3280,by decide⟩) 125 (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3280_0_0v (by simp) n3280_0_0t9
private theorem n3280_0_0j4 : SpanFeatureComponent (atomOwner ⟨3280,by decide⟩) 125 (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3280_valid endpointValue3281_valid endpointPass3280_4
private theorem n3280_0_0j10 : SpanFeatureComponent (atomOwner ⟨3280,by decide⟩) 125 (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3280_valid endpointValue3281_valid endpointPass3280_10
theorem atomReplay3280 : Numerics.SpanFeatureBounds (atomOwner ⟨3280,by decide⟩) (atomSpan ⟨3280,by decide⟩) (atomLeft ⟨3280,by decide⟩) (atomRight ⟨3280,by decide⟩) := by
  have hs : atomSpan ⟨3280,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3280,by decide⟩ = (⟨1051939633,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3280,by decide⟩ = (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3280_0_0j0
  · exact n3280_0_0j1
  · exact n3280_0_0j2
  · exact n3280_0_0j3
  · exact n3280_0_0j4
  · exact n3280_0_0j5
  · exact n3280_0_0j6
  · exact n3280_0_0j7
  · exact n3280_0_0j8
  · exact n3280_0_0j9
  · exact n3280_0_0j10
private theorem n3281_0_0j0 : SpanFeatureComponent (atomOwner ⟨3281,by decide⟩) 125 (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3281_0_0v (by simp) n3281_0_0t0
private theorem n3281_0_0j1 : SpanFeatureComponent (atomOwner ⟨3281,by decide⟩) 125 (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3281_0_0v (by simp) n3281_0_0t1
private theorem n3281_0_0j2 : SpanFeatureComponent (atomOwner ⟨3281,by decide⟩) 125 (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3281_0_0v (by simp) n3281_0_0t2
private theorem n3281_0_0j3 : SpanFeatureComponent (atomOwner ⟨3281,by decide⟩) 125 (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3281_0_0v (by simp) n3281_0_0t3
private theorem n3281_0_0j5 : SpanFeatureComponent (atomOwner ⟨3281,by decide⟩) 125 (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3281_0_0v (by simp) n3281_0_0t5
private theorem n3281_0_0j6 : SpanFeatureComponent (atomOwner ⟨3281,by decide⟩) 125 (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3281_0_0v (fun _ => activeSpan125) n3281_0_0t6
private theorem n3281_0_0j7 : SpanFeatureComponent (atomOwner ⟨3281,by decide⟩) 125 (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3281_0_0v (by simp) n3281_0_0t7
private theorem n3281_0_0j8 : SpanFeatureComponent (atomOwner ⟨3281,by decide⟩) 125 (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3281_0_0v (by simp) n3281_0_0t8
private theorem n3281_0_0j9 : SpanFeatureComponent (atomOwner ⟨3281,by decide⟩) 125 (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3281_0_0v (by simp) n3281_0_0t9
private theorem n3281_0_0j4 : SpanFeatureComponent (atomOwner ⟨3281,by decide⟩) 125 (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3281_valid endpointValue3282_valid endpointPass3281_4
private theorem n3281_0_0j10 : SpanFeatureComponent (atomOwner ⟨3281,by decide⟩) 125 (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3281_valid endpointValue3282_valid endpointPass3281_10
theorem atomReplay3281 : Numerics.SpanFeatureBounds (atomOwner ⟨3281,by decide⟩) (atomSpan ⟨3281,by decide⟩) (atomLeft ⟨3281,by decide⟩) (atomRight ⟨3281,by decide⟩) := by
  have hs : atomSpan ⟨3281,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3281,by decide⟩ = (⟨3550350601,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3281,by decide⟩ = (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3281_0_0j0
  · exact n3281_0_0j1
  · exact n3281_0_0j2
  · exact n3281_0_0j3
  · exact n3281_0_0j4
  · exact n3281_0_0j5
  · exact n3281_0_0j6
  · exact n3281_0_0j7
  · exact n3281_0_0j8
  · exact n3281_0_0j9
  · exact n3281_0_0j10
private theorem n3282_0_0j0 : SpanFeatureComponent (atomOwner ⟨3282,by decide⟩) 125 (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) (⟨256833,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3282_0_0v (by simp) n3282_0_0t0
private theorem n3282_0_0j1 : SpanFeatureComponent (atomOwner ⟨3282,by decide⟩) 125 (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) (⟨256833,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3282_0_0v (by simp) n3282_0_0t1
private theorem n3282_0_0j2 : SpanFeatureComponent (atomOwner ⟨3282,by decide⟩) 125 (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) (⟨256833,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3282_0_0v (by simp) n3282_0_0t2
private theorem n3282_0_0j3 : SpanFeatureComponent (atomOwner ⟨3282,by decide⟩) 125 (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) (⟨256833,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3282_0_0v (by simp) n3282_0_0t3
private theorem n3282_0_0j5 : SpanFeatureComponent (atomOwner ⟨3282,by decide⟩) 125 (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) (⟨256833,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3282_0_0v (by simp) n3282_0_0t5
private theorem n3282_0_0j6 : SpanFeatureComponent (atomOwner ⟨3282,by decide⟩) 125 (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) (⟨256833,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3282_0_0v (fun _ => activeSpan125) n3282_0_0t6
private theorem n3282_0_0j7 : SpanFeatureComponent (atomOwner ⟨3282,by decide⟩) 125 (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) (⟨256833,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3282_0_0v (by simp) n3282_0_0t7
private theorem n3282_0_0j8 : SpanFeatureComponent (atomOwner ⟨3282,by decide⟩) 125 (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) (⟨256833,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3282_0_0v (by simp) n3282_0_0t8
private theorem n3282_0_0j9 : SpanFeatureComponent (atomOwner ⟨3282,by decide⟩) 125 (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) (⟨256833,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3282_0_0v (by simp) n3282_0_0t9
private theorem n3282_0_0j4 : SpanFeatureComponent (atomOwner ⟨3282,by decide⟩) 125 (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) (⟨256833,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3282_valid endpointValue3283_valid endpointPass3282_4
private theorem n3282_0_0j10 : SpanFeatureComponent (atomOwner ⟨3282,by decide⟩) 125 (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) (⟨256833,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3282_valid endpointValue3283_valid endpointPass3282_10
theorem atomReplay3282 : Numerics.SpanFeatureBounds (atomOwner ⟨3282,by decide⟩) (atomSpan ⟨3282,by decide⟩) (atomLeft ⟨3282,by decide⟩) (atomRight ⟨3282,by decide⟩) := by
  have hs : atomSpan ⟨3282,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3282,by decide⟩ = (⟨1136129593,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3282,by decide⟩ = (⟨256833,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3282_0_0j0
  · exact n3282_0_0j1
  · exact n3282_0_0j2
  · exact n3282_0_0j3
  · exact n3282_0_0j4
  · exact n3282_0_0j5
  · exact n3282_0_0j6
  · exact n3282_0_0j7
  · exact n3282_0_0j8
  · exact n3282_0_0j9
  · exact n3282_0_0j10
private theorem n3283_0_0j0 : SpanFeatureComponent (atomOwner ⟨3283,by decide⟩) 125 (⟨256833,409600,by decide,by decide⟩ : ℚ) (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3283_0_0v (by simp) n3283_0_0t0
private theorem n3283_0_0j1 : SpanFeatureComponent (atomOwner ⟨3283,by decide⟩) 125 (⟨256833,409600,by decide,by decide⟩ : ℚ) (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3283_0_0v (by simp) n3283_0_0t1
private theorem n3283_0_0j2 : SpanFeatureComponent (atomOwner ⟨3283,by decide⟩) 125 (⟨256833,409600,by decide,by decide⟩ : ℚ) (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3283_0_0v (by simp) n3283_0_0t2
private theorem n3283_0_0j3 : SpanFeatureComponent (atomOwner ⟨3283,by decide⟩) 125 (⟨256833,409600,by decide,by decide⟩ : ℚ) (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3283_0_0v (by simp) n3283_0_0t3
private theorem n3283_0_0j5 : SpanFeatureComponent (atomOwner ⟨3283,by decide⟩) 125 (⟨256833,409600,by decide,by decide⟩ : ℚ) (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3283_0_0v (by simp) n3283_0_0t5
private theorem n3283_0_0j6 : SpanFeatureComponent (atomOwner ⟨3283,by decide⟩) 125 (⟨256833,409600,by decide,by decide⟩ : ℚ) (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3283_0_0v (fun _ => activeSpan125) n3283_0_0t6
private theorem n3283_0_0j7 : SpanFeatureComponent (atomOwner ⟨3283,by decide⟩) 125 (⟨256833,409600,by decide,by decide⟩ : ℚ) (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3283_0_0v (by simp) n3283_0_0t7
private theorem n3283_0_0j8 : SpanFeatureComponent (atomOwner ⟨3283,by decide⟩) 125 (⟨256833,409600,by decide,by decide⟩ : ℚ) (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3283_0_0v (by simp) n3283_0_0t8
private theorem n3283_0_0j9 : SpanFeatureComponent (atomOwner ⟨3283,by decide⟩) 125 (⟨256833,409600,by decide,by decide⟩ : ℚ) (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3283_0_0v (by simp) n3283_0_0t9
private theorem n3283_0_0j4 : SpanFeatureComponent (atomOwner ⟨3283,by decide⟩) 125 (⟨256833,409600,by decide,by decide⟩ : ℚ) (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3283_valid endpointValue3284_valid endpointPass3283_4
private theorem n3283_0_0j10 : SpanFeatureComponent (atomOwner ⟨3283,by decide⟩) 125 (⟨256833,409600,by decide,by decide⟩ : ℚ) (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3283_valid endpointValue3284_valid endpointPass3283_10
theorem atomReplay3283 : Numerics.SpanFeatureBounds (atomOwner ⟨3283,by decide⟩) (atomSpan ⟨3283,by decide⟩) (atomLeft ⟨3283,by decide⟩) (atomRight ⟨3283,by decide⟩) := by
  have hs : atomSpan ⟨3283,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3283,by decide⟩ = (⟨256833,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3283,by decide⟩ = (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3283_0_0j0
  · exact n3283_0_0j1
  · exact n3283_0_0j2
  · exact n3283_0_0j3
  · exact n3283_0_0j4
  · exact n3283_0_0j5
  · exact n3283_0_0j6
  · exact n3283_0_0j7
  · exact n3283_0_0j8
  · exact n3283_0_0j9
  · exact n3283_0_0j10
private theorem n3284_0_0j0 : SpanFeatureComponent (atomOwner ⟨3284,by decide⟩) 125 (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3284_0_0v (by simp) n3284_0_0t0
private theorem n3284_0_0j1 : SpanFeatureComponent (atomOwner ⟨3284,by decide⟩) 125 (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3284_0_0v (by simp) n3284_0_0t1
private theorem n3284_0_0j2 : SpanFeatureComponent (atomOwner ⟨3284,by decide⟩) 125 (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3284_0_0v (by simp) n3284_0_0t2
private theorem n3284_0_0j3 : SpanFeatureComponent (atomOwner ⟨3284,by decide⟩) 125 (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3284_0_0v (by simp) n3284_0_0t3
private theorem n3284_0_0j5 : SpanFeatureComponent (atomOwner ⟨3284,by decide⟩) 125 (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3284_0_0v (by simp) n3284_0_0t5
private theorem n3284_0_0j6 : SpanFeatureComponent (atomOwner ⟨3284,by decide⟩) 125 (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3284_0_0v (fun _ => activeSpan125) n3284_0_0t6
private theorem n3284_0_0j7 : SpanFeatureComponent (atomOwner ⟨3284,by decide⟩) 125 (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3284_0_0v (by simp) n3284_0_0t7
private theorem n3284_0_0j8 : SpanFeatureComponent (atomOwner ⟨3284,by decide⟩) 125 (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3284_0_0v (by simp) n3284_0_0t8
private theorem n3284_0_0j9 : SpanFeatureComponent (atomOwner ⟨3284,by decide⟩) 125 (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3284_0_0v (by simp) n3284_0_0t9
private theorem n3284_0_0j4 : SpanFeatureComponent (atomOwner ⟨3284,by decide⟩) 125 (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3284_valid endpointValue3285_valid endpointPass3284_4
private theorem n3284_0_0j10 : SpanFeatureComponent (atomOwner ⟨3284,by decide⟩) 125 (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3284_valid endpointValue3285_valid endpointPass3284_10
theorem atomReplay3284 : Numerics.SpanFeatureBounds (atomOwner ⟨3284,by decide⟩) (atomSpan ⟨3284,by decide⟩) (atomLeft ⟨3284,by decide⟩) (atomRight ⟨3284,by decide⟩) := by
  have hs : atomSpan ⟨3284,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3284,by decide⟩ = (⟨5680822147,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3284,by decide⟩ = (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3284_0_0j0
  · exact n3284_0_0j1
  · exact n3284_0_0j2
  · exact n3284_0_0j3
  · exact n3284_0_0j4
  · exact n3284_0_0j5
  · exact n3284_0_0j6
  · exact n3284_0_0j7
  · exact n3284_0_0j8
  · exact n3284_0_0j9
  · exact n3284_0_0j10
private theorem n3285_0_0j0 : SpanFeatureComponent (atomOwner ⟨3285,by decide⟩) 125 (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3285_0_0v (by simp) n3285_0_0t0
private theorem n3285_0_0j1 : SpanFeatureComponent (atomOwner ⟨3285,by decide⟩) 125 (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3285_0_0v (by simp) n3285_0_0t1
private theorem n3285_0_0j2 : SpanFeatureComponent (atomOwner ⟨3285,by decide⟩) 125 (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3285_0_0v (by simp) n3285_0_0t2
private theorem n3285_0_0j3 : SpanFeatureComponent (atomOwner ⟨3285,by decide⟩) 125 (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3285_0_0v (by simp) n3285_0_0t3
private theorem n3285_0_0j5 : SpanFeatureComponent (atomOwner ⟨3285,by decide⟩) 125 (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3285_0_0v (by simp) n3285_0_0t5
private theorem n3285_0_0j6 : SpanFeatureComponent (atomOwner ⟨3285,by decide⟩) 125 (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3285_0_0v (fun _ => activeSpan125) n3285_0_0t6
private theorem n3285_0_0j7 : SpanFeatureComponent (atomOwner ⟨3285,by decide⟩) 125 (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3285_0_0v (by simp) n3285_0_0t7
private theorem n3285_0_0j8 : SpanFeatureComponent (atomOwner ⟨3285,by decide⟩) 125 (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3285_0_0v (by simp) n3285_0_0t8
private theorem n3285_0_0j9 : SpanFeatureComponent (atomOwner ⟨3285,by decide⟩) 125 (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3285_0_0v (by simp) n3285_0_0t9
private theorem n3285_0_0j4 : SpanFeatureComponent (atomOwner ⟨3285,by decide⟩) 125 (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3285_valid endpointValue3286_valid endpointPass3285_4
private theorem n3285_0_0j10 : SpanFeatureComponent (atomOwner ⟨3285,by decide⟩) 125 (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3285_valid endpointValue3286_valid endpointPass3285_10
theorem atomReplay3285 : Numerics.SpanFeatureBounds (atomOwner ⟨3285,by decide⟩) (atomSpan ⟨3285,by decide⟩) (atomLeft ⟨3285,by decide⟩) (atomRight ⟨3285,by decide⟩) := by
  have hs : atomSpan ⟨3285,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3285,by decide⟩ = (⟨3550568327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3285,by decide⟩ = (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3285_0_0j0
  · exact n3285_0_0j1
  · exact n3285_0_0j2
  · exact n3285_0_0j3
  · exact n3285_0_0j4
  · exact n3285_0_0j5
  · exact n3285_0_0j6
  · exact n3285_0_0j7
  · exact n3285_0_0j8
  · exact n3285_0_0j9
  · exact n3285_0_0j10
private theorem n3286_0_0j0 : SpanFeatureComponent (atomOwner ⟨3286,by decide⟩) 125 (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) (⟨17753387,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3286_0_0v (by simp) n3286_0_0t0
private theorem n3286_0_0j1 : SpanFeatureComponent (atomOwner ⟨3286,by decide⟩) 125 (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) (⟨17753387,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3286_0_0v (by simp) n3286_0_0t1
private theorem n3286_0_0j2 : SpanFeatureComponent (atomOwner ⟨3286,by decide⟩) 125 (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) (⟨17753387,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3286_0_0v (by simp) n3286_0_0t2
private theorem n3286_0_0j3 : SpanFeatureComponent (atomOwner ⟨3286,by decide⟩) 125 (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) (⟨17753387,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3286_0_0v (by simp) n3286_0_0t3
private theorem n3286_0_0j5 : SpanFeatureComponent (atomOwner ⟨3286,by decide⟩) 125 (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) (⟨17753387,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3286_0_0v (by simp) n3286_0_0t5
private theorem n3286_0_0j6 : SpanFeatureComponent (atomOwner ⟨3286,by decide⟩) 125 (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) (⟨17753387,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3286_0_0v (fun _ => activeSpan125) n3286_0_0t6
private theorem n3286_0_0j7 : SpanFeatureComponent (atomOwner ⟨3286,by decide⟩) 125 (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) (⟨17753387,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3286_0_0v (by simp) n3286_0_0t7
private theorem n3286_0_0j8 : SpanFeatureComponent (atomOwner ⟨3286,by decide⟩) 125 (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) (⟨17753387,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3286_0_0v (by simp) n3286_0_0t8
private theorem n3286_0_0j9 : SpanFeatureComponent (atomOwner ⟨3286,by decide⟩) 125 (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) (⟨17753387,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3286_0_0v (by simp) n3286_0_0t9
private theorem n3286_0_0j4 : SpanFeatureComponent (atomOwner ⟨3286,by decide⟩) 125 (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) (⟨17753387,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3286_valid endpointValue3287_valid endpointPass3286_4
private theorem n3286_0_0j10 : SpanFeatureComponent (atomOwner ⟨3286,by decide⟩) 125 (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) (⟨17753387,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3286_valid endpointValue3287_valid endpointPass3286_10
theorem atomReplay3286 : Numerics.SpanFeatureBounds (atomOwner ⟨3286,by decide⟩) (atomSpan ⟨3286,by decide⟩) (atomLeft ⟨3286,by decide⟩) (atomRight ⟨3286,by decide⟩) := by
  have hs : atomSpan ⟨3286,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3286,by decide⟩ = (⟨1052036399,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3286,by decide⟩ = (⟨17753387,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3286_0_0j0
  · exact n3286_0_0j1
  · exact n3286_0_0j2
  · exact n3286_0_0j3
  · exact n3286_0_0j4
  · exact n3286_0_0j5
  · exact n3286_0_0j6
  · exact n3286_0_0j7
  · exact n3286_0_0j8
  · exact n3286_0_0j9
  · exact n3286_0_0j10
private theorem n3287_0_0j0 : SpanFeatureComponent (atomOwner ⟨3287,by decide⟩) 125 (⟨17753387,28311552,by decide,by decide⟩ : ℚ) (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3287_0_0v (by simp) n3287_0_0t0
private theorem n3287_0_0j1 : SpanFeatureComponent (atomOwner ⟨3287,by decide⟩) 125 (⟨17753387,28311552,by decide,by decide⟩ : ℚ) (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3287_0_0v (by simp) n3287_0_0t1
private theorem n3287_0_0j2 : SpanFeatureComponent (atomOwner ⟨3287,by decide⟩) 125 (⟨17753387,28311552,by decide,by decide⟩ : ℚ) (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3287_0_0v (by simp) n3287_0_0t2
private theorem n3287_0_0j3 : SpanFeatureComponent (atomOwner ⟨3287,by decide⟩) 125 (⟨17753387,28311552,by decide,by decide⟩ : ℚ) (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3287_0_0v (by simp) n3287_0_0t3
private theorem n3287_0_0j5 : SpanFeatureComponent (atomOwner ⟨3287,by decide⟩) 125 (⟨17753387,28311552,by decide,by decide⟩ : ℚ) (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3287_0_0v (by simp) n3287_0_0t5
private theorem n3287_0_0j6 : SpanFeatureComponent (atomOwner ⟨3287,by decide⟩) 125 (⟨17753387,28311552,by decide,by decide⟩ : ℚ) (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3287_0_0v (fun _ => activeSpan125) n3287_0_0t6
private theorem n3287_0_0j7 : SpanFeatureComponent (atomOwner ⟨3287,by decide⟩) 125 (⟨17753387,28311552,by decide,by decide⟩ : ℚ) (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3287_0_0v (by simp) n3287_0_0t7
private theorem n3287_0_0j8 : SpanFeatureComponent (atomOwner ⟨3287,by decide⟩) 125 (⟨17753387,28311552,by decide,by decide⟩ : ℚ) (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3287_0_0v (by simp) n3287_0_0t8
private theorem n3287_0_0j9 : SpanFeatureComponent (atomOwner ⟨3287,by decide⟩) 125 (⟨17753387,28311552,by decide,by decide⟩ : ℚ) (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3287_0_0v (by simp) n3287_0_0t9
private theorem n3287_0_0j4 : SpanFeatureComponent (atomOwner ⟨3287,by decide⟩) 125 (⟨17753387,28311552,by decide,by decide⟩ : ℚ) (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3287_valid endpointValue3288_valid endpointPass3287_4
private theorem n3287_0_0j10 : SpanFeatureComponent (atomOwner ⟨3287,by decide⟩) 125 (⟨17753387,28311552,by decide,by decide⟩ : ℚ) (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3287_valid endpointValue3288_valid endpointPass3287_10
theorem atomReplay3287 : Numerics.SpanFeatureBounds (atomOwner ⟨3287,by decide⟩) (atomSpan ⟨3287,by decide⟩) (atomLeft ⟨3287,by decide⟩) (atomRight ⟨3287,by decide⟩) := by
  have hs : atomSpan ⟨3287,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3287,by decide⟩ = (⟨17753387,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3287,by decide⟩ = (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3287_0_0j0
  · exact n3287_0_0j1
  · exact n3287_0_0j2
  · exact n3287_0_0j3
  · exact n3287_0_0j4
  · exact n3287_0_0j5
  · exact n3287_0_0j6
  · exact n3287_0_0j7
  · exact n3287_0_0j8
  · exact n3287_0_0j9
  · exact n3287_0_0j10
private theorem n3288_0_0j0 : SpanFeatureComponent (atomOwner ⟨3288,by decide⟩) 125 (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) (⟨26302123,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3288_0_0v (by simp) n3288_0_0t0
private theorem n3288_0_0j1 : SpanFeatureComponent (atomOwner ⟨3288,by decide⟩) 125 (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) (⟨26302123,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3288_0_0v (by simp) n3288_0_0t1
private theorem n3288_0_0j2 : SpanFeatureComponent (atomOwner ⟨3288,by decide⟩) 125 (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) (⟨26302123,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3288_0_0v (by simp) n3288_0_0t2
private theorem n3288_0_0j3 : SpanFeatureComponent (atomOwner ⟨3288,by decide⟩) 125 (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) (⟨26302123,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3288_0_0v (by simp) n3288_0_0t3
private theorem n3288_0_0j5 : SpanFeatureComponent (atomOwner ⟨3288,by decide⟩) 125 (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) (⟨26302123,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3288_0_0v (by simp) n3288_0_0t5
private theorem n3288_0_0j6 : SpanFeatureComponent (atomOwner ⟨3288,by decide⟩) 125 (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) (⟨26302123,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3288_0_0v (fun _ => activeSpan125) n3288_0_0t6
private theorem n3288_0_0j7 : SpanFeatureComponent (atomOwner ⟨3288,by decide⟩) 125 (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) (⟨26302123,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3288_0_0v (by simp) n3288_0_0t7
private theorem n3288_0_0j8 : SpanFeatureComponent (atomOwner ⟨3288,by decide⟩) 125 (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) (⟨26302123,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3288_0_0v (by simp) n3288_0_0t8
private theorem n3288_0_0j9 : SpanFeatureComponent (atomOwner ⟨3288,by decide⟩) 125 (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) (⟨26302123,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3288_0_0v (by simp) n3288_0_0t9
private theorem n3288_0_0j4 : SpanFeatureComponent (atomOwner ⟨3288,by decide⟩) 125 (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) (⟨26302123,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3288_valid endpointValue3289_valid endpointPass3288_4
private theorem n3288_0_0j10 : SpanFeatureComponent (atomOwner ⟨3288,by decide⟩) 125 (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) (⟨26302123,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3288_valid endpointValue3289_valid endpointPass3288_10
theorem atomReplay3288 : Numerics.SpanFeatureBounds (atomOwner ⟨3288,by decide⟩) (atomSpan ⟨3288,by decide⟩) (atomLeft ⟨3288,by decide⟩) (atomRight ⟨3288,by decide⟩) := by
  have hs : atomSpan ⟨3288,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3288,by decide⟩ = (⟨28405855891,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3288,by decide⟩ = (⟨26302123,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3288_0_0j0
  · exact n3288_0_0j1
  · exact n3288_0_0j2
  · exact n3288_0_0j3
  · exact n3288_0_0j4
  · exact n3288_0_0j5
  · exact n3288_0_0j6
  · exact n3288_0_0j7
  · exact n3288_0_0j8
  · exact n3288_0_0j9
  · exact n3288_0_0j10
private theorem n3289_0_0j0 : SpanFeatureComponent (atomOwner ⟨3289,by decide⟩) 125 (⟨26302123,41943040,by decide,by decide⟩ : ℚ) (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3289_0_0v (by simp) n3289_0_0t0
private theorem n3289_0_0j1 : SpanFeatureComponent (atomOwner ⟨3289,by decide⟩) 125 (⟨26302123,41943040,by decide,by decide⟩ : ℚ) (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3289_0_0v (by simp) n3289_0_0t1
private theorem n3289_0_0j2 : SpanFeatureComponent (atomOwner ⟨3289,by decide⟩) 125 (⟨26302123,41943040,by decide,by decide⟩ : ℚ) (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3289_0_0v (by simp) n3289_0_0t2
private theorem n3289_0_0j3 : SpanFeatureComponent (atomOwner ⟨3289,by decide⟩) 125 (⟨26302123,41943040,by decide,by decide⟩ : ℚ) (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3289_0_0v (by simp) n3289_0_0t3
private theorem n3289_0_0j5 : SpanFeatureComponent (atomOwner ⟨3289,by decide⟩) 125 (⟨26302123,41943040,by decide,by decide⟩ : ℚ) (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3289_0_0v (by simp) n3289_0_0t5
private theorem n3289_0_0j6 : SpanFeatureComponent (atomOwner ⟨3289,by decide⟩) 125 (⟨26302123,41943040,by decide,by decide⟩ : ℚ) (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3289_0_0v (fun _ => activeSpan125) n3289_0_0t6
private theorem n3289_0_0j7 : SpanFeatureComponent (atomOwner ⟨3289,by decide⟩) 125 (⟨26302123,41943040,by decide,by decide⟩ : ℚ) (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3289_0_0v (by simp) n3289_0_0t7
private theorem n3289_0_0j8 : SpanFeatureComponent (atomOwner ⟨3289,by decide⟩) 125 (⟨26302123,41943040,by decide,by decide⟩ : ℚ) (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3289_0_0v (by simp) n3289_0_0t8
private theorem n3289_0_0j9 : SpanFeatureComponent (atomOwner ⟨3289,by decide⟩) 125 (⟨26302123,41943040,by decide,by decide⟩ : ℚ) (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3289_0_0v (by simp) n3289_0_0t9
private theorem n3289_0_0j4 : SpanFeatureComponent (atomOwner ⟨3289,by decide⟩) 125 (⟨26302123,41943040,by decide,by decide⟩ : ℚ) (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3289_valid endpointValue3290_valid endpointPass3289_4
private theorem n3289_0_0j10 : SpanFeatureComponent (atomOwner ⟨3289,by decide⟩) 125 (⟨26302123,41943040,by decide,by decide⟩ : ℚ) (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3289_valid endpointValue3290_valid endpointPass3289_10
theorem atomReplay3289 : Numerics.SpanFeatureBounds (atomOwner ⟨3289,by decide⟩) (atomSpan ⟨3289,by decide⟩) (atomLeft ⟨3289,by decide⟩) (atomRight ⟨3289,by decide⟩) := by
  have hs : atomSpan ⟨3289,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3289,by decide⟩ = (⟨26302123,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3289,by decide⟩ = (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3289_0_0j0
  · exact n3289_0_0j1
  · exact n3289_0_0j2
  · exact n3289_0_0j3
  · exact n3289_0_0j4
  · exact n3289_0_0j5
  · exact n3289_0_0j6
  · exact n3289_0_0j7
  · exact n3289_0_0j8
  · exact n3289_0_0j9
  · exact n3289_0_0j10
private theorem n3290_0_0j0 : SpanFeatureComponent (atomOwner ⟨3290,by decide⟩) 125 (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) (⟨55482749,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3290_0_0v (by simp) n3290_0_0t0
private theorem n3290_0_0j1 : SpanFeatureComponent (atomOwner ⟨3290,by decide⟩) 125 (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) (⟨55482749,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3290_0_0v (by simp) n3290_0_0t1
private theorem n3290_0_0j2 : SpanFeatureComponent (atomOwner ⟨3290,by decide⟩) 125 (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) (⟨55482749,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3290_0_0v (by simp) n3290_0_0t2
private theorem n3290_0_0j3 : SpanFeatureComponent (atomOwner ⟨3290,by decide⟩) 125 (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) (⟨55482749,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3290_0_0v (by simp) n3290_0_0t3
private theorem n3290_0_0j5 : SpanFeatureComponent (atomOwner ⟨3290,by decide⟩) 125 (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) (⟨55482749,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3290_0_0v (by simp) n3290_0_0t5
private theorem n3290_0_0j6 : SpanFeatureComponent (atomOwner ⟨3290,by decide⟩) 125 (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) (⟨55482749,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3290_0_0v (fun _ => activeSpan125) n3290_0_0t6
private theorem n3290_0_0j7 : SpanFeatureComponent (atomOwner ⟨3290,by decide⟩) 125 (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) (⟨55482749,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3290_0_0v (by simp) n3290_0_0t7
private theorem n3290_0_0j8 : SpanFeatureComponent (atomOwner ⟨3290,by decide⟩) 125 (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) (⟨55482749,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3290_0_0v (by simp) n3290_0_0t8
private theorem n3290_0_0j9 : SpanFeatureComponent (atomOwner ⟨3290,by decide⟩) 125 (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) (⟨55482749,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3290_0_0v (by simp) n3290_0_0t9
private theorem n3290_0_0j4 : SpanFeatureComponent (atomOwner ⟨3290,by decide⟩) 125 (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) (⟨55482749,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3290_valid endpointValue3291_valid endpointPass3290_4
private theorem n3290_0_0j10 : SpanFeatureComponent (atomOwner ⟨3290,by decide⟩) 125 (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) (⟨55482749,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3290_valid endpointValue3291_valid endpointPass3290_10
theorem atomReplay3290 : Numerics.SpanFeatureBounds (atomOwner ⟨3290,by decide⟩) (atomSpan ⟨3290,by decide⟩) (atomLeft ⟨3290,by decide⟩) (atomRight ⟨3290,by decide⟩) := by
  have hs : atomSpan ⟨3290,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3290,by decide⟩ = (⟨28406730041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3290,by decide⟩ = (⟨55482749,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3290_0_0j0
  · exact n3290_0_0j1
  · exact n3290_0_0j2
  · exact n3290_0_0j3
  · exact n3290_0_0j4
  · exact n3290_0_0j5
  · exact n3290_0_0j6
  · exact n3290_0_0j7
  · exact n3290_0_0j8
  · exact n3290_0_0j9
  · exact n3290_0_0j10
private theorem n3291_0_0j0 : SpanFeatureComponent (atomOwner ⟨3291,by decide⟩) 125 (⟨55482749,88473600,by decide,by decide⟩ : ℚ) (⟨42085341,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3291_0_0v (by simp) n3291_0_0t0
private theorem n3291_0_0j1 : SpanFeatureComponent (atomOwner ⟨3291,by decide⟩) 125 (⟨55482749,88473600,by decide,by decide⟩ : ℚ) (⟨42085341,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3291_0_0v (by simp) n3291_0_0t1
private theorem n3291_0_0j2 : SpanFeatureComponent (atomOwner ⟨3291,by decide⟩) 125 (⟨55482749,88473600,by decide,by decide⟩ : ℚ) (⟨42085341,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3291_0_0v (by simp) n3291_0_0t2
private theorem n3291_0_0j3 : SpanFeatureComponent (atomOwner ⟨3291,by decide⟩) 125 (⟨55482749,88473600,by decide,by decide⟩ : ℚ) (⟨42085341,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3291_0_0v (by simp) n3291_0_0t3
private theorem n3291_0_0j5 : SpanFeatureComponent (atomOwner ⟨3291,by decide⟩) 125 (⟨55482749,88473600,by decide,by decide⟩ : ℚ) (⟨42085341,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3291_0_0v (by simp) n3291_0_0t5
private theorem n3291_0_0j6 : SpanFeatureComponent (atomOwner ⟨3291,by decide⟩) 125 (⟨55482749,88473600,by decide,by decide⟩ : ℚ) (⟨42085341,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3291_0_0v (fun _ => activeSpan125) n3291_0_0t6
private theorem n3291_0_0j7 : SpanFeatureComponent (atomOwner ⟨3291,by decide⟩) 125 (⟨55482749,88473600,by decide,by decide⟩ : ℚ) (⟨42085341,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3291_0_0v (by simp) n3291_0_0t7
private theorem n3291_0_0j8 : SpanFeatureComponent (atomOwner ⟨3291,by decide⟩) 125 (⟨55482749,88473600,by decide,by decide⟩ : ℚ) (⟨42085341,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3291_0_0v (by simp) n3291_0_0t8
private theorem n3291_0_0j9 : SpanFeatureComponent (atomOwner ⟨3291,by decide⟩) 125 (⟨55482749,88473600,by decide,by decide⟩ : ℚ) (⟨42085341,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3291_0_0v (by simp) n3291_0_0t9
private theorem n3291_0_0j4 : SpanFeatureComponent (atomOwner ⟨3291,by decide⟩) 125 (⟨55482749,88473600,by decide,by decide⟩ : ℚ) (⟨42085341,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3291_valid endpointValue3292_valid endpointPass3291_4
private theorem n3291_0_0j10 : SpanFeatureComponent (atomOwner ⟨3291,by decide⟩) 125 (⟨55482749,88473600,by decide,by decide⟩ : ℚ) (⟨42085341,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3291_valid endpointValue3292_valid endpointPass3291_10
theorem atomReplay3291 : Numerics.SpanFeatureBounds (atomOwner ⟨3291,by decide⟩) (atomSpan ⟨3291,by decide⟩) (atomLeft ⟨3291,by decide⟩) (atomRight ⟨3291,by decide⟩) := by
  have hs : atomSpan ⟨3291,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3291,by decide⟩ = (⟨55482749,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3291,by decide⟩ = (⟨42085341,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3291_0_0j0
  · exact n3291_0_0j1
  · exact n3291_0_0j2
  · exact n3291_0_0j3
  · exact n3291_0_0j4
  · exact n3291_0_0j5
  · exact n3291_0_0j6
  · exact n3291_0_0j7
  · exact n3291_0_0j8
  · exact n3291_0_0j9
  · exact n3291_0_0j10
private theorem n3292_0_0j0 : SpanFeatureComponent (atomOwner ⟨3292,by decide⟩) 125 (⟨42085341,67108864,by decide,by decide⟩ : ℚ) (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3292_0_0v (by simp) n3292_0_0t0
private theorem n3292_0_0j1 : SpanFeatureComponent (atomOwner ⟨3292,by decide⟩) 125 (⟨42085341,67108864,by decide,by decide⟩ : ℚ) (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3292_0_0v (by simp) n3292_0_0t1
private theorem n3292_0_0j2 : SpanFeatureComponent (atomOwner ⟨3292,by decide⟩) 125 (⟨42085341,67108864,by decide,by decide⟩ : ℚ) (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3292_0_0v (by simp) n3292_0_0t2
private theorem n3292_0_0j3 : SpanFeatureComponent (atomOwner ⟨3292,by decide⟩) 125 (⟨42085341,67108864,by decide,by decide⟩ : ℚ) (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3292_0_0v (by simp) n3292_0_0t3
private theorem n3292_0_0j5 : SpanFeatureComponent (atomOwner ⟨3292,by decide⟩) 125 (⟨42085341,67108864,by decide,by decide⟩ : ℚ) (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3292_0_0v (by simp) n3292_0_0t5
private theorem n3292_0_0j6 : SpanFeatureComponent (atomOwner ⟨3292,by decide⟩) 125 (⟨42085341,67108864,by decide,by decide⟩ : ℚ) (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3292_0_0v (fun _ => activeSpan125) n3292_0_0t6
private theorem n3292_0_0j7 : SpanFeatureComponent (atomOwner ⟨3292,by decide⟩) 125 (⟨42085341,67108864,by decide,by decide⟩ : ℚ) (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3292_0_0v (by simp) n3292_0_0t7
private theorem n3292_0_0j8 : SpanFeatureComponent (atomOwner ⟨3292,by decide⟩) 125 (⟨42085341,67108864,by decide,by decide⟩ : ℚ) (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3292_0_0v (by simp) n3292_0_0t8
private theorem n3292_0_0j9 : SpanFeatureComponent (atomOwner ⟨3292,by decide⟩) 125 (⟨42085341,67108864,by decide,by decide⟩ : ℚ) (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3292_0_0v (by simp) n3292_0_0t9
private theorem n3292_0_0j4 : SpanFeatureComponent (atomOwner ⟨3292,by decide⟩) 125 (⟨42085341,67108864,by decide,by decide⟩ : ℚ) (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3292_valid endpointValue3293_valid endpointPass3292_4
private theorem n3292_0_0j10 : SpanFeatureComponent (atomOwner ⟨3292,by decide⟩) 125 (⟨42085341,67108864,by decide,by decide⟩ : ℚ) (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3292_valid endpointValue3293_valid endpointPass3292_10
theorem atomReplay3292 : Numerics.SpanFeatureBounds (atomOwner ⟨3292,by decide⟩) (atomSpan ⟨3292,by decide⟩) (atomLeft ⟨3292,by decide⟩) (atomRight ⟨3292,by decide⟩) := by
  have hs : atomSpan ⟨3292,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3292,by decide⟩ = (⟨42085341,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3292,by decide⟩ = (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3292_0_0j0
  · exact n3292_0_0j1
  · exact n3292_0_0j2
  · exact n3292_0_0j3
  · exact n3292_0_0j4
  · exact n3292_0_0j5
  · exact n3292_0_0j6
  · exact n3292_0_0j7
  · exact n3292_0_0j8
  · exact n3292_0_0j9
  · exact n3292_0_0j10
private theorem n3293_0_0j0 : SpanFeatureComponent (atomOwner ⟨3293,by decide⟩) 125 (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3293_0_0v (by simp) n3293_0_0t0
private theorem n3293_0_0j1 : SpanFeatureComponent (atomOwner ⟨3293,by decide⟩) 125 (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3293_0_0v (by simp) n3293_0_0t1
private theorem n3293_0_0j2 : SpanFeatureComponent (atomOwner ⟨3293,by decide⟩) 125 (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3293_0_0v (by simp) n3293_0_0t2
private theorem n3293_0_0j3 : SpanFeatureComponent (atomOwner ⟨3293,by decide⟩) 125 (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3293_0_0v (by simp) n3293_0_0t3
private theorem n3293_0_0j5 : SpanFeatureComponent (atomOwner ⟨3293,by decide⟩) 125 (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3293_0_0v (by simp) n3293_0_0t5
private theorem n3293_0_0j6 : SpanFeatureComponent (atomOwner ⟨3293,by decide⟩) 125 (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3293_0_0v (fun _ => activeSpan125) n3293_0_0t6
private theorem n3293_0_0j7 : SpanFeatureComponent (atomOwner ⟨3293,by decide⟩) 125 (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3293_0_0v (by simp) n3293_0_0t7
private theorem n3293_0_0j8 : SpanFeatureComponent (atomOwner ⟨3293,by decide⟩) 125 (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3293_0_0v (by simp) n3293_0_0t8
private theorem n3293_0_0j9 : SpanFeatureComponent (atomOwner ⟨3293,by decide⟩) 125 (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3293_0_0v (by simp) n3293_0_0t9
private theorem n3293_0_0j4 : SpanFeatureComponent (atomOwner ⟨3293,by decide⟩) 125 (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3293_valid endpointValue3294_valid endpointPass3293_4
private theorem n3293_0_0j10 : SpanFeatureComponent (atomOwner ⟨3293,by decide⟩) 125 (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3293_valid endpointValue3294_valid endpointPass3293_10
theorem atomReplay3293 : Numerics.SpanFeatureBounds (atomOwner ⟨3293,by decide⟩) (atomSpan ⟨3293,by decide⟩) (atomLeft ⟨3293,by decide⟩) (atomRight ⟨3293,by decide⟩) := by
  have hs : atomSpan ⟨3293,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3293,by decide⟩ = (⟨3551005387,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3293,by decide⟩ = (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3293_0_0j0
  · exact n3293_0_0j1
  · exact n3293_0_0j2
  · exact n3293_0_0j3
  · exact n3293_0_0j4
  · exact n3293_0_0j5
  · exact n3293_0_0j6
  · exact n3293_0_0j7
  · exact n3293_0_0j8
  · exact n3293_0_0j9
  · exact n3293_0_0j10
private theorem n3294_0_0j0 : SpanFeatureComponent (atomOwner ⟨3294,by decide⟩) 125 (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) (⟨16440347,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3294_0_0v (by simp) n3294_0_0t0
private theorem n3294_0_0j1 : SpanFeatureComponent (atomOwner ⟨3294,by decide⟩) 125 (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) (⟨16440347,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3294_0_0v (by simp) n3294_0_0t1
private theorem n3294_0_0j2 : SpanFeatureComponent (atomOwner ⟨3294,by decide⟩) 125 (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) (⟨16440347,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3294_0_0v (by simp) n3294_0_0t2
private theorem n3294_0_0j3 : SpanFeatureComponent (atomOwner ⟨3294,by decide⟩) 125 (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) (⟨16440347,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3294_0_0v (by simp) n3294_0_0t3
private theorem n3294_0_0j5 : SpanFeatureComponent (atomOwner ⟨3294,by decide⟩) 125 (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) (⟨16440347,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3294_0_0v (by simp) n3294_0_0t5
private theorem n3294_0_0j6 : SpanFeatureComponent (atomOwner ⟨3294,by decide⟩) 125 (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) (⟨16440347,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3294_0_0v (fun _ => activeSpan125) n3294_0_0t6
private theorem n3294_0_0j7 : SpanFeatureComponent (atomOwner ⟨3294,by decide⟩) 125 (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) (⟨16440347,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3294_0_0v (by simp) n3294_0_0t7
private theorem n3294_0_0j8 : SpanFeatureComponent (atomOwner ⟨3294,by decide⟩) 125 (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) (⟨16440347,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3294_0_0v (by simp) n3294_0_0t8
private theorem n3294_0_0j9 : SpanFeatureComponent (atomOwner ⟨3294,by decide⟩) 125 (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) (⟨16440347,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3294_0_0v (by simp) n3294_0_0t9
private theorem n3294_0_0j4 : SpanFeatureComponent (atomOwner ⟨3294,by decide⟩) 125 (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) (⟨16440347,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3294_valid endpointValue3295_valid endpointPass3294_4
private theorem n3294_0_0j10 : SpanFeatureComponent (atomOwner ⟨3294,by decide⟩) 125 (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) (⟨16440347,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3294_valid endpointValue3295_valid endpointPass3294_10
theorem atomReplay3294 : Numerics.SpanFeatureBounds (atomOwner ⟨3294,by decide⟩) (atomSpan ⟨3294,by decide⟩) (atomLeft ⟨3294,by decide⟩) (atomRight ⟨3294,by decide⟩) := by
  have hs : atomSpan ⟨3294,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3294,by decide⟩ = (⟨5681696249,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3294,by decide⟩ = (⟨16440347,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3294_0_0j0
  · exact n3294_0_0j1
  · exact n3294_0_0j2
  · exact n3294_0_0j3
  · exact n3294_0_0j4
  · exact n3294_0_0j5
  · exact n3294_0_0j6
  · exact n3294_0_0j7
  · exact n3294_0_0j8
  · exact n3294_0_0j9
  · exact n3294_0_0j10
private theorem n3295_0_0j0 : SpanFeatureComponent (atomOwner ⟨3295,by decide⟩) 125 (⟨16440347,26214400,by decide,by decide⟩ : ℚ) (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3295_0_0v (by simp) n3295_0_0t0
private theorem n3295_0_0j1 : SpanFeatureComponent (atomOwner ⟨3295,by decide⟩) 125 (⟨16440347,26214400,by decide,by decide⟩ : ℚ) (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3295_0_0v (by simp) n3295_0_0t1
private theorem n3295_0_0j2 : SpanFeatureComponent (atomOwner ⟨3295,by decide⟩) 125 (⟨16440347,26214400,by decide,by decide⟩ : ℚ) (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3295_0_0v (by simp) n3295_0_0t2
private theorem n3295_0_0j3 : SpanFeatureComponent (atomOwner ⟨3295,by decide⟩) 125 (⟨16440347,26214400,by decide,by decide⟩ : ℚ) (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3295_0_0v (by simp) n3295_0_0t3
private theorem n3295_0_0j5 : SpanFeatureComponent (atomOwner ⟨3295,by decide⟩) 125 (⟨16440347,26214400,by decide,by decide⟩ : ℚ) (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3295_0_0v (by simp) n3295_0_0t5
private theorem n3295_0_0j6 : SpanFeatureComponent (atomOwner ⟨3295,by decide⟩) 125 (⟨16440347,26214400,by decide,by decide⟩ : ℚ) (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3295_0_0v (fun _ => activeSpan125) n3295_0_0t6
private theorem n3295_0_0j7 : SpanFeatureComponent (atomOwner ⟨3295,by decide⟩) 125 (⟨16440347,26214400,by decide,by decide⟩ : ℚ) (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3295_0_0v (by simp) n3295_0_0t7
private theorem n3295_0_0j8 : SpanFeatureComponent (atomOwner ⟨3295,by decide⟩) 125 (⟨16440347,26214400,by decide,by decide⟩ : ℚ) (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3295_0_0v (by simp) n3295_0_0t8
private theorem n3295_0_0j9 : SpanFeatureComponent (atomOwner ⟨3295,by decide⟩) 125 (⟨16440347,26214400,by decide,by decide⟩ : ℚ) (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3295_0_0v (by simp) n3295_0_0t9
private theorem n3295_0_0j4 : SpanFeatureComponent (atomOwner ⟨3295,by decide⟩) 125 (⟨16440347,26214400,by decide,by decide⟩ : ℚ) (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3295_valid endpointValue3296_valid endpointPass3295_4
private theorem n3295_0_0j10 : SpanFeatureComponent (atomOwner ⟨3295,by decide⟩) 125 (⟨16440347,26214400,by decide,by decide⟩ : ℚ) (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3295_valid endpointValue3296_valid endpointPass3295_10
theorem atomReplay3295 : Numerics.SpanFeatureBounds (atomOwner ⟨3295,by decide⟩) (atomSpan ⟨3295,by decide⟩) (atomLeft ⟨3295,by decide⟩) (atomRight ⟨3295,by decide⟩) := by
  have hs : atomSpan ⟨3295,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3295,by decide⟩ = (⟨16440347,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3295,by decide⟩ = (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3295_0_0j0
  · exact n3295_0_0j1
  · exact n3295_0_0j2
  · exact n3295_0_0j3
  · exact n3295_0_0j4
  · exact n3295_0_0j5
  · exact n3295_0_0j6
  · exact n3295_0_0j7
  · exact n3295_0_0j8
  · exact n3295_0_0j9
  · exact n3295_0_0j10

theorem replayPart102 : CoversIndices AtomReplayed 3264 3296 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3264 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3264
  · intro h
    exact atomReplay3265
  · intro h
    exact atomReplay3266
  · intro h
    exact atomReplay3267
  · intro h
    exact atomReplay3268
  · intro h
    exact atomReplay3269
  · intro h
    exact atomReplay3270
  · intro h
    exact atomReplay3271
  · intro h
    exact atomReplay3272
  · intro h
    exact atomReplay3273
  · intro h
    exact atomReplay3274
  · intro h
    exact atomReplay3275
  · intro h
    exact atomReplay3276
  · intro h
    exact atomReplay3277
  · intro h
    exact atomReplay3278
  · intro h
    exact atomReplay3279
  · intro h
    exact atomReplay3280
  · intro h
    exact atomReplay3281
  · intro h
    exact atomReplay3282
  · intro h
    exact atomReplay3283
  · intro h
    exact atomReplay3284
  · intro h
    exact atomReplay3285
  · intro h
    exact atomReplay3286
  · intro h
    exact atomReplay3287
  · intro h
    exact atomReplay3288
  · intro h
    exact atomReplay3289
  · intro h
    exact atomReplay3290
  · intro h
    exact atomReplay3291
  · intro h
    exact atomReplay3292
  · intro h
    exact atomReplay3293
  · intro h
    exact atomReplay3294
  · intro h
    exact atomReplay3295
end Frankl.CertificateFeature
