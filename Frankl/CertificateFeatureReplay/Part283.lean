import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part283
import Frankl.CertificateFeatureReplay.Part281
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9056_0_0j0 : SpanFeatureComponent (atomOwner ⟨9056,by decide⟩) 134 (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) (⟨95410523,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9056_0_0v (by simp) n9056_0_0t0
private theorem n9056_0_0j1 : SpanFeatureComponent (atomOwner ⟨9056,by decide⟩) 134 (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) (⟨95410523,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9056_0_0v (by simp) n9056_0_0t1
private theorem n9056_0_0j2 : SpanFeatureComponent (atomOwner ⟨9056,by decide⟩) 134 (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) (⟨95410523,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9056_0_0v (by simp) n9056_0_0t2
private theorem n9056_0_0j3 : SpanFeatureComponent (atomOwner ⟨9056,by decide⟩) 134 (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) (⟨95410523,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9056_0_0v (by simp) n9056_0_0t3
private theorem n9056_0_0j5 : SpanFeatureComponent (atomOwner ⟨9056,by decide⟩) 134 (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) (⟨95410523,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9056_0_0v (by simp) n9056_0_0t5
private theorem n9056_0_0j6 : SpanFeatureComponent (atomOwner ⟨9056,by decide⟩) 134 (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) (⟨95410523,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9056_0_0v (fun _ => activeSpan134) n9056_0_0t6
private theorem n9056_0_0j7 : SpanFeatureComponent (atomOwner ⟨9056,by decide⟩) 134 (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) (⟨95410523,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9056_0_0v (by simp) n9056_0_0t7
private theorem n9056_0_0j8 : SpanFeatureComponent (atomOwner ⟨9056,by decide⟩) 134 (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) (⟨95410523,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9056_0_0v (by simp) n9056_0_0t8
private theorem n9056_0_0j9 : SpanFeatureComponent (atomOwner ⟨9056,by decide⟩) 134 (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) (⟨95410523,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9056_0_0v (by simp) n9056_0_0t9
private theorem n9056_0_0j4 : SpanFeatureComponent (atomOwner ⟨9056,by decide⟩) 134 (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) (⟨95410523,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9056_valid endpointValue9057_valid endpointPass9056_4
private theorem n9056_0_0j10 : SpanFeatureComponent (atomOwner ⟨9056,by decide⟩) 134 (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) (⟨95410523,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9056_valid endpointValue9057_valid endpointPass9056_10
theorem atomReplay9056 : Numerics.SpanFeatureBounds (atomOwner ⟨9056,by decide⟩) (atomSpan ⟨9056,by decide⟩) (atomLeft ⟨9056,by decide⟩) (atomRight ⟨9056,by decide⟩) := by
  have hs : atomSpan ⟨9056,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9056,by decide⟩ = (⟨30531005189,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9056,by decide⟩ = (⟨95410523,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9056_0_0j0
  · exact n9056_0_0j1
  · exact n9056_0_0j2
  · exact n9056_0_0j3
  · exact n9056_0_0j4
  · exact n9056_0_0j5
  · exact n9056_0_0j6
  · exact n9056_0_0j7
  · exact n9056_0_0j8
  · exact n9056_0_0j9
  · exact n9056_0_0j10
private theorem n9057_0_0j0 : SpanFeatureComponent (atomOwner ⟨9057,by decide⟩) 134 (⟨95410523,141557760,by decide,by decide⟩ : ℚ) (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9057_0_0v (by simp) n9057_0_0t0
private theorem n9057_0_0j1 : SpanFeatureComponent (atomOwner ⟨9057,by decide⟩) 134 (⟨95410523,141557760,by decide,by decide⟩ : ℚ) (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9057_0_0v (by simp) n9057_0_0t1
private theorem n9057_0_0j2 : SpanFeatureComponent (atomOwner ⟨9057,by decide⟩) 134 (⟨95410523,141557760,by decide,by decide⟩ : ℚ) (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9057_0_0v (by simp) n9057_0_0t2
private theorem n9057_0_0j3 : SpanFeatureComponent (atomOwner ⟨9057,by decide⟩) 134 (⟨95410523,141557760,by decide,by decide⟩ : ℚ) (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9057_0_0v (by simp) n9057_0_0t3
private theorem n9057_0_0j5 : SpanFeatureComponent (atomOwner ⟨9057,by decide⟩) 134 (⟨95410523,141557760,by decide,by decide⟩ : ℚ) (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9057_0_0v (by simp) n9057_0_0t5
private theorem n9057_0_0j6 : SpanFeatureComponent (atomOwner ⟨9057,by decide⟩) 134 (⟨95410523,141557760,by decide,by decide⟩ : ℚ) (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9057_0_0v (fun _ => activeSpan134) n9057_0_0t6
private theorem n9057_0_0j7 : SpanFeatureComponent (atomOwner ⟨9057,by decide⟩) 134 (⟨95410523,141557760,by decide,by decide⟩ : ℚ) (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9057_0_0v (by simp) n9057_0_0t7
private theorem n9057_0_0j8 : SpanFeatureComponent (atomOwner ⟨9057,by decide⟩) 134 (⟨95410523,141557760,by decide,by decide⟩ : ℚ) (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9057_0_0v (by simp) n9057_0_0t8
private theorem n9057_0_0j9 : SpanFeatureComponent (atomOwner ⟨9057,by decide⟩) 134 (⟨95410523,141557760,by decide,by decide⟩ : ℚ) (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9057_0_0v (by simp) n9057_0_0t9
private theorem n9057_0_0j4 : SpanFeatureComponent (atomOwner ⟨9057,by decide⟩) 134 (⟨95410523,141557760,by decide,by decide⟩ : ℚ) (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9057_valid endpointValue9058_valid endpointPass9057_4
private theorem n9057_0_0j10 : SpanFeatureComponent (atomOwner ⟨9057,by decide⟩) 134 (⟨95410523,141557760,by decide,by decide⟩ : ℚ) (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9057_valid endpointValue9058_valid endpointPass9057_10
theorem atomReplay9057 : Numerics.SpanFeatureBounds (atomOwner ⟨9057,by decide⟩) (atomSpan ⟨9057,by decide⟩) (atomLeft ⟨9057,by decide⟩) (atomRight ⟨9057,by decide⟩) := by
  have hs : atomSpan ⟨9057,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9057,by decide⟩ = (⟨95410523,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9057,by decide⟩ = (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9057_0_0j0
  · exact n9057_0_0j1
  · exact n9057_0_0j2
  · exact n9057_0_0j3
  · exact n9057_0_0j4
  · exact n9057_0_0j5
  · exact n9057_0_0j6
  · exact n9057_0_0j7
  · exact n9057_0_0j8
  · exact n9057_0_0j9
  · exact n9057_0_0j10
private theorem n9058_0_0j0 : SpanFeatureComponent (atomOwner ⟨9058,by decide⟩) 134 (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9058_0_0v (by simp) n9058_0_0t0
private theorem n9058_0_0j1 : SpanFeatureComponent (atomOwner ⟨9058,by decide⟩) 134 (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9058_0_0v (by simp) n9058_0_0t1
private theorem n9058_0_0j2 : SpanFeatureComponent (atomOwner ⟨9058,by decide⟩) 134 (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9058_0_0v (by simp) n9058_0_0t2
private theorem n9058_0_0j3 : SpanFeatureComponent (atomOwner ⟨9058,by decide⟩) 134 (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9058_0_0v (by simp) n9058_0_0t3
private theorem n9058_0_0j5 : SpanFeatureComponent (atomOwner ⟨9058,by decide⟩) 134 (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9058_0_0v (by simp) n9058_0_0t5
private theorem n9058_0_0j6 : SpanFeatureComponent (atomOwner ⟨9058,by decide⟩) 134 (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9058_0_0v (fun _ => activeSpan134) n9058_0_0t6
private theorem n9058_0_0j7 : SpanFeatureComponent (atomOwner ⟨9058,by decide⟩) 134 (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9058_0_0v (by simp) n9058_0_0t7
private theorem n9058_0_0j8 : SpanFeatureComponent (atomOwner ⟨9058,by decide⟩) 134 (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9058_0_0v (by simp) n9058_0_0t8
private theorem n9058_0_0j9 : SpanFeatureComponent (atomOwner ⟨9058,by decide⟩) 134 (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9058_0_0v (by simp) n9058_0_0t9
private theorem n9058_0_0j4 : SpanFeatureComponent (atomOwner ⟨9058,by decide⟩) 134 (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9058_valid endpointValue9059_valid endpointPass9058_4
private theorem n9058_0_0j10 : SpanFeatureComponent (atomOwner ⟨9058,by decide⟩) 134 (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9058_valid endpointValue9059_valid endpointPass9058_10
theorem atomReplay9058 : Numerics.SpanFeatureBounds (atomOwner ⟨9058,by decide⟩) (atomSpan ⟨9058,by decide⟩) (atomLeft ⟨9058,by decide⟩) (atomRight ⟨9058,by decide⟩) := by
  have hs : atomSpan ⟨9058,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9058,by decide⟩ = (⟨1130804761,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9058,by decide⟩ = (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9058_0_0j0
  · exact n9058_0_0j1
  · exact n9058_0_0j2
  · exact n9058_0_0j3
  · exact n9058_0_0j4
  · exact n9058_0_0j5
  · exact n9058_0_0j6
  · exact n9058_0_0j7
  · exact n9058_0_0j8
  · exact n9058_0_0j9
  · exact n9058_0_0j10
private theorem n9059_0_0j0 : SpanFeatureComponent (atomOwner ⟨9059,by decide⟩) 134 (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9059_0_0v (by simp) n9059_0_0t0
private theorem n9059_0_0j1 : SpanFeatureComponent (atomOwner ⟨9059,by decide⟩) 134 (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9059_0_0v (by simp) n9059_0_0t1
private theorem n9059_0_0j2 : SpanFeatureComponent (atomOwner ⟨9059,by decide⟩) 134 (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9059_0_0v (by simp) n9059_0_0t2
private theorem n9059_0_0j3 : SpanFeatureComponent (atomOwner ⟨9059,by decide⟩) 134 (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9059_0_0v (by simp) n9059_0_0t3
private theorem n9059_0_0j5 : SpanFeatureComponent (atomOwner ⟨9059,by decide⟩) 134 (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9059_0_0v (by simp) n9059_0_0t5
private theorem n9059_0_0j6 : SpanFeatureComponent (atomOwner ⟨9059,by decide⟩) 134 (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9059_0_0v (fun _ => activeSpan134) n9059_0_0t6
private theorem n9059_0_0j7 : SpanFeatureComponent (atomOwner ⟨9059,by decide⟩) 134 (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9059_0_0v (by simp) n9059_0_0t7
private theorem n9059_0_0j8 : SpanFeatureComponent (atomOwner ⟨9059,by decide⟩) 134 (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9059_0_0v (by simp) n9059_0_0t8
private theorem n9059_0_0j9 : SpanFeatureComponent (atomOwner ⟨9059,by decide⟩) 134 (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9059_0_0v (by simp) n9059_0_0t9
private theorem n9059_0_0j4 : SpanFeatureComponent (atomOwner ⟨9059,by decide⟩) 134 (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9059_valid endpointValue9060_valid endpointPass9059_4
private theorem n9059_0_0j10 : SpanFeatureComponent (atomOwner ⟨9059,by decide⟩) 134 (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9059_valid endpointValue9060_valid endpointPass9059_10
theorem atomReplay9059 : Numerics.SpanFeatureBounds (atomOwner ⟨9059,by decide⟩) (atomSpan ⟨9059,by decide⟩) (atomLeft ⟨9059,by decide⟩) (atomRight ⟨9059,by decide⟩) := by
  have hs : atomSpan ⟨9059,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9059,by decide⟩ = (⟨3816511093,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9059,by decide⟩ = (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9059_0_0j0
  · exact n9059_0_0j1
  · exact n9059_0_0j2
  · exact n9059_0_0j3
  · exact n9059_0_0j4
  · exact n9059_0_0j5
  · exact n9059_0_0j6
  · exact n9059_0_0j7
  · exact n9059_0_0j8
  · exact n9059_0_0j9
  · exact n9059_0_0j10
private theorem n9060_0_0j0 : SpanFeatureComponent (atomOwner ⟨9060,by decide⟩) 134 (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) (⟨2208681,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9060_0_0v (by simp) n9060_0_0t0
private theorem n9060_0_0j1 : SpanFeatureComponent (atomOwner ⟨9060,by decide⟩) 134 (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) (⟨2208681,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9060_0_0v (by simp) n9060_0_0t1
private theorem n9060_0_0j2 : SpanFeatureComponent (atomOwner ⟨9060,by decide⟩) 134 (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) (⟨2208681,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9060_0_0v (by simp) n9060_0_0t2
private theorem n9060_0_0j3 : SpanFeatureComponent (atomOwner ⟨9060,by decide⟩) 134 (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) (⟨2208681,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9060_0_0v (by simp) n9060_0_0t3
private theorem n9060_0_0j5 : SpanFeatureComponent (atomOwner ⟨9060,by decide⟩) 134 (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) (⟨2208681,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9060_0_0v (by simp) n9060_0_0t5
private theorem n9060_0_0j6 : SpanFeatureComponent (atomOwner ⟨9060,by decide⟩) 134 (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) (⟨2208681,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9060_0_0v (fun _ => activeSpan134) n9060_0_0t6
private theorem n9060_0_0j7 : SpanFeatureComponent (atomOwner ⟨9060,by decide⟩) 134 (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) (⟨2208681,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9060_0_0v (by simp) n9060_0_0t7
private theorem n9060_0_0j8 : SpanFeatureComponent (atomOwner ⟨9060,by decide⟩) 134 (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) (⟨2208681,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9060_0_0v (by simp) n9060_0_0t8
private theorem n9060_0_0j9 : SpanFeatureComponent (atomOwner ⟨9060,by decide⟩) 134 (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) (⟨2208681,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9060_0_0v (by simp) n9060_0_0t9
private theorem n9060_0_0j4 : SpanFeatureComponent (atomOwner ⟨9060,by decide⟩) 134 (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) (⟨2208681,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9060_valid endpointValue9061_valid endpointPass9060_4
private theorem n9060_0_0j10 : SpanFeatureComponent (atomOwner ⟨9060,by decide⟩) 134 (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) (⟨2208681,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9060_valid endpointValue9061_valid endpointPass9060_10
theorem atomReplay9060 : Numerics.SpanFeatureBounds (atomOwner ⟨9060,by decide⟩) (atomSpan ⟨9060,by decide⟩) (atomLeft ⟨9060,by decide⟩) (atomRight ⟨9060,by decide⟩) := by
  have hs : atomSpan ⟨9060,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9060,by decide⟩ = (⟨6106489589,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9060,by decide⟩ = (⟨2208681,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9060_0_0j0
  · exact n9060_0_0j1
  · exact n9060_0_0j2
  · exact n9060_0_0j3
  · exact n9060_0_0j4
  · exact n9060_0_0j5
  · exact n9060_0_0j6
  · exact n9060_0_0j7
  · exact n9060_0_0j8
  · exact n9060_0_0j9
  · exact n9060_0_0j10
private theorem n9061_0_0j0 : SpanFeatureComponent (atomOwner ⟨9061,by decide⟩) 134 (⟨2208681,3276800,by decide,by decide⟩ : ℚ) (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9061_0_0v (by simp) n9061_0_0t0
private theorem n9061_0_0j1 : SpanFeatureComponent (atomOwner ⟨9061,by decide⟩) 134 (⟨2208681,3276800,by decide,by decide⟩ : ℚ) (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9061_0_0v (by simp) n9061_0_0t1
private theorem n9061_0_0j2 : SpanFeatureComponent (atomOwner ⟨9061,by decide⟩) 134 (⟨2208681,3276800,by decide,by decide⟩ : ℚ) (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9061_0_0v (by simp) n9061_0_0t2
private theorem n9061_0_0j3 : SpanFeatureComponent (atomOwner ⟨9061,by decide⟩) 134 (⟨2208681,3276800,by decide,by decide⟩ : ℚ) (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9061_0_0v (by simp) n9061_0_0t3
private theorem n9061_0_0j5 : SpanFeatureComponent (atomOwner ⟨9061,by decide⟩) 134 (⟨2208681,3276800,by decide,by decide⟩ : ℚ) (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9061_0_0v (by simp) n9061_0_0t5
private theorem n9061_0_0j6 : SpanFeatureComponent (atomOwner ⟨9061,by decide⟩) 134 (⟨2208681,3276800,by decide,by decide⟩ : ℚ) (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9061_0_0v (fun _ => activeSpan134) n9061_0_0t6
private theorem n9061_0_0j7 : SpanFeatureComponent (atomOwner ⟨9061,by decide⟩) 134 (⟨2208681,3276800,by decide,by decide⟩ : ℚ) (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9061_0_0v (by simp) n9061_0_0t7
private theorem n9061_0_0j8 : SpanFeatureComponent (atomOwner ⟨9061,by decide⟩) 134 (⟨2208681,3276800,by decide,by decide⟩ : ℚ) (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9061_0_0v (by simp) n9061_0_0t8
private theorem n9061_0_0j9 : SpanFeatureComponent (atomOwner ⟨9061,by decide⟩) 134 (⟨2208681,3276800,by decide,by decide⟩ : ℚ) (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9061_0_0v (by simp) n9061_0_0t9
private theorem n9061_0_0j4 : SpanFeatureComponent (atomOwner ⟨9061,by decide⟩) 134 (⟨2208681,3276800,by decide,by decide⟩ : ℚ) (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9061_valid endpointValue9062_valid endpointPass9061_4
private theorem n9061_0_0j10 : SpanFeatureComponent (atomOwner ⟨9061,by decide⟩) 134 (⟨2208681,3276800,by decide,by decide⟩ : ℚ) (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9061_valid endpointValue9062_valid endpointPass9061_10
theorem atomReplay9061 : Numerics.SpanFeatureBounds (atomOwner ⟨9061,by decide⟩) (atomSpan ⟨9061,by decide⟩) (atomLeft ⟨9061,by decide⟩) (atomRight ⟨9061,by decide⟩) := by
  have hs : atomSpan ⟨9061,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9061,by decide⟩ = (⟨2208681,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9061,by decide⟩ = (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9061_0_0j0
  · exact n9061_0_0j1
  · exact n9061_0_0j2
  · exact n9061_0_0j3
  · exact n9061_0_0j4
  · exact n9061_0_0j5
  · exact n9061_0_0j6
  · exact n9061_0_0j7
  · exact n9061_0_0j8
  · exact n9061_0_0j9
  · exact n9061_0_0j10
private theorem n9062_0_0j0 : SpanFeatureComponent (atomOwner ⟨9062,by decide⟩) 134 (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9062_0_0v (by simp) n9062_0_0t0
private theorem n9062_0_0j1 : SpanFeatureComponent (atomOwner ⟨9062,by decide⟩) 134 (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9062_0_0v (by simp) n9062_0_0t1
private theorem n9062_0_0j2 : SpanFeatureComponent (atomOwner ⟨9062,by decide⟩) 134 (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9062_0_0v (by simp) n9062_0_0t2
private theorem n9062_0_0j3 : SpanFeatureComponent (atomOwner ⟨9062,by decide⟩) 134 (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9062_0_0v (by simp) n9062_0_0t3
private theorem n9062_0_0j5 : SpanFeatureComponent (atomOwner ⟨9062,by decide⟩) 134 (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9062_0_0v (by simp) n9062_0_0t5
private theorem n9062_0_0j6 : SpanFeatureComponent (atomOwner ⟨9062,by decide⟩) 134 (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9062_0_0v (fun _ => activeSpan134) n9062_0_0t6
private theorem n9062_0_0j7 : SpanFeatureComponent (atomOwner ⟨9062,by decide⟩) 134 (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9062_0_0v (by simp) n9062_0_0t7
private theorem n9062_0_0j8 : SpanFeatureComponent (atomOwner ⟨9062,by decide⟩) 134 (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9062_0_0v (by simp) n9062_0_0t8
private theorem n9062_0_0j9 : SpanFeatureComponent (atomOwner ⟨9062,by decide⟩) 134 (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9062_0_0v (by simp) n9062_0_0t9
private theorem n9062_0_0j4 : SpanFeatureComponent (atomOwner ⟨9062,by decide⟩) 134 (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9062_valid endpointValue9063_valid endpointPass9062_4
private theorem n9062_0_0j10 : SpanFeatureComponent (atomOwner ⟨9062,by decide⟩) 134 (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9062_valid endpointValue9063_valid endpointPass9062_10
theorem atomReplay9062 : Numerics.SpanFeatureBounds (atomOwner ⟨9062,by decide⟩) (atomSpan ⟨9062,by decide⟩) (atomLeft ⟨9062,by decide⟩) (atomRight ⟨9062,by decide⟩) := by
  have hs : atomSpan ⟨9062,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9062,by decide⟩ = (⟨6106632667,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9062,by decide⟩ = (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9062_0_0j0
  · exact n9062_0_0j1
  · exact n9062_0_0j2
  · exact n9062_0_0j3
  · exact n9062_0_0j4
  · exact n9062_0_0j5
  · exact n9062_0_0j6
  · exact n9062_0_0j7
  · exact n9062_0_0j8
  · exact n9062_0_0j9
  · exact n9062_0_0j10
private theorem n9063_0_0j0 : SpanFeatureComponent (atomOwner ⟨9063,by decide⟩) 134 (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9063_0_0v (by simp) n9063_0_0t0
private theorem n9063_0_0j1 : SpanFeatureComponent (atomOwner ⟨9063,by decide⟩) 134 (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9063_0_0v (by simp) n9063_0_0t1
private theorem n9063_0_0j2 : SpanFeatureComponent (atomOwner ⟨9063,by decide⟩) 134 (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9063_0_0v (by simp) n9063_0_0t2
private theorem n9063_0_0j3 : SpanFeatureComponent (atomOwner ⟨9063,by decide⟩) 134 (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9063_0_0v (by simp) n9063_0_0t3
private theorem n9063_0_0j5 : SpanFeatureComponent (atomOwner ⟨9063,by decide⟩) 134 (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9063_0_0v (by simp) n9063_0_0t5
private theorem n9063_0_0j6 : SpanFeatureComponent (atomOwner ⟨9063,by decide⟩) 134 (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9063_0_0v (fun _ => activeSpan134) n9063_0_0t6
private theorem n9063_0_0j7 : SpanFeatureComponent (atomOwner ⟨9063,by decide⟩) 134 (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9063_0_0v (by simp) n9063_0_0t7
private theorem n9063_0_0j8 : SpanFeatureComponent (atomOwner ⟨9063,by decide⟩) 134 (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9063_0_0v (by simp) n9063_0_0t8
private theorem n9063_0_0j9 : SpanFeatureComponent (atomOwner ⟨9063,by decide⟩) 134 (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9063_0_0v (by simp) n9063_0_0t9
private theorem n9063_0_0j4 : SpanFeatureComponent (atomOwner ⟨9063,by decide⟩) 134 (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9063_valid endpointValue9064_valid endpointPass9063_4
private theorem n9063_0_0j10 : SpanFeatureComponent (atomOwner ⟨9063,by decide⟩) 134 (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9063_valid endpointValue9064_valid endpointPass9063_10
theorem atomReplay9063 : Numerics.SpanFeatureBounds (atomOwner ⟨9063,by decide⟩) (atomSpan ⟨9063,by decide⟩) (atomLeft ⟨9063,by decide⟩) (atomRight ⟨9063,by decide⟩) := by
  have hs : atomSpan ⟨9063,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9063,by decide⟩ = (⟨3816689939,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9063,by decide⟩ = (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9063_0_0j0
  · exact n9063_0_0j1
  · exact n9063_0_0j2
  · exact n9063_0_0j3
  · exact n9063_0_0j4
  · exact n9063_0_0j5
  · exact n9063_0_0j6
  · exact n9063_0_0j7
  · exact n9063_0_0j8
  · exact n9063_0_0j9
  · exact n9063_0_0j10
private theorem n9064_0_0j0 : SpanFeatureComponent (atomOwner ⟨9064,by decide⟩) 134 (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) (⟨19083893,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9064_0_0v (by simp) n9064_0_0t0
private theorem n9064_0_0j1 : SpanFeatureComponent (atomOwner ⟨9064,by decide⟩) 134 (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) (⟨19083893,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9064_0_0v (by simp) n9064_0_0t1
private theorem n9064_0_0j2 : SpanFeatureComponent (atomOwner ⟨9064,by decide⟩) 134 (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) (⟨19083893,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9064_0_0v (by simp) n9064_0_0t2
private theorem n9064_0_0j3 : SpanFeatureComponent (atomOwner ⟨9064,by decide⟩) 134 (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) (⟨19083893,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9064_0_0v (by simp) n9064_0_0t3
private theorem n9064_0_0j5 : SpanFeatureComponent (atomOwner ⟨9064,by decide⟩) 134 (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) (⟨19083893,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9064_0_0v (by simp) n9064_0_0t5
private theorem n9064_0_0j6 : SpanFeatureComponent (atomOwner ⟨9064,by decide⟩) 134 (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) (⟨19083893,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9064_0_0v (fun _ => activeSpan134) n9064_0_0t6
private theorem n9064_0_0j7 : SpanFeatureComponent (atomOwner ⟨9064,by decide⟩) 134 (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) (⟨19083893,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9064_0_0v (by simp) n9064_0_0t7
private theorem n9064_0_0j8 : SpanFeatureComponent (atomOwner ⟨9064,by decide⟩) 134 (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) (⟨19083893,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9064_0_0v (by simp) n9064_0_0t8
private theorem n9064_0_0j9 : SpanFeatureComponent (atomOwner ⟨9064,by decide⟩) 134 (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) (⟨19083893,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9064_0_0v (by simp) n9064_0_0t9
private theorem n9064_0_0j4 : SpanFeatureComponent (atomOwner ⟨9064,by decide⟩) 134 (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) (⟨19083893,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9064_valid endpointValue9065_valid endpointPass9064_4
private theorem n9064_0_0j10 : SpanFeatureComponent (atomOwner ⟨9064,by decide⟩) 134 (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) (⟨19083893,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9064_valid endpointValue9065_valid endpointPass9064_10
theorem atomReplay9064 : Numerics.SpanFeatureBounds (atomOwner ⟨9064,by decide⟩) (atomSpan ⟨9064,by decide⟩) (atomLeft ⟨9064,by decide⟩) (atomRight ⟨9064,by decide⟩) := by
  have hs : atomSpan ⟨9064,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9064,by decide⟩ = (⟨1130884247,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9064,by decide⟩ = (⟨19083893,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9064_0_0j0
  · exact n9064_0_0j1
  · exact n9064_0_0j2
  · exact n9064_0_0j3
  · exact n9064_0_0j4
  · exact n9064_0_0j5
  · exact n9064_0_0j6
  · exact n9064_0_0j7
  · exact n9064_0_0j8
  · exact n9064_0_0j9
  · exact n9064_0_0j10
private theorem n9065_0_0j0 : SpanFeatureComponent (atomOwner ⟨9065,by decide⟩) 134 (⟨19083893,28311552,by decide,by decide⟩ : ℚ) (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9065_0_0v (by simp) n9065_0_0t0
private theorem n9065_0_0j1 : SpanFeatureComponent (atomOwner ⟨9065,by decide⟩) 134 (⟨19083893,28311552,by decide,by decide⟩ : ℚ) (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9065_0_0v (by simp) n9065_0_0t1
private theorem n9065_0_0j2 : SpanFeatureComponent (atomOwner ⟨9065,by decide⟩) 134 (⟨19083893,28311552,by decide,by decide⟩ : ℚ) (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9065_0_0v (by simp) n9065_0_0t2
private theorem n9065_0_0j3 : SpanFeatureComponent (atomOwner ⟨9065,by decide⟩) 134 (⟨19083893,28311552,by decide,by decide⟩ : ℚ) (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9065_0_0v (by simp) n9065_0_0t3
private theorem n9065_0_0j5 : SpanFeatureComponent (atomOwner ⟨9065,by decide⟩) 134 (⟨19083893,28311552,by decide,by decide⟩ : ℚ) (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9065_0_0v (by simp) n9065_0_0t5
private theorem n9065_0_0j6 : SpanFeatureComponent (atomOwner ⟨9065,by decide⟩) 134 (⟨19083893,28311552,by decide,by decide⟩ : ℚ) (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9065_0_0v (fun _ => activeSpan134) n9065_0_0t6
private theorem n9065_0_0j7 : SpanFeatureComponent (atomOwner ⟨9065,by decide⟩) 134 (⟨19083893,28311552,by decide,by decide⟩ : ℚ) (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9065_0_0v (by simp) n9065_0_0t7
private theorem n9065_0_0j8 : SpanFeatureComponent (atomOwner ⟨9065,by decide⟩) 134 (⟨19083893,28311552,by decide,by decide⟩ : ℚ) (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9065_0_0v (by simp) n9065_0_0t8
private theorem n9065_0_0j9 : SpanFeatureComponent (atomOwner ⟨9065,by decide⟩) 134 (⟨19083893,28311552,by decide,by decide⟩ : ℚ) (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9065_0_0v (by simp) n9065_0_0t9
private theorem n9065_0_0j4 : SpanFeatureComponent (atomOwner ⟨9065,by decide⟩) 134 (⟨19083893,28311552,by decide,by decide⟩ : ℚ) (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9065_valid endpointValue9066_valid endpointPass9065_4
private theorem n9065_0_0j10 : SpanFeatureComponent (atomOwner ⟨9065,by decide⟩) 134 (⟨19083893,28311552,by decide,by decide⟩ : ℚ) (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9065_valid endpointValue9066_valid endpointPass9065_10
theorem atomReplay9065 : Numerics.SpanFeatureBounds (atomOwner ⟨9065,by decide⟩) (atomSpan ⟨9065,by decide⟩) (atomLeft ⟨9065,by decide⟩) (atomRight ⟨9065,by decide⟩) := by
  have hs : atomSpan ⟨9065,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9065,by decide⟩ = (⟨19083893,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9065,by decide⟩ = (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9065_0_0j0
  · exact n9065_0_0j1
  · exact n9065_0_0j2
  · exact n9065_0_0j3
  · exact n9065_0_0j4
  · exact n9065_0_0j5
  · exact n9065_0_0j6
  · exact n9065_0_0j7
  · exact n9065_0_0j8
  · exact n9065_0_0j9
  · exact n9065_0_0j10
private theorem n9066_0_0j0 : SpanFeatureComponent (atomOwner ⟨9066,by decide⟩) 134 (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) (⟨28273087,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9066_0_0v (by simp) n9066_0_0t0
private theorem n9066_0_0j1 : SpanFeatureComponent (atomOwner ⟨9066,by decide⟩) 134 (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) (⟨28273087,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9066_0_0v (by simp) n9066_0_0t1
private theorem n9066_0_0j2 : SpanFeatureComponent (atomOwner ⟨9066,by decide⟩) 134 (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) (⟨28273087,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9066_0_0v (by simp) n9066_0_0t2
private theorem n9066_0_0j3 : SpanFeatureComponent (atomOwner ⟨9066,by decide⟩) 134 (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) (⟨28273087,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9066_0_0v (by simp) n9066_0_0t3
private theorem n9066_0_0j5 : SpanFeatureComponent (atomOwner ⟨9066,by decide⟩) 134 (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) (⟨28273087,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9066_0_0v (by simp) n9066_0_0t5
private theorem n9066_0_0j6 : SpanFeatureComponent (atomOwner ⟨9066,by decide⟩) 134 (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) (⟨28273087,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9066_0_0v (fun _ => activeSpan134) n9066_0_0t6
private theorem n9066_0_0j7 : SpanFeatureComponent (atomOwner ⟨9066,by decide⟩) 134 (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) (⟨28273087,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9066_0_0v (by simp) n9066_0_0t7
private theorem n9066_0_0j8 : SpanFeatureComponent (atomOwner ⟨9066,by decide⟩) 134 (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) (⟨28273087,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9066_0_0v (by simp) n9066_0_0t8
private theorem n9066_0_0j9 : SpanFeatureComponent (atomOwner ⟨9066,by decide⟩) 134 (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) (⟨28273087,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9066_0_0v (by simp) n9066_0_0t9
private theorem n9066_0_0j4 : SpanFeatureComponent (atomOwner ⟨9066,by decide⟩) 134 (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) (⟨28273087,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9066_valid endpointValue9067_valid endpointPass9066_4
private theorem n9066_0_0j10 : SpanFeatureComponent (atomOwner ⟨9066,by decide⟩) 134 (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) (⟨28273087,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9066_valid endpointValue9067_valid endpointPass9066_10
theorem atomReplay9066 : Numerics.SpanFeatureBounds (atomOwner ⟨9066,by decide⟩) (atomSpan ⟨9066,by decide⟩) (atomLeft ⟨9066,by decide⟩) (atomRight ⟨9066,by decide⟩) := by
  have hs : atomSpan ⟨9066,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9066,by decide⟩ = (⟨30534581899,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9066,by decide⟩ = (⟨28273087,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9066_0_0j0
  · exact n9066_0_0j1
  · exact n9066_0_0j2
  · exact n9066_0_0j3
  · exact n9066_0_0j4
  · exact n9066_0_0j5
  · exact n9066_0_0j6
  · exact n9066_0_0j7
  · exact n9066_0_0j8
  · exact n9066_0_0j9
  · exact n9066_0_0j10
private theorem n9067_0_0j0 : SpanFeatureComponent (atomOwner ⟨9067,by decide⟩) 134 (⟨28273087,41943040,by decide,by decide⟩ : ℚ) (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9067_0_0v (by simp) n9067_0_0t0
private theorem n9067_0_0j1 : SpanFeatureComponent (atomOwner ⟨9067,by decide⟩) 134 (⟨28273087,41943040,by decide,by decide⟩ : ℚ) (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9067_0_0v (by simp) n9067_0_0t1
private theorem n9067_0_0j2 : SpanFeatureComponent (atomOwner ⟨9067,by decide⟩) 134 (⟨28273087,41943040,by decide,by decide⟩ : ℚ) (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9067_0_0v (by simp) n9067_0_0t2
private theorem n9067_0_0j3 : SpanFeatureComponent (atomOwner ⟨9067,by decide⟩) 134 (⟨28273087,41943040,by decide,by decide⟩ : ℚ) (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9067_0_0v (by simp) n9067_0_0t3
private theorem n9067_0_0j5 : SpanFeatureComponent (atomOwner ⟨9067,by decide⟩) 134 (⟨28273087,41943040,by decide,by decide⟩ : ℚ) (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9067_0_0v (by simp) n9067_0_0t5
private theorem n9067_0_0j6 : SpanFeatureComponent (atomOwner ⟨9067,by decide⟩) 134 (⟨28273087,41943040,by decide,by decide⟩ : ℚ) (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9067_0_0v (fun _ => activeSpan134) n9067_0_0t6
private theorem n9067_0_0j7 : SpanFeatureComponent (atomOwner ⟨9067,by decide⟩) 134 (⟨28273087,41943040,by decide,by decide⟩ : ℚ) (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9067_0_0v (by simp) n9067_0_0t7
private theorem n9067_0_0j8 : SpanFeatureComponent (atomOwner ⟨9067,by decide⟩) 134 (⟨28273087,41943040,by decide,by decide⟩ : ℚ) (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9067_0_0v (by simp) n9067_0_0t8
private theorem n9067_0_0j9 : SpanFeatureComponent (atomOwner ⟨9067,by decide⟩) 134 (⟨28273087,41943040,by decide,by decide⟩ : ℚ) (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9067_0_0v (by simp) n9067_0_0t9
private theorem n9067_0_0j4 : SpanFeatureComponent (atomOwner ⟨9067,by decide⟩) 134 (⟨28273087,41943040,by decide,by decide⟩ : ℚ) (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9067_valid endpointValue9068_valid endpointPass9067_4
private theorem n9067_0_0j10 : SpanFeatureComponent (atomOwner ⟨9067,by decide⟩) 134 (⟨28273087,41943040,by decide,by decide⟩ : ℚ) (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9067_valid endpointValue9068_valid endpointPass9067_10
theorem atomReplay9067 : Numerics.SpanFeatureBounds (atomOwner ⟨9067,by decide⟩) (atomSpan ⟨9067,by decide⟩) (atomLeft ⟨9067,by decide⟩) (atomRight ⟨9067,by decide⟩) := by
  have hs : atomSpan ⟨9067,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9067,by decide⟩ = (⟨28273087,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9067,by decide⟩ = (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9067_0_0j0
  · exact n9067_0_0j1
  · exact n9067_0_0j2
  · exact n9067_0_0j3
  · exact n9067_0_0j4
  · exact n9067_0_0j5
  · exact n9067_0_0j6
  · exact n9067_0_0j7
  · exact n9067_0_0j8
  · exact n9067_0_0j9
  · exact n9067_0_0j10
private theorem n9068_0_0j0 : SpanFeatureComponent (atomOwner ⟨9068,by decide⟩) 134 (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) (⟨7454989,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9068_0_0v (by simp) n9068_0_0t0
private theorem n9068_0_0j1 : SpanFeatureComponent (atomOwner ⟨9068,by decide⟩) 134 (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) (⟨7454989,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9068_0_0v (by simp) n9068_0_0t1
private theorem n9068_0_0j2 : SpanFeatureComponent (atomOwner ⟨9068,by decide⟩) 134 (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) (⟨7454989,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9068_0_0v (by simp) n9068_0_0t2
private theorem n9068_0_0j3 : SpanFeatureComponent (atomOwner ⟨9068,by decide⟩) 134 (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) (⟨7454989,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9068_0_0v (by simp) n9068_0_0t3
private theorem n9068_0_0j5 : SpanFeatureComponent (atomOwner ⟨9068,by decide⟩) 134 (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) (⟨7454989,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9068_0_0v (by simp) n9068_0_0t5
private theorem n9068_0_0j6 : SpanFeatureComponent (atomOwner ⟨9068,by decide⟩) 134 (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) (⟨7454989,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9068_0_0v (fun _ => activeSpan134) n9068_0_0t6
private theorem n9068_0_0j7 : SpanFeatureComponent (atomOwner ⟨9068,by decide⟩) 134 (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) (⟨7454989,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9068_0_0v (by simp) n9068_0_0t7
private theorem n9068_0_0j8 : SpanFeatureComponent (atomOwner ⟨9068,by decide⟩) 134 (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) (⟨7454989,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9068_0_0v (by simp) n9068_0_0t8
private theorem n9068_0_0j9 : SpanFeatureComponent (atomOwner ⟨9068,by decide⟩) 134 (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) (⟨7454989,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9068_0_0v (by simp) n9068_0_0t9
private theorem n9068_0_0j4 : SpanFeatureComponent (atomOwner ⟨9068,by decide⟩) 134 (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) (⟨7454989,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9068_valid endpointValue9069_valid endpointPass9068_4
private theorem n9068_0_0j10 : SpanFeatureComponent (atomOwner ⟨9068,by decide⟩) 134 (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) (⟨7454989,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9068_valid endpointValue9069_valid endpointPass9068_10
theorem atomReplay9068 : Numerics.SpanFeatureBounds (atomOwner ⟨9068,by decide⟩) (atomSpan ⟨9068,by decide⟩) (atomLeft ⟨9068,by decide⟩) (atomRight ⟨9068,by decide⟩) := by
  have hs : atomSpan ⟨9068,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9068,by decide⟩ = (⟨30535284977,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9068,by decide⟩ = (⟨7454989,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9068_0_0j0
  · exact n9068_0_0j1
  · exact n9068_0_0j2
  · exact n9068_0_0j3
  · exact n9068_0_0j4
  · exact n9068_0_0j5
  · exact n9068_0_0j6
  · exact n9068_0_0j7
  · exact n9068_0_0j8
  · exact n9068_0_0j9
  · exact n9068_0_0j10
private theorem n9069_0_0j0 : SpanFeatureComponent (atomOwner ⟨9069,by decide⟩) 134 (⟨7454989,11059200,by decide,by decide⟩ : ℚ) (⟨226192473,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9069_0_0v (by simp) n9069_0_0t0
private theorem n9069_0_0j1 : SpanFeatureComponent (atomOwner ⟨9069,by decide⟩) 134 (⟨7454989,11059200,by decide,by decide⟩ : ℚ) (⟨226192473,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9069_0_0v (by simp) n9069_0_0t1
private theorem n9069_0_0j2 : SpanFeatureComponent (atomOwner ⟨9069,by decide⟩) 134 (⟨7454989,11059200,by decide,by decide⟩ : ℚ) (⟨226192473,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9069_0_0v (by simp) n9069_0_0t2
private theorem n9069_0_0j3 : SpanFeatureComponent (atomOwner ⟨9069,by decide⟩) 134 (⟨7454989,11059200,by decide,by decide⟩ : ℚ) (⟨226192473,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9069_0_0v (by simp) n9069_0_0t3
private theorem n9069_0_0j5 : SpanFeatureComponent (atomOwner ⟨9069,by decide⟩) 134 (⟨7454989,11059200,by decide,by decide⟩ : ℚ) (⟨226192473,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9069_0_0v (by simp) n9069_0_0t5
private theorem n9069_0_0j6 : SpanFeatureComponent (atomOwner ⟨9069,by decide⟩) 134 (⟨7454989,11059200,by decide,by decide⟩ : ℚ) (⟨226192473,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9069_0_0v (fun _ => activeSpan134) n9069_0_0t6
private theorem n9069_0_0j7 : SpanFeatureComponent (atomOwner ⟨9069,by decide⟩) 134 (⟨7454989,11059200,by decide,by decide⟩ : ℚ) (⟨226192473,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9069_0_0v (by simp) n9069_0_0t7
private theorem n9069_0_0j8 : SpanFeatureComponent (atomOwner ⟨9069,by decide⟩) 134 (⟨7454989,11059200,by decide,by decide⟩ : ℚ) (⟨226192473,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9069_0_0v (by simp) n9069_0_0t8
private theorem n9069_0_0j9 : SpanFeatureComponent (atomOwner ⟨9069,by decide⟩) 134 (⟨7454989,11059200,by decide,by decide⟩ : ℚ) (⟨226192473,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9069_0_0v (by simp) n9069_0_0t9
private theorem n9069_0_0j4 : SpanFeatureComponent (atomOwner ⟨9069,by decide⟩) 134 (⟨7454989,11059200,by decide,by decide⟩ : ℚ) (⟨226192473,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9069_valid endpointValue9070_valid endpointPass9069_4
private theorem n9069_0_0j10 : SpanFeatureComponent (atomOwner ⟨9069,by decide⟩) 134 (⟨7454989,11059200,by decide,by decide⟩ : ℚ) (⟨226192473,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9069_valid endpointValue9070_valid endpointPass9069_10
theorem atomReplay9069 : Numerics.SpanFeatureBounds (atomOwner ⟨9069,by decide⟩) (atomSpan ⟨9069,by decide⟩) (atomLeft ⟨9069,by decide⟩) (atomRight ⟨9069,by decide⟩) := by
  have hs : atomSpan ⟨9069,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9069,by decide⟩ = (⟨7454989,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9069,by decide⟩ = (⟨226192473,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9069_0_0j0
  · exact n9069_0_0j1
  · exact n9069_0_0j2
  · exact n9069_0_0j3
  · exact n9069_0_0j4
  · exact n9069_0_0j5
  · exact n9069_0_0j6
  · exact n9069_0_0j7
  · exact n9069_0_0j8
  · exact n9069_0_0j9
  · exact n9069_0_0j10
private theorem n9070_0_0j0 : SpanFeatureComponent (atomOwner ⟨9070,by decide⟩) 134 (⟨226192473,335544320,by decide,by decide⟩ : ℚ) (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9070_0_0v (by simp) n9070_0_0t0
private theorem n9070_0_0j1 : SpanFeatureComponent (atomOwner ⟨9070,by decide⟩) 134 (⟨226192473,335544320,by decide,by decide⟩ : ℚ) (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9070_0_0v (by simp) n9070_0_0t1
private theorem n9070_0_0j2 : SpanFeatureComponent (atomOwner ⟨9070,by decide⟩) 134 (⟨226192473,335544320,by decide,by decide⟩ : ℚ) (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9070_0_0v (by simp) n9070_0_0t2
private theorem n9070_0_0j3 : SpanFeatureComponent (atomOwner ⟨9070,by decide⟩) 134 (⟨226192473,335544320,by decide,by decide⟩ : ℚ) (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9070_0_0v (by simp) n9070_0_0t3
private theorem n9070_0_0j5 : SpanFeatureComponent (atomOwner ⟨9070,by decide⟩) 134 (⟨226192473,335544320,by decide,by decide⟩ : ℚ) (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9070_0_0v (by simp) n9070_0_0t5
private theorem n9070_0_0j6 : SpanFeatureComponent (atomOwner ⟨9070,by decide⟩) 134 (⟨226192473,335544320,by decide,by decide⟩ : ℚ) (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9070_0_0v (fun _ => activeSpan134) n9070_0_0t6
private theorem n9070_0_0j7 : SpanFeatureComponent (atomOwner ⟨9070,by decide⟩) 134 (⟨226192473,335544320,by decide,by decide⟩ : ℚ) (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9070_0_0v (by simp) n9070_0_0t7
private theorem n9070_0_0j8 : SpanFeatureComponent (atomOwner ⟨9070,by decide⟩) 134 (⟨226192473,335544320,by decide,by decide⟩ : ℚ) (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9070_0_0v (by simp) n9070_0_0t8
private theorem n9070_0_0j9 : SpanFeatureComponent (atomOwner ⟨9070,by decide⟩) 134 (⟨226192473,335544320,by decide,by decide⟩ : ℚ) (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9070_0_0v (by simp) n9070_0_0t9
private theorem n9070_0_0j4 : SpanFeatureComponent (atomOwner ⟨9070,by decide⟩) 134 (⟨226192473,335544320,by decide,by decide⟩ : ℚ) (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9070_valid endpointValue9071_valid endpointPass9070_4
private theorem n9070_0_0j10 : SpanFeatureComponent (atomOwner ⟨9070,by decide⟩) 134 (⟨226192473,335544320,by decide,by decide⟩ : ℚ) (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9070_valid endpointValue9071_valid endpointPass9070_10
theorem atomReplay9070 : Numerics.SpanFeatureBounds (atomOwner ⟨9070,by decide⟩) (atomSpan ⟨9070,by decide⟩) (atomLeft ⟨9070,by decide⟩) (atomRight ⟨9070,by decide⟩) := by
  have hs : atomSpan ⟨9070,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9070,by decide⟩ = (⟨226192473,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9070,by decide⟩ = (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9070_0_0j0
  · exact n9070_0_0j1
  · exact n9070_0_0j2
  · exact n9070_0_0j3
  · exact n9070_0_0j4
  · exact n9070_0_0j5
  · exact n9070_0_0j6
  · exact n9070_0_0j7
  · exact n9070_0_0j8
  · exact n9070_0_0j9
  · exact n9070_0_0j10
private theorem n9071_0_0j0 : SpanFeatureComponent (atomOwner ⟨9071,by decide⟩) 134 (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9071_0_0v (by simp) n9071_0_0t0
private theorem n9071_0_0j1 : SpanFeatureComponent (atomOwner ⟨9071,by decide⟩) 134 (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9071_0_0v (by simp) n9071_0_0t1
private theorem n9071_0_0j2 : SpanFeatureComponent (atomOwner ⟨9071,by decide⟩) 134 (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9071_0_0v (by simp) n9071_0_0t2
private theorem n9071_0_0j3 : SpanFeatureComponent (atomOwner ⟨9071,by decide⟩) 134 (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9071_0_0v (by simp) n9071_0_0t3
private theorem n9071_0_0j5 : SpanFeatureComponent (atomOwner ⟨9071,by decide⟩) 134 (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9071_0_0v (by simp) n9071_0_0t5
private theorem n9071_0_0j6 : SpanFeatureComponent (atomOwner ⟨9071,by decide⟩) 134 (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9071_0_0v (fun _ => activeSpan134) n9071_0_0t6
private theorem n9071_0_0j7 : SpanFeatureComponent (atomOwner ⟨9071,by decide⟩) 134 (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9071_0_0v (by simp) n9071_0_0t7
private theorem n9071_0_0j8 : SpanFeatureComponent (atomOwner ⟨9071,by decide⟩) 134 (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9071_0_0v (by simp) n9071_0_0t8
private theorem n9071_0_0j9 : SpanFeatureComponent (atomOwner ⟨9071,by decide⟩) 134 (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9071_0_0v (by simp) n9071_0_0t9
private theorem n9071_0_0j4 : SpanFeatureComponent (atomOwner ⟨9071,by decide⟩) 134 (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9071_valid endpointValue9072_valid endpointPass9071_4
private theorem n9071_0_0j10 : SpanFeatureComponent (atomOwner ⟨9071,by decide⟩) 134 (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9071_valid endpointValue9072_valid endpointPass9071_10
theorem atomReplay9071 : Numerics.SpanFeatureBounds (atomOwner ⟨9071,by decide⟩) (atomSpan ⟨9071,by decide⟩) (atomLeft ⟨9071,by decide⟩) (atomRight ⟨9071,by decide⟩) := by
  have hs : atomSpan ⟨9071,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9071,by decide⟩ = (⟨3817041463,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9071,by decide⟩ = (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9071_0_0j0
  · exact n9071_0_0j1
  · exact n9071_0_0j2
  · exact n9071_0_0j3
  · exact n9071_0_0j4
  · exact n9071_0_0j5
  · exact n9071_0_0j6
  · exact n9071_0_0j7
  · exact n9071_0_0j8
  · exact n9071_0_0j9
  · exact n9071_0_0j10
private theorem n9072_0_0j0 : SpanFeatureComponent (atomOwner ⟨9072,by decide⟩) 134 (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) (⟨17671889,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9072_0_0v (by simp) n9072_0_0t0
private theorem n9072_0_0j1 : SpanFeatureComponent (atomOwner ⟨9072,by decide⟩) 134 (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) (⟨17671889,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9072_0_0v (by simp) n9072_0_0t1
private theorem n9072_0_0j2 : SpanFeatureComponent (atomOwner ⟨9072,by decide⟩) 134 (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) (⟨17671889,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9072_0_0v (by simp) n9072_0_0t2
private theorem n9072_0_0j3 : SpanFeatureComponent (atomOwner ⟨9072,by decide⟩) 134 (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) (⟨17671889,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9072_0_0v (by simp) n9072_0_0t3
private theorem n9072_0_0j5 : SpanFeatureComponent (atomOwner ⟨9072,by decide⟩) 134 (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) (⟨17671889,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9072_0_0v (by simp) n9072_0_0t5
private theorem n9072_0_0j6 : SpanFeatureComponent (atomOwner ⟨9072,by decide⟩) 134 (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) (⟨17671889,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9072_0_0v (fun _ => activeSpan134) n9072_0_0t6
private theorem n9072_0_0j7 : SpanFeatureComponent (atomOwner ⟨9072,by decide⟩) 134 (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) (⟨17671889,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9072_0_0v (by simp) n9072_0_0t7
private theorem n9072_0_0j8 : SpanFeatureComponent (atomOwner ⟨9072,by decide⟩) 134 (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) (⟨17671889,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9072_0_0v (by simp) n9072_0_0t8
private theorem n9072_0_0j9 : SpanFeatureComponent (atomOwner ⟨9072,by decide⟩) 134 (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) (⟨17671889,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9072_0_0v (by simp) n9072_0_0t9
private theorem n9072_0_0j4 : SpanFeatureComponent (atomOwner ⟨9072,by decide⟩) 134 (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) (⟨17671889,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9072_valid endpointValue9073_valid endpointPass9072_4
private theorem n9072_0_0j10 : SpanFeatureComponent (atomOwner ⟨9072,by decide⟩) 134 (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) (⟨17671889,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9072_valid endpointValue9073_valid endpointPass9072_10
theorem atomReplay9072 : Numerics.SpanFeatureBounds (atomOwner ⟨9072,by decide⟩) (atomSpan ⟨9072,by decide⟩) (atomLeft ⟨9072,by decide⟩) (atomRight ⟨9072,by decide⟩) := by
  have hs : atomSpan ⟨9072,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9072,by decide⟩ = (⟨6107335697,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9072,by decide⟩ = (⟨17671889,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9072_0_0j0
  · exact n9072_0_0j1
  · exact n9072_0_0j2
  · exact n9072_0_0j3
  · exact n9072_0_0j4
  · exact n9072_0_0j5
  · exact n9072_0_0j6
  · exact n9072_0_0j7
  · exact n9072_0_0j8
  · exact n9072_0_0j9
  · exact n9072_0_0j10
private theorem n9073_0_0j0 : SpanFeatureComponent (atomOwner ⟨9073,by decide⟩) 134 (⟨17671889,26214400,by decide,by decide⟩ : ℚ) (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9073_0_0v (by simp) n9073_0_0t0
private theorem n9073_0_0j1 : SpanFeatureComponent (atomOwner ⟨9073,by decide⟩) 134 (⟨17671889,26214400,by decide,by decide⟩ : ℚ) (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9073_0_0v (by simp) n9073_0_0t1
private theorem n9073_0_0j2 : SpanFeatureComponent (atomOwner ⟨9073,by decide⟩) 134 (⟨17671889,26214400,by decide,by decide⟩ : ℚ) (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9073_0_0v (by simp) n9073_0_0t2
private theorem n9073_0_0j3 : SpanFeatureComponent (atomOwner ⟨9073,by decide⟩) 134 (⟨17671889,26214400,by decide,by decide⟩ : ℚ) (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9073_0_0v (by simp) n9073_0_0t3
private theorem n9073_0_0j5 : SpanFeatureComponent (atomOwner ⟨9073,by decide⟩) 134 (⟨17671889,26214400,by decide,by decide⟩ : ℚ) (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9073_0_0v (by simp) n9073_0_0t5
private theorem n9073_0_0j6 : SpanFeatureComponent (atomOwner ⟨9073,by decide⟩) 134 (⟨17671889,26214400,by decide,by decide⟩ : ℚ) (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9073_0_0v (fun _ => activeSpan134) n9073_0_0t6
private theorem n9073_0_0j7 : SpanFeatureComponent (atomOwner ⟨9073,by decide⟩) 134 (⟨17671889,26214400,by decide,by decide⟩ : ℚ) (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9073_0_0v (by simp) n9073_0_0t7
private theorem n9073_0_0j8 : SpanFeatureComponent (atomOwner ⟨9073,by decide⟩) 134 (⟨17671889,26214400,by decide,by decide⟩ : ℚ) (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9073_0_0v (by simp) n9073_0_0t8
private theorem n9073_0_0j9 : SpanFeatureComponent (atomOwner ⟨9073,by decide⟩) 134 (⟨17671889,26214400,by decide,by decide⟩ : ℚ) (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9073_0_0v (by simp) n9073_0_0t9
private theorem n9073_0_0j4 : SpanFeatureComponent (atomOwner ⟨9073,by decide⟩) 134 (⟨17671889,26214400,by decide,by decide⟩ : ℚ) (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9073_valid endpointValue9074_valid endpointPass9073_4
private theorem n9073_0_0j10 : SpanFeatureComponent (atomOwner ⟨9073,by decide⟩) 134 (⟨17671889,26214400,by decide,by decide⟩ : ℚ) (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9073_valid endpointValue9074_valid endpointPass9073_10
theorem atomReplay9073 : Numerics.SpanFeatureBounds (atomOwner ⟨9073,by decide⟩) (atomSpan ⟨9073,by decide⟩) (atomLeft ⟨9073,by decide⟩) (atomRight ⟨9073,by decide⟩) := by
  have hs : atomSpan ⟨9073,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9073,by decide⟩ = (⟨17671889,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9073,by decide⟩ = (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9073_0_0j0
  · exact n9073_0_0j1
  · exact n9073_0_0j2
  · exact n9073_0_0j3
  · exact n9073_0_0j4
  · exact n9073_0_0j5
  · exact n9073_0_0j6
  · exact n9073_0_0j7
  · exact n9073_0_0j8
  · exact n9073_0_0j9
  · exact n9073_0_0j10
private theorem n9074_0_0j0 : SpanFeatureComponent (atomOwner ⟨9074,by decide⟩) 134 (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9074_0_0v (by simp) n9074_0_0t0
private theorem n9074_0_0j1 : SpanFeatureComponent (atomOwner ⟨9074,by decide⟩) 134 (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9074_0_0v (by simp) n9074_0_0t1
private theorem n9074_0_0j2 : SpanFeatureComponent (atomOwner ⟨9074,by decide⟩) 134 (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9074_0_0v (by simp) n9074_0_0t2
private theorem n9074_0_0j3 : SpanFeatureComponent (atomOwner ⟨9074,by decide⟩) 134 (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9074_0_0v (by simp) n9074_0_0t3
private theorem n9074_0_0j5 : SpanFeatureComponent (atomOwner ⟨9074,by decide⟩) 134 (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9074_0_0v (by simp) n9074_0_0t5
private theorem n9074_0_0j6 : SpanFeatureComponent (atomOwner ⟨9074,by decide⟩) 134 (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9074_0_0v (fun _ => activeSpan134) n9074_0_0t6
private theorem n9074_0_0j7 : SpanFeatureComponent (atomOwner ⟨9074,by decide⟩) 134 (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9074_0_0v (by simp) n9074_0_0t7
private theorem n9074_0_0j8 : SpanFeatureComponent (atomOwner ⟨9074,by decide⟩) 134 (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9074_0_0v (by simp) n9074_0_0t8
private theorem n9074_0_0j9 : SpanFeatureComponent (atomOwner ⟨9074,by decide⟩) 134 (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9074_0_0v (by simp) n9074_0_0t9
private theorem n9074_0_0j4 : SpanFeatureComponent (atomOwner ⟨9074,by decide⟩) 134 (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9074_valid endpointValue9075_valid endpointPass9074_4
private theorem n9074_0_0j10 : SpanFeatureComponent (atomOwner ⟨9074,by decide⟩) 134 (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9074_valid endpointValue9075_valid endpointPass9074_10
theorem atomReplay9074 : Numerics.SpanFeatureBounds (atomOwner ⟨9074,by decide⟩) (atomSpan ⟨9074,by decide⟩) (atomLeft ⟨9074,by decide⟩) (atomRight ⟨9074,by decide⟩) := by
  have hs : atomSpan ⟨9074,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9074,by decide⟩ = (⟨30537368819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9074,by decide⟩ = (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9074_0_0j0
  · exact n9074_0_0j1
  · exact n9074_0_0j2
  · exact n9074_0_0j3
  · exact n9074_0_0j4
  · exact n9074_0_0j5
  · exact n9074_0_0j6
  · exact n9074_0_0j7
  · exact n9074_0_0j8
  · exact n9074_0_0j9
  · exact n9074_0_0j10
private theorem n9075_0_0j0 : SpanFeatureComponent (atomOwner ⟨9075,by decide⟩) 134 (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9075_0_0v (by simp) n9075_0_0t0
private theorem n9075_0_0j1 : SpanFeatureComponent (atomOwner ⟨9075,by decide⟩) 134 (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9075_0_0v (by simp) n9075_0_0t1
private theorem n9075_0_0j2 : SpanFeatureComponent (atomOwner ⟨9075,by decide⟩) 134 (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9075_0_0v (by simp) n9075_0_0t2
private theorem n9075_0_0j3 : SpanFeatureComponent (atomOwner ⟨9075,by decide⟩) 134 (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9075_0_0v (by simp) n9075_0_0t3
private theorem n9075_0_0j5 : SpanFeatureComponent (atomOwner ⟨9075,by decide⟩) 134 (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9075_0_0v (by simp) n9075_0_0t5
private theorem n9075_0_0j6 : SpanFeatureComponent (atomOwner ⟨9075,by decide⟩) 134 (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9075_0_0v (fun _ => activeSpan134) n9075_0_0t6
private theorem n9075_0_0j7 : SpanFeatureComponent (atomOwner ⟨9075,by decide⟩) 134 (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9075_0_0v (by simp) n9075_0_0t7
private theorem n9075_0_0j8 : SpanFeatureComponent (atomOwner ⟨9075,by decide⟩) 134 (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9075_0_0v (by simp) n9075_0_0t8
private theorem n9075_0_0j9 : SpanFeatureComponent (atomOwner ⟨9075,by decide⟩) 134 (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9075_0_0v (by simp) n9075_0_0t9
private theorem n9075_0_0j4 : SpanFeatureComponent (atomOwner ⟨9075,by decide⟩) 134 (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9075_valid endpointValue9076_valid endpointPass9075_4
private theorem n9075_0_0j10 : SpanFeatureComponent (atomOwner ⟨9075,by decide⟩) 134 (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9075_valid endpointValue9076_valid endpointPass9075_10
theorem atomReplay9075 : Numerics.SpanFeatureBounds (atomOwner ⟨9075,by decide⟩) (atomSpan ⟨9075,by decide⟩) (atomLeft ⟨9075,by decide⟩) (atomRight ⟨9075,by decide⟩) := by
  have hs : atomSpan ⟨9075,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9075,by decide⟩ = (⟨763442809,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9075,by decide⟩ = (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9075_0_0j0
  · exact n9075_0_0j1
  · exact n9075_0_0j2
  · exact n9075_0_0j3
  · exact n9075_0_0j4
  · exact n9075_0_0j5
  · exact n9075_0_0j6
  · exact n9075_0_0j7
  · exact n9075_0_0j8
  · exact n9075_0_0j9
  · exact n9075_0_0j10
private theorem n9076_0_0j0 : SpanFeatureComponent (atomOwner ⟨9076,by decide⟩) 134 (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) (⟨11929061,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9076_0_0v (by simp) n9076_0_0t0
private theorem n9076_0_0j1 : SpanFeatureComponent (atomOwner ⟨9076,by decide⟩) 134 (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) (⟨11929061,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9076_0_0v (by simp) n9076_0_0t1
private theorem n9076_0_0j2 : SpanFeatureComponent (atomOwner ⟨9076,by decide⟩) 134 (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) (⟨11929061,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9076_0_0v (by simp) n9076_0_0t2
private theorem n9076_0_0j3 : SpanFeatureComponent (atomOwner ⟨9076,by decide⟩) 134 (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) (⟨11929061,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9076_0_0v (by simp) n9076_0_0t3
private theorem n9076_0_0j5 : SpanFeatureComponent (atomOwner ⟨9076,by decide⟩) 134 (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) (⟨11929061,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9076_0_0v (by simp) n9076_0_0t5
private theorem n9076_0_0j6 : SpanFeatureComponent (atomOwner ⟨9076,by decide⟩) 134 (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) (⟨11929061,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9076_0_0v (fun _ => activeSpan134) n9076_0_0t6
private theorem n9076_0_0j7 : SpanFeatureComponent (atomOwner ⟨9076,by decide⟩) 134 (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) (⟨11929061,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9076_0_0v (by simp) n9076_0_0t7
private theorem n9076_0_0j8 : SpanFeatureComponent (atomOwner ⟨9076,by decide⟩) 134 (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) (⟨11929061,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9076_0_0v (by simp) n9076_0_0t8
private theorem n9076_0_0j9 : SpanFeatureComponent (atomOwner ⟨9076,by decide⟩) 134 (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) (⟨11929061,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9076_0_0v (by simp) n9076_0_0t9
private theorem n9076_0_0j4 : SpanFeatureComponent (atomOwner ⟨9076,by decide⟩) 134 (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) (⟨11929061,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9076_valid endpointValue9077_valid endpointPass9076_4
private theorem n9076_0_0j10 : SpanFeatureComponent (atomOwner ⟨9076,by decide⟩) 134 (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) (⟨11929061,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9076_valid endpointValue9077_valid endpointPass9076_10
theorem atomReplay9076 : Numerics.SpanFeatureBounds (atomOwner ⟨9076,by decide⟩) (atomSpan ⟨9076,by decide⟩) (atomLeft ⟨9076,by decide⟩) (atomRight ⟨9076,by decide⟩) := by
  have hs : atomSpan ⟨9076,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9076,by decide⟩ = (⟨1131039067,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9076,by decide⟩ = (⟨11929061,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9076_0_0j0
  · exact n9076_0_0j1
  · exact n9076_0_0j2
  · exact n9076_0_0j3
  · exact n9076_0_0j4
  · exact n9076_0_0j5
  · exact n9076_0_0j6
  · exact n9076_0_0j7
  · exact n9076_0_0j8
  · exact n9076_0_0j9
  · exact n9076_0_0j10
private theorem n9077_0_0j0 : SpanFeatureComponent (atomOwner ⟨9077,by decide⟩) 134 (⟨11929061,17694720,by decide,by decide⟩ : ℚ) (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9077_0_0v (by simp) n9077_0_0t0
private theorem n9077_0_0j1 : SpanFeatureComponent (atomOwner ⟨9077,by decide⟩) 134 (⟨11929061,17694720,by decide,by decide⟩ : ℚ) (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9077_0_0v (by simp) n9077_0_0t1
private theorem n9077_0_0j2 : SpanFeatureComponent (atomOwner ⟨9077,by decide⟩) 134 (⟨11929061,17694720,by decide,by decide⟩ : ℚ) (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9077_0_0v (by simp) n9077_0_0t2
private theorem n9077_0_0j3 : SpanFeatureComponent (atomOwner ⟨9077,by decide⟩) 134 (⟨11929061,17694720,by decide,by decide⟩ : ℚ) (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9077_0_0v (by simp) n9077_0_0t3
private theorem n9077_0_0j5 : SpanFeatureComponent (atomOwner ⟨9077,by decide⟩) 134 (⟨11929061,17694720,by decide,by decide⟩ : ℚ) (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9077_0_0v (by simp) n9077_0_0t5
private theorem n9077_0_0j6 : SpanFeatureComponent (atomOwner ⟨9077,by decide⟩) 134 (⟨11929061,17694720,by decide,by decide⟩ : ℚ) (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9077_0_0v (fun _ => activeSpan134) n9077_0_0t6
private theorem n9077_0_0j7 : SpanFeatureComponent (atomOwner ⟨9077,by decide⟩) 134 (⟨11929061,17694720,by decide,by decide⟩ : ℚ) (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9077_0_0v (by simp) n9077_0_0t7
private theorem n9077_0_0j8 : SpanFeatureComponent (atomOwner ⟨9077,by decide⟩) 134 (⟨11929061,17694720,by decide,by decide⟩ : ℚ) (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9077_0_0v (by simp) n9077_0_0t8
private theorem n9077_0_0j9 : SpanFeatureComponent (atomOwner ⟨9077,by decide⟩) 134 (⟨11929061,17694720,by decide,by decide⟩ : ℚ) (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9077_0_0v (by simp) n9077_0_0t9
private theorem n9077_0_0j4 : SpanFeatureComponent (atomOwner ⟨9077,by decide⟩) 134 (⟨11929061,17694720,by decide,by decide⟩ : ℚ) (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9077_valid endpointValue9078_valid endpointPass9077_4
private theorem n9077_0_0j10 : SpanFeatureComponent (atomOwner ⟨9077,by decide⟩) 134 (⟨11929061,17694720,by decide,by decide⟩ : ℚ) (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9077_valid endpointValue9078_valid endpointPass9077_10
theorem atomReplay9077 : Numerics.SpanFeatureBounds (atomOwner ⟨9077,by decide⟩) (atomSpan ⟨9077,by decide⟩) (atomLeft ⟨9077,by decide⟩) (atomRight ⟨9077,by decide⟩) := by
  have hs : atomSpan ⟨9077,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9077,by decide⟩ = (⟨11929061,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9077,by decide⟩ = (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9077_0_0j0
  · exact n9077_0_0j1
  · exact n9077_0_0j2
  · exact n9077_0_0j3
  · exact n9077_0_0j4
  · exact n9077_0_0j5
  · exact n9077_0_0j6
  · exact n9077_0_0j7
  · exact n9077_0_0j8
  · exact n9077_0_0j9
  · exact n9077_0_0j10
private theorem n9078_0_0j0 : SpanFeatureComponent (atomOwner ⟨9078,by decide⟩) 134 (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) (⟨141384609,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9078_0_0v (by simp) n9078_0_0t0
private theorem n9078_0_0j1 : SpanFeatureComponent (atomOwner ⟨9078,by decide⟩) 134 (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) (⟨141384609,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9078_0_0v (by simp) n9078_0_0t1
private theorem n9078_0_0j2 : SpanFeatureComponent (atomOwner ⟨9078,by decide⟩) 134 (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) (⟨141384609,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9078_0_0v (by simp) n9078_0_0t2
private theorem n9078_0_0j3 : SpanFeatureComponent (atomOwner ⟨9078,by decide⟩) 134 (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) (⟨141384609,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9078_0_0v (by simp) n9078_0_0t3
private theorem n9078_0_0j5 : SpanFeatureComponent (atomOwner ⟨9078,by decide⟩) 134 (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) (⟨141384609,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9078_0_0v (by simp) n9078_0_0t5
private theorem n9078_0_0j6 : SpanFeatureComponent (atomOwner ⟨9078,by decide⟩) 134 (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) (⟨141384609,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9078_0_0v (fun _ => activeSpan134) n9078_0_0t6
private theorem n9078_0_0j7 : SpanFeatureComponent (atomOwner ⟨9078,by decide⟩) 134 (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) (⟨141384609,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9078_0_0v (by simp) n9078_0_0t7
private theorem n9078_0_0j8 : SpanFeatureComponent (atomOwner ⟨9078,by decide⟩) 134 (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) (⟨141384609,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9078_0_0v (by simp) n9078_0_0t8
private theorem n9078_0_0j9 : SpanFeatureComponent (atomOwner ⟨9078,by decide⟩) 134 (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) (⟨141384609,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9078_0_0v (by simp) n9078_0_0t9
private theorem n9078_0_0j4 : SpanFeatureComponent (atomOwner ⟨9078,by decide⟩) 134 (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) (⟨141384609,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9078_valid endpointValue9079_valid endpointPass9078_4
private theorem n9078_0_0j10 : SpanFeatureComponent (atomOwner ⟨9078,by decide⟩) 134 (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) (⟨141384609,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9078_valid endpointValue9079_valid endpointPass9078_10
theorem atomReplay9078 : Numerics.SpanFeatureBounds (atomOwner ⟨9078,by decide⟩) (atomSpan ⟨9078,by decide⟩) (atomLeft ⟨9078,by decide⟩) (atomRight ⟨9078,by decide⟩) := by
  have hs : atomSpan ⟨9078,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9078,by decide⟩ = (⟨30538736407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9078,by decide⟩ = (⟨141384609,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9078_0_0j0
  · exact n9078_0_0j1
  · exact n9078_0_0j2
  · exact n9078_0_0j3
  · exact n9078_0_0j4
  · exact n9078_0_0j5
  · exact n9078_0_0j6
  · exact n9078_0_0j7
  · exact n9078_0_0j8
  · exact n9078_0_0j9
  · exact n9078_0_0j10
private theorem n9079_0_0j0 : SpanFeatureComponent (atomOwner ⟨9079,by decide⟩) 134 (⟨141384609,209715200,by decide,by decide⟩ : ℚ) (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9079_0_0v (by simp) n9079_0_0t0
private theorem n9079_0_0j1 : SpanFeatureComponent (atomOwner ⟨9079,by decide⟩) 134 (⟨141384609,209715200,by decide,by decide⟩ : ℚ) (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9079_0_0v (by simp) n9079_0_0t1
private theorem n9079_0_0j2 : SpanFeatureComponent (atomOwner ⟨9079,by decide⟩) 134 (⟨141384609,209715200,by decide,by decide⟩ : ℚ) (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9079_0_0v (by simp) n9079_0_0t2
private theorem n9079_0_0j3 : SpanFeatureComponent (atomOwner ⟨9079,by decide⟩) 134 (⟨141384609,209715200,by decide,by decide⟩ : ℚ) (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9079_0_0v (by simp) n9079_0_0t3
private theorem n9079_0_0j5 : SpanFeatureComponent (atomOwner ⟨9079,by decide⟩) 134 (⟨141384609,209715200,by decide,by decide⟩ : ℚ) (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9079_0_0v (by simp) n9079_0_0t5
private theorem n9079_0_0j6 : SpanFeatureComponent (atomOwner ⟨9079,by decide⟩) 134 (⟨141384609,209715200,by decide,by decide⟩ : ℚ) (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9079_0_0v (fun _ => activeSpan134) n9079_0_0t6
private theorem n9079_0_0j7 : SpanFeatureComponent (atomOwner ⟨9079,by decide⟩) 134 (⟨141384609,209715200,by decide,by decide⟩ : ℚ) (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9079_0_0v (by simp) n9079_0_0t7
private theorem n9079_0_0j8 : SpanFeatureComponent (atomOwner ⟨9079,by decide⟩) 134 (⟨141384609,209715200,by decide,by decide⟩ : ℚ) (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9079_0_0v (by simp) n9079_0_0t8
private theorem n9079_0_0j9 : SpanFeatureComponent (atomOwner ⟨9079,by decide⟩) 134 (⟨141384609,209715200,by decide,by decide⟩ : ℚ) (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9079_0_0v (by simp) n9079_0_0t9
private theorem n9079_0_0j4 : SpanFeatureComponent (atomOwner ⟨9079,by decide⟩) 134 (⟨141384609,209715200,by decide,by decide⟩ : ℚ) (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9079_valid endpointValue9080_valid endpointPass9079_4
private theorem n9079_0_0j10 : SpanFeatureComponent (atomOwner ⟨9079,by decide⟩) 134 (⟨141384609,209715200,by decide,by decide⟩ : ℚ) (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9079_valid endpointValue9080_valid endpointPass9079_10
theorem atomReplay9079 : Numerics.SpanFeatureBounds (atomOwner ⟨9079,by decide⟩) (atomSpan ⟨9079,by decide⟩) (atomLeft ⟨9079,by decide⟩) (atomRight ⟨9079,by decide⟩) := by
  have hs : atomSpan ⟨9079,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9079,by decide⟩ = (⟨141384609,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9079,by decide⟩ = (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9079_0_0j0
  · exact n9079_0_0j1
  · exact n9079_0_0j2
  · exact n9079_0_0j3
  · exact n9079_0_0j4
  · exact n9079_0_0j5
  · exact n9079_0_0j6
  · exact n9079_0_0j7
  · exact n9079_0_0j8
  · exact n9079_0_0j9
  · exact n9079_0_0j10
private theorem n9080_0_0j0 : SpanFeatureComponent (atomOwner ⟨9080,by decide⟩) 134 (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) (⟨477183601,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9080_0_0v (by simp) n9080_0_0t0
private theorem n9080_0_0j1 : SpanFeatureComponent (atomOwner ⟨9080,by decide⟩) 134 (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) (⟨477183601,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9080_0_0v (by simp) n9080_0_0t1
private theorem n9080_0_0j2 : SpanFeatureComponent (atomOwner ⟨9080,by decide⟩) 134 (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) (⟨477183601,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9080_0_0v (by simp) n9080_0_0t2
private theorem n9080_0_0j3 : SpanFeatureComponent (atomOwner ⟨9080,by decide⟩) 134 (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) (⟨477183601,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9080_0_0v (by simp) n9080_0_0t3
private theorem n9080_0_0j5 : SpanFeatureComponent (atomOwner ⟨9080,by decide⟩) 134 (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) (⟨477183601,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9080_0_0v (by simp) n9080_0_0t5
private theorem n9080_0_0j6 : SpanFeatureComponent (atomOwner ⟨9080,by decide⟩) 134 (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) (⟨477183601,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9080_0_0v (fun _ => activeSpan134) n9080_0_0t6
private theorem n9080_0_0j7 : SpanFeatureComponent (atomOwner ⟨9080,by decide⟩) 134 (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) (⟨477183601,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9080_0_0v (by simp) n9080_0_0t7
private theorem n9080_0_0j8 : SpanFeatureComponent (atomOwner ⟨9080,by decide⟩) 134 (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) (⟨477183601,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9080_0_0v (by simp) n9080_0_0t8
private theorem n9080_0_0j9 : SpanFeatureComponent (atomOwner ⟨9080,by decide⟩) 134 (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) (⟨477183601,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9080_0_0v (by simp) n9080_0_0t9
private theorem n9080_0_0j4 : SpanFeatureComponent (atomOwner ⟨9080,by decide⟩) 134 (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) (⟨477183601,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9080_valid endpointValue9081_valid endpointPass9080_4
private theorem n9080_0_0j10 : SpanFeatureComponent (atomOwner ⟨9080,by decide⟩) 134 (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) (⟨477183601,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9080_valid endpointValue9081_valid endpointPass9080_10
theorem atomReplay9080 : Numerics.SpanFeatureBounds (atomOwner ⟨9080,by decide⟩) (atomSpan ⟨9080,by decide⟩) (atomLeft ⟨9080,by decide⟩) (atomRight ⟨9080,by decide⟩) := by
  have hs : atomSpan ⟨9080,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9080,by decide⟩ = (⟨6107882713,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9080,by decide⟩ = (⟨477183601,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9080_0_0j0
  · exact n9080_0_0j1
  · exact n9080_0_0j2
  · exact n9080_0_0j3
  · exact n9080_0_0j4
  · exact n9080_0_0j5
  · exact n9080_0_0j6
  · exact n9080_0_0j7
  · exact n9080_0_0j8
  · exact n9080_0_0j9
  · exact n9080_0_0j10
private theorem n9081_0_0j0 : SpanFeatureComponent (atomOwner ⟨9081,by decide⟩) 134 (⟨477183601,707788800,by decide,by decide⟩ : ℚ) (⟨226222861,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9081_0_0v (by simp) n9081_0_0t0
private theorem n9081_0_0j1 : SpanFeatureComponent (atomOwner ⟨9081,by decide⟩) 134 (⟨477183601,707788800,by decide,by decide⟩ : ℚ) (⟨226222861,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9081_0_0v (by simp) n9081_0_0t1
private theorem n9081_0_0j2 : SpanFeatureComponent (atomOwner ⟨9081,by decide⟩) 134 (⟨477183601,707788800,by decide,by decide⟩ : ℚ) (⟨226222861,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9081_0_0v (by simp) n9081_0_0t2
private theorem n9081_0_0j3 : SpanFeatureComponent (atomOwner ⟨9081,by decide⟩) 134 (⟨477183601,707788800,by decide,by decide⟩ : ℚ) (⟨226222861,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9081_0_0v (by simp) n9081_0_0t3
private theorem n9081_0_0j5 : SpanFeatureComponent (atomOwner ⟨9081,by decide⟩) 134 (⟨477183601,707788800,by decide,by decide⟩ : ℚ) (⟨226222861,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9081_0_0v (by simp) n9081_0_0t5
private theorem n9081_0_0j6 : SpanFeatureComponent (atomOwner ⟨9081,by decide⟩) 134 (⟨477183601,707788800,by decide,by decide⟩ : ℚ) (⟨226222861,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9081_0_0v (fun _ => activeSpan134) n9081_0_0t6
private theorem n9081_0_0j7 : SpanFeatureComponent (atomOwner ⟨9081,by decide⟩) 134 (⟨477183601,707788800,by decide,by decide⟩ : ℚ) (⟨226222861,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9081_0_0v (by simp) n9081_0_0t7
private theorem n9081_0_0j8 : SpanFeatureComponent (atomOwner ⟨9081,by decide⟩) 134 (⟨477183601,707788800,by decide,by decide⟩ : ℚ) (⟨226222861,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9081_0_0v (by simp) n9081_0_0t8
private theorem n9081_0_0j9 : SpanFeatureComponent (atomOwner ⟨9081,by decide⟩) 134 (⟨477183601,707788800,by decide,by decide⟩ : ℚ) (⟨226222861,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9081_0_0v (by simp) n9081_0_0t9
private theorem n9081_0_0j4 : SpanFeatureComponent (atomOwner ⟨9081,by decide⟩) 134 (⟨477183601,707788800,by decide,by decide⟩ : ℚ) (⟨226222861,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9081_valid endpointValue9082_valid endpointPass9081_4
private theorem n9081_0_0j10 : SpanFeatureComponent (atomOwner ⟨9081,by decide⟩) 134 (⟨477183601,707788800,by decide,by decide⟩ : ℚ) (⟨226222861,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9081_valid endpointValue9082_valid endpointPass9081_10
theorem atomReplay9081 : Numerics.SpanFeatureBounds (atomOwner ⟨9081,by decide⟩) (atomSpan ⟨9081,by decide⟩) (atomLeft ⟨9081,by decide⟩) (atomRight ⟨9081,by decide⟩) := by
  have hs : atomSpan ⟨9081,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9081,by decide⟩ = (⟨477183601,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9081,by decide⟩ = (⟨226222861,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9081_0_0j0
  · exact n9081_0_0j1
  · exact n9081_0_0j2
  · exact n9081_0_0j3
  · exact n9081_0_0j4
  · exact n9081_0_0j5
  · exact n9081_0_0j6
  · exact n9081_0_0j7
  · exact n9081_0_0j8
  · exact n9081_0_0j9
  · exact n9081_0_0j10
private theorem n9082_0_0j0 : SpanFeatureComponent (atomOwner ⟨9082,by decide⟩) 134 (⟨226222861,335544320,by decide,by decide⟩ : ℚ) (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9082_0_0v (by simp) n9082_0_0t0
private theorem n9082_0_0j1 : SpanFeatureComponent (atomOwner ⟨9082,by decide⟩) 134 (⟨226222861,335544320,by decide,by decide⟩ : ℚ) (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9082_0_0v (by simp) n9082_0_0t1
private theorem n9082_0_0j2 : SpanFeatureComponent (atomOwner ⟨9082,by decide⟩) 134 (⟨226222861,335544320,by decide,by decide⟩ : ℚ) (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9082_0_0v (by simp) n9082_0_0t2
private theorem n9082_0_0j3 : SpanFeatureComponent (atomOwner ⟨9082,by decide⟩) 134 (⟨226222861,335544320,by decide,by decide⟩ : ℚ) (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9082_0_0v (by simp) n9082_0_0t3
private theorem n9082_0_0j5 : SpanFeatureComponent (atomOwner ⟨9082,by decide⟩) 134 (⟨226222861,335544320,by decide,by decide⟩ : ℚ) (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9082_0_0v (by simp) n9082_0_0t5
private theorem n9082_0_0j6 : SpanFeatureComponent (atomOwner ⟨9082,by decide⟩) 134 (⟨226222861,335544320,by decide,by decide⟩ : ℚ) (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9082_0_0v (fun _ => activeSpan134) n9082_0_0t6
private theorem n9082_0_0j7 : SpanFeatureComponent (atomOwner ⟨9082,by decide⟩) 134 (⟨226222861,335544320,by decide,by decide⟩ : ℚ) (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9082_0_0v (by simp) n9082_0_0t7
private theorem n9082_0_0j8 : SpanFeatureComponent (atomOwner ⟨9082,by decide⟩) 134 (⟨226222861,335544320,by decide,by decide⟩ : ℚ) (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9082_0_0v (by simp) n9082_0_0t8
private theorem n9082_0_0j9 : SpanFeatureComponent (atomOwner ⟨9082,by decide⟩) 134 (⟨226222861,335544320,by decide,by decide⟩ : ℚ) (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9082_0_0v (by simp) n9082_0_0t9
private theorem n9082_0_0j4 : SpanFeatureComponent (atomOwner ⟨9082,by decide⟩) 134 (⟨226222861,335544320,by decide,by decide⟩ : ℚ) (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9082_valid endpointValue9083_valid endpointPass9082_4
private theorem n9082_0_0j10 : SpanFeatureComponent (atomOwner ⟨9082,by decide⟩) 134 (⟨226222861,335544320,by decide,by decide⟩ : ℚ) (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9082_valid endpointValue9083_valid endpointPass9082_10
theorem atomReplay9082 : Numerics.SpanFeatureBounds (atomOwner ⟨9082,by decide⟩) (atomSpan ⟨9082,by decide⟩) (atomLeft ⟨9082,by decide⟩) (atomRight ⟨9082,by decide⟩) := by
  have hs : atomSpan ⟨9082,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9082,by decide⟩ = (⟨226222861,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9082,by decide⟩ = (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9082_0_0j0
  · exact n9082_0_0j1
  · exact n9082_0_0j2
  · exact n9082_0_0j3
  · exact n9082_0_0j4
  · exact n9082_0_0j5
  · exact n9082_0_0j6
  · exact n9082_0_0j7
  · exact n9082_0_0j8
  · exact n9082_0_0j9
  · exact n9082_0_0j10
private theorem n9083_0_0j0 : SpanFeatureComponent (atomOwner ⟨9083,by decide⟩) 134 (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9083_0_0v (by simp) n9083_0_0t0
private theorem n9083_0_0j1 : SpanFeatureComponent (atomOwner ⟨9083,by decide⟩) 134 (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9083_0_0v (by simp) n9083_0_0t1
private theorem n9083_0_0j2 : SpanFeatureComponent (atomOwner ⟨9083,by decide⟩) 134 (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9083_0_0v (by simp) n9083_0_0t2
private theorem n9083_0_0j3 : SpanFeatureComponent (atomOwner ⟨9083,by decide⟩) 134 (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9083_0_0v (by simp) n9083_0_0t3
private theorem n9083_0_0j5 : SpanFeatureComponent (atomOwner ⟨9083,by decide⟩) 134 (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9083_0_0v (by simp) n9083_0_0t5
private theorem n9083_0_0j6 : SpanFeatureComponent (atomOwner ⟨9083,by decide⟩) 134 (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9083_0_0v (fun _ => activeSpan134) n9083_0_0t6
private theorem n9083_0_0j7 : SpanFeatureComponent (atomOwner ⟨9083,by decide⟩) 134 (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9083_0_0v (by simp) n9083_0_0t7
private theorem n9083_0_0j8 : SpanFeatureComponent (atomOwner ⟨9083,by decide⟩) 134 (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9083_0_0v (by simp) n9083_0_0t8
private theorem n9083_0_0j9 : SpanFeatureComponent (atomOwner ⟨9083,by decide⟩) 134 (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9083_0_0v (by simp) n9083_0_0t9
private theorem n9083_0_0j4 : SpanFeatureComponent (atomOwner ⟨9083,by decide⟩) 134 (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9083_valid endpointValue9084_valid endpointPass9083_4
private theorem n9083_0_0j10 : SpanFeatureComponent (atomOwner ⟨9083,by decide⟩) 134 (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9083_valid endpointValue9084_valid endpointPass9083_10
theorem atomReplay9083 : Numerics.SpanFeatureBounds (atomOwner ⟨9083,by decide⟩) (atomSpan ⟨9083,by decide⟩) (atomLeft ⟨9083,by decide⟩) (atomRight ⟨9083,by decide⟩) := by
  have hs : atomSpan ⟨9083,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9083,by decide⟩ = (⟨3817552609,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9083,by decide⟩ = (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9083_0_0j0
  · exact n9083_0_0j1
  · exact n9083_0_0j2
  · exact n9083_0_0j3
  · exact n9083_0_0j4
  · exact n9083_0_0j5
  · exact n9083_0_0j6
  · exact n9083_0_0j7
  · exact n9083_0_0j8
  · exact n9083_0_0j9
  · exact n9083_0_0j10
private theorem n9084_0_0j0 : SpanFeatureComponent (atomOwner ⟨9084,by decide⟩) 134 (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) (⟨863,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9084_0_0v (by simp) n9084_0_0t0
private theorem n9084_0_0j1 : SpanFeatureComponent (atomOwner ⟨9084,by decide⟩) 134 (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) (⟨863,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9084_0_0v (by simp) n9084_0_0t1
private theorem n9084_0_0j2 : SpanFeatureComponent (atomOwner ⟨9084,by decide⟩) 134 (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) (⟨863,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9084_0_0v (by simp) n9084_0_0t2
private theorem n9084_0_0j3 : SpanFeatureComponent (atomOwner ⟨9084,by decide⟩) 134 (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) (⟨863,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9084_0_0v (by simp) n9084_0_0t3
private theorem n9084_0_0j5 : SpanFeatureComponent (atomOwner ⟨9084,by decide⟩) 134 (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) (⟨863,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9084_0_0v (by simp) n9084_0_0t5
private theorem n9084_0_0j6 : SpanFeatureComponent (atomOwner ⟨9084,by decide⟩) 134 (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) (⟨863,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9084_0_0v (fun _ => activeSpan134) n9084_0_0t6
private theorem n9084_0_0j7 : SpanFeatureComponent (atomOwner ⟨9084,by decide⟩) 134 (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) (⟨863,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9084_0_0v (by simp) n9084_0_0t7
private theorem n9084_0_0j8 : SpanFeatureComponent (atomOwner ⟨9084,by decide⟩) 134 (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) (⟨863,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9084_0_0v (by simp) n9084_0_0t8
private theorem n9084_0_0j9 : SpanFeatureComponent (atomOwner ⟨9084,by decide⟩) 134 (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) (⟨863,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9084_0_0v (by simp) n9084_0_0t9
private theorem n9084_0_0j4 : SpanFeatureComponent (atomOwner ⟨9084,by decide⟩) 134 (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) (⟨863,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9084_valid endpointValue9085_valid endpointPass9084_4
private theorem n9084_0_0j10 : SpanFeatureComponent (atomOwner ⟨9084,by decide⟩) 134 (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) (⟨863,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9084_valid endpointValue9085_valid endpointPass9084_10
theorem atomReplay9084 : Numerics.SpanFeatureBounds (atomOwner ⟨9084,by decide⟩) (atomSpan ⟨9084,by decide⟩) (atomLeft ⟨9084,by decide⟩) (atomRight ⟨9084,by decide⟩) := by
  have hs : atomSpan ⟨9084,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9084,by decide⟩ = (⟨30540754369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9084,by decide⟩ = (⟨863,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9084_0_0j0
  · exact n9084_0_0j1
  · exact n9084_0_0j2
  · exact n9084_0_0j3
  · exact n9084_0_0j4
  · exact n9084_0_0j5
  · exact n9084_0_0j6
  · exact n9084_0_0j7
  · exact n9084_0_0j8
  · exact n9084_0_0j9
  · exact n9084_0_0j10
private theorem n9085_0_0j0 : SpanFeatureComponent (atomOwner ⟨9085,by decide⟩) 134 (⟨863,1280,by decide,by decide⟩ : ℚ) (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9085_0_0v (by simp) n9085_0_0t0
private theorem n9085_0_0j1 : SpanFeatureComponent (atomOwner ⟨9085,by decide⟩) 134 (⟨863,1280,by decide,by decide⟩ : ℚ) (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9085_0_0v (by simp) n9085_0_0t1
private theorem n9085_0_0j2 : SpanFeatureComponent (atomOwner ⟨9085,by decide⟩) 134 (⟨863,1280,by decide,by decide⟩ : ℚ) (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9085_0_0v (by simp) n9085_0_0t2
private theorem n9085_0_0j3 : SpanFeatureComponent (atomOwner ⟨9085,by decide⟩) 134 (⟨863,1280,by decide,by decide⟩ : ℚ) (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9085_0_0v (by simp) n9085_0_0t3
private theorem n9085_0_0j5 : SpanFeatureComponent (atomOwner ⟨9085,by decide⟩) 134 (⟨863,1280,by decide,by decide⟩ : ℚ) (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9085_0_0v (by simp) n9085_0_0t5
private theorem n9085_0_0j6 : SpanFeatureComponent (atomOwner ⟨9085,by decide⟩) 134 (⟨863,1280,by decide,by decide⟩ : ℚ) (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9085_0_0v (fun _ => activeSpan134) n9085_0_0t6
private theorem n9085_0_0j7 : SpanFeatureComponent (atomOwner ⟨9085,by decide⟩) 134 (⟨863,1280,by decide,by decide⟩ : ℚ) (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9085_0_0v (by simp) n9085_0_0t7
private theorem n9085_0_0j8 : SpanFeatureComponent (atomOwner ⟨9085,by decide⟩) 134 (⟨863,1280,by decide,by decide⟩ : ℚ) (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9085_0_0v (by simp) n9085_0_0t8
private theorem n9085_0_0j9 : SpanFeatureComponent (atomOwner ⟨9085,by decide⟩) 134 (⟨863,1280,by decide,by decide⟩ : ℚ) (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9085_0_0v (by simp) n9085_0_0t9
private theorem n9085_0_0j4 : SpanFeatureComponent (atomOwner ⟨9085,by decide⟩) 134 (⟨863,1280,by decide,by decide⟩ : ℚ) (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9085_valid endpointValue9086_valid endpointPass9085_4
private theorem n9085_0_0j10 : SpanFeatureComponent (atomOwner ⟨9085,by decide⟩) 134 (⟨863,1280,by decide,by decide⟩ : ℚ) (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9085_valid endpointValue9086_valid endpointPass9085_10
theorem atomReplay9085 : Numerics.SpanFeatureBounds (atomOwner ⟨9085,by decide⟩) (atomSpan ⟨9085,by decide⟩) (atomLeft ⟨9085,by decide⟩) (atomRight ⟨9085,by decide⟩) := by
  have hs : atomSpan ⟨9085,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9085,by decide⟩ = (⟨863,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9085,by decide⟩ = (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9085_0_0j0
  · exact n9085_0_0j1
  · exact n9085_0_0j2
  · exact n9085_0_0j3
  · exact n9085_0_0j4
  · exact n9085_0_0j5
  · exact n9085_0_0j6
  · exact n9085_0_0j7
  · exact n9085_0_0j8
  · exact n9085_0_0j9
  · exact n9085_0_0j10
private theorem n9086_0_0j0 : SpanFeatureComponent (atomOwner ⟨9086,by decide⟩) 134 (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9086_0_0v (by simp) n9086_0_0t0
private theorem n9086_0_0j1 : SpanFeatureComponent (atomOwner ⟨9086,by decide⟩) 134 (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9086_0_0v (by simp) n9086_0_0t1
private theorem n9086_0_0j2 : SpanFeatureComponent (atomOwner ⟨9086,by decide⟩) 134 (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9086_0_0v (by simp) n9086_0_0t2
private theorem n9086_0_0j3 : SpanFeatureComponent (atomOwner ⟨9086,by decide⟩) 134 (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9086_0_0v (by simp) n9086_0_0t3
private theorem n9086_0_0j5 : SpanFeatureComponent (atomOwner ⟨9086,by decide⟩) 134 (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9086_0_0v (by simp) n9086_0_0t5
private theorem n9086_0_0j6 : SpanFeatureComponent (atomOwner ⟨9086,by decide⟩) 134 (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9086_0_0v (fun _ => activeSpan134) n9086_0_0t6
private theorem n9086_0_0j7 : SpanFeatureComponent (atomOwner ⟨9086,by decide⟩) 134 (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9086_0_0v (by simp) n9086_0_0t7
private theorem n9086_0_0j8 : SpanFeatureComponent (atomOwner ⟨9086,by decide⟩) 134 (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9086_0_0v (by simp) n9086_0_0t8
private theorem n9086_0_0j9 : SpanFeatureComponent (atomOwner ⟨9086,by decide⟩) 134 (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9086_0_0v (by simp) n9086_0_0t9
private theorem n9086_0_0j4 : SpanFeatureComponent (atomOwner ⟨9086,by decide⟩) 134 (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9086_valid endpointValue9087_valid endpointPass9086_4
private theorem n9086_0_0j10 : SpanFeatureComponent (atomOwner ⟨9086,by decide⟩) 134 (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9086_valid endpointValue9087_valid endpointPass9086_10
theorem atomReplay9086 : Numerics.SpanFeatureBounds (atomOwner ⟨9086,by decide⟩) (atomSpan ⟨9086,by decide⟩) (atomLeft ⟨9086,by decide⟩) (atomRight ⟨9086,by decide⟩) := by
  have hs : atomSpan ⟨9086,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9086,by decide⟩ = (⟨30541417919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9086,by decide⟩ = (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9086_0_0j0
  · exact n9086_0_0j1
  · exact n9086_0_0j2
  · exact n9086_0_0j3
  · exact n9086_0_0j4
  · exact n9086_0_0j5
  · exact n9086_0_0j6
  · exact n9086_0_0j7
  · exact n9086_0_0j8
  · exact n9086_0_0j9
  · exact n9086_0_0j10
private theorem n9087_0_0j0 : SpanFeatureComponent (atomOwner ⟨9087,by decide⟩) 134 (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9087_0_0v (by simp) n9087_0_0t0
private theorem n9087_0_0j1 : SpanFeatureComponent (atomOwner ⟨9087,by decide⟩) 134 (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9087_0_0v (by simp) n9087_0_0t1
private theorem n9087_0_0j2 : SpanFeatureComponent (atomOwner ⟨9087,by decide⟩) 134 (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9087_0_0v (by simp) n9087_0_0t2
private theorem n9087_0_0j3 : SpanFeatureComponent (atomOwner ⟨9087,by decide⟩) 134 (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9087_0_0v (by simp) n9087_0_0t3
private theorem n9087_0_0j5 : SpanFeatureComponent (atomOwner ⟨9087,by decide⟩) 134 (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9087_0_0v (by simp) n9087_0_0t5
private theorem n9087_0_0j6 : SpanFeatureComponent (atomOwner ⟨9087,by decide⟩) 134 (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9087_0_0v (fun _ => activeSpan134) n9087_0_0t6
private theorem n9087_0_0j7 : SpanFeatureComponent (atomOwner ⟨9087,by decide⟩) 134 (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9087_0_0v (by simp) n9087_0_0t7
private theorem n9087_0_0j8 : SpanFeatureComponent (atomOwner ⟨9087,by decide⟩) 134 (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9087_0_0v (by simp) n9087_0_0t8
private theorem n9087_0_0j9 : SpanFeatureComponent (atomOwner ⟨9087,by decide⟩) 134 (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9087_0_0v (by simp) n9087_0_0t9
private theorem n9087_0_0j4 : SpanFeatureComponent (atomOwner ⟨9087,by decide⟩) 134 (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9087_valid endpointValue9088_valid endpointPass9087_4
private theorem n9087_0_0j10 : SpanFeatureComponent (atomOwner ⟨9087,by decide⟩) 134 (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9087_valid endpointValue9088_valid endpointPass9087_10
theorem atomReplay9087 : Numerics.SpanFeatureBounds (atomOwner ⟨9087,by decide⟩) (atomSpan ⟨9087,by decide⟩) (atomLeft ⟨9087,by decide⟩) (atomRight ⟨9087,by decide⟩) := by
  have hs : atomSpan ⟨9087,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9087,by decide⟩ = (⟨763543699,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9087,by decide⟩ = (⟨1131188031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9087_0_0j0
  · exact n9087_0_0j1
  · exact n9087_0_0j2
  · exact n9087_0_0j3
  · exact n9087_0_0j4
  · exact n9087_0_0j5
  · exact n9087_0_0j6
  · exact n9087_0_0j7
  · exact n9087_0_0j8
  · exact n9087_0_0j9
  · exact n9087_0_0j10

theorem replayPart283 : CoversIndices AtomReplayed 9056 9088 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9056 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9056
  · intro h
    exact atomReplay9057
  · intro h
    exact atomReplay9058
  · intro h
    exact atomReplay9059
  · intro h
    exact atomReplay9060
  · intro h
    exact atomReplay9061
  · intro h
    exact atomReplay9062
  · intro h
    exact atomReplay9063
  · intro h
    exact atomReplay9064
  · intro h
    exact atomReplay9065
  · intro h
    exact atomReplay9066
  · intro h
    exact atomReplay9067
  · intro h
    exact atomReplay9068
  · intro h
    exact atomReplay9069
  · intro h
    exact atomReplay9070
  · intro h
    exact atomReplay9071
  · intro h
    exact atomReplay9072
  · intro h
    exact atomReplay9073
  · intro h
    exact atomReplay9074
  · intro h
    exact atomReplay9075
  · intro h
    exact atomReplay9076
  · intro h
    exact atomReplay9077
  · intro h
    exact atomReplay9078
  · intro h
    exact atomReplay9079
  · intro h
    exact atomReplay9080
  · intro h
    exact atomReplay9081
  · intro h
    exact atomReplay9082
  · intro h
    exact atomReplay9083
  · intro h
    exact atomReplay9084
  · intro h
    exact atomReplay9085
  · intro h
    exact atomReplay9086
  · intro h
    exact atomReplay9087
end Frankl.CertificateFeature
