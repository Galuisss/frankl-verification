import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part366
import Frankl.CertificateFeatureReplay.Part364
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11712_0_0j0 : SpanFeatureComponent (atomOwner ⟨11712,by decide⟩) 140 (⟨146876051,209715200,by decide,by decide⟩ : ℚ) (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11712_0_0v (by simp) n11712_0_0t0
private theorem n11712_0_0j1 : SpanFeatureComponent (atomOwner ⟨11712,by decide⟩) 140 (⟨146876051,209715200,by decide,by decide⟩ : ℚ) (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11712_0_0v (by simp) n11712_0_0t1
private theorem n11712_0_0j2 : SpanFeatureComponent (atomOwner ⟨11712,by decide⟩) 140 (⟨146876051,209715200,by decide,by decide⟩ : ℚ) (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11712_0_0v (by simp) n11712_0_0t2
private theorem n11712_0_0j3 : SpanFeatureComponent (atomOwner ⟨11712,by decide⟩) 140 (⟨146876051,209715200,by decide,by decide⟩ : ℚ) (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11712_0_0v (by simp) n11712_0_0t3
private theorem n11712_0_0j5 : SpanFeatureComponent (atomOwner ⟨11712,by decide⟩) 140 (⟨146876051,209715200,by decide,by decide⟩ : ℚ) (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11712_0_0v (by simp) n11712_0_0t5
private theorem n11712_0_0j6 : SpanFeatureComponent (atomOwner ⟨11712,by decide⟩) 140 (⟨146876051,209715200,by decide,by decide⟩ : ℚ) (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11712_0_0v (fun _ => activeSpan140) n11712_0_0t6
private theorem n11712_0_0j7 : SpanFeatureComponent (atomOwner ⟨11712,by decide⟩) 140 (⟨146876051,209715200,by decide,by decide⟩ : ℚ) (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11712_0_0v (by simp) n11712_0_0t7
private theorem n11712_0_0j8 : SpanFeatureComponent (atomOwner ⟨11712,by decide⟩) 140 (⟨146876051,209715200,by decide,by decide⟩ : ℚ) (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11712_0_0v (by simp) n11712_0_0t8
private theorem n11712_0_0j9 : SpanFeatureComponent (atomOwner ⟨11712,by decide⟩) 140 (⟨146876051,209715200,by decide,by decide⟩ : ℚ) (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11712_0_0v (by simp) n11712_0_0t9
private theorem n11712_0_0j4 : SpanFeatureComponent (atomOwner ⟨11712,by decide⟩) 140 (⟨146876051,209715200,by decide,by decide⟩ : ℚ) (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11712_valid endpointValue11713_valid endpointPass11712_4
private theorem n11712_0_0j10 : SpanFeatureComponent (atomOwner ⟨11712,by decide⟩) 140 (⟨146876051,209715200,by decide,by decide⟩ : ℚ) (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11712_valid endpointValue11713_valid endpointPass11712_10
theorem atomReplay11712 : Numerics.SpanFeatureBounds (atomOwner ⟨11712,by decide⟩) (atomSpan ⟨11712,by decide⟩) (atomLeft ⟨11712,by decide⟩) (atomRight ⟨11712,by decide⟩) := by
  have hs : atomSpan ⟨11712,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11712,by decide⟩ = (⟨146876051,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11712,by decide⟩ = (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11712_0_0j0
  · exact n11712_0_0j1
  · exact n11712_0_0j2
  · exact n11712_0_0j3
  · exact n11712_0_0j4
  · exact n11712_0_0j5
  · exact n11712_0_0j6
  · exact n11712_0_0j7
  · exact n11712_0_0j8
  · exact n11712_0_0j9
  · exact n11712_0_0j10
private theorem n11713_0_0j0 : SpanFeatureComponent (atomOwner ⟨11713,by decide⟩) 140 (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) (⟨1891,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11713_0_0v (by simp) n11713_0_0t0
private theorem n11713_0_0j1 : SpanFeatureComponent (atomOwner ⟨11713,by decide⟩) 140 (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) (⟨1891,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11713_0_0v (by simp) n11713_0_0t1
private theorem n11713_0_0j2 : SpanFeatureComponent (atomOwner ⟨11713,by decide⟩) 140 (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) (⟨1891,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11713_0_0v (by simp) n11713_0_0t2
private theorem n11713_0_0j3 : SpanFeatureComponent (atomOwner ⟨11713,by decide⟩) 140 (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) (⟨1891,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11713_0_0v (by simp) n11713_0_0t3
private theorem n11713_0_0j5 : SpanFeatureComponent (atomOwner ⟨11713,by decide⟩) 140 (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) (⟨1891,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11713_0_0v (by simp) n11713_0_0t5
private theorem n11713_0_0j6 : SpanFeatureComponent (atomOwner ⟨11713,by decide⟩) 140 (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) (⟨1891,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11713_0_0v (fun _ => activeSpan140) n11713_0_0t6
private theorem n11713_0_0j7 : SpanFeatureComponent (atomOwner ⟨11713,by decide⟩) 140 (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) (⟨1891,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11713_0_0v (by simp) n11713_0_0t7
private theorem n11713_0_0j8 : SpanFeatureComponent (atomOwner ⟨11713,by decide⟩) 140 (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) (⟨1891,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11713_0_0v (by simp) n11713_0_0t8
private theorem n11713_0_0j9 : SpanFeatureComponent (atomOwner ⟨11713,by decide⟩) 140 (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) (⟨1891,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11713_0_0v (by simp) n11713_0_0t9
private theorem n11713_0_0j4 : SpanFeatureComponent (atomOwner ⟨11713,by decide⟩) 140 (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) (⟨1891,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11713_valid endpointValue11714_valid endpointPass11713_4
private theorem n11713_0_0j10 : SpanFeatureComponent (atomOwner ⟨11713,by decide⟩) 140 (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) (⟨1891,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11713_valid endpointValue11714_valid endpointPass11713_10
theorem atomReplay11713 : Numerics.SpanFeatureBounds (atomOwner ⟨11713,by decide⟩) (atomSpan ⟨11713,by decide⟩) (atomLeft ⟨11713,by decide⟩) (atomRight ⟨11713,by decide⟩) := by
  have hs : atomSpan ⟨11713,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11713,by decide⟩ = (⟨6345094093,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11713,by decide⟩ = (⟨1891,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11713_0_0j0
  · exact n11713_0_0j1
  · exact n11713_0_0j2
  · exact n11713_0_0j3
  · exact n11713_0_0j4
  · exact n11713_0_0j5
  · exact n11713_0_0j6
  · exact n11713_0_0j7
  · exact n11713_0_0j8
  · exact n11713_0_0j9
  · exact n11713_0_0j10
private theorem n11714_0_0j0 : SpanFeatureComponent (atomOwner ⟨11714,by decide⟩) 140 (⟨1891,2700,by decide,by decide⟩ : ℚ) (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11714_0_0v (by simp) n11714_0_0t0
private theorem n11714_0_0j1 : SpanFeatureComponent (atomOwner ⟨11714,by decide⟩) 140 (⟨1891,2700,by decide,by decide⟩ : ℚ) (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11714_0_0v (by simp) n11714_0_0t1
private theorem n11714_0_0j2 : SpanFeatureComponent (atomOwner ⟨11714,by decide⟩) 140 (⟨1891,2700,by decide,by decide⟩ : ℚ) (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11714_0_0v (by simp) n11714_0_0t2
private theorem n11714_0_0j3 : SpanFeatureComponent (atomOwner ⟨11714,by decide⟩) 140 (⟨1891,2700,by decide,by decide⟩ : ℚ) (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11714_0_0v (by simp) n11714_0_0t3
private theorem n11714_0_0j5 : SpanFeatureComponent (atomOwner ⟨11714,by decide⟩) 140 (⟨1891,2700,by decide,by decide⟩ : ℚ) (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11714_0_0v (by simp) n11714_0_0t5
private theorem n11714_0_0j6 : SpanFeatureComponent (atomOwner ⟨11714,by decide⟩) 140 (⟨1891,2700,by decide,by decide⟩ : ℚ) (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11714_0_0v (fun _ => activeSpan140) n11714_0_0t6
private theorem n11714_0_0j7 : SpanFeatureComponent (atomOwner ⟨11714,by decide⟩) 140 (⟨1891,2700,by decide,by decide⟩ : ℚ) (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11714_0_0v (by simp) n11714_0_0t7
private theorem n11714_0_0j8 : SpanFeatureComponent (atomOwner ⟨11714,by decide⟩) 140 (⟨1891,2700,by decide,by decide⟩ : ℚ) (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11714_0_0v (by simp) n11714_0_0t8
private theorem n11714_0_0j9 : SpanFeatureComponent (atomOwner ⟨11714,by decide⟩) 140 (⟨1891,2700,by decide,by decide⟩ : ℚ) (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11714_0_0v (by simp) n11714_0_0t9
private theorem n11714_0_0j4 : SpanFeatureComponent (atomOwner ⟨11714,by decide⟩) 140 (⟨1891,2700,by decide,by decide⟩ : ℚ) (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11714_valid endpointValue11715_valid endpointPass11714_4
private theorem n11714_0_0j10 : SpanFeatureComponent (atomOwner ⟨11714,by decide⟩) 140 (⟨1891,2700,by decide,by decide⟩ : ℚ) (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11714_valid endpointValue11715_valid endpointPass11714_10
theorem atomReplay11714 : Numerics.SpanFeatureBounds (atomOwner ⟨11714,by decide⟩) (atomSpan ⟨11714,by decide⟩) (atomLeft ⟨11714,by decide⟩) (atomRight ⟨11714,by decide⟩) := by
  have hs : atomSpan ⟨11714,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11714,by decide⟩ = (⟨1891,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11714,by decide⟩ = (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11714_0_0j0
  · exact n11714_0_0j1
  · exact n11714_0_0j2
  · exact n11714_0_0j3
  · exact n11714_0_0j4
  · exact n11714_0_0j5
  · exact n11714_0_0j6
  · exact n11714_0_0j7
  · exact n11714_0_0j8
  · exact n11714_0_0j9
  · exact n11714_0_0j10
private theorem n11715_0_0j0 : SpanFeatureComponent (atomOwner ⟨11715,by decide⟩) 140 (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11715_0_0v (by simp) n11715_0_0t0
private theorem n11715_0_0j1 : SpanFeatureComponent (atomOwner ⟨11715,by decide⟩) 140 (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11715_0_0v (by simp) n11715_0_0t1
private theorem n11715_0_0j2 : SpanFeatureComponent (atomOwner ⟨11715,by decide⟩) 140 (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11715_0_0v (by simp) n11715_0_0t2
private theorem n11715_0_0j3 : SpanFeatureComponent (atomOwner ⟨11715,by decide⟩) 140 (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11715_0_0v (by simp) n11715_0_0t3
private theorem n11715_0_0j5 : SpanFeatureComponent (atomOwner ⟨11715,by decide⟩) 140 (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11715_0_0v (by simp) n11715_0_0t5
private theorem n11715_0_0j6 : SpanFeatureComponent (atomOwner ⟨11715,by decide⟩) 140 (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11715_0_0v (fun _ => activeSpan140) n11715_0_0t6
private theorem n11715_0_0j7 : SpanFeatureComponent (atomOwner ⟨11715,by decide⟩) 140 (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11715_0_0v (by simp) n11715_0_0t7
private theorem n11715_0_0j8 : SpanFeatureComponent (atomOwner ⟨11715,by decide⟩) 140 (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11715_0_0v (by simp) n11715_0_0t8
private theorem n11715_0_0j9 : SpanFeatureComponent (atomOwner ⟨11715,by decide⟩) 140 (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11715_0_0v (by simp) n11715_0_0t9
private theorem n11715_0_0j4 : SpanFeatureComponent (atomOwner ⟨11715,by decide⟩) 140 (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11715_valid endpointValue11716_valid endpointPass11715_4
private theorem n11715_0_0j10 : SpanFeatureComponent (atomOwner ⟨11715,by decide⟩) 140 (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11715_valid endpointValue11716_valid endpointPass11715_10
theorem atomReplay11715 : Numerics.SpanFeatureBounds (atomOwner ⟨11715,by decide⟩) (atomSpan ⟨11715,by decide⟩) (atomLeft ⟨11715,by decide⟩) (atomRight ⟨11715,by decide⟩) := by
  have hs : atomSpan ⟨11715,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11715,by decide⟩ = (⟨1175035629,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11715,by decide⟩ = (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11715_0_0j0
  · exact n11715_0_0j1
  · exact n11715_0_0j2
  · exact n11715_0_0j3
  · exact n11715_0_0j4
  · exact n11715_0_0j5
  · exact n11715_0_0j6
  · exact n11715_0_0j7
  · exact n11715_0_0j8
  · exact n11715_0_0j9
  · exact n11715_0_0j10
private theorem n11716_0_0j0 : SpanFeatureComponent (atomOwner ⟨11716,by decide⟩) 140 (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11716_0_0v (by simp) n11716_0_0t0
private theorem n11716_0_0j1 : SpanFeatureComponent (atomOwner ⟨11716,by decide⟩) 140 (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11716_0_0v (by simp) n11716_0_0t1
private theorem n11716_0_0j2 : SpanFeatureComponent (atomOwner ⟨11716,by decide⟩) 140 (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11716_0_0v (by simp) n11716_0_0t2
private theorem n11716_0_0j3 : SpanFeatureComponent (atomOwner ⟨11716,by decide⟩) 140 (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11716_0_0v (by simp) n11716_0_0t3
private theorem n11716_0_0j5 : SpanFeatureComponent (atomOwner ⟨11716,by decide⟩) 140 (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11716_0_0v (by simp) n11716_0_0t5
private theorem n11716_0_0j6 : SpanFeatureComponent (atomOwner ⟨11716,by decide⟩) 140 (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11716_0_0v (fun _ => activeSpan140) n11716_0_0t6
private theorem n11716_0_0j7 : SpanFeatureComponent (atomOwner ⟨11716,by decide⟩) 140 (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11716_0_0v (by simp) n11716_0_0t7
private theorem n11716_0_0j8 : SpanFeatureComponent (atomOwner ⟨11716,by decide⟩) 140 (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11716_0_0v (by simp) n11716_0_0t8
private theorem n11716_0_0j9 : SpanFeatureComponent (atomOwner ⟨11716,by decide⟩) 140 (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11716_0_0v (by simp) n11716_0_0t9
private theorem n11716_0_0j4 : SpanFeatureComponent (atomOwner ⟨11716,by decide⟩) 140 (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11716_valid endpointValue11717_valid endpointPass11716_4
private theorem n11716_0_0j10 : SpanFeatureComponent (atomOwner ⟨11716,by decide⟩) 140 (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11716_valid endpointValue11717_valid endpointPass11716_10
theorem atomReplay11716 : Numerics.SpanFeatureBounds (atomOwner ⟨11716,by decide⟩) (atomSpan ⟨11716,by decide⟩) (atomLeft ⟨11716,by decide⟩) (atomRight ⟨11716,by decide⟩) := by
  have hs : atomSpan ⟨11716,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11716,by decide⟩ = (⟨793155251,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11716,by decide⟩ = (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11716_0_0j0
  · exact n11716_0_0j1
  · exact n11716_0_0j2
  · exact n11716_0_0j3
  · exact n11716_0_0j4
  · exact n11716_0_0j5
  · exact n11716_0_0j6
  · exact n11716_0_0j7
  · exact n11716_0_0j8
  · exact n11716_0_0j9
  · exact n11716_0_0j10
private theorem n11717_0_0j0 : SpanFeatureComponent (atomOwner ⟨11717,by decide⟩) 140 (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) (⟨3672073,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11717_0_0v (by simp) n11717_0_0t0
private theorem n11717_0_0j1 : SpanFeatureComponent (atomOwner ⟨11717,by decide⟩) 140 (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) (⟨3672073,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11717_0_0v (by simp) n11717_0_0t1
private theorem n11717_0_0j2 : SpanFeatureComponent (atomOwner ⟨11717,by decide⟩) 140 (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) (⟨3672073,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11717_0_0v (by simp) n11717_0_0t2
private theorem n11717_0_0j3 : SpanFeatureComponent (atomOwner ⟨11717,by decide⟩) 140 (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) (⟨3672073,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11717_0_0v (by simp) n11717_0_0t3
private theorem n11717_0_0j5 : SpanFeatureComponent (atomOwner ⟨11717,by decide⟩) 140 (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) (⟨3672073,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11717_0_0v (by simp) n11717_0_0t5
private theorem n11717_0_0j6 : SpanFeatureComponent (atomOwner ⟨11717,by decide⟩) 140 (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) (⟨3672073,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11717_0_0v (fun _ => activeSpan140) n11717_0_0t6
private theorem n11717_0_0j7 : SpanFeatureComponent (atomOwner ⟨11717,by decide⟩) 140 (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) (⟨3672073,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11717_0_0v (by simp) n11717_0_0t7
private theorem n11717_0_0j8 : SpanFeatureComponent (atomOwner ⟨11717,by decide⟩) 140 (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) (⟨3672073,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11717_0_0v (by simp) n11717_0_0t8
private theorem n11717_0_0j9 : SpanFeatureComponent (atomOwner ⟨11717,by decide⟩) 140 (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) (⟨3672073,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11717_0_0v (by simp) n11717_0_0t9
private theorem n11717_0_0j4 : SpanFeatureComponent (atomOwner ⟨11717,by decide⟩) 140 (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) (⟨3672073,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11717_valid endpointValue11718_valid endpointPass11717_4
private theorem n11717_0_0j10 : SpanFeatureComponent (atomOwner ⟨11717,by decide⟩) 140 (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) (⟨3672073,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11717_valid endpointValue11718_valid endpointPass11717_10
theorem atomReplay11717 : Numerics.SpanFeatureBounds (atomOwner ⟨11717,by decide⟩) (atomSpan ⟨11717,by decide⟩) (atomLeft ⟨11717,by decide⟩) (atomRight ⟨11717,by decide⟩) := by
  have hs : atomSpan ⟨11717,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11717,by decide⟩ = (⟨31726459621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11717,by decide⟩ = (⟨3672073,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11717_0_0j0
  · exact n11717_0_0j1
  · exact n11717_0_0j2
  · exact n11717_0_0j3
  · exact n11717_0_0j4
  · exact n11717_0_0j5
  · exact n11717_0_0j6
  · exact n11717_0_0j7
  · exact n11717_0_0j8
  · exact n11717_0_0j9
  · exact n11717_0_0j10
private theorem n11718_0_0j0 : SpanFeatureComponent (atomOwner ⟨11718,by decide⟩) 140 (⟨3672073,5242880,by decide,by decide⟩ : ℚ) (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11718_0_0v (by simp) n11718_0_0t0
private theorem n11718_0_0j1 : SpanFeatureComponent (atomOwner ⟨11718,by decide⟩) 140 (⟨3672073,5242880,by decide,by decide⟩ : ℚ) (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11718_0_0v (by simp) n11718_0_0t1
private theorem n11718_0_0j2 : SpanFeatureComponent (atomOwner ⟨11718,by decide⟩) 140 (⟨3672073,5242880,by decide,by decide⟩ : ℚ) (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11718_0_0v (by simp) n11718_0_0t2
private theorem n11718_0_0j3 : SpanFeatureComponent (atomOwner ⟨11718,by decide⟩) 140 (⟨3672073,5242880,by decide,by decide⟩ : ℚ) (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11718_0_0v (by simp) n11718_0_0t3
private theorem n11718_0_0j5 : SpanFeatureComponent (atomOwner ⟨11718,by decide⟩) 140 (⟨3672073,5242880,by decide,by decide⟩ : ℚ) (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11718_0_0v (by simp) n11718_0_0t5
private theorem n11718_0_0j6 : SpanFeatureComponent (atomOwner ⟨11718,by decide⟩) 140 (⟨3672073,5242880,by decide,by decide⟩ : ℚ) (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11718_0_0v (fun _ => activeSpan140) n11718_0_0t6
private theorem n11718_0_0j7 : SpanFeatureComponent (atomOwner ⟨11718,by decide⟩) 140 (⟨3672073,5242880,by decide,by decide⟩ : ℚ) (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11718_0_0v (by simp) n11718_0_0t7
private theorem n11718_0_0j8 : SpanFeatureComponent (atomOwner ⟨11718,by decide⟩) 140 (⟨3672073,5242880,by decide,by decide⟩ : ℚ) (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11718_0_0v (by simp) n11718_0_0t8
private theorem n11718_0_0j9 : SpanFeatureComponent (atomOwner ⟨11718,by decide⟩) 140 (⟨3672073,5242880,by decide,by decide⟩ : ℚ) (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11718_0_0v (by simp) n11718_0_0t9
private theorem n11718_0_0j4 : SpanFeatureComponent (atomOwner ⟨11718,by decide⟩) 140 (⟨3672073,5242880,by decide,by decide⟩ : ℚ) (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11718_valid endpointValue11719_valid endpointPass11718_4
private theorem n11718_0_0j10 : SpanFeatureComponent (atomOwner ⟨11718,by decide⟩) 140 (⟨3672073,5242880,by decide,by decide⟩ : ℚ) (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11718_valid endpointValue11719_valid endpointPass11718_10
theorem atomReplay11718 : Numerics.SpanFeatureBounds (atomOwner ⟨11718,by decide⟩) (atomSpan ⟨11718,by decide⟩) (atomLeft ⟨11718,by decide⟩) (atomRight ⟨11718,by decide⟩) := by
  have hs : atomSpan ⟨11718,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11718,by decide⟩ = (⟨3672073,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11718,by decide⟩ = (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11718_0_0j0
  · exact n11718_0_0j1
  · exact n11718_0_0j2
  · exact n11718_0_0j3
  · exact n11718_0_0j4
  · exact n11718_0_0j5
  · exact n11718_0_0j6
  · exact n11718_0_0j7
  · exact n11718_0_0j8
  · exact n11718_0_0j9
  · exact n11718_0_0j10
private theorem n11719_0_0j0 : SpanFeatureComponent (atomOwner ⟨11719,by decide⟩) 140 (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11719_0_0v (by simp) n11719_0_0t0
private theorem n11719_0_0j1 : SpanFeatureComponent (atomOwner ⟨11719,by decide⟩) 140 (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11719_0_0v (by simp) n11719_0_0t1
private theorem n11719_0_0j2 : SpanFeatureComponent (atomOwner ⟨11719,by decide⟩) 140 (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11719_0_0v (by simp) n11719_0_0t2
private theorem n11719_0_0j3 : SpanFeatureComponent (atomOwner ⟨11719,by decide⟩) 140 (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11719_0_0v (by simp) n11719_0_0t3
private theorem n11719_0_0j5 : SpanFeatureComponent (atomOwner ⟨11719,by decide⟩) 140 (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11719_0_0v (by simp) n11719_0_0t5
private theorem n11719_0_0j6 : SpanFeatureComponent (atomOwner ⟨11719,by decide⟩) 140 (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11719_0_0v (fun _ => activeSpan140) n11719_0_0t6
private theorem n11719_0_0j7 : SpanFeatureComponent (atomOwner ⟨11719,by decide⟩) 140 (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11719_0_0v (by simp) n11719_0_0t7
private theorem n11719_0_0j8 : SpanFeatureComponent (atomOwner ⟨11719,by decide⟩) 140 (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11719_0_0v (by simp) n11719_0_0t8
private theorem n11719_0_0j9 : SpanFeatureComponent (atomOwner ⟨11719,by decide⟩) 140 (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11719_0_0v (by simp) n11719_0_0t9
private theorem n11719_0_0j4 : SpanFeatureComponent (atomOwner ⟨11719,by decide⟩) 140 (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11719_valid endpointValue11720_valid endpointPass11719_4
private theorem n11719_0_0j10 : SpanFeatureComponent (atomOwner ⟨11719,by decide⟩) 140 (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11719_valid endpointValue11720_valid endpointPass11719_10
theorem atomReplay11719 : Numerics.SpanFeatureBounds (atomOwner ⟨11719,by decide⟩) (atomSpan ⟨11719,by decide⟩) (atomLeft ⟨11719,by decide⟩) (atomRight ⟨11719,by decide⟩) := by
  have hs : atomSpan ⟨11719,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11719,by decide⟩ = (⟨31726963331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11719,by decide⟩ = (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11719_0_0j0
  · exact n11719_0_0j1
  · exact n11719_0_0j2
  · exact n11719_0_0j3
  · exact n11719_0_0j4
  · exact n11719_0_0j5
  · exact n11719_0_0j6
  · exact n11719_0_0j7
  · exact n11719_0_0j8
  · exact n11719_0_0j9
  · exact n11719_0_0j10
private theorem n11720_0_0j0 : SpanFeatureComponent (atomOwner ⟨11720,by decide⟩) 140 (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) (⟨235018319,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11720_0_0v (by simp) n11720_0_0t0
private theorem n11720_0_0j1 : SpanFeatureComponent (atomOwner ⟨11720,by decide⟩) 140 (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) (⟨235018319,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11720_0_0v (by simp) n11720_0_0t1
private theorem n11720_0_0j2 : SpanFeatureComponent (atomOwner ⟨11720,by decide⟩) 140 (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) (⟨235018319,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11720_0_0v (by simp) n11720_0_0t2
private theorem n11720_0_0j3 : SpanFeatureComponent (atomOwner ⟨11720,by decide⟩) 140 (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) (⟨235018319,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11720_0_0v (by simp) n11720_0_0t3
private theorem n11720_0_0j5 : SpanFeatureComponent (atomOwner ⟨11720,by decide⟩) 140 (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) (⟨235018319,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11720_0_0v (by simp) n11720_0_0t5
private theorem n11720_0_0j6 : SpanFeatureComponent (atomOwner ⟨11720,by decide⟩) 140 (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) (⟨235018319,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11720_0_0v (fun _ => activeSpan140) n11720_0_0t6
private theorem n11720_0_0j7 : SpanFeatureComponent (atomOwner ⟨11720,by decide⟩) 140 (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) (⟨235018319,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11720_0_0v (by simp) n11720_0_0t7
private theorem n11720_0_0j8 : SpanFeatureComponent (atomOwner ⟨11720,by decide⟩) 140 (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) (⟨235018319,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11720_0_0v (by simp) n11720_0_0t8
private theorem n11720_0_0j9 : SpanFeatureComponent (atomOwner ⟨11720,by decide⟩) 140 (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) (⟨235018319,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11720_0_0v (by simp) n11720_0_0t9
private theorem n11720_0_0j4 : SpanFeatureComponent (atomOwner ⟨11720,by decide⟩) 140 (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) (⟨235018319,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11720_valid endpointValue11721_valid endpointPass11720_4
private theorem n11720_0_0j10 : SpanFeatureComponent (atomOwner ⟨11720,by decide⟩) 140 (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) (⟨235018319,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11720_valid endpointValue11721_valid endpointPass11720_10
theorem atomReplay11720 : Numerics.SpanFeatureBounds (atomOwner ⟨11720,by decide⟩) (atomSpan ⟨11720,by decide⟩) (atomLeft ⟨11720,by decide⟩) (atomRight ⟨11720,by decide⟩) := by
  have hs : atomSpan ⟨11720,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11720,by decide⟩ = (⟨3965902181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11720,by decide⟩ = (⟨235018319,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11720_0_0j0
  · exact n11720_0_0j1
  · exact n11720_0_0j2
  · exact n11720_0_0j3
  · exact n11720_0_0j4
  · exact n11720_0_0j5
  · exact n11720_0_0j6
  · exact n11720_0_0j7
  · exact n11720_0_0j8
  · exact n11720_0_0j9
  · exact n11720_0_0j10
private theorem n11721_0_0j0 : SpanFeatureComponent (atomOwner ⟨11721,by decide⟩) 140 (⟨235018319,335544320,by decide,by decide⟩ : ℚ) (⟨61968223,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11721_0_0v (by simp) n11721_0_0t0
private theorem n11721_0_0j1 : SpanFeatureComponent (atomOwner ⟨11721,by decide⟩) 140 (⟨235018319,335544320,by decide,by decide⟩ : ℚ) (⟨61968223,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11721_0_0v (by simp) n11721_0_0t1
private theorem n11721_0_0j2 : SpanFeatureComponent (atomOwner ⟨11721,by decide⟩) 140 (⟨235018319,335544320,by decide,by decide⟩ : ℚ) (⟨61968223,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11721_0_0v (by simp) n11721_0_0t2
private theorem n11721_0_0j3 : SpanFeatureComponent (atomOwner ⟨11721,by decide⟩) 140 (⟨235018319,335544320,by decide,by decide⟩ : ℚ) (⟨61968223,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11721_0_0v (by simp) n11721_0_0t3
private theorem n11721_0_0j5 : SpanFeatureComponent (atomOwner ⟨11721,by decide⟩) 140 (⟨235018319,335544320,by decide,by decide⟩ : ℚ) (⟨61968223,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11721_0_0v (by simp) n11721_0_0t5
private theorem n11721_0_0j6 : SpanFeatureComponent (atomOwner ⟨11721,by decide⟩) 140 (⟨235018319,335544320,by decide,by decide⟩ : ℚ) (⟨61968223,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11721_0_0v (fun _ => activeSpan140) n11721_0_0t6
private theorem n11721_0_0j7 : SpanFeatureComponent (atomOwner ⟨11721,by decide⟩) 140 (⟨235018319,335544320,by decide,by decide⟩ : ℚ) (⟨61968223,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11721_0_0v (by simp) n11721_0_0t7
private theorem n11721_0_0j8 : SpanFeatureComponent (atomOwner ⟨11721,by decide⟩) 140 (⟨235018319,335544320,by decide,by decide⟩ : ℚ) (⟨61968223,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11721_0_0v (by simp) n11721_0_0t8
private theorem n11721_0_0j9 : SpanFeatureComponent (atomOwner ⟨11721,by decide⟩) 140 (⟨235018319,335544320,by decide,by decide⟩ : ℚ) (⟨61968223,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11721_0_0v (by simp) n11721_0_0t9
private theorem n11721_0_0j4 : SpanFeatureComponent (atomOwner ⟨11721,by decide⟩) 140 (⟨235018319,335544320,by decide,by decide⟩ : ℚ) (⟨61968223,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11721_valid endpointValue11722_valid endpointPass11721_4
private theorem n11721_0_0j10 : SpanFeatureComponent (atomOwner ⟨11721,by decide⟩) 140 (⟨235018319,335544320,by decide,by decide⟩ : ℚ) (⟨61968223,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11721_valid endpointValue11722_valid endpointPass11721_10
theorem atomReplay11721 : Numerics.SpanFeatureBounds (atomOwner ⟨11721,by decide⟩) (atomSpan ⟨11721,by decide⟩) (atomLeft ⟨11721,by decide⟩) (atomRight ⟨11721,by decide⟩) := by
  have hs : atomSpan ⟨11721,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11721,by decide⟩ = (⟨235018319,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11721,by decide⟩ = (⟨61968223,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11721_0_0j0
  · exact n11721_0_0j1
  · exact n11721_0_0j2
  · exact n11721_0_0j3
  · exact n11721_0_0j4
  · exact n11721_0_0j5
  · exact n11721_0_0j6
  · exact n11721_0_0j7
  · exact n11721_0_0j8
  · exact n11721_0_0j9
  · exact n11721_0_0j10
private theorem n11722_0_0j0 : SpanFeatureComponent (atomOwner ⟨11722,by decide⟩) 140 (⟨61968223,88473600,by decide,by decide⟩ : ℚ) (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11722_0_0v (by simp) n11722_0_0t0
private theorem n11722_0_0j1 : SpanFeatureComponent (atomOwner ⟨11722,by decide⟩) 140 (⟨61968223,88473600,by decide,by decide⟩ : ℚ) (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11722_0_0v (by simp) n11722_0_0t1
private theorem n11722_0_0j2 : SpanFeatureComponent (atomOwner ⟨11722,by decide⟩) 140 (⟨61968223,88473600,by decide,by decide⟩ : ℚ) (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11722_0_0v (by simp) n11722_0_0t2
private theorem n11722_0_0j3 : SpanFeatureComponent (atomOwner ⟨11722,by decide⟩) 140 (⟨61968223,88473600,by decide,by decide⟩ : ℚ) (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11722_0_0v (by simp) n11722_0_0t3
private theorem n11722_0_0j5 : SpanFeatureComponent (atomOwner ⟨11722,by decide⟩) 140 (⟨61968223,88473600,by decide,by decide⟩ : ℚ) (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11722_0_0v (by simp) n11722_0_0t5
private theorem n11722_0_0j6 : SpanFeatureComponent (atomOwner ⟨11722,by decide⟩) 140 (⟨61968223,88473600,by decide,by decide⟩ : ℚ) (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11722_0_0v (fun _ => activeSpan140) n11722_0_0t6
private theorem n11722_0_0j7 : SpanFeatureComponent (atomOwner ⟨11722,by decide⟩) 140 (⟨61968223,88473600,by decide,by decide⟩ : ℚ) (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11722_0_0v (by simp) n11722_0_0t7
private theorem n11722_0_0j8 : SpanFeatureComponent (atomOwner ⟨11722,by decide⟩) 140 (⟨61968223,88473600,by decide,by decide⟩ : ℚ) (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11722_0_0v (by simp) n11722_0_0t8
private theorem n11722_0_0j9 : SpanFeatureComponent (atomOwner ⟨11722,by decide⟩) 140 (⟨61968223,88473600,by decide,by decide⟩ : ℚ) (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11722_0_0v (by simp) n11722_0_0t9
private theorem n11722_0_0j4 : SpanFeatureComponent (atomOwner ⟨11722,by decide⟩) 140 (⟨61968223,88473600,by decide,by decide⟩ : ℚ) (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11722_valid endpointValue11723_valid endpointPass11722_4
private theorem n11722_0_0j10 : SpanFeatureComponent (atomOwner ⟨11722,by decide⟩) 140 (⟨61968223,88473600,by decide,by decide⟩ : ℚ) (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11722_valid endpointValue11723_valid endpointPass11722_10
theorem atomReplay11722 : Numerics.SpanFeatureBounds (atomOwner ⟨11722,by decide⟩) (atomSpan ⟨11722,by decide⟩) (atomLeft ⟨11722,by decide⟩) (atomRight ⟨11722,by decide⟩) := by
  have hs : atomSpan ⟨11722,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11722,by decide⟩ = (⟨61968223,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11722,by decide⟩ = (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11722_0_0j0
  · exact n11722_0_0j1
  · exact n11722_0_0j2
  · exact n11722_0_0j3
  · exact n11722_0_0j4
  · exact n11722_0_0j5
  · exact n11722_0_0j6
  · exact n11722_0_0j7
  · exact n11722_0_0j8
  · exact n11722_0_0j9
  · exact n11722_0_0j10
private theorem n11723_0_0j0 : SpanFeatureComponent (atomOwner ⟨11723,by decide⟩) 140 (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) (⟨146890041,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11723_0_0v (by simp) n11723_0_0t0
private theorem n11723_0_0j1 : SpanFeatureComponent (atomOwner ⟨11723,by decide⟩) 140 (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) (⟨146890041,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11723_0_0v (by simp) n11723_0_0t1
private theorem n11723_0_0j2 : SpanFeatureComponent (atomOwner ⟨11723,by decide⟩) 140 (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) (⟨146890041,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11723_0_0v (by simp) n11723_0_0t2
private theorem n11723_0_0j3 : SpanFeatureComponent (atomOwner ⟨11723,by decide⟩) 140 (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) (⟨146890041,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11723_0_0v (by simp) n11723_0_0t3
private theorem n11723_0_0j5 : SpanFeatureComponent (atomOwner ⟨11723,by decide⟩) 140 (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) (⟨146890041,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11723_0_0v (by simp) n11723_0_0t5
private theorem n11723_0_0j6 : SpanFeatureComponent (atomOwner ⟨11723,by decide⟩) 140 (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) (⟨146890041,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11723_0_0v (fun _ => activeSpan140) n11723_0_0t6
private theorem n11723_0_0j7 : SpanFeatureComponent (atomOwner ⟨11723,by decide⟩) 140 (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) (⟨146890041,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11723_0_0v (by simp) n11723_0_0t7
private theorem n11723_0_0j8 : SpanFeatureComponent (atomOwner ⟨11723,by decide⟩) 140 (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) (⟨146890041,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11723_0_0v (by simp) n11723_0_0t8
private theorem n11723_0_0j9 : SpanFeatureComponent (atomOwner ⟨11723,by decide⟩) 140 (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) (⟨146890041,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11723_0_0v (by simp) n11723_0_0t9
private theorem n11723_0_0j4 : SpanFeatureComponent (atomOwner ⟨11723,by decide⟩) 140 (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) (⟨146890041,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11723_valid endpointValue11724_valid endpointPass11723_4
private theorem n11723_0_0j10 : SpanFeatureComponent (atomOwner ⟨11723,by decide⟩) 140 (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) (⟨146890041,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11723_valid endpointValue11724_valid endpointPass11723_10
theorem atomReplay11723 : Numerics.SpanFeatureBounds (atomOwner ⟨11723,by decide⟩) (atomSpan ⟨11723,by decide⟩) (atomLeft ⟨11723,by decide⟩) (atomRight ⟨11723,by decide⟩) := by
  have hs : atomSpan ⟨11723,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11723,by decide⟩ = (⟨1269119551,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11723,by decide⟩ = (⟨146890041,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11723_0_0j0
  · exact n11723_0_0j1
  · exact n11723_0_0j2
  · exact n11723_0_0j3
  · exact n11723_0_0j4
  · exact n11723_0_0j5
  · exact n11723_0_0j6
  · exact n11723_0_0j7
  · exact n11723_0_0j8
  · exact n11723_0_0j9
  · exact n11723_0_0j10
private theorem n11724_0_0j0 : SpanFeatureComponent (atomOwner ⟨11724,by decide⟩) 140 (⟨146890041,209715200,by decide,by decide⟩ : ℚ) (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11724_0_0v (by simp) n11724_0_0t0
private theorem n11724_0_0j1 : SpanFeatureComponent (atomOwner ⟨11724,by decide⟩) 140 (⟨146890041,209715200,by decide,by decide⟩ : ℚ) (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11724_0_0v (by simp) n11724_0_0t1
private theorem n11724_0_0j2 : SpanFeatureComponent (atomOwner ⟨11724,by decide⟩) 140 (⟨146890041,209715200,by decide,by decide⟩ : ℚ) (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11724_0_0v (by simp) n11724_0_0t2
private theorem n11724_0_0j3 : SpanFeatureComponent (atomOwner ⟨11724,by decide⟩) 140 (⟨146890041,209715200,by decide,by decide⟩ : ℚ) (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11724_0_0v (by simp) n11724_0_0t3
private theorem n11724_0_0j5 : SpanFeatureComponent (atomOwner ⟨11724,by decide⟩) 140 (⟨146890041,209715200,by decide,by decide⟩ : ℚ) (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11724_0_0v (by simp) n11724_0_0t5
private theorem n11724_0_0j6 : SpanFeatureComponent (atomOwner ⟨11724,by decide⟩) 140 (⟨146890041,209715200,by decide,by decide⟩ : ℚ) (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11724_0_0v (fun _ => activeSpan140) n11724_0_0t6
private theorem n11724_0_0j7 : SpanFeatureComponent (atomOwner ⟨11724,by decide⟩) 140 (⟨146890041,209715200,by decide,by decide⟩ : ℚ) (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11724_0_0v (by simp) n11724_0_0t7
private theorem n11724_0_0j8 : SpanFeatureComponent (atomOwner ⟨11724,by decide⟩) 140 (⟨146890041,209715200,by decide,by decide⟩ : ℚ) (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11724_0_0v (by simp) n11724_0_0t8
private theorem n11724_0_0j9 : SpanFeatureComponent (atomOwner ⟨11724,by decide⟩) 140 (⟨146890041,209715200,by decide,by decide⟩ : ℚ) (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11724_0_0v (by simp) n11724_0_0t9
private theorem n11724_0_0j4 : SpanFeatureComponent (atomOwner ⟨11724,by decide⟩) 140 (⟨146890041,209715200,by decide,by decide⟩ : ℚ) (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11724_valid endpointValue11725_valid endpointPass11724_4
private theorem n11724_0_0j10 : SpanFeatureComponent (atomOwner ⟨11724,by decide⟩) 140 (⟨146890041,209715200,by decide,by decide⟩ : ℚ) (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11724_valid endpointValue11725_valid endpointPass11724_10
theorem atomReplay11724 : Numerics.SpanFeatureBounds (atomOwner ⟨11724,by decide⟩) (atomSpan ⟨11724,by decide⟩) (atomLeft ⟨11724,by decide⟩) (atomRight ⟨11724,by decide⟩) := by
  have hs : atomSpan ⟨11724,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11724,by decide⟩ = (⟨146890041,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11724,by decide⟩ = (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11724_0_0j0
  · exact n11724_0_0j1
  · exact n11724_0_0j2
  · exact n11724_0_0j3
  · exact n11724_0_0j4
  · exact n11724_0_0j5
  · exact n11724_0_0j6
  · exact n11724_0_0j7
  · exact n11724_0_0j8
  · exact n11724_0_0j9
  · exact n11724_0_0j10
private theorem n11725_0_0j0 : SpanFeatureComponent (atomOwner ⟨11725,by decide⟩) 140 (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) (⟨99152417,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11725_0_0v (by simp) n11725_0_0t0
private theorem n11725_0_0j1 : SpanFeatureComponent (atomOwner ⟨11725,by decide⟩) 140 (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) (⟨99152417,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11725_0_0v (by simp) n11725_0_0t1
private theorem n11725_0_0j2 : SpanFeatureComponent (atomOwner ⟨11725,by decide⟩) 140 (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) (⟨99152417,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11725_0_0v (by simp) n11725_0_0t2
private theorem n11725_0_0j3 : SpanFeatureComponent (atomOwner ⟨11725,by decide⟩) 140 (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) (⟨99152417,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11725_0_0v (by simp) n11725_0_0t3
private theorem n11725_0_0j5 : SpanFeatureComponent (atomOwner ⟨11725,by decide⟩) 140 (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) (⟨99152417,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11725_0_0v (by simp) n11725_0_0t5
private theorem n11725_0_0j6 : SpanFeatureComponent (atomOwner ⟨11725,by decide⟩) 140 (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) (⟨99152417,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11725_0_0v (fun _ => activeSpan140) n11725_0_0t6
private theorem n11725_0_0j7 : SpanFeatureComponent (atomOwner ⟨11725,by decide⟩) 140 (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) (⟨99152417,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11725_0_0v (by simp) n11725_0_0t7
private theorem n11725_0_0j8 : SpanFeatureComponent (atomOwner ⟨11725,by decide⟩) 140 (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) (⟨99152417,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11725_0_0v (by simp) n11725_0_0t8
private theorem n11725_0_0j9 : SpanFeatureComponent (atomOwner ⟨11725,by decide⟩) 140 (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) (⟨99152417,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11725_0_0v (by simp) n11725_0_0t9
private theorem n11725_0_0j4 : SpanFeatureComponent (atomOwner ⟨11725,by decide⟩) 140 (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) (⟨99152417,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11725_valid endpointValue11726_valid endpointPass11725_4
private theorem n11725_0_0j10 : SpanFeatureComponent (atomOwner ⟨11725,by decide⟩) 140 (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) (⟨99152417,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11725_valid endpointValue11726_valid endpointPass11725_10
theorem atomReplay11725 : Numerics.SpanFeatureBounds (atomOwner ⟨11725,by decide⟩) (atomSpan ⟨11725,by decide⟩) (atomLeft ⟨11725,by decide⟩) (atomRight ⟨11725,by decide⟩) := by
  have hs : atomSpan ⟨11725,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11725,by decide⟩ = (⟨31728510413,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11725,by decide⟩ = (⟨99152417,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11725_0_0j0
  · exact n11725_0_0j1
  · exact n11725_0_0j2
  · exact n11725_0_0j3
  · exact n11725_0_0j4
  · exact n11725_0_0j5
  · exact n11725_0_0j6
  · exact n11725_0_0j7
  · exact n11725_0_0j8
  · exact n11725_0_0j9
  · exact n11725_0_0j10
private theorem n11726_0_0j0 : SpanFeatureComponent (atomOwner ⟨11726,by decide⟩) 140 (⟨99152417,141557760,by decide,by decide⟩ : ℚ) (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11726_0_0v (by simp) n11726_0_0t0
private theorem n11726_0_0j1 : SpanFeatureComponent (atomOwner ⟨11726,by decide⟩) 140 (⟨99152417,141557760,by decide,by decide⟩ : ℚ) (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11726_0_0v (by simp) n11726_0_0t1
private theorem n11726_0_0j2 : SpanFeatureComponent (atomOwner ⟨11726,by decide⟩) 140 (⟨99152417,141557760,by decide,by decide⟩ : ℚ) (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11726_0_0v (by simp) n11726_0_0t2
private theorem n11726_0_0j3 : SpanFeatureComponent (atomOwner ⟨11726,by decide⟩) 140 (⟨99152417,141557760,by decide,by decide⟩ : ℚ) (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11726_0_0v (by simp) n11726_0_0t3
private theorem n11726_0_0j5 : SpanFeatureComponent (atomOwner ⟨11726,by decide⟩) 140 (⟨99152417,141557760,by decide,by decide⟩ : ℚ) (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11726_0_0v (by simp) n11726_0_0t5
private theorem n11726_0_0j6 : SpanFeatureComponent (atomOwner ⟨11726,by decide⟩) 140 (⟨99152417,141557760,by decide,by decide⟩ : ℚ) (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11726_0_0v (fun _ => activeSpan140) n11726_0_0t6
private theorem n11726_0_0j7 : SpanFeatureComponent (atomOwner ⟨11726,by decide⟩) 140 (⟨99152417,141557760,by decide,by decide⟩ : ℚ) (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11726_0_0v (by simp) n11726_0_0t7
private theorem n11726_0_0j8 : SpanFeatureComponent (atomOwner ⟨11726,by decide⟩) 140 (⟨99152417,141557760,by decide,by decide⟩ : ℚ) (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11726_0_0v (by simp) n11726_0_0t8
private theorem n11726_0_0j9 : SpanFeatureComponent (atomOwner ⟨11726,by decide⟩) 140 (⟨99152417,141557760,by decide,by decide⟩ : ℚ) (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11726_0_0v (by simp) n11726_0_0t9
private theorem n11726_0_0j4 : SpanFeatureComponent (atomOwner ⟨11726,by decide⟩) 140 (⟨99152417,141557760,by decide,by decide⟩ : ℚ) (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11726_valid endpointValue11727_valid endpointPass11726_4
private theorem n11726_0_0j10 : SpanFeatureComponent (atomOwner ⟨11726,by decide⟩) 140 (⟨99152417,141557760,by decide,by decide⟩ : ℚ) (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11726_valid endpointValue11727_valid endpointPass11726_10
theorem atomReplay11726 : Numerics.SpanFeatureBounds (atomOwner ⟨11726,by decide⟩) (atomSpan ⟨11726,by decide⟩) (atomLeft ⟨11726,by decide⟩) (atomRight ⟨11726,by decide⟩) := by
  have hs : atomSpan ⟨11726,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11726,by decide⟩ = (⟨99152417,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11726,by decide⟩ = (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11726_0_0j0
  · exact n11726_0_0j1
  · exact n11726_0_0j2
  · exact n11726_0_0j3
  · exact n11726_0_0j4
  · exact n11726_0_0j5
  · exact n11726_0_0j6
  · exact n11726_0_0j7
  · exact n11726_0_0j8
  · exact n11726_0_0j9
  · exact n11726_0_0j10
private theorem n11727_0_0j0 : SpanFeatureComponent (atomOwner ⟨11727,by decide⟩) 140 (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11727_0_0v (by simp) n11727_0_0t0
private theorem n11727_0_0j1 : SpanFeatureComponent (atomOwner ⟨11727,by decide⟩) 140 (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11727_0_0v (by simp) n11727_0_0t1
private theorem n11727_0_0j2 : SpanFeatureComponent (atomOwner ⟨11727,by decide⟩) 140 (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11727_0_0v (by simp) n11727_0_0t2
private theorem n11727_0_0j3 : SpanFeatureComponent (atomOwner ⟨11727,by decide⟩) 140 (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11727_0_0v (by simp) n11727_0_0t3
private theorem n11727_0_0j5 : SpanFeatureComponent (atomOwner ⟨11727,by decide⟩) 140 (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11727_0_0v (by simp) n11727_0_0t5
private theorem n11727_0_0j6 : SpanFeatureComponent (atomOwner ⟨11727,by decide⟩) 140 (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11727_0_0v (fun _ => activeSpan140) n11727_0_0t6
private theorem n11727_0_0j7 : SpanFeatureComponent (atomOwner ⟨11727,by decide⟩) 140 (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11727_0_0v (by simp) n11727_0_0t7
private theorem n11727_0_0j8 : SpanFeatureComponent (atomOwner ⟨11727,by decide⟩) 140 (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11727_0_0v (by simp) n11727_0_0t8
private theorem n11727_0_0j9 : SpanFeatureComponent (atomOwner ⟨11727,by decide⟩) 140 (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11727_0_0v (by simp) n11727_0_0t9
private theorem n11727_0_0j4 : SpanFeatureComponent (atomOwner ⟨11727,by decide⟩) 140 (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11727_valid endpointValue11728_valid endpointPass11727_4
private theorem n11727_0_0j10 : SpanFeatureComponent (atomOwner ⟨11727,by decide⟩) 140 (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11727_valid endpointValue11728_valid endpointPass11727_10
theorem atomReplay11727 : Numerics.SpanFeatureBounds (atomOwner ⟨11727,by decide⟩) (atomSpan ⟨11727,by decide⟩) (atomLeft ⟨11727,by decide⟩) (atomRight ⟨11727,by decide⟩) := by
  have hs : atomSpan ⟨11727,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11727,by decide⟩ = (⟨1175149553,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11727,by decide⟩ = (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11727_0_0j0
  · exact n11727_0_0j1
  · exact n11727_0_0j2
  · exact n11727_0_0j3
  · exact n11727_0_0j4
  · exact n11727_0_0j5
  · exact n11727_0_0j6
  · exact n11727_0_0j7
  · exact n11727_0_0j8
  · exact n11727_0_0j9
  · exact n11727_0_0j10
private theorem n11728_0_0j0 : SpanFeatureComponent (atomOwner ⟨11728,by decide⟩) 140 (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11728_0_0v (by simp) n11728_0_0t0
private theorem n11728_0_0j1 : SpanFeatureComponent (atomOwner ⟨11728,by decide⟩) 140 (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11728_0_0v (by simp) n11728_0_0t1
private theorem n11728_0_0j2 : SpanFeatureComponent (atomOwner ⟨11728,by decide⟩) 140 (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11728_0_0v (by simp) n11728_0_0t2
private theorem n11728_0_0j3 : SpanFeatureComponent (atomOwner ⟨11728,by decide⟩) 140 (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11728_0_0v (by simp) n11728_0_0t3
private theorem n11728_0_0j5 : SpanFeatureComponent (atomOwner ⟨11728,by decide⟩) 140 (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11728_0_0v (by simp) n11728_0_0t5
private theorem n11728_0_0j6 : SpanFeatureComponent (atomOwner ⟨11728,by decide⟩) 140 (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11728_0_0v (fun _ => activeSpan140) n11728_0_0t6
private theorem n11728_0_0j7 : SpanFeatureComponent (atomOwner ⟨11728,by decide⟩) 140 (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11728_0_0v (by simp) n11728_0_0t7
private theorem n11728_0_0j8 : SpanFeatureComponent (atomOwner ⟨11728,by decide⟩) 140 (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11728_0_0v (by simp) n11728_0_0t8
private theorem n11728_0_0j9 : SpanFeatureComponent (atomOwner ⟨11728,by decide⟩) 140 (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11728_0_0v (by simp) n11728_0_0t9
private theorem n11728_0_0j4 : SpanFeatureComponent (atomOwner ⟨11728,by decide⟩) 140 (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11728_valid endpointValue11729_valid endpointPass11728_4
private theorem n11728_0_0j10 : SpanFeatureComponent (atomOwner ⟨11728,by decide⟩) 140 (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11728_valid endpointValue11729_valid endpointPass11728_10
theorem atomReplay11728 : Numerics.SpanFeatureBounds (atomOwner ⟨11728,by decide⟩) (atomSpan ⟨11728,by decide⟩) (atomLeft ⟨11728,by decide⟩) (atomRight ⟨11728,by decide⟩) := by
  have hs : atomSpan ⟨11728,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11728,by decide⟩ = (⟨793232597,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11728,by decide⟩ = (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11728_0_0j0
  · exact n11728_0_0j1
  · exact n11728_0_0j2
  · exact n11728_0_0j3
  · exact n11728_0_0j4
  · exact n11728_0_0j5
  · exact n11728_0_0j6
  · exact n11728_0_0j7
  · exact n11728_0_0j8
  · exact n11728_0_0j9
  · exact n11728_0_0j10
private theorem n11729_0_0j0 : SpanFeatureComponent (atomOwner ⟨11729,by decide⟩) 140 (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) (⟨286909,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11729_0_0v (by simp) n11729_0_0t0
private theorem n11729_0_0j1 : SpanFeatureComponent (atomOwner ⟨11729,by decide⟩) 140 (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) (⟨286909,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11729_0_0v (by simp) n11729_0_0t1
private theorem n11729_0_0j2 : SpanFeatureComponent (atomOwner ⟨11729,by decide⟩) 140 (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) (⟨286909,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11729_0_0v (by simp) n11729_0_0t2
private theorem n11729_0_0j3 : SpanFeatureComponent (atomOwner ⟨11729,by decide⟩) 140 (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) (⟨286909,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11729_0_0v (by simp) n11729_0_0t3
private theorem n11729_0_0j5 : SpanFeatureComponent (atomOwner ⟨11729,by decide⟩) 140 (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) (⟨286909,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11729_0_0v (by simp) n11729_0_0t5
private theorem n11729_0_0j6 : SpanFeatureComponent (atomOwner ⟨11729,by decide⟩) 140 (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) (⟨286909,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11729_0_0v (fun _ => activeSpan140) n11729_0_0t6
private theorem n11729_0_0j7 : SpanFeatureComponent (atomOwner ⟨11729,by decide⟩) 140 (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) (⟨286909,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11729_0_0v (by simp) n11729_0_0t7
private theorem n11729_0_0j8 : SpanFeatureComponent (atomOwner ⟨11729,by decide⟩) 140 (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) (⟨286909,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11729_0_0v (by simp) n11729_0_0t8
private theorem n11729_0_0j9 : SpanFeatureComponent (atomOwner ⟨11729,by decide⟩) 140 (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) (⟨286909,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11729_0_0v (by simp) n11729_0_0t9
private theorem n11729_0_0j4 : SpanFeatureComponent (atomOwner ⟨11729,by decide⟩) 140 (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) (⟨286909,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11729_valid endpointValue11730_valid endpointPass11729_4
private theorem n11729_0_0j10 : SpanFeatureComponent (atomOwner ⟨11729,by decide⟩) 140 (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) (⟨286909,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11729_valid endpointValue11730_valid endpointPass11729_10
theorem atomReplay11729 : Numerics.SpanFeatureBounds (atomOwner ⟨11729,by decide⟩) (atomSpan ⟨11729,by decide⟩) (atomLeft ⟨11729,by decide⟩) (atomRight ⟨11729,by decide⟩) := by
  have hs : atomSpan ⟨11729,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11729,by decide⟩ = (⟨31729571281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11729,by decide⟩ = (⟨286909,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11729_0_0j0
  · exact n11729_0_0j1
  · exact n11729_0_0j2
  · exact n11729_0_0j3
  · exact n11729_0_0j4
  · exact n11729_0_0j5
  · exact n11729_0_0j6
  · exact n11729_0_0j7
  · exact n11729_0_0j8
  · exact n11729_0_0j9
  · exact n11729_0_0j10
private theorem n11730_0_0j0 : SpanFeatureComponent (atomOwner ⟨11730,by decide⟩) 140 (⟨286909,409600,by decide,by decide⟩ : ℚ) (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11730_0_0v (by simp) n11730_0_0t0
private theorem n11730_0_0j1 : SpanFeatureComponent (atomOwner ⟨11730,by decide⟩) 140 (⟨286909,409600,by decide,by decide⟩ : ℚ) (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11730_0_0v (by simp) n11730_0_0t1
private theorem n11730_0_0j2 : SpanFeatureComponent (atomOwner ⟨11730,by decide⟩) 140 (⟨286909,409600,by decide,by decide⟩ : ℚ) (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11730_0_0v (by simp) n11730_0_0t2
private theorem n11730_0_0j3 : SpanFeatureComponent (atomOwner ⟨11730,by decide⟩) 140 (⟨286909,409600,by decide,by decide⟩ : ℚ) (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11730_0_0v (by simp) n11730_0_0t3
private theorem n11730_0_0j5 : SpanFeatureComponent (atomOwner ⟨11730,by decide⟩) 140 (⟨286909,409600,by decide,by decide⟩ : ℚ) (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11730_0_0v (by simp) n11730_0_0t5
private theorem n11730_0_0j6 : SpanFeatureComponent (atomOwner ⟨11730,by decide⟩) 140 (⟨286909,409600,by decide,by decide⟩ : ℚ) (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11730_0_0v (fun _ => activeSpan140) n11730_0_0t6
private theorem n11730_0_0j7 : SpanFeatureComponent (atomOwner ⟨11730,by decide⟩) 140 (⟨286909,409600,by decide,by decide⟩ : ℚ) (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11730_0_0v (by simp) n11730_0_0t7
private theorem n11730_0_0j8 : SpanFeatureComponent (atomOwner ⟨11730,by decide⟩) 140 (⟨286909,409600,by decide,by decide⟩ : ℚ) (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11730_0_0v (by simp) n11730_0_0t8
private theorem n11730_0_0j9 : SpanFeatureComponent (atomOwner ⟨11730,by decide⟩) 140 (⟨286909,409600,by decide,by decide⟩ : ℚ) (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11730_0_0v (by simp) n11730_0_0t9
private theorem n11730_0_0j4 : SpanFeatureComponent (atomOwner ⟨11730,by decide⟩) 140 (⟨286909,409600,by decide,by decide⟩ : ℚ) (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11730_valid endpointValue11731_valid endpointPass11730_4
private theorem n11730_0_0j10 : SpanFeatureComponent (atomOwner ⟨11730,by decide⟩) 140 (⟨286909,409600,by decide,by decide⟩ : ℚ) (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11730_valid endpointValue11731_valid endpointPass11730_10
theorem atomReplay11730 : Numerics.SpanFeatureBounds (atomOwner ⟨11730,by decide⟩) (atomSpan ⟨11730,by decide⟩) (atomLeft ⟨11730,by decide⟩) (atomRight ⟨11730,by decide⟩) := by
  have hs : atomSpan ⟨11730,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11730,by decide⟩ = (⟨286909,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11730,by decide⟩ = (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11730_0_0j0
  · exact n11730_0_0j1
  · exact n11730_0_0j2
  · exact n11730_0_0j3
  · exact n11730_0_0j4
  · exact n11730_0_0j5
  · exact n11730_0_0j6
  · exact n11730_0_0j7
  · exact n11730_0_0j8
  · exact n11730_0_0j9
  · exact n11730_0_0j10
private theorem n11731_0_0j0 : SpanFeatureComponent (atomOwner ⟨11731,by decide⟩) 140 (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11731_0_0v (by simp) n11731_0_0t0
private theorem n11731_0_0j1 : SpanFeatureComponent (atomOwner ⟨11731,by decide⟩) 140 (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11731_0_0v (by simp) n11731_0_0t1
private theorem n11731_0_0j2 : SpanFeatureComponent (atomOwner ⟨11731,by decide⟩) 140 (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11731_0_0v (by simp) n11731_0_0t2
private theorem n11731_0_0j3 : SpanFeatureComponent (atomOwner ⟨11731,by decide⟩) 140 (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11731_0_0v (by simp) n11731_0_0t3
private theorem n11731_0_0j5 : SpanFeatureComponent (atomOwner ⟨11731,by decide⟩) 140 (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11731_0_0v (by simp) n11731_0_0t5
private theorem n11731_0_0j6 : SpanFeatureComponent (atomOwner ⟨11731,by decide⟩) 140 (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11731_0_0v (fun _ => activeSpan140) n11731_0_0t6
private theorem n11731_0_0j7 : SpanFeatureComponent (atomOwner ⟨11731,by decide⟩) 140 (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11731_0_0v (by simp) n11731_0_0t7
private theorem n11731_0_0j8 : SpanFeatureComponent (atomOwner ⟨11731,by decide⟩) 140 (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11731_0_0v (by simp) n11731_0_0t8
private theorem n11731_0_0j9 : SpanFeatureComponent (atomOwner ⟨11731,by decide⟩) 140 (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11731_0_0v (by simp) n11731_0_0t9
private theorem n11731_0_0j4 : SpanFeatureComponent (atomOwner ⟨11731,by decide⟩) 140 (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11731_valid endpointValue11732_valid endpointPass11731_4
private theorem n11731_0_0j10 : SpanFeatureComponent (atomOwner ⟨11731,by decide⟩) 140 (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11731_valid endpointValue11732_valid endpointPass11731_10
theorem atomReplay11731 : Numerics.SpanFeatureBounds (atomOwner ⟨11731,by decide⟩) (atomSpan ⟨11731,by decide⟩) (atomLeft ⟨11731,by decide⟩) (atomRight ⟨11731,by decide⟩) := by
  have hs : atomSpan ⟨11731,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11731,by decide⟩ = (⟨6346022083,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11731,by decide⟩ = (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11731_0_0j0
  · exact n11731_0_0j1
  · exact n11731_0_0j2
  · exact n11731_0_0j3
  · exact n11731_0_0j4
  · exact n11731_0_0j5
  · exact n11731_0_0j6
  · exact n11731_0_0j7
  · exact n11731_0_0j8
  · exact n11731_0_0j9
  · exact n11731_0_0j10
private theorem n11732_0_0j0 : SpanFeatureComponent (atomOwner ⟨11732,by decide⟩) 140 (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) (⟨235041891,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11732_0_0v (by simp) n11732_0_0t0
private theorem n11732_0_0j1 : SpanFeatureComponent (atomOwner ⟨11732,by decide⟩) 140 (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) (⟨235041891,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11732_0_0v (by simp) n11732_0_0t1
private theorem n11732_0_0j2 : SpanFeatureComponent (atomOwner ⟨11732,by decide⟩) 140 (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) (⟨235041891,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11732_0_0v (by simp) n11732_0_0t2
private theorem n11732_0_0j3 : SpanFeatureComponent (atomOwner ⟨11732,by decide⟩) 140 (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) (⟨235041891,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11732_0_0v (by simp) n11732_0_0t3
private theorem n11732_0_0j5 : SpanFeatureComponent (atomOwner ⟨11732,by decide⟩) 140 (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) (⟨235041891,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11732_0_0v (by simp) n11732_0_0t5
private theorem n11732_0_0j6 : SpanFeatureComponent (atomOwner ⟨11732,by decide⟩) 140 (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) (⟨235041891,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11732_0_0v (fun _ => activeSpan140) n11732_0_0t6
private theorem n11732_0_0j7 : SpanFeatureComponent (atomOwner ⟨11732,by decide⟩) 140 (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) (⟨235041891,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11732_0_0v (by simp) n11732_0_0t7
private theorem n11732_0_0j8 : SpanFeatureComponent (atomOwner ⟨11732,by decide⟩) 140 (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) (⟨235041891,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11732_0_0v (by simp) n11732_0_0t8
private theorem n11732_0_0j9 : SpanFeatureComponent (atomOwner ⟨11732,by decide⟩) 140 (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) (⟨235041891,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11732_0_0v (by simp) n11732_0_0t9
private theorem n11732_0_0j4 : SpanFeatureComponent (atomOwner ⟨11732,by decide⟩) 140 (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) (⟨235041891,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11732_valid endpointValue11733_valid endpointPass11732_4
private theorem n11732_0_0j10 : SpanFeatureComponent (atomOwner ⟨11732,by decide⟩) 140 (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) (⟨235041891,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11732_valid endpointValue11733_valid endpointPass11732_10
theorem atomReplay11732 : Numerics.SpanFeatureBounds (atomOwner ⟨11732,by decide⟩) (atomSpan ⟨11732,by decide⟩) (atomLeft ⟨11732,by decide⟩) (atomRight ⟨11732,by decide⟩) := by
  have hs : atomSpan ⟨11732,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11732,by decide⟩ = (⟨3966297767,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11732,by decide⟩ = (⟨235041891,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11732_0_0j0
  · exact n11732_0_0j1
  · exact n11732_0_0j2
  · exact n11732_0_0j3
  · exact n11732_0_0j4
  · exact n11732_0_0j5
  · exact n11732_0_0j6
  · exact n11732_0_0j7
  · exact n11732_0_0j8
  · exact n11732_0_0j9
  · exact n11732_0_0j10
private theorem n11733_0_0j0 : SpanFeatureComponent (atomOwner ⟨11733,by decide⟩) 140 (⟨235041891,335544320,by decide,by decide⟩ : ℚ) (⟨495795779,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11733_0_0v (by simp) n11733_0_0t0
private theorem n11733_0_0j1 : SpanFeatureComponent (atomOwner ⟨11733,by decide⟩) 140 (⟨235041891,335544320,by decide,by decide⟩ : ℚ) (⟨495795779,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11733_0_0v (by simp) n11733_0_0t1
private theorem n11733_0_0j2 : SpanFeatureComponent (atomOwner ⟨11733,by decide⟩) 140 (⟨235041891,335544320,by decide,by decide⟩ : ℚ) (⟨495795779,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11733_0_0v (by simp) n11733_0_0t2
private theorem n11733_0_0j3 : SpanFeatureComponent (atomOwner ⟨11733,by decide⟩) 140 (⟨235041891,335544320,by decide,by decide⟩ : ℚ) (⟨495795779,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11733_0_0v (by simp) n11733_0_0t3
private theorem n11733_0_0j5 : SpanFeatureComponent (atomOwner ⟨11733,by decide⟩) 140 (⟨235041891,335544320,by decide,by decide⟩ : ℚ) (⟨495795779,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11733_0_0v (by simp) n11733_0_0t5
private theorem n11733_0_0j6 : SpanFeatureComponent (atomOwner ⟨11733,by decide⟩) 140 (⟨235041891,335544320,by decide,by decide⟩ : ℚ) (⟨495795779,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11733_0_0v (fun _ => activeSpan140) n11733_0_0t6
private theorem n11733_0_0j7 : SpanFeatureComponent (atomOwner ⟨11733,by decide⟩) 140 (⟨235041891,335544320,by decide,by decide⟩ : ℚ) (⟨495795779,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11733_0_0v (by simp) n11733_0_0t7
private theorem n11733_0_0j8 : SpanFeatureComponent (atomOwner ⟨11733,by decide⟩) 140 (⟨235041891,335544320,by decide,by decide⟩ : ℚ) (⟨495795779,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11733_0_0v (by simp) n11733_0_0t8
private theorem n11733_0_0j9 : SpanFeatureComponent (atomOwner ⟨11733,by decide⟩) 140 (⟨235041891,335544320,by decide,by decide⟩ : ℚ) (⟨495795779,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11733_0_0v (by simp) n11733_0_0t9
private theorem n11733_0_0j4 : SpanFeatureComponent (atomOwner ⟨11733,by decide⟩) 140 (⟨235041891,335544320,by decide,by decide⟩ : ℚ) (⟨495795779,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11733_valid endpointValue11734_valid endpointPass11733_4
private theorem n11733_0_0j10 : SpanFeatureComponent (atomOwner ⟨11733,by decide⟩) 140 (⟨235041891,335544320,by decide,by decide⟩ : ℚ) (⟨495795779,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11733_valid endpointValue11734_valid endpointPass11733_10
theorem atomReplay11733 : Numerics.SpanFeatureBounds (atomOwner ⟨11733,by decide⟩) (atomSpan ⟨11733,by decide⟩) (atomLeft ⟨11733,by decide⟩) (atomRight ⟨11733,by decide⟩) := by
  have hs : atomSpan ⟨11733,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11733,by decide⟩ = (⟨235041891,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11733,by decide⟩ = (⟨495795779,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11733_0_0j0
  · exact n11733_0_0j1
  · exact n11733_0_0j2
  · exact n11733_0_0j3
  · exact n11733_0_0j4
  · exact n11733_0_0j5
  · exact n11733_0_0j6
  · exact n11733_0_0j7
  · exact n11733_0_0j8
  · exact n11733_0_0j9
  · exact n11733_0_0j10
private theorem n11734_0_0j0 : SpanFeatureComponent (atomOwner ⟨11734,by decide⟩) 140 (⟨495795779,707788800,by decide,by decide⟩ : ℚ) (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11734_0_0v (by simp) n11734_0_0t0
private theorem n11734_0_0j1 : SpanFeatureComponent (atomOwner ⟨11734,by decide⟩) 140 (⟨495795779,707788800,by decide,by decide⟩ : ℚ) (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11734_0_0v (by simp) n11734_0_0t1
private theorem n11734_0_0j2 : SpanFeatureComponent (atomOwner ⟨11734,by decide⟩) 140 (⟨495795779,707788800,by decide,by decide⟩ : ℚ) (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11734_0_0v (by simp) n11734_0_0t2
private theorem n11734_0_0j3 : SpanFeatureComponent (atomOwner ⟨11734,by decide⟩) 140 (⟨495795779,707788800,by decide,by decide⟩ : ℚ) (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11734_0_0v (by simp) n11734_0_0t3
private theorem n11734_0_0j5 : SpanFeatureComponent (atomOwner ⟨11734,by decide⟩) 140 (⟨495795779,707788800,by decide,by decide⟩ : ℚ) (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11734_0_0v (by simp) n11734_0_0t5
private theorem n11734_0_0j6 : SpanFeatureComponent (atomOwner ⟨11734,by decide⟩) 140 (⟨495795779,707788800,by decide,by decide⟩ : ℚ) (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11734_0_0v (fun _ => activeSpan140) n11734_0_0t6
private theorem n11734_0_0j7 : SpanFeatureComponent (atomOwner ⟨11734,by decide⟩) 140 (⟨495795779,707788800,by decide,by decide⟩ : ℚ) (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11734_0_0v (by simp) n11734_0_0t7
private theorem n11734_0_0j8 : SpanFeatureComponent (atomOwner ⟨11734,by decide⟩) 140 (⟨495795779,707788800,by decide,by decide⟩ : ℚ) (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11734_0_0v (by simp) n11734_0_0t8
private theorem n11734_0_0j9 : SpanFeatureComponent (atomOwner ⟨11734,by decide⟩) 140 (⟨495795779,707788800,by decide,by decide⟩ : ℚ) (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11734_0_0v (by simp) n11734_0_0t9
private theorem n11734_0_0j4 : SpanFeatureComponent (atomOwner ⟨11734,by decide⟩) 140 (⟨495795779,707788800,by decide,by decide⟩ : ℚ) (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11734_valid endpointValue11735_valid endpointPass11734_4
private theorem n11734_0_0j10 : SpanFeatureComponent (atomOwner ⟨11734,by decide⟩) 140 (⟨495795779,707788800,by decide,by decide⟩ : ℚ) (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11734_valid endpointValue11735_valid endpointPass11734_10
theorem atomReplay11734 : Numerics.SpanFeatureBounds (atomOwner ⟨11734,by decide⟩) (atomSpan ⟨11734,by decide⟩) (atomLeft ⟨11734,by decide⟩) (atomRight ⟨11734,by decide⟩) := by
  have hs : atomSpan ⟨11734,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11734,by decide⟩ = (⟨495795779,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11734,by decide⟩ = (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11734_0_0j0
  · exact n11734_0_0j1
  · exact n11734_0_0j2
  · exact n11734_0_0j3
  · exact n11734_0_0j4
  · exact n11734_0_0j5
  · exact n11734_0_0j6
  · exact n11734_0_0j7
  · exact n11734_0_0j8
  · exact n11734_0_0j9
  · exact n11734_0_0j10
private theorem n11735_0_0j0 : SpanFeatureComponent (atomOwner ⟨11735,by decide⟩) 140 (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) (⟨29381003,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11735_0_0v (by simp) n11735_0_0t0
private theorem n11735_0_0j1 : SpanFeatureComponent (atomOwner ⟨11735,by decide⟩) 140 (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) (⟨29381003,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11735_0_0v (by simp) n11735_0_0t1
private theorem n11735_0_0j2 : SpanFeatureComponent (atomOwner ⟨11735,by decide⟩) 140 (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) (⟨29381003,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11735_0_0v (by simp) n11735_0_0t2
private theorem n11735_0_0j3 : SpanFeatureComponent (atomOwner ⟨11735,by decide⟩) 140 (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) (⟨29381003,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11735_0_0v (by simp) n11735_0_0t3
private theorem n11735_0_0j5 : SpanFeatureComponent (atomOwner ⟨11735,by decide⟩) 140 (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) (⟨29381003,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11735_0_0v (by simp) n11735_0_0t5
private theorem n11735_0_0j6 : SpanFeatureComponent (atomOwner ⟨11735,by decide⟩) 140 (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) (⟨29381003,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11735_0_0v (fun _ => activeSpan140) n11735_0_0t6
private theorem n11735_0_0j7 : SpanFeatureComponent (atomOwner ⟨11735,by decide⟩) 140 (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) (⟨29381003,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11735_0_0v (by simp) n11735_0_0t7
private theorem n11735_0_0j8 : SpanFeatureComponent (atomOwner ⟨11735,by decide⟩) 140 (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) (⟨29381003,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11735_0_0v (by simp) n11735_0_0t8
private theorem n11735_0_0j9 : SpanFeatureComponent (atomOwner ⟨11735,by decide⟩) 140 (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) (⟨29381003,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11735_0_0v (by simp) n11735_0_0t9
private theorem n11735_0_0j4 : SpanFeatureComponent (atomOwner ⟨11735,by decide⟩) 140 (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) (⟨29381003,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11735_valid endpointValue11736_valid endpointPass11735_4
private theorem n11735_0_0j10 : SpanFeatureComponent (atomOwner ⟨11735,by decide⟩) 140 (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) (⟨29381003,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11735_valid endpointValue11736_valid endpointPass11735_10
theorem atomReplay11735 : Numerics.SpanFeatureBounds (atomOwner ⟨11735,by decide⟩) (atomSpan ⟨11735,by decide⟩) (atomLeft ⟨11735,by decide⟩) (atomRight ⟨11735,by decide⟩) := by
  have hs : atomSpan ⟨11735,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11735,by decide⟩ = (⟨31731205843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11735,by decide⟩ = (⟨29381003,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11735_0_0j0
  · exact n11735_0_0j1
  · exact n11735_0_0j2
  · exact n11735_0_0j3
  · exact n11735_0_0j4
  · exact n11735_0_0j5
  · exact n11735_0_0j6
  · exact n11735_0_0j7
  · exact n11735_0_0j8
  · exact n11735_0_0j9
  · exact n11735_0_0j10
private theorem n11736_0_0j0 : SpanFeatureComponent (atomOwner ⟨11736,by decide⟩) 140 (⟨29381003,41943040,by decide,by decide⟩ : ℚ) (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11736_0_0v (by simp) n11736_0_0t0
private theorem n11736_0_0j1 : SpanFeatureComponent (atomOwner ⟨11736,by decide⟩) 140 (⟨29381003,41943040,by decide,by decide⟩ : ℚ) (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11736_0_0v (by simp) n11736_0_0t1
private theorem n11736_0_0j2 : SpanFeatureComponent (atomOwner ⟨11736,by decide⟩) 140 (⟨29381003,41943040,by decide,by decide⟩ : ℚ) (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11736_0_0v (by simp) n11736_0_0t2
private theorem n11736_0_0j3 : SpanFeatureComponent (atomOwner ⟨11736,by decide⟩) 140 (⟨29381003,41943040,by decide,by decide⟩ : ℚ) (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11736_0_0v (by simp) n11736_0_0t3
private theorem n11736_0_0j5 : SpanFeatureComponent (atomOwner ⟨11736,by decide⟩) 140 (⟨29381003,41943040,by decide,by decide⟩ : ℚ) (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11736_0_0v (by simp) n11736_0_0t5
private theorem n11736_0_0j6 : SpanFeatureComponent (atomOwner ⟨11736,by decide⟩) 140 (⟨29381003,41943040,by decide,by decide⟩ : ℚ) (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11736_0_0v (fun _ => activeSpan140) n11736_0_0t6
private theorem n11736_0_0j7 : SpanFeatureComponent (atomOwner ⟨11736,by decide⟩) 140 (⟨29381003,41943040,by decide,by decide⟩ : ℚ) (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11736_0_0v (by simp) n11736_0_0t7
private theorem n11736_0_0j8 : SpanFeatureComponent (atomOwner ⟨11736,by decide⟩) 140 (⟨29381003,41943040,by decide,by decide⟩ : ℚ) (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11736_0_0v (by simp) n11736_0_0t8
private theorem n11736_0_0j9 : SpanFeatureComponent (atomOwner ⟨11736,by decide⟩) 140 (⟨29381003,41943040,by decide,by decide⟩ : ℚ) (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11736_0_0v (by simp) n11736_0_0t9
private theorem n11736_0_0j4 : SpanFeatureComponent (atomOwner ⟨11736,by decide⟩) 140 (⟨29381003,41943040,by decide,by decide⟩ : ℚ) (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11736_valid endpointValue11737_valid endpointPass11736_4
private theorem n11736_0_0j10 : SpanFeatureComponent (atomOwner ⟨11736,by decide⟩) 140 (⟨29381003,41943040,by decide,by decide⟩ : ℚ) (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11736_valid endpointValue11737_valid endpointPass11736_10
theorem atomReplay11736 : Numerics.SpanFeatureBounds (atomOwner ⟨11736,by decide⟩) (atomSpan ⟨11736,by decide⟩) (atomLeft ⟨11736,by decide⟩) (atomRight ⟨11736,by decide⟩) := by
  have hs : atomSpan ⟨11736,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11736,by decide⟩ = (⟨29381003,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11736,by decide⟩ = (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11736_0_0j0
  · exact n11736_0_0j1
  · exact n11736_0_0j2
  · exact n11736_0_0j3
  · exact n11736_0_0j4
  · exact n11736_0_0j5
  · exact n11736_0_0j6
  · exact n11736_0_0j7
  · exact n11736_0_0j8
  · exact n11736_0_0j9
  · exact n11736_0_0j10
private theorem n11737_0_0j0 : SpanFeatureComponent (atomOwner ⟨11737,by decide⟩) 140 (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) (⟨12395329,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11737_0_0v (by simp) n11737_0_0t0
private theorem n11737_0_0j1 : SpanFeatureComponent (atomOwner ⟨11737,by decide⟩) 140 (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) (⟨12395329,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11737_0_0v (by simp) n11737_0_0t1
private theorem n11737_0_0j2 : SpanFeatureComponent (atomOwner ⟨11737,by decide⟩) 140 (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) (⟨12395329,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11737_0_0v (by simp) n11737_0_0t2
private theorem n11737_0_0j3 : SpanFeatureComponent (atomOwner ⟨11737,by decide⟩) 140 (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) (⟨12395329,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11737_0_0v (by simp) n11737_0_0t3
private theorem n11737_0_0j5 : SpanFeatureComponent (atomOwner ⟨11737,by decide⟩) 140 (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) (⟨12395329,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11737_0_0v (by simp) n11737_0_0t5
private theorem n11737_0_0j6 : SpanFeatureComponent (atomOwner ⟨11737,by decide⟩) 140 (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) (⟨12395329,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11737_0_0v (fun _ => activeSpan140) n11737_0_0t6
private theorem n11737_0_0j7 : SpanFeatureComponent (atomOwner ⟨11737,by decide⟩) 140 (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) (⟨12395329,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11737_0_0v (by simp) n11737_0_0t7
private theorem n11737_0_0j8 : SpanFeatureComponent (atomOwner ⟨11737,by decide⟩) 140 (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) (⟨12395329,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11737_0_0v (by simp) n11737_0_0t8
private theorem n11737_0_0j9 : SpanFeatureComponent (atomOwner ⟨11737,by decide⟩) 140 (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) (⟨12395329,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11737_0_0v (by simp) n11737_0_0t9
private theorem n11737_0_0j4 : SpanFeatureComponent (atomOwner ⟨11737,by decide⟩) 140 (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) (⟨12395329,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11737_valid endpointValue11738_valid endpointPass11737_4
private theorem n11737_0_0j10 : SpanFeatureComponent (atomOwner ⟨11737,by decide⟩) 140 (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) (⟨12395329,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11737_valid endpointValue11738_valid endpointPass11737_10
theorem atomReplay11737 : Numerics.SpanFeatureBounds (atomOwner ⟨11737,by decide⟩) (atomSpan ⟨11737,by decide⟩) (atomLeft ⟨11737,by decide⟩) (atomRight ⟨11737,by decide⟩) := by
  have hs : atomSpan ⟨11737,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11737,by decide⟩ = (⟨31731762041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11737,by decide⟩ = (⟨12395329,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11737_0_0j0
  · exact n11737_0_0j1
  · exact n11737_0_0j2
  · exact n11737_0_0j3
  · exact n11737_0_0j4
  · exact n11737_0_0j5
  · exact n11737_0_0j6
  · exact n11737_0_0j7
  · exact n11737_0_0j8
  · exact n11737_0_0j9
  · exact n11737_0_0j10
private theorem n11738_0_0j0 : SpanFeatureComponent (atomOwner ⟨11738,by decide⟩) 140 (⟨12395329,17694720,by decide,by decide⟩ : ℚ) (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11738_0_0v (by simp) n11738_0_0t0
private theorem n11738_0_0j1 : SpanFeatureComponent (atomOwner ⟨11738,by decide⟩) 140 (⟨12395329,17694720,by decide,by decide⟩ : ℚ) (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11738_0_0v (by simp) n11738_0_0t1
private theorem n11738_0_0j2 : SpanFeatureComponent (atomOwner ⟨11738,by decide⟩) 140 (⟨12395329,17694720,by decide,by decide⟩ : ℚ) (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11738_0_0v (by simp) n11738_0_0t2
private theorem n11738_0_0j3 : SpanFeatureComponent (atomOwner ⟨11738,by decide⟩) 140 (⟨12395329,17694720,by decide,by decide⟩ : ℚ) (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11738_0_0v (by simp) n11738_0_0t3
private theorem n11738_0_0j5 : SpanFeatureComponent (atomOwner ⟨11738,by decide⟩) 140 (⟨12395329,17694720,by decide,by decide⟩ : ℚ) (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11738_0_0v (by simp) n11738_0_0t5
private theorem n11738_0_0j6 : SpanFeatureComponent (atomOwner ⟨11738,by decide⟩) 140 (⟨12395329,17694720,by decide,by decide⟩ : ℚ) (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11738_0_0v (fun _ => activeSpan140) n11738_0_0t6
private theorem n11738_0_0j7 : SpanFeatureComponent (atomOwner ⟨11738,by decide⟩) 140 (⟨12395329,17694720,by decide,by decide⟩ : ℚ) (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11738_0_0v (by simp) n11738_0_0t7
private theorem n11738_0_0j8 : SpanFeatureComponent (atomOwner ⟨11738,by decide⟩) 140 (⟨12395329,17694720,by decide,by decide⟩ : ℚ) (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11738_0_0v (by simp) n11738_0_0t8
private theorem n11738_0_0j9 : SpanFeatureComponent (atomOwner ⟨11738,by decide⟩) 140 (⟨12395329,17694720,by decide,by decide⟩ : ℚ) (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11738_0_0v (by simp) n11738_0_0t9
private theorem n11738_0_0j4 : SpanFeatureComponent (atomOwner ⟨11738,by decide⟩) 140 (⟨12395329,17694720,by decide,by decide⟩ : ℚ) (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11738_valid endpointValue11739_valid endpointPass11738_4
private theorem n11738_0_0j10 : SpanFeatureComponent (atomOwner ⟨11738,by decide⟩) 140 (⟨12395329,17694720,by decide,by decide⟩ : ℚ) (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11738_valid endpointValue11739_valid endpointPass11738_10
theorem atomReplay11738 : Numerics.SpanFeatureBounds (atomOwner ⟨11738,by decide⟩) (atomSpan ⟨11738,by decide⟩) (atomLeft ⟨11738,by decide⟩) (atomRight ⟨11738,by decide⟩) := by
  have hs : atomSpan ⟨11738,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11738,by decide⟩ = (⟨12395329,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11738,by decide⟩ = (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11738_0_0j0
  · exact n11738_0_0j1
  · exact n11738_0_0j2
  · exact n11738_0_0j3
  · exact n11738_0_0j4
  · exact n11738_0_0j5
  · exact n11738_0_0j6
  · exact n11738_0_0j7
  · exact n11738_0_0j8
  · exact n11738_0_0j9
  · exact n11738_0_0j10
private theorem n11739_0_0j0 : SpanFeatureComponent (atomOwner ⟨11739,by decide⟩) 140 (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11739_0_0v (by simp) n11739_0_0t0
private theorem n11739_0_0j1 : SpanFeatureComponent (atomOwner ⟨11739,by decide⟩) 140 (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11739_0_0v (by simp) n11739_0_0t1
private theorem n11739_0_0j2 : SpanFeatureComponent (atomOwner ⟨11739,by decide⟩) 140 (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11739_0_0v (by simp) n11739_0_0t2
private theorem n11739_0_0j3 : SpanFeatureComponent (atomOwner ⟨11739,by decide⟩) 140 (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11739_0_0v (by simp) n11739_0_0t3
private theorem n11739_0_0j5 : SpanFeatureComponent (atomOwner ⟨11739,by decide⟩) 140 (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11739_0_0v (by simp) n11739_0_0t5
private theorem n11739_0_0j6 : SpanFeatureComponent (atomOwner ⟨11739,by decide⟩) 140 (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11739_0_0v (fun _ => activeSpan140) n11739_0_0t6
private theorem n11739_0_0j7 : SpanFeatureComponent (atomOwner ⟨11739,by decide⟩) 140 (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11739_0_0v (by simp) n11739_0_0t7
private theorem n11739_0_0j8 : SpanFeatureComponent (atomOwner ⟨11739,by decide⟩) 140 (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11739_0_0v (by simp) n11739_0_0t8
private theorem n11739_0_0j9 : SpanFeatureComponent (atomOwner ⟨11739,by decide⟩) 140 (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11739_0_0v (by simp) n11739_0_0t9
private theorem n11739_0_0j4 : SpanFeatureComponent (atomOwner ⟨11739,by decide⟩) 140 (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11739_valid endpointValue11740_valid endpointPass11739_4
private theorem n11739_0_0j10 : SpanFeatureComponent (atomOwner ⟨11739,by decide⟩) 140 (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11739_valid endpointValue11740_valid endpointPass11739_10
theorem atomReplay11739 : Numerics.SpanFeatureBounds (atomOwner ⟨11739,by decide⟩) (atomSpan ⟨11739,by decide⟩) (atomLeft ⟨11739,by decide⟩) (atomRight ⟨11739,by decide⟩) := by
  have hs : atomSpan ⟨11739,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11739,by decide⟩ = (⟨1175271253,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11739,by decide⟩ = (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11739_0_0j0
  · exact n11739_0_0j1
  · exact n11739_0_0j2
  · exact n11739_0_0j3
  · exact n11739_0_0j4
  · exact n11739_0_0j5
  · exact n11739_0_0j6
  · exact n11739_0_0j7
  · exact n11739_0_0j8
  · exact n11739_0_0j9
  · exact n11739_0_0j10
private theorem n11740_0_0j0 : SpanFeatureComponent (atomOwner ⟨11740,by decide⟩) 140 (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11740_0_0v (by simp) n11740_0_0t0
private theorem n11740_0_0j1 : SpanFeatureComponent (atomOwner ⟨11740,by decide⟩) 140 (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11740_0_0v (by simp) n11740_0_0t1
private theorem n11740_0_0j2 : SpanFeatureComponent (atomOwner ⟨11740,by decide⟩) 140 (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11740_0_0v (by simp) n11740_0_0t2
private theorem n11740_0_0j3 : SpanFeatureComponent (atomOwner ⟨11740,by decide⟩) 140 (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11740_0_0v (by simp) n11740_0_0t3
private theorem n11740_0_0j5 : SpanFeatureComponent (atomOwner ⟨11740,by decide⟩) 140 (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11740_0_0v (by simp) n11740_0_0t5
private theorem n11740_0_0j6 : SpanFeatureComponent (atomOwner ⟨11740,by decide⟩) 140 (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11740_0_0v (fun _ => activeSpan140) n11740_0_0t6
private theorem n11740_0_0j7 : SpanFeatureComponent (atomOwner ⟨11740,by decide⟩) 140 (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11740_0_0v (by simp) n11740_0_0t7
private theorem n11740_0_0j8 : SpanFeatureComponent (atomOwner ⟨11740,by decide⟩) 140 (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11740_0_0v (by simp) n11740_0_0t8
private theorem n11740_0_0j9 : SpanFeatureComponent (atomOwner ⟨11740,by decide⟩) 140 (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11740_0_0v (by simp) n11740_0_0t9
private theorem n11740_0_0j4 : SpanFeatureComponent (atomOwner ⟨11740,by decide⟩) 140 (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11740_valid endpointValue11741_valid endpointPass11740_4
private theorem n11740_0_0j10 : SpanFeatureComponent (atomOwner ⟨11740,by decide⟩) 140 (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11740_valid endpointValue11741_valid endpointPass11740_10
theorem atomReplay11740 : Numerics.SpanFeatureBounds (atomOwner ⟨11740,by decide⟩) (atomSpan ⟨11740,by decide⟩) (atomLeft ⟨11740,by decide⟩) (atomRight ⟨11740,by decide⟩) := by
  have hs : atomSpan ⟨11740,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11740,by decide⟩ = (⟨3966575851,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11740,by decide⟩ = (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11740_0_0j0
  · exact n11740_0_0j1
  · exact n11740_0_0j2
  · exact n11740_0_0j3
  · exact n11740_0_0j4
  · exact n11740_0_0j5
  · exact n11740_0_0j6
  · exact n11740_0_0j7
  · exact n11740_0_0j8
  · exact n11740_0_0j9
  · exact n11740_0_0j10
private theorem n11741_0_0j0 : SpanFeatureComponent (atomOwner ⟨11741,by decide⟩) 140 (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) (⟨18364107,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11741_0_0v (by simp) n11741_0_0t0
private theorem n11741_0_0j1 : SpanFeatureComponent (atomOwner ⟨11741,by decide⟩) 140 (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) (⟨18364107,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11741_0_0v (by simp) n11741_0_0t1
private theorem n11741_0_0j2 : SpanFeatureComponent (atomOwner ⟨11741,by decide⟩) 140 (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) (⟨18364107,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11741_0_0v (by simp) n11741_0_0t2
private theorem n11741_0_0j3 : SpanFeatureComponent (atomOwner ⟨11741,by decide⟩) 140 (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) (⟨18364107,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11741_0_0v (by simp) n11741_0_0t3
private theorem n11741_0_0j5 : SpanFeatureComponent (atomOwner ⟨11741,by decide⟩) 140 (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) (⟨18364107,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11741_0_0v (by simp) n11741_0_0t5
private theorem n11741_0_0j6 : SpanFeatureComponent (atomOwner ⟨11741,by decide⟩) 140 (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) (⟨18364107,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11741_0_0v (fun _ => activeSpan140) n11741_0_0t6
private theorem n11741_0_0j7 : SpanFeatureComponent (atomOwner ⟨11741,by decide⟩) 140 (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) (⟨18364107,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11741_0_0v (by simp) n11741_0_0t7
private theorem n11741_0_0j8 : SpanFeatureComponent (atomOwner ⟨11741,by decide⟩) 140 (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) (⟨18364107,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11741_0_0v (by simp) n11741_0_0t8
private theorem n11741_0_0j9 : SpanFeatureComponent (atomOwner ⟨11741,by decide⟩) 140 (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) (⟨18364107,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11741_0_0v (by simp) n11741_0_0t9
private theorem n11741_0_0j4 : SpanFeatureComponent (atomOwner ⟨11741,by decide⟩) 140 (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) (⟨18364107,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11741_valid endpointValue11742_valid endpointPass11741_4
private theorem n11741_0_0j10 : SpanFeatureComponent (atomOwner ⟨11741,by decide⟩) 140 (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) (⟨18364107,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11741_valid endpointValue11742_valid endpointPass11741_10
theorem atomReplay11741 : Numerics.SpanFeatureBounds (atomOwner ⟨11741,by decide⟩) (atomSpan ⟨11741,by decide⟩) (atomLeft ⟨11741,by decide⟩) (atomRight ⟨11741,by decide⟩) := by
  have hs : atomSpan ⟨11741,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11741,by decide⟩ = (⟨6346578233,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11741,by decide⟩ = (⟨18364107,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11741_0_0j0
  · exact n11741_0_0j1
  · exact n11741_0_0j2
  · exact n11741_0_0j3
  · exact n11741_0_0j4
  · exact n11741_0_0j5
  · exact n11741_0_0j6
  · exact n11741_0_0j7
  · exact n11741_0_0j8
  · exact n11741_0_0j9
  · exact n11741_0_0j10
private theorem n11742_0_0j0 : SpanFeatureComponent (atomOwner ⟨11742,by decide⟩) 140 (⟨18364107,26214400,by decide,by decide⟩ : ℚ) (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11742_0_0v (by simp) n11742_0_0t0
private theorem n11742_0_0j1 : SpanFeatureComponent (atomOwner ⟨11742,by decide⟩) 140 (⟨18364107,26214400,by decide,by decide⟩ : ℚ) (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11742_0_0v (by simp) n11742_0_0t1
private theorem n11742_0_0j2 : SpanFeatureComponent (atomOwner ⟨11742,by decide⟩) 140 (⟨18364107,26214400,by decide,by decide⟩ : ℚ) (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11742_0_0v (by simp) n11742_0_0t2
private theorem n11742_0_0j3 : SpanFeatureComponent (atomOwner ⟨11742,by decide⟩) 140 (⟨18364107,26214400,by decide,by decide⟩ : ℚ) (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11742_0_0v (by simp) n11742_0_0t3
private theorem n11742_0_0j5 : SpanFeatureComponent (atomOwner ⟨11742,by decide⟩) 140 (⟨18364107,26214400,by decide,by decide⟩ : ℚ) (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11742_0_0v (by simp) n11742_0_0t5
private theorem n11742_0_0j6 : SpanFeatureComponent (atomOwner ⟨11742,by decide⟩) 140 (⟨18364107,26214400,by decide,by decide⟩ : ℚ) (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11742_0_0v (fun _ => activeSpan140) n11742_0_0t6
private theorem n11742_0_0j7 : SpanFeatureComponent (atomOwner ⟨11742,by decide⟩) 140 (⟨18364107,26214400,by decide,by decide⟩ : ℚ) (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11742_0_0v (by simp) n11742_0_0t7
private theorem n11742_0_0j8 : SpanFeatureComponent (atomOwner ⟨11742,by decide⟩) 140 (⟨18364107,26214400,by decide,by decide⟩ : ℚ) (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11742_0_0v (by simp) n11742_0_0t8
private theorem n11742_0_0j9 : SpanFeatureComponent (atomOwner ⟨11742,by decide⟩) 140 (⟨18364107,26214400,by decide,by decide⟩ : ℚ) (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11742_0_0v (by simp) n11742_0_0t9
private theorem n11742_0_0j4 : SpanFeatureComponent (atomOwner ⟨11742,by decide⟩) 140 (⟨18364107,26214400,by decide,by decide⟩ : ℚ) (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11742_valid endpointValue11743_valid endpointPass11742_4
private theorem n11742_0_0j10 : SpanFeatureComponent (atomOwner ⟨11742,by decide⟩) 140 (⟨18364107,26214400,by decide,by decide⟩ : ℚ) (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11742_valid endpointValue11743_valid endpointPass11742_10
theorem atomReplay11742 : Numerics.SpanFeatureBounds (atomOwner ⟨11742,by decide⟩) (atomSpan ⟨11742,by decide⟩) (atomLeft ⟨11742,by decide⟩) (atomRight ⟨11742,by decide⟩) := by
  have hs : atomSpan ⟨11742,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11742,by decide⟩ = (⟨18364107,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11742,by decide⟩ = (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11742_0_0j0
  · exact n11742_0_0j1
  · exact n11742_0_0j2
  · exact n11742_0_0j3
  · exact n11742_0_0j4
  · exact n11742_0_0j5
  · exact n11742_0_0j6
  · exact n11742_0_0j7
  · exact n11742_0_0j8
  · exact n11742_0_0j9
  · exact n11742_0_0j10
private theorem n11743_0_0j0 : SpanFeatureComponent (atomOwner ⟨11743,by decide⟩) 140 (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11743_0_0v (by simp) n11743_0_0t0
private theorem n11743_0_0j1 : SpanFeatureComponent (atomOwner ⟨11743,by decide⟩) 140 (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11743_0_0v (by simp) n11743_0_0t1
private theorem n11743_0_0j2 : SpanFeatureComponent (atomOwner ⟨11743,by decide⟩) 140 (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11743_0_0v (by simp) n11743_0_0t2
private theorem n11743_0_0j3 : SpanFeatureComponent (atomOwner ⟨11743,by decide⟩) 140 (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11743_0_0v (by simp) n11743_0_0t3
private theorem n11743_0_0j5 : SpanFeatureComponent (atomOwner ⟨11743,by decide⟩) 140 (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11743_0_0v (by simp) n11743_0_0t5
private theorem n11743_0_0j6 : SpanFeatureComponent (atomOwner ⟨11743,by decide⟩) 140 (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11743_0_0v (fun _ => activeSpan140) n11743_0_0t6
private theorem n11743_0_0j7 : SpanFeatureComponent (atomOwner ⟨11743,by decide⟩) 140 (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11743_0_0v (by simp) n11743_0_0t7
private theorem n11743_0_0j8 : SpanFeatureComponent (atomOwner ⟨11743,by decide⟩) 140 (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11743_0_0v (by simp) n11743_0_0t8
private theorem n11743_0_0j9 : SpanFeatureComponent (atomOwner ⟨11743,by decide⟩) 140 (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11743_0_0v (by simp) n11743_0_0t9
private theorem n11743_0_0j4 : SpanFeatureComponent (atomOwner ⟨11743,by decide⟩) 140 (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11743_valid endpointValue11744_valid endpointPass11743_4
private theorem n11743_0_0j10 : SpanFeatureComponent (atomOwner ⟨11743,by decide⟩) 140 (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11743_valid endpointValue11744_valid endpointPass11743_10
theorem atomReplay11743 : Numerics.SpanFeatureBounds (atomOwner ⟨11743,by decide⟩) (atomSpan ⟨11743,by decide⟩) (atomLeft ⟨11743,by decide⟩) (atomRight ⟨11743,by decide⟩) := by
  have hs : atomSpan ⟨11743,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11743,by decide⟩ = (⟨6346692799,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11743,by decide⟩ = (⟨3966719057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11743_0_0j0
  · exact n11743_0_0j1
  · exact n11743_0_0j2
  · exact n11743_0_0j3
  · exact n11743_0_0j4
  · exact n11743_0_0j5
  · exact n11743_0_0j6
  · exact n11743_0_0j7
  · exact n11743_0_0j8
  · exact n11743_0_0j9
  · exact n11743_0_0j10

theorem replayPart366 : CoversIndices AtomReplayed 11712 11744 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11712 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11712
  · intro h
    exact atomReplay11713
  · intro h
    exact atomReplay11714
  · intro h
    exact atomReplay11715
  · intro h
    exact atomReplay11716
  · intro h
    exact atomReplay11717
  · intro h
    exact atomReplay11718
  · intro h
    exact atomReplay11719
  · intro h
    exact atomReplay11720
  · intro h
    exact atomReplay11721
  · intro h
    exact atomReplay11722
  · intro h
    exact atomReplay11723
  · intro h
    exact atomReplay11724
  · intro h
    exact atomReplay11725
  · intro h
    exact atomReplay11726
  · intro h
    exact atomReplay11727
  · intro h
    exact atomReplay11728
  · intro h
    exact atomReplay11729
  · intro h
    exact atomReplay11730
  · intro h
    exact atomReplay11731
  · intro h
    exact atomReplay11732
  · intro h
    exact atomReplay11733
  · intro h
    exact atomReplay11734
  · intro h
    exact atomReplay11735
  · intro h
    exact atomReplay11736
  · intro h
    exact atomReplay11737
  · intro h
    exact atomReplay11738
  · intro h
    exact atomReplay11739
  · intro h
    exact atomReplay11740
  · intro h
    exact atomReplay11741
  · intro h
    exact atomReplay11742
  · intro h
    exact atomReplay11743
end Frankl.CertificateFeature
