import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part352
import Frankl.CertificateFeatureReplay.Part350
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11264_0_0j0 : SpanFeatureComponent (atomOwner ⟨11264,by decide⟩) 139 (⟨29181357,41943040,by decide,by decide⟩ : ℚ) (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11264_0_0v (by simp) n11264_0_0t0
private theorem n11264_0_0j1 : SpanFeatureComponent (atomOwner ⟨11264,by decide⟩) 139 (⟨29181357,41943040,by decide,by decide⟩ : ℚ) (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11264_0_0v (by simp) n11264_0_0t1
private theorem n11264_0_0j2 : SpanFeatureComponent (atomOwner ⟨11264,by decide⟩) 139 (⟨29181357,41943040,by decide,by decide⟩ : ℚ) (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11264_0_0v (by simp) n11264_0_0t2
private theorem n11264_0_0j3 : SpanFeatureComponent (atomOwner ⟨11264,by decide⟩) 139 (⟨29181357,41943040,by decide,by decide⟩ : ℚ) (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11264_0_0v (by simp) n11264_0_0t3
private theorem n11264_0_0j5 : SpanFeatureComponent (atomOwner ⟨11264,by decide⟩) 139 (⟨29181357,41943040,by decide,by decide⟩ : ℚ) (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11264_0_0v (by simp) n11264_0_0t5
private theorem n11264_0_0j6 : SpanFeatureComponent (atomOwner ⟨11264,by decide⟩) 139 (⟨29181357,41943040,by decide,by decide⟩ : ℚ) (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11264_0_0v (fun _ => activeSpan139) n11264_0_0t6
private theorem n11264_0_0j7 : SpanFeatureComponent (atomOwner ⟨11264,by decide⟩) 139 (⟨29181357,41943040,by decide,by decide⟩ : ℚ) (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11264_0_0v (by simp) n11264_0_0t7
private theorem n11264_0_0j8 : SpanFeatureComponent (atomOwner ⟨11264,by decide⟩) 139 (⟨29181357,41943040,by decide,by decide⟩ : ℚ) (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11264_0_0v (by simp) n11264_0_0t8
private theorem n11264_0_0j9 : SpanFeatureComponent (atomOwner ⟨11264,by decide⟩) 139 (⟨29181357,41943040,by decide,by decide⟩ : ℚ) (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11264_0_0v (by simp) n11264_0_0t9
private theorem n11264_0_0j4 : SpanFeatureComponent (atomOwner ⟨11264,by decide⟩) 139 (⟨29181357,41943040,by decide,by decide⟩ : ℚ) (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11264_valid endpointValue11265_valid endpointPass11264_4
private theorem n11264_0_0j10 : SpanFeatureComponent (atomOwner ⟨11264,by decide⟩) 139 (⟨29181357,41943040,by decide,by decide⟩ : ℚ) (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11264_valid endpointValue11265_valid endpointPass11264_10
theorem atomReplay11264 : Numerics.SpanFeatureBounds (atomOwner ⟨11264,by decide⟩) (atomSpan ⟨11264,by decide⟩) (atomLeft ⟨11264,by decide⟩) (atomRight ⟨11264,by decide⟩) := by
  have hs : atomSpan ⟨11264,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11264,by decide⟩ = (⟨29181357,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11264,by decide⟩ = (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11264_0_0j0
  · exact n11264_0_0j1
  · exact n11264_0_0j2
  · exact n11264_0_0j3
  · exact n11264_0_0j4
  · exact n11264_0_0j5
  · exact n11264_0_0j6
  · exact n11264_0_0j7
  · exact n11264_0_0j8
  · exact n11264_0_0j9
  · exact n11264_0_0j10
private theorem n11265_0_0j0 : SpanFeatureComponent (atomOwner ⟨11265,by decide⟩) 139 (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) (⟨98489117,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11265_0_0v (by simp) n11265_0_0t0
private theorem n11265_0_0j1 : SpanFeatureComponent (atomOwner ⟨11265,by decide⟩) 139 (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) (⟨98489117,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11265_0_0v (by simp) n11265_0_0t1
private theorem n11265_0_0j2 : SpanFeatureComponent (atomOwner ⟨11265,by decide⟩) 139 (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) (⟨98489117,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11265_0_0v (by simp) n11265_0_0t2
private theorem n11265_0_0j3 : SpanFeatureComponent (atomOwner ⟨11265,by decide⟩) 139 (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) (⟨98489117,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11265_0_0v (by simp) n11265_0_0t3
private theorem n11265_0_0j5 : SpanFeatureComponent (atomOwner ⟨11265,by decide⟩) 139 (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) (⟨98489117,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11265_0_0v (by simp) n11265_0_0t5
private theorem n11265_0_0j6 : SpanFeatureComponent (atomOwner ⟨11265,by decide⟩) 139 (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) (⟨98489117,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11265_0_0v (fun _ => activeSpan139) n11265_0_0t6
private theorem n11265_0_0j7 : SpanFeatureComponent (atomOwner ⟨11265,by decide⟩) 139 (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) (⟨98489117,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11265_0_0v (by simp) n11265_0_0t7
private theorem n11265_0_0j8 : SpanFeatureComponent (atomOwner ⟨11265,by decide⟩) 139 (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) (⟨98489117,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11265_0_0v (by simp) n11265_0_0t8
private theorem n11265_0_0j9 : SpanFeatureComponent (atomOwner ⟨11265,by decide⟩) 139 (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) (⟨98489117,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11265_0_0v (by simp) n11265_0_0t9
private theorem n11265_0_0j4 : SpanFeatureComponent (atomOwner ⟨11265,by decide⟩) 139 (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) (⟨98489117,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11265_valid endpointValue11266_valid endpointPass11265_4
private theorem n11265_0_0j10 : SpanFeatureComponent (atomOwner ⟨11265,by decide⟩) 139 (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) (⟨98489117,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11265_valid endpointValue11266_valid endpointPass11265_10
theorem atomReplay11265 : Numerics.SpanFeatureBounds (atomOwner ⟨11265,by decide⟩) (atomSpan ⟨11265,by decide⟩) (atomLeft ⟨11265,by decide⟩) (atomRight ⟨11265,by decide⟩) := by
  have hs : atomSpan ⟨11265,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11265,by decide⟩ = (⟨31516190909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11265,by decide⟩ = (⟨98489117,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11265_0_0j0
  · exact n11265_0_0j1
  · exact n11265_0_0j2
  · exact n11265_0_0j3
  · exact n11265_0_0j4
  · exact n11265_0_0j5
  · exact n11265_0_0j6
  · exact n11265_0_0j7
  · exact n11265_0_0j8
  · exact n11265_0_0j9
  · exact n11265_0_0j10
private theorem n11266_0_0j0 : SpanFeatureComponent (atomOwner ⟨11266,by decide⟩) 139 (⟨98489117,141557760,by decide,by decide⟩ : ℚ) (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11266_0_0v (by simp) n11266_0_0t0
private theorem n11266_0_0j1 : SpanFeatureComponent (atomOwner ⟨11266,by decide⟩) 139 (⟨98489117,141557760,by decide,by decide⟩ : ℚ) (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11266_0_0v (by simp) n11266_0_0t1
private theorem n11266_0_0j2 : SpanFeatureComponent (atomOwner ⟨11266,by decide⟩) 139 (⟨98489117,141557760,by decide,by decide⟩ : ℚ) (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11266_0_0v (by simp) n11266_0_0t2
private theorem n11266_0_0j3 : SpanFeatureComponent (atomOwner ⟨11266,by decide⟩) 139 (⟨98489117,141557760,by decide,by decide⟩ : ℚ) (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11266_0_0v (by simp) n11266_0_0t3
private theorem n11266_0_0j5 : SpanFeatureComponent (atomOwner ⟨11266,by decide⟩) 139 (⟨98489117,141557760,by decide,by decide⟩ : ℚ) (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11266_0_0v (by simp) n11266_0_0t5
private theorem n11266_0_0j6 : SpanFeatureComponent (atomOwner ⟨11266,by decide⟩) 139 (⟨98489117,141557760,by decide,by decide⟩ : ℚ) (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11266_0_0v (fun _ => activeSpan139) n11266_0_0t6
private theorem n11266_0_0j7 : SpanFeatureComponent (atomOwner ⟨11266,by decide⟩) 139 (⟨98489117,141557760,by decide,by decide⟩ : ℚ) (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11266_0_0v (by simp) n11266_0_0t7
private theorem n11266_0_0j8 : SpanFeatureComponent (atomOwner ⟨11266,by decide⟩) 139 (⟨98489117,141557760,by decide,by decide⟩ : ℚ) (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11266_0_0v (by simp) n11266_0_0t8
private theorem n11266_0_0j9 : SpanFeatureComponent (atomOwner ⟨11266,by decide⟩) 139 (⟨98489117,141557760,by decide,by decide⟩ : ℚ) (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11266_0_0v (by simp) n11266_0_0t9
private theorem n11266_0_0j4 : SpanFeatureComponent (atomOwner ⟨11266,by decide⟩) 139 (⟨98489117,141557760,by decide,by decide⟩ : ℚ) (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11266_valid endpointValue11267_valid endpointPass11266_4
private theorem n11266_0_0j10 : SpanFeatureComponent (atomOwner ⟨11266,by decide⟩) 139 (⟨98489117,141557760,by decide,by decide⟩ : ℚ) (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11266_valid endpointValue11267_valid endpointPass11266_10
theorem atomReplay11266 : Numerics.SpanFeatureBounds (atomOwner ⟨11266,by decide⟩) (atomSpan ⟨11266,by decide⟩) (atomLeft ⟨11266,by decide⟩) (atomRight ⟨11266,by decide⟩) := by
  have hs : atomSpan ⟨11266,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11266,by decide⟩ = (⟨98489117,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11266,by decide⟩ = (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11266_0_0j0
  · exact n11266_0_0j1
  · exact n11266_0_0j2
  · exact n11266_0_0j3
  · exact n11266_0_0j4
  · exact n11266_0_0j5
  · exact n11266_0_0j6
  · exact n11266_0_0j7
  · exact n11266_0_0j8
  · exact n11266_0_0j9
  · exact n11266_0_0j10
private theorem n11267_0_0j0 : SpanFeatureComponent (atomOwner ⟨11267,by decide⟩) 139 (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11267_0_0v (by simp) n11267_0_0t0
private theorem n11267_0_0j1 : SpanFeatureComponent (atomOwner ⟨11267,by decide⟩) 139 (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11267_0_0v (by simp) n11267_0_0t1
private theorem n11267_0_0j2 : SpanFeatureComponent (atomOwner ⟨11267,by decide⟩) 139 (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11267_0_0v (by simp) n11267_0_0t2
private theorem n11267_0_0j3 : SpanFeatureComponent (atomOwner ⟨11267,by decide⟩) 139 (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11267_0_0v (by simp) n11267_0_0t3
private theorem n11267_0_0j5 : SpanFeatureComponent (atomOwner ⟨11267,by decide⟩) 139 (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11267_0_0v (by simp) n11267_0_0t5
private theorem n11267_0_0j6 : SpanFeatureComponent (atomOwner ⟨11267,by decide⟩) 139 (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11267_0_0v (fun _ => activeSpan139) n11267_0_0t6
private theorem n11267_0_0j7 : SpanFeatureComponent (atomOwner ⟨11267,by decide⟩) 139 (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11267_0_0v (by simp) n11267_0_0t7
private theorem n11267_0_0j8 : SpanFeatureComponent (atomOwner ⟨11267,by decide⟩) 139 (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11267_0_0v (by simp) n11267_0_0t8
private theorem n11267_0_0j9 : SpanFeatureComponent (atomOwner ⟨11267,by decide⟩) 139 (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11267_0_0v (by simp) n11267_0_0t9
private theorem n11267_0_0j4 : SpanFeatureComponent (atomOwner ⟨11267,by decide⟩) 139 (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11267_valid endpointValue11268_valid endpointPass11267_4
private theorem n11267_0_0j10 : SpanFeatureComponent (atomOwner ⟨11267,by decide⟩) 139 (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11267_valid endpointValue11268_valid endpointPass11267_10
theorem atomReplay11267 : Numerics.SpanFeatureBounds (atomOwner ⟨11267,by decide⟩) (atomSpan ⟨11267,by decide⟩) (atomLeft ⟨11267,by decide⟩) (atomRight ⟨11267,by decide⟩) := by
  have hs : atomSpan ⟨11267,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11267,by decide⟩ = (⟨1167290561,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11267,by decide⟩ = (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11267_0_0j0
  · exact n11267_0_0j1
  · exact n11267_0_0j2
  · exact n11267_0_0j3
  · exact n11267_0_0j4
  · exact n11267_0_0j5
  · exact n11267_0_0j6
  · exact n11267_0_0j7
  · exact n11267_0_0j8
  · exact n11267_0_0j9
  · exact n11267_0_0j10
private theorem n11268_0_0j0 : SpanFeatureComponent (atomOwner ⟨11268,by decide⟩) 139 (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11268_0_0v (by simp) n11268_0_0t0
private theorem n11268_0_0j1 : SpanFeatureComponent (atomOwner ⟨11268,by decide⟩) 139 (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11268_0_0v (by simp) n11268_0_0t1
private theorem n11268_0_0j2 : SpanFeatureComponent (atomOwner ⟨11268,by decide⟩) 139 (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11268_0_0v (by simp) n11268_0_0t2
private theorem n11268_0_0j3 : SpanFeatureComponent (atomOwner ⟨11268,by decide⟩) 139 (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11268_0_0v (by simp) n11268_0_0t3
private theorem n11268_0_0j5 : SpanFeatureComponent (atomOwner ⟨11268,by decide⟩) 139 (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11268_0_0v (by simp) n11268_0_0t5
private theorem n11268_0_0j6 : SpanFeatureComponent (atomOwner ⟨11268,by decide⟩) 139 (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11268_0_0v (fun _ => activeSpan139) n11268_0_0t6
private theorem n11268_0_0j7 : SpanFeatureComponent (atomOwner ⟨11268,by decide⟩) 139 (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11268_0_0v (by simp) n11268_0_0t7
private theorem n11268_0_0j8 : SpanFeatureComponent (atomOwner ⟨11268,by decide⟩) 139 (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11268_0_0v (by simp) n11268_0_0t8
private theorem n11268_0_0j9 : SpanFeatureComponent (atomOwner ⟨11268,by decide⟩) 139 (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11268_0_0v (by simp) n11268_0_0t9
private theorem n11268_0_0j4 : SpanFeatureComponent (atomOwner ⟨11268,by decide⟩) 139 (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11268_valid endpointValue11269_valid endpointPass11268_4
private theorem n11268_0_0j10 : SpanFeatureComponent (atomOwner ⟨11268,by decide⟩) 139 (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11268_valid endpointValue11269_valid endpointPass11268_10
theorem atomReplay11268 : Numerics.SpanFeatureBounds (atomOwner ⟨11268,by decide⟩) (atomSpan ⟨11268,by decide⟩) (atomLeft ⟨11268,by decide⟩) (atomRight ⟨11268,by decide⟩) := by
  have hs : atomSpan ⟨11268,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11268,by decide⟩ = (⟨3939646753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11268,by decide⟩ = (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11268_0_0j0
  · exact n11268_0_0j1
  · exact n11268_0_0j2
  · exact n11268_0_0j3
  · exact n11268_0_0j4
  · exact n11268_0_0j5
  · exact n11268_0_0j6
  · exact n11268_0_0j7
  · exact n11268_0_0j8
  · exact n11268_0_0j9
  · exact n11268_0_0j10
private theorem n11269_0_0j0 : SpanFeatureComponent (atomOwner ⟨11269,by decide⟩) 139 (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) (⟨4453,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11269_0_0v (by simp) n11269_0_0t0
private theorem n11269_0_0j1 : SpanFeatureComponent (atomOwner ⟨11269,by decide⟩) 139 (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) (⟨4453,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11269_0_0v (by simp) n11269_0_0t1
private theorem n11269_0_0j2 : SpanFeatureComponent (atomOwner ⟨11269,by decide⟩) 139 (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) (⟨4453,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11269_0_0v (by simp) n11269_0_0t2
private theorem n11269_0_0j3 : SpanFeatureComponent (atomOwner ⟨11269,by decide⟩) 139 (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) (⟨4453,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11269_0_0v (by simp) n11269_0_0t3
private theorem n11269_0_0j5 : SpanFeatureComponent (atomOwner ⟨11269,by decide⟩) 139 (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) (⟨4453,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11269_0_0v (by simp) n11269_0_0t5
private theorem n11269_0_0j6 : SpanFeatureComponent (atomOwner ⟨11269,by decide⟩) 139 (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) (⟨4453,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11269_0_0v (fun _ => activeSpan139) n11269_0_0t6
private theorem n11269_0_0j7 : SpanFeatureComponent (atomOwner ⟨11269,by decide⟩) 139 (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) (⟨4453,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11269_0_0v (by simp) n11269_0_0t7
private theorem n11269_0_0j8 : SpanFeatureComponent (atomOwner ⟨11269,by decide⟩) 139 (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) (⟨4453,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11269_0_0v (by simp) n11269_0_0t8
private theorem n11269_0_0j9 : SpanFeatureComponent (atomOwner ⟨11269,by decide⟩) 139 (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) (⟨4453,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11269_0_0v (by simp) n11269_0_0t9
private theorem n11269_0_0j4 : SpanFeatureComponent (atomOwner ⟨11269,by decide⟩) 139 (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) (⟨4453,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11269_valid endpointValue11270_valid endpointPass11269_4
private theorem n11269_0_0j10 : SpanFeatureComponent (atomOwner ⟨11269,by decide⟩) 139 (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) (⟨4453,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11269_valid endpointValue11270_valid endpointPass11269_10
theorem atomReplay11269 : Numerics.SpanFeatureBounds (atomOwner ⟨11269,by decide⟩) (atomSpan ⟨11269,by decide⟩) (atomLeft ⟨11269,by decide⟩) (atomRight ⟨11269,by decide⟩) := by
  have hs : atomSpan ⟨11269,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11269,by decide⟩ = (⟨6303500813,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11269,by decide⟩ = (⟨4453,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11269_0_0j0
  · exact n11269_0_0j1
  · exact n11269_0_0j2
  · exact n11269_0_0j3
  · exact n11269_0_0j4
  · exact n11269_0_0j5
  · exact n11269_0_0j6
  · exact n11269_0_0j7
  · exact n11269_0_0j8
  · exact n11269_0_0j9
  · exact n11269_0_0j10
private theorem n11270_0_0j0 : SpanFeatureComponent (atomOwner ⟨11270,by decide⟩) 139 (⟨4453,6400,by decide,by decide⟩ : ℚ) (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11270_0_0v (by simp) n11270_0_0t0
private theorem n11270_0_0j1 : SpanFeatureComponent (atomOwner ⟨11270,by decide⟩) 139 (⟨4453,6400,by decide,by decide⟩ : ℚ) (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11270_0_0v (by simp) n11270_0_0t1
private theorem n11270_0_0j2 : SpanFeatureComponent (atomOwner ⟨11270,by decide⟩) 139 (⟨4453,6400,by decide,by decide⟩ : ℚ) (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11270_0_0v (by simp) n11270_0_0t2
private theorem n11270_0_0j3 : SpanFeatureComponent (atomOwner ⟨11270,by decide⟩) 139 (⟨4453,6400,by decide,by decide⟩ : ℚ) (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11270_0_0v (by simp) n11270_0_0t3
private theorem n11270_0_0j5 : SpanFeatureComponent (atomOwner ⟨11270,by decide⟩) 139 (⟨4453,6400,by decide,by decide⟩ : ℚ) (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11270_0_0v (by simp) n11270_0_0t5
private theorem n11270_0_0j6 : SpanFeatureComponent (atomOwner ⟨11270,by decide⟩) 139 (⟨4453,6400,by decide,by decide⟩ : ℚ) (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11270_0_0v (fun _ => activeSpan139) n11270_0_0t6
private theorem n11270_0_0j7 : SpanFeatureComponent (atomOwner ⟨11270,by decide⟩) 139 (⟨4453,6400,by decide,by decide⟩ : ℚ) (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11270_0_0v (by simp) n11270_0_0t7
private theorem n11270_0_0j8 : SpanFeatureComponent (atomOwner ⟨11270,by decide⟩) 139 (⟨4453,6400,by decide,by decide⟩ : ℚ) (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11270_0_0v (by simp) n11270_0_0t8
private theorem n11270_0_0j9 : SpanFeatureComponent (atomOwner ⟨11270,by decide⟩) 139 (⟨4453,6400,by decide,by decide⟩ : ℚ) (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11270_0_0v (by simp) n11270_0_0t9
private theorem n11270_0_0j4 : SpanFeatureComponent (atomOwner ⟨11270,by decide⟩) 139 (⟨4453,6400,by decide,by decide⟩ : ℚ) (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11270_valid endpointValue11271_valid endpointPass11270_4
private theorem n11270_0_0j10 : SpanFeatureComponent (atomOwner ⟨11270,by decide⟩) 139 (⟨4453,6400,by decide,by decide⟩ : ℚ) (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11270_valid endpointValue11271_valid endpointPass11270_10
theorem atomReplay11270 : Numerics.SpanFeatureBounds (atomOwner ⟨11270,by decide⟩) (atomSpan ⟨11270,by decide⟩) (atomLeft ⟨11270,by decide⟩) (atomRight ⟨11270,by decide⟩) := by
  have hs : atomSpan ⟨11270,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11270,by decide⟩ = (⟨4453,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11270,by decide⟩ = (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11270_0_0j0
  · exact n11270_0_0j1
  · exact n11270_0_0j2
  · exact n11270_0_0j3
  · exact n11270_0_0j4
  · exact n11270_0_0j5
  · exact n11270_0_0j6
  · exact n11270_0_0j7
  · exact n11270_0_0j8
  · exact n11270_0_0j9
  · exact n11270_0_0j10
private theorem n11271_0_0j0 : SpanFeatureComponent (atomOwner ⟨11271,by decide⟩) 139 (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11271_0_0v (by simp) n11271_0_0t0
private theorem n11271_0_0j1 : SpanFeatureComponent (atomOwner ⟨11271,by decide⟩) 139 (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11271_0_0v (by simp) n11271_0_0t1
private theorem n11271_0_0j2 : SpanFeatureComponent (atomOwner ⟨11271,by decide⟩) 139 (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11271_0_0v (by simp) n11271_0_0t2
private theorem n11271_0_0j3 : SpanFeatureComponent (atomOwner ⟨11271,by decide⟩) 139 (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11271_0_0v (by simp) n11271_0_0t3
private theorem n11271_0_0j5 : SpanFeatureComponent (atomOwner ⟨11271,by decide⟩) 139 (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11271_0_0v (by simp) n11271_0_0t5
private theorem n11271_0_0j6 : SpanFeatureComponent (atomOwner ⟨11271,by decide⟩) 139 (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11271_0_0v (fun _ => activeSpan139) n11271_0_0t6
private theorem n11271_0_0j7 : SpanFeatureComponent (atomOwner ⟨11271,by decide⟩) 139 (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11271_0_0v (by simp) n11271_0_0t7
private theorem n11271_0_0j8 : SpanFeatureComponent (atomOwner ⟨11271,by decide⟩) 139 (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11271_0_0v (by simp) n11271_0_0t8
private theorem n11271_0_0j9 : SpanFeatureComponent (atomOwner ⟨11271,by decide⟩) 139 (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11271_0_0v (by simp) n11271_0_0t9
private theorem n11271_0_0j4 : SpanFeatureComponent (atomOwner ⟨11271,by decide⟩) 139 (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11271_valid endpointValue11272_valid endpointPass11271_4
private theorem n11271_0_0j10 : SpanFeatureComponent (atomOwner ⟨11271,by decide⟩) 139 (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11271_valid endpointValue11272_valid endpointPass11271_10
theorem atomReplay11271 : Numerics.SpanFeatureBounds (atomOwner ⟨11271,by decide⟩) (atomSpan ⟨11271,by decide⟩) (atomLeft ⟨11271,by decide⟩) (atomRight ⟨11271,by decide⟩) := by
  have hs : atomSpan ⟨11271,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11271,by decide⟩ = (⟨6303633523,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11271,by decide⟩ = (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11271_0_0j0
  · exact n11271_0_0j1
  · exact n11271_0_0j2
  · exact n11271_0_0j3
  · exact n11271_0_0j4
  · exact n11271_0_0j5
  · exact n11271_0_0j6
  · exact n11271_0_0j7
  · exact n11271_0_0j8
  · exact n11271_0_0j9
  · exact n11271_0_0j10
private theorem n11272_0_0j0 : SpanFeatureComponent (atomOwner ⟨11272,by decide⟩) 139 (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11272_0_0v (by simp) n11272_0_0t0
private theorem n11272_0_0j1 : SpanFeatureComponent (atomOwner ⟨11272,by decide⟩) 139 (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11272_0_0v (by simp) n11272_0_0t1
private theorem n11272_0_0j2 : SpanFeatureComponent (atomOwner ⟨11272,by decide⟩) 139 (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11272_0_0v (by simp) n11272_0_0t2
private theorem n11272_0_0j3 : SpanFeatureComponent (atomOwner ⟨11272,by decide⟩) 139 (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11272_0_0v (by simp) n11272_0_0t3
private theorem n11272_0_0j5 : SpanFeatureComponent (atomOwner ⟨11272,by decide⟩) 139 (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11272_0_0v (by simp) n11272_0_0t5
private theorem n11272_0_0j6 : SpanFeatureComponent (atomOwner ⟨11272,by decide⟩) 139 (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11272_0_0v (fun _ => activeSpan139) n11272_0_0t6
private theorem n11272_0_0j7 : SpanFeatureComponent (atomOwner ⟨11272,by decide⟩) 139 (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11272_0_0v (by simp) n11272_0_0t7
private theorem n11272_0_0j8 : SpanFeatureComponent (atomOwner ⟨11272,by decide⟩) 139 (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11272_0_0v (by simp) n11272_0_0t8
private theorem n11272_0_0j9 : SpanFeatureComponent (atomOwner ⟨11272,by decide⟩) 139 (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11272_0_0v (by simp) n11272_0_0t9
private theorem n11272_0_0j4 : SpanFeatureComponent (atomOwner ⟨11272,by decide⟩) 139 (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11272_valid endpointValue11273_valid endpointPass11272_4
private theorem n11272_0_0j10 : SpanFeatureComponent (atomOwner ⟨11272,by decide⟩) 139 (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11272_valid endpointValue11273_valid endpointPass11272_10
theorem atomReplay11272 : Numerics.SpanFeatureBounds (atomOwner ⟨11272,by decide⟩) (atomSpan ⟨11272,by decide⟩) (atomLeft ⟨11272,by decide⟩) (atomRight ⟨11272,by decide⟩) := by
  have hs : atomSpan ⟨11272,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11272,by decide⟩ = (⟨3939812639,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11272,by decide⟩ = (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11272_0_0j0
  · exact n11272_0_0j1
  · exact n11272_0_0j2
  · exact n11272_0_0j3
  · exact n11272_0_0j4
  · exact n11272_0_0j5
  · exact n11272_0_0j6
  · exact n11272_0_0j7
  · exact n11272_0_0j8
  · exact n11272_0_0j9
  · exact n11272_0_0j10
private theorem n11273_0_0j0 : SpanFeatureComponent (atomOwner ⟨11273,by decide⟩) 139 (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) (⟨98497411,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11273_0_0v (by simp) n11273_0_0t0
private theorem n11273_0_0j1 : SpanFeatureComponent (atomOwner ⟨11273,by decide⟩) 139 (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) (⟨98497411,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11273_0_0v (by simp) n11273_0_0t1
private theorem n11273_0_0j2 : SpanFeatureComponent (atomOwner ⟨11273,by decide⟩) 139 (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) (⟨98497411,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11273_0_0v (by simp) n11273_0_0t2
private theorem n11273_0_0j3 : SpanFeatureComponent (atomOwner ⟨11273,by decide⟩) 139 (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) (⟨98497411,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11273_0_0v (by simp) n11273_0_0t3
private theorem n11273_0_0j5 : SpanFeatureComponent (atomOwner ⟨11273,by decide⟩) 139 (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) (⟨98497411,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11273_0_0v (by simp) n11273_0_0t5
private theorem n11273_0_0j6 : SpanFeatureComponent (atomOwner ⟨11273,by decide⟩) 139 (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) (⟨98497411,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11273_0_0v (fun _ => activeSpan139) n11273_0_0t6
private theorem n11273_0_0j7 : SpanFeatureComponent (atomOwner ⟨11273,by decide⟩) 139 (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) (⟨98497411,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11273_0_0v (by simp) n11273_0_0t7
private theorem n11273_0_0j8 : SpanFeatureComponent (atomOwner ⟨11273,by decide⟩) 139 (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) (⟨98497411,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11273_0_0v (by simp) n11273_0_0t8
private theorem n11273_0_0j9 : SpanFeatureComponent (atomOwner ⟨11273,by decide⟩) 139 (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) (⟨98497411,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11273_0_0v (by simp) n11273_0_0t9
private theorem n11273_0_0j4 : SpanFeatureComponent (atomOwner ⟨11273,by decide⟩) 139 (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) (⟨98497411,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11273_valid endpointValue11274_valid endpointPass11273_4
private theorem n11273_0_0j10 : SpanFeatureComponent (atomOwner ⟨11273,by decide⟩) 139 (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) (⟨98497411,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11273_valid endpointValue11274_valid endpointPass11273_10
theorem atomReplay11273 : Numerics.SpanFeatureBounds (atomOwner ⟨11273,by decide⟩) (atomSpan ⟨11273,by decide⟩) (atomLeft ⟨11273,by decide⟩) (atomRight ⟨11273,by decide⟩) := by
  have hs : atomSpan ⟨11273,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11273,by decide⟩ = (⟨1167364287,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11273,by decide⟩ = (⟨98497411,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11273_0_0j0
  · exact n11273_0_0j1
  · exact n11273_0_0j2
  · exact n11273_0_0j3
  · exact n11273_0_0j4
  · exact n11273_0_0j5
  · exact n11273_0_0j6
  · exact n11273_0_0j7
  · exact n11273_0_0j8
  · exact n11273_0_0j9
  · exact n11273_0_0j10
private theorem n11274_0_0j0 : SpanFeatureComponent (atomOwner ⟨11274,by decide⟩) 139 (⟨98497411,141557760,by decide,by decide⟩ : ℚ) (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11274_0_0v (by simp) n11274_0_0t0
private theorem n11274_0_0j1 : SpanFeatureComponent (atomOwner ⟨11274,by decide⟩) 139 (⟨98497411,141557760,by decide,by decide⟩ : ℚ) (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11274_0_0v (by simp) n11274_0_0t1
private theorem n11274_0_0j2 : SpanFeatureComponent (atomOwner ⟨11274,by decide⟩) 139 (⟨98497411,141557760,by decide,by decide⟩ : ℚ) (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11274_0_0v (by simp) n11274_0_0t2
private theorem n11274_0_0j3 : SpanFeatureComponent (atomOwner ⟨11274,by decide⟩) 139 (⟨98497411,141557760,by decide,by decide⟩ : ℚ) (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11274_0_0v (by simp) n11274_0_0t3
private theorem n11274_0_0j5 : SpanFeatureComponent (atomOwner ⟨11274,by decide⟩) 139 (⟨98497411,141557760,by decide,by decide⟩ : ℚ) (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11274_0_0v (by simp) n11274_0_0t5
private theorem n11274_0_0j6 : SpanFeatureComponent (atomOwner ⟨11274,by decide⟩) 139 (⟨98497411,141557760,by decide,by decide⟩ : ℚ) (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11274_0_0v (fun _ => activeSpan139) n11274_0_0t6
private theorem n11274_0_0j7 : SpanFeatureComponent (atomOwner ⟨11274,by decide⟩) 139 (⟨98497411,141557760,by decide,by decide⟩ : ℚ) (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11274_0_0v (by simp) n11274_0_0t7
private theorem n11274_0_0j8 : SpanFeatureComponent (atomOwner ⟨11274,by decide⟩) 139 (⟨98497411,141557760,by decide,by decide⟩ : ℚ) (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11274_0_0v (by simp) n11274_0_0t8
private theorem n11274_0_0j9 : SpanFeatureComponent (atomOwner ⟨11274,by decide⟩) 139 (⟨98497411,141557760,by decide,by decide⟩ : ℚ) (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11274_0_0v (by simp) n11274_0_0t9
private theorem n11274_0_0j4 : SpanFeatureComponent (atomOwner ⟨11274,by decide⟩) 139 (⟨98497411,141557760,by decide,by decide⟩ : ℚ) (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11274_valid endpointValue11275_valid endpointPass11274_4
private theorem n11274_0_0j10 : SpanFeatureComponent (atomOwner ⟨11274,by decide⟩) 139 (⟨98497411,141557760,by decide,by decide⟩ : ℚ) (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11274_valid endpointValue11275_valid endpointPass11274_10
theorem atomReplay11274 : Numerics.SpanFeatureBounds (atomOwner ⟨11274,by decide⟩) (atomSpan ⟨11274,by decide⟩) (atomLeft ⟨11274,by decide⟩) (atomRight ⟨11274,by decide⟩) := by
  have hs : atomSpan ⟨11274,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11274,by decide⟩ = (⟨98497411,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11274,by decide⟩ = (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11274_0_0j0
  · exact n11274_0_0j1
  · exact n11274_0_0j2
  · exact n11274_0_0j3
  · exact n11274_0_0j4
  · exact n11274_0_0j5
  · exact n11274_0_0j6
  · exact n11274_0_0j7
  · exact n11274_0_0j8
  · exact n11274_0_0j9
  · exact n11274_0_0j10
private theorem n11275_0_0j0 : SpanFeatureComponent (atomOwner ⟨11275,by decide⟩) 139 (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) (⟨29185043,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11275_0_0v (by simp) n11275_0_0t0
private theorem n11275_0_0j1 : SpanFeatureComponent (atomOwner ⟨11275,by decide⟩) 139 (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) (⟨29185043,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11275_0_0v (by simp) n11275_0_0t1
private theorem n11275_0_0j2 : SpanFeatureComponent (atomOwner ⟨11275,by decide⟩) 139 (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) (⟨29185043,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11275_0_0v (by simp) n11275_0_0t2
private theorem n11275_0_0j3 : SpanFeatureComponent (atomOwner ⟨11275,by decide⟩) 139 (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) (⟨29185043,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11275_0_0v (by simp) n11275_0_0t3
private theorem n11275_0_0j5 : SpanFeatureComponent (atomOwner ⟨11275,by decide⟩) 139 (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) (⟨29185043,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11275_0_0v (by simp) n11275_0_0t5
private theorem n11275_0_0j6 : SpanFeatureComponent (atomOwner ⟨11275,by decide⟩) 139 (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) (⟨29185043,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11275_0_0v (fun _ => activeSpan139) n11275_0_0t6
private theorem n11275_0_0j7 : SpanFeatureComponent (atomOwner ⟨11275,by decide⟩) 139 (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) (⟨29185043,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11275_0_0v (by simp) n11275_0_0t7
private theorem n11275_0_0j8 : SpanFeatureComponent (atomOwner ⟨11275,by decide⟩) 139 (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) (⟨29185043,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11275_0_0v (by simp) n11275_0_0t8
private theorem n11275_0_0j9 : SpanFeatureComponent (atomOwner ⟨11275,by decide⟩) 139 (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) (⟨29185043,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11275_0_0v (by simp) n11275_0_0t9
private theorem n11275_0_0j4 : SpanFeatureComponent (atomOwner ⟨11275,by decide⟩) 139 (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) (⟨29185043,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11275_valid endpointValue11276_valid endpointPass11275_4
private theorem n11275_0_0j10 : SpanFeatureComponent (atomOwner ⟨11275,by decide⟩) 139 (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) (⟨29185043,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11275_valid endpointValue11276_valid endpointPass11275_10
theorem atomReplay11275 : Numerics.SpanFeatureBounds (atomOwner ⟨11275,by decide⟩) (atomSpan ⟨11275,by decide⟩) (atomLeft ⟨11275,by decide⟩) (atomRight ⟨11275,by decide⟩) := by
  have hs : atomSpan ⟨11275,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11275,by decide⟩ = (⟨31519508419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11275,by decide⟩ = (⟨29185043,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11275_0_0j0
  · exact n11275_0_0j1
  · exact n11275_0_0j2
  · exact n11275_0_0j3
  · exact n11275_0_0j4
  · exact n11275_0_0j5
  · exact n11275_0_0j6
  · exact n11275_0_0j7
  · exact n11275_0_0j8
  · exact n11275_0_0j9
  · exact n11275_0_0j10
private theorem n11276_0_0j0 : SpanFeatureComponent (atomOwner ⟨11276,by decide⟩) 139 (⟨29185043,41943040,by decide,by decide⟩ : ℚ) (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11276_0_0v (by simp) n11276_0_0t0
private theorem n11276_0_0j1 : SpanFeatureComponent (atomOwner ⟨11276,by decide⟩) 139 (⟨29185043,41943040,by decide,by decide⟩ : ℚ) (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11276_0_0v (by simp) n11276_0_0t1
private theorem n11276_0_0j2 : SpanFeatureComponent (atomOwner ⟨11276,by decide⟩) 139 (⟨29185043,41943040,by decide,by decide⟩ : ℚ) (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11276_0_0v (by simp) n11276_0_0t2
private theorem n11276_0_0j3 : SpanFeatureComponent (atomOwner ⟨11276,by decide⟩) 139 (⟨29185043,41943040,by decide,by decide⟩ : ℚ) (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11276_0_0v (by simp) n11276_0_0t3
private theorem n11276_0_0j5 : SpanFeatureComponent (atomOwner ⟨11276,by decide⟩) 139 (⟨29185043,41943040,by decide,by decide⟩ : ℚ) (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11276_0_0v (by simp) n11276_0_0t5
private theorem n11276_0_0j6 : SpanFeatureComponent (atomOwner ⟨11276,by decide⟩) 139 (⟨29185043,41943040,by decide,by decide⟩ : ℚ) (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11276_0_0v (fun _ => activeSpan139) n11276_0_0t6
private theorem n11276_0_0j7 : SpanFeatureComponent (atomOwner ⟨11276,by decide⟩) 139 (⟨29185043,41943040,by decide,by decide⟩ : ℚ) (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11276_0_0v (by simp) n11276_0_0t7
private theorem n11276_0_0j8 : SpanFeatureComponent (atomOwner ⟨11276,by decide⟩) 139 (⟨29185043,41943040,by decide,by decide⟩ : ℚ) (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11276_0_0v (by simp) n11276_0_0t8
private theorem n11276_0_0j9 : SpanFeatureComponent (atomOwner ⟨11276,by decide⟩) 139 (⟨29185043,41943040,by decide,by decide⟩ : ℚ) (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11276_0_0v (by simp) n11276_0_0t9
private theorem n11276_0_0j4 : SpanFeatureComponent (atomOwner ⟨11276,by decide⟩) 139 (⟨29185043,41943040,by decide,by decide⟩ : ℚ) (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11276_valid endpointValue11277_valid endpointPass11276_4
private theorem n11276_0_0j10 : SpanFeatureComponent (atomOwner ⟨11276,by decide⟩) 139 (⟨29185043,41943040,by decide,by decide⟩ : ℚ) (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11276_valid endpointValue11277_valid endpointPass11276_10
theorem atomReplay11276 : Numerics.SpanFeatureBounds (atomOwner ⟨11276,by decide⟩) (atomSpan ⟨11276,by decide⟩) (atomLeft ⟨11276,by decide⟩) (atomRight ⟨11276,by decide⟩) := by
  have hs : atomSpan ⟨11276,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11276,by decide⟩ = (⟨29185043,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11276,by decide⟩ = (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11276_0_0j0
  · exact n11276_0_0j1
  · exact n11276_0_0j2
  · exact n11276_0_0j3
  · exact n11276_0_0j4
  · exact n11276_0_0j5
  · exact n11276_0_0j6
  · exact n11276_0_0j7
  · exact n11276_0_0j8
  · exact n11276_0_0j9
  · exact n11276_0_0j10
private theorem n11277_0_0j0 : SpanFeatureComponent (atomOwner ⟨11277,by decide⟩) 139 (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) (⟨61563527,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11277_0_0v (by simp) n11277_0_0t0
private theorem n11277_0_0j1 : SpanFeatureComponent (atomOwner ⟨11277,by decide⟩) 139 (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) (⟨61563527,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11277_0_0v (by simp) n11277_0_0t1
private theorem n11277_0_0j2 : SpanFeatureComponent (atomOwner ⟨11277,by decide⟩) 139 (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) (⟨61563527,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11277_0_0v (by simp) n11277_0_0t2
private theorem n11277_0_0j3 : SpanFeatureComponent (atomOwner ⟨11277,by decide⟩) 139 (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) (⟨61563527,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11277_0_0v (by simp) n11277_0_0t3
private theorem n11277_0_0j5 : SpanFeatureComponent (atomOwner ⟨11277,by decide⟩) 139 (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) (⟨61563527,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11277_0_0v (by simp) n11277_0_0t5
private theorem n11277_0_0j6 : SpanFeatureComponent (atomOwner ⟨11277,by decide⟩) 139 (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) (⟨61563527,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11277_0_0v (fun _ => activeSpan139) n11277_0_0t6
private theorem n11277_0_0j7 : SpanFeatureComponent (atomOwner ⟨11277,by decide⟩) 139 (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) (⟨61563527,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11277_0_0v (by simp) n11277_0_0t7
private theorem n11277_0_0j8 : SpanFeatureComponent (atomOwner ⟨11277,by decide⟩) 139 (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) (⟨61563527,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11277_0_0v (by simp) n11277_0_0t8
private theorem n11277_0_0j9 : SpanFeatureComponent (atomOwner ⟨11277,by decide⟩) 139 (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) (⟨61563527,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11277_0_0v (by simp) n11277_0_0t9
private theorem n11277_0_0j4 : SpanFeatureComponent (atomOwner ⟨11277,by decide⟩) 139 (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) (⟨61563527,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11277_valid endpointValue11278_valid endpointPass11277_4
private theorem n11277_0_0j10 : SpanFeatureComponent (atomOwner ⟨11277,by decide⟩) 139 (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) (⟨61563527,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11277_valid endpointValue11278_valid endpointPass11277_10
theorem atomReplay11277 : Numerics.SpanFeatureBounds (atomOwner ⟨11277,by decide⟩) (atomSpan ⟨11277,by decide⟩) (atomLeft ⟨11277,by decide⟩) (atomRight ⟨11277,by decide⟩) := by
  have hs : atomSpan ⟨11277,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11277,by decide⟩ = (⟨31520185577,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11277,by decide⟩ = (⟨61563527,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11277_0_0j0
  · exact n11277_0_0j1
  · exact n11277_0_0j2
  · exact n11277_0_0j3
  · exact n11277_0_0j4
  · exact n11277_0_0j5
  · exact n11277_0_0j6
  · exact n11277_0_0j7
  · exact n11277_0_0j8
  · exact n11277_0_0j9
  · exact n11277_0_0j10
private theorem n11278_0_0j0 : SpanFeatureComponent (atomOwner ⟨11278,by decide⟩) 139 (⟨61563527,88473600,by decide,by decide⟩ : ℚ) (⟨46697581,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11278_0_0v (by simp) n11278_0_0t0
private theorem n11278_0_0j1 : SpanFeatureComponent (atomOwner ⟨11278,by decide⟩) 139 (⟨61563527,88473600,by decide,by decide⟩ : ℚ) (⟨46697581,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11278_0_0v (by simp) n11278_0_0t1
private theorem n11278_0_0j2 : SpanFeatureComponent (atomOwner ⟨11278,by decide⟩) 139 (⟨61563527,88473600,by decide,by decide⟩ : ℚ) (⟨46697581,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11278_0_0v (by simp) n11278_0_0t2
private theorem n11278_0_0j3 : SpanFeatureComponent (atomOwner ⟨11278,by decide⟩) 139 (⟨61563527,88473600,by decide,by decide⟩ : ℚ) (⟨46697581,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11278_0_0v (by simp) n11278_0_0t3
private theorem n11278_0_0j5 : SpanFeatureComponent (atomOwner ⟨11278,by decide⟩) 139 (⟨61563527,88473600,by decide,by decide⟩ : ℚ) (⟨46697581,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11278_0_0v (by simp) n11278_0_0t5
private theorem n11278_0_0j6 : SpanFeatureComponent (atomOwner ⟨11278,by decide⟩) 139 (⟨61563527,88473600,by decide,by decide⟩ : ℚ) (⟨46697581,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11278_0_0v (fun _ => activeSpan139) n11278_0_0t6
private theorem n11278_0_0j7 : SpanFeatureComponent (atomOwner ⟨11278,by decide⟩) 139 (⟨61563527,88473600,by decide,by decide⟩ : ℚ) (⟨46697581,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11278_0_0v (by simp) n11278_0_0t7
private theorem n11278_0_0j8 : SpanFeatureComponent (atomOwner ⟨11278,by decide⟩) 139 (⟨61563527,88473600,by decide,by decide⟩ : ℚ) (⟨46697581,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11278_0_0v (by simp) n11278_0_0t8
private theorem n11278_0_0j9 : SpanFeatureComponent (atomOwner ⟨11278,by decide⟩) 139 (⟨61563527,88473600,by decide,by decide⟩ : ℚ) (⟨46697581,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11278_0_0v (by simp) n11278_0_0t9
private theorem n11278_0_0j4 : SpanFeatureComponent (atomOwner ⟨11278,by decide⟩) 139 (⟨61563527,88473600,by decide,by decide⟩ : ℚ) (⟨46697581,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11278_valid endpointValue11279_valid endpointPass11278_4
private theorem n11278_0_0j10 : SpanFeatureComponent (atomOwner ⟨11278,by decide⟩) 139 (⟨61563527,88473600,by decide,by decide⟩ : ℚ) (⟨46697581,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11278_valid endpointValue11279_valid endpointPass11278_10
theorem atomReplay11278 : Numerics.SpanFeatureBounds (atomOwner ⟨11278,by decide⟩) (atomSpan ⟨11278,by decide⟩) (atomLeft ⟨11278,by decide⟩) (atomRight ⟨11278,by decide⟩) := by
  have hs : atomSpan ⟨11278,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11278,by decide⟩ = (⟨61563527,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11278,by decide⟩ = (⟨46697581,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11278_0_0j0
  · exact n11278_0_0j1
  · exact n11278_0_0j2
  · exact n11278_0_0j3
  · exact n11278_0_0j4
  · exact n11278_0_0j5
  · exact n11278_0_0j6
  · exact n11278_0_0j7
  · exact n11278_0_0j8
  · exact n11278_0_0j9
  · exact n11278_0_0j10
private theorem n11279_0_0j0 : SpanFeatureComponent (atomOwner ⟨11279,by decide⟩) 139 (⟨46697581,67108864,by decide,by decide⟩ : ℚ) (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11279_0_0v (by simp) n11279_0_0t0
private theorem n11279_0_0j1 : SpanFeatureComponent (atomOwner ⟨11279,by decide⟩) 139 (⟨46697581,67108864,by decide,by decide⟩ : ℚ) (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11279_0_0v (by simp) n11279_0_0t1
private theorem n11279_0_0j2 : SpanFeatureComponent (atomOwner ⟨11279,by decide⟩) 139 (⟨46697581,67108864,by decide,by decide⟩ : ℚ) (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11279_0_0v (by simp) n11279_0_0t2
private theorem n11279_0_0j3 : SpanFeatureComponent (atomOwner ⟨11279,by decide⟩) 139 (⟨46697581,67108864,by decide,by decide⟩ : ℚ) (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11279_0_0v (by simp) n11279_0_0t3
private theorem n11279_0_0j5 : SpanFeatureComponent (atomOwner ⟨11279,by decide⟩) 139 (⟨46697581,67108864,by decide,by decide⟩ : ℚ) (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11279_0_0v (by simp) n11279_0_0t5
private theorem n11279_0_0j6 : SpanFeatureComponent (atomOwner ⟨11279,by decide⟩) 139 (⟨46697581,67108864,by decide,by decide⟩ : ℚ) (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11279_0_0v (fun _ => activeSpan139) n11279_0_0t6
private theorem n11279_0_0j7 : SpanFeatureComponent (atomOwner ⟨11279,by decide⟩) 139 (⟨46697581,67108864,by decide,by decide⟩ : ℚ) (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11279_0_0v (by simp) n11279_0_0t7
private theorem n11279_0_0j8 : SpanFeatureComponent (atomOwner ⟨11279,by decide⟩) 139 (⟨46697581,67108864,by decide,by decide⟩ : ℚ) (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11279_0_0v (by simp) n11279_0_0t8
private theorem n11279_0_0j9 : SpanFeatureComponent (atomOwner ⟨11279,by decide⟩) 139 (⟨46697581,67108864,by decide,by decide⟩ : ℚ) (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11279_0_0v (by simp) n11279_0_0t9
private theorem n11279_0_0j4 : SpanFeatureComponent (atomOwner ⟨11279,by decide⟩) 139 (⟨46697581,67108864,by decide,by decide⟩ : ℚ) (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11279_valid endpointValue11280_valid endpointPass11279_4
private theorem n11279_0_0j10 : SpanFeatureComponent (atomOwner ⟨11279,by decide⟩) 139 (⟨46697581,67108864,by decide,by decide⟩ : ℚ) (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11279_valid endpointValue11280_valid endpointPass11279_10
theorem atomReplay11279 : Numerics.SpanFeatureBounds (atomOwner ⟨11279,by decide⟩) (atomSpan ⟨11279,by decide⟩) (atomLeft ⟨11279,by decide⟩) (atomRight ⟨11279,by decide⟩) := by
  have hs : atomSpan ⟨11279,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11279,by decide⟩ = (⟨46697581,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11279,by decide⟩ = (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11279_0_0j0
  · exact n11279_0_0j1
  · exact n11279_0_0j2
  · exact n11279_0_0j3
  · exact n11279_0_0j4
  · exact n11279_0_0j5
  · exact n11279_0_0j6
  · exact n11279_0_0j7
  · exact n11279_0_0j8
  · exact n11279_0_0j9
  · exact n11279_0_0j10
private theorem n11280_0_0j0 : SpanFeatureComponent (atomOwner ⟨11280,by decide⟩) 139 (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11280_0_0v (by simp) n11280_0_0t0
private theorem n11280_0_0j1 : SpanFeatureComponent (atomOwner ⟨11280,by decide⟩) 139 (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11280_0_0v (by simp) n11280_0_0t1
private theorem n11280_0_0j2 : SpanFeatureComponent (atomOwner ⟨11280,by decide⟩) 139 (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11280_0_0v (by simp) n11280_0_0t2
private theorem n11280_0_0j3 : SpanFeatureComponent (atomOwner ⟨11280,by decide⟩) 139 (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11280_0_0v (by simp) n11280_0_0t3
private theorem n11280_0_0j5 : SpanFeatureComponent (atomOwner ⟨11280,by decide⟩) 139 (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11280_0_0v (by simp) n11280_0_0t5
private theorem n11280_0_0j6 : SpanFeatureComponent (atomOwner ⟨11280,by decide⟩) 139 (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11280_0_0v (fun _ => activeSpan139) n11280_0_0t6
private theorem n11280_0_0j7 : SpanFeatureComponent (atomOwner ⟨11280,by decide⟩) 139 (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11280_0_0v (by simp) n11280_0_0t7
private theorem n11280_0_0j8 : SpanFeatureComponent (atomOwner ⟨11280,by decide⟩) 139 (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11280_0_0v (by simp) n11280_0_0t8
private theorem n11280_0_0j9 : SpanFeatureComponent (atomOwner ⟨11280,by decide⟩) 139 (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11280_0_0v (by simp) n11280_0_0t9
private theorem n11280_0_0j4 : SpanFeatureComponent (atomOwner ⟨11280,by decide⟩) 139 (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11280_valid endpointValue11281_valid endpointPass11280_4
private theorem n11280_0_0j10 : SpanFeatureComponent (atomOwner ⟨11280,by decide⟩) 139 (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11280_valid endpointValue11281_valid endpointPass11280_10
theorem atomReplay11280 : Numerics.SpanFeatureBounds (atomOwner ⟨11280,by decide⟩) (atomSpan ⟨11280,by decide⟩) (atomLeft ⟨11280,by decide⟩) (atomRight ⟨11280,by decide⟩) := by
  have hs : atomSpan ⟨11280,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11280,by decide⟩ = (⟨3940151203,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11280,by decide⟩ = (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11280_0_0j0
  · exact n11280_0_0j1
  · exact n11280_0_0j2
  · exact n11280_0_0j3
  · exact n11280_0_0j4
  · exact n11280_0_0j5
  · exact n11280_0_0j6
  · exact n11280_0_0j7
  · exact n11280_0_0j8
  · exact n11280_0_0j9
  · exact n11280_0_0j10
private theorem n11281_0_0j0 : SpanFeatureComponent (atomOwner ⟨11281,by decide⟩) 139 (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) (⟨18241839,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11281_0_0v (by simp) n11281_0_0t0
private theorem n11281_0_0j1 : SpanFeatureComponent (atomOwner ⟨11281,by decide⟩) 139 (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) (⟨18241839,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11281_0_0v (by simp) n11281_0_0t1
private theorem n11281_0_0j2 : SpanFeatureComponent (atomOwner ⟨11281,by decide⟩) 139 (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) (⟨18241839,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11281_0_0v (by simp) n11281_0_0t2
private theorem n11281_0_0j3 : SpanFeatureComponent (atomOwner ⟨11281,by decide⟩) 139 (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) (⟨18241839,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11281_0_0v (by simp) n11281_0_0t3
private theorem n11281_0_0j5 : SpanFeatureComponent (atomOwner ⟨11281,by decide⟩) 139 (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) (⟨18241839,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11281_0_0v (by simp) n11281_0_0t5
private theorem n11281_0_0j6 : SpanFeatureComponent (atomOwner ⟨11281,by decide⟩) 139 (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) (⟨18241839,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11281_0_0v (fun _ => activeSpan139) n11281_0_0t6
private theorem n11281_0_0j7 : SpanFeatureComponent (atomOwner ⟨11281,by decide⟩) 139 (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) (⟨18241839,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11281_0_0v (by simp) n11281_0_0t7
private theorem n11281_0_0j8 : SpanFeatureComponent (atomOwner ⟨11281,by decide⟩) 139 (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) (⟨18241839,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11281_0_0v (by simp) n11281_0_0t8
private theorem n11281_0_0j9 : SpanFeatureComponent (atomOwner ⟨11281,by decide⟩) 139 (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) (⟨18241839,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11281_0_0v (by simp) n11281_0_0t9
private theorem n11281_0_0j4 : SpanFeatureComponent (atomOwner ⟨11281,by decide⟩) 139 (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) (⟨18241839,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11281_valid endpointValue11282_valid endpointPass11281_4
private theorem n11281_0_0j10 : SpanFeatureComponent (atomOwner ⟨11281,by decide⟩) 139 (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) (⟨18241839,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11281_valid endpointValue11282_valid endpointPass11281_10
theorem atomReplay11281 : Numerics.SpanFeatureBounds (atomOwner ⟨11281,by decide⟩) (atomSpan ⟨11281,by decide⟩) (atomLeft ⟨11281,by decide⟩) (atomRight ⟨11281,by decide⟩) := by
  have hs : atomSpan ⟨11281,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11281,by decide⟩ = (⟨6304310633,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11281,by decide⟩ = (⟨18241839,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11281_0_0j0
  · exact n11281_0_0j1
  · exact n11281_0_0j2
  · exact n11281_0_0j3
  · exact n11281_0_0j4
  · exact n11281_0_0j5
  · exact n11281_0_0j6
  · exact n11281_0_0j7
  · exact n11281_0_0j8
  · exact n11281_0_0j9
  · exact n11281_0_0j10
private theorem n11282_0_0j0 : SpanFeatureComponent (atomOwner ⟨11282,by decide⟩) 139 (⟨18241839,26214400,by decide,by decide⟩ : ℚ) (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11282_0_0v (by simp) n11282_0_0t0
private theorem n11282_0_0j1 : SpanFeatureComponent (atomOwner ⟨11282,by decide⟩) 139 (⟨18241839,26214400,by decide,by decide⟩ : ℚ) (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11282_0_0v (by simp) n11282_0_0t1
private theorem n11282_0_0j2 : SpanFeatureComponent (atomOwner ⟨11282,by decide⟩) 139 (⟨18241839,26214400,by decide,by decide⟩ : ℚ) (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11282_0_0v (by simp) n11282_0_0t2
private theorem n11282_0_0j3 : SpanFeatureComponent (atomOwner ⟨11282,by decide⟩) 139 (⟨18241839,26214400,by decide,by decide⟩ : ℚ) (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11282_0_0v (by simp) n11282_0_0t3
private theorem n11282_0_0j5 : SpanFeatureComponent (atomOwner ⟨11282,by decide⟩) 139 (⟨18241839,26214400,by decide,by decide⟩ : ℚ) (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11282_0_0v (by simp) n11282_0_0t5
private theorem n11282_0_0j6 : SpanFeatureComponent (atomOwner ⟨11282,by decide⟩) 139 (⟨18241839,26214400,by decide,by decide⟩ : ℚ) (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11282_0_0v (fun _ => activeSpan139) n11282_0_0t6
private theorem n11282_0_0j7 : SpanFeatureComponent (atomOwner ⟨11282,by decide⟩) 139 (⟨18241839,26214400,by decide,by decide⟩ : ℚ) (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11282_0_0v (by simp) n11282_0_0t7
private theorem n11282_0_0j8 : SpanFeatureComponent (atomOwner ⟨11282,by decide⟩) 139 (⟨18241839,26214400,by decide,by decide⟩ : ℚ) (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11282_0_0v (by simp) n11282_0_0t8
private theorem n11282_0_0j9 : SpanFeatureComponent (atomOwner ⟨11282,by decide⟩) 139 (⟨18241839,26214400,by decide,by decide⟩ : ℚ) (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11282_0_0v (by simp) n11282_0_0t9
private theorem n11282_0_0j4 : SpanFeatureComponent (atomOwner ⟨11282,by decide⟩) 139 (⟨18241839,26214400,by decide,by decide⟩ : ℚ) (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11282_valid endpointValue11283_valid endpointPass11282_4
private theorem n11282_0_0j10 : SpanFeatureComponent (atomOwner ⟨11282,by decide⟩) 139 (⟨18241839,26214400,by decide,by decide⟩ : ℚ) (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11282_valid endpointValue11283_valid endpointPass11282_10
theorem atomReplay11282 : Numerics.SpanFeatureBounds (atomOwner ⟨11282,by decide⟩) (atomSpan ⟨11282,by decide⟩) (atomLeft ⟨11282,by decide⟩) (atomRight ⟨11282,by decide⟩) := by
  have hs : atomSpan ⟨11282,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11282,by decide⟩ = (⟨18241839,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11282,by decide⟩ = (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11282_0_0j0
  · exact n11282_0_0j1
  · exact n11282_0_0j2
  · exact n11282_0_0j3
  · exact n11282_0_0j4
  · exact n11282_0_0j5
  · exact n11282_0_0j6
  · exact n11282_0_0j7
  · exact n11282_0_0j8
  · exact n11282_0_0j9
  · exact n11282_0_0j10
private theorem n11283_0_0j0 : SpanFeatureComponent (atomOwner ⟨11283,by decide⟩) 139 (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11283_0_0v (by simp) n11283_0_0t0
private theorem n11283_0_0j1 : SpanFeatureComponent (atomOwner ⟨11283,by decide⟩) 139 (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11283_0_0v (by simp) n11283_0_0t1
private theorem n11283_0_0j2 : SpanFeatureComponent (atomOwner ⟨11283,by decide⟩) 139 (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11283_0_0v (by simp) n11283_0_0t2
private theorem n11283_0_0j3 : SpanFeatureComponent (atomOwner ⟨11283,by decide⟩) 139 (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11283_0_0v (by simp) n11283_0_0t3
private theorem n11283_0_0j5 : SpanFeatureComponent (atomOwner ⟨11283,by decide⟩) 139 (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11283_0_0v (by simp) n11283_0_0t5
private theorem n11283_0_0j6 : SpanFeatureComponent (atomOwner ⟨11283,by decide⟩) 139 (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11283_0_0v (fun _ => activeSpan139) n11283_0_0t6
private theorem n11283_0_0j7 : SpanFeatureComponent (atomOwner ⟨11283,by decide⟩) 139 (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11283_0_0v (by simp) n11283_0_0t7
private theorem n11283_0_0j8 : SpanFeatureComponent (atomOwner ⟨11283,by decide⟩) 139 (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11283_0_0v (by simp) n11283_0_0t8
private theorem n11283_0_0j9 : SpanFeatureComponent (atomOwner ⟨11283,by decide⟩) 139 (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11283_0_0v (by simp) n11283_0_0t9
private theorem n11283_0_0j4 : SpanFeatureComponent (atomOwner ⟨11283,by decide⟩) 139 (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11283_valid endpointValue11284_valid endpointPass11283_4
private theorem n11283_0_0j10 : SpanFeatureComponent (atomOwner ⟨11283,by decide⟩) 139 (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11283_valid endpointValue11284_valid endpointPass11283_10
theorem atomReplay11283 : Numerics.SpanFeatureBounds (atomOwner ⟨11283,by decide⟩) (atomSpan ⟨11283,by decide⟩) (atomLeft ⟨11283,by decide⟩) (atomRight ⟨11283,by decide⟩) := by
  have hs : atomSpan ⟨11283,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11283,by decide⟩ = (⟨31522243499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11283,by decide⟩ = (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11283_0_0j0
  · exact n11283_0_0j1
  · exact n11283_0_0j2
  · exact n11283_0_0j3
  · exact n11283_0_0j4
  · exact n11283_0_0j5
  · exact n11283_0_0j6
  · exact n11283_0_0j7
  · exact n11283_0_0j8
  · exact n11283_0_0j9
  · exact n11283_0_0j10
private theorem n11284_0_0j0 : SpanFeatureComponent (atomOwner ⟨11284,by decide⟩) 139 (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11284_0_0v (by simp) n11284_0_0t0
private theorem n11284_0_0j1 : SpanFeatureComponent (atomOwner ⟨11284,by decide⟩) 139 (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11284_0_0v (by simp) n11284_0_0t1
private theorem n11284_0_0j2 : SpanFeatureComponent (atomOwner ⟨11284,by decide⟩) 139 (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11284_0_0v (by simp) n11284_0_0t2
private theorem n11284_0_0j3 : SpanFeatureComponent (atomOwner ⟨11284,by decide⟩) 139 (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11284_0_0v (by simp) n11284_0_0t3
private theorem n11284_0_0j5 : SpanFeatureComponent (atomOwner ⟨11284,by decide⟩) 139 (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11284_0_0v (by simp) n11284_0_0t5
private theorem n11284_0_0j6 : SpanFeatureComponent (atomOwner ⟨11284,by decide⟩) 139 (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11284_0_0v (fun _ => activeSpan139) n11284_0_0t6
private theorem n11284_0_0j7 : SpanFeatureComponent (atomOwner ⟨11284,by decide⟩) 139 (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11284_0_0v (by simp) n11284_0_0t7
private theorem n11284_0_0j8 : SpanFeatureComponent (atomOwner ⟨11284,by decide⟩) 139 (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11284_0_0v (by simp) n11284_0_0t8
private theorem n11284_0_0j9 : SpanFeatureComponent (atomOwner ⟨11284,by decide⟩) 139 (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11284_0_0v (by simp) n11284_0_0t9
private theorem n11284_0_0j4 : SpanFeatureComponent (atomOwner ⟨11284,by decide⟩) 139 (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11284_valid endpointValue11285_valid endpointPass11284_4
private theorem n11284_0_0j10 : SpanFeatureComponent (atomOwner ⟨11284,by decide⟩) 139 (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11284_valid endpointValue11285_valid endpointPass11284_10
theorem atomReplay11284 : Numerics.SpanFeatureBounds (atomOwner ⟨11284,by decide⟩) (atomSpan ⟨11284,by decide⟩) (atomLeft ⟨11284,by decide⟩) (atomRight ⟨11284,by decide⟩) := by
  have hs : atomSpan ⟨11284,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11284,by decide⟩ = (⟨788064757,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11284,by decide⟩ = (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11284_0_0j0
  · exact n11284_0_0j1
  · exact n11284_0_0j2
  · exact n11284_0_0j3
  · exact n11284_0_0j4
  · exact n11284_0_0j5
  · exact n11284_0_0j6
  · exact n11284_0_0j7
  · exact n11284_0_0j8
  · exact n11284_0_0j9
  · exact n11284_0_0j10
private theorem n11285_0_0j0 : SpanFeatureComponent (atomOwner ⟨11285,by decide⟩) 139 (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) (⟨1539223,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11285_0_0v (by simp) n11285_0_0t0
private theorem n11285_0_0j1 : SpanFeatureComponent (atomOwner ⟨11285,by decide⟩) 139 (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) (⟨1539223,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11285_0_0v (by simp) n11285_0_0t1
private theorem n11285_0_0j2 : SpanFeatureComponent (atomOwner ⟨11285,by decide⟩) 139 (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) (⟨1539223,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11285_0_0v (by simp) n11285_0_0t2
private theorem n11285_0_0j3 : SpanFeatureComponent (atomOwner ⟨11285,by decide⟩) 139 (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) (⟨1539223,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11285_0_0v (by simp) n11285_0_0t3
private theorem n11285_0_0j5 : SpanFeatureComponent (atomOwner ⟨11285,by decide⟩) 139 (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) (⟨1539223,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11285_0_0v (by simp) n11285_0_0t5
private theorem n11285_0_0j6 : SpanFeatureComponent (atomOwner ⟨11285,by decide⟩) 139 (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) (⟨1539223,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11285_0_0v (fun _ => activeSpan139) n11285_0_0t6
private theorem n11285_0_0j7 : SpanFeatureComponent (atomOwner ⟨11285,by decide⟩) 139 (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) (⟨1539223,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11285_0_0v (by simp) n11285_0_0t7
private theorem n11285_0_0j8 : SpanFeatureComponent (atomOwner ⟨11285,by decide⟩) 139 (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) (⟨1539223,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11285_0_0v (by simp) n11285_0_0t8
private theorem n11285_0_0j9 : SpanFeatureComponent (atomOwner ⟨11285,by decide⟩) 139 (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) (⟨1539223,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11285_0_0v (by simp) n11285_0_0t9
private theorem n11285_0_0j4 : SpanFeatureComponent (atomOwner ⟨11285,by decide⟩) 139 (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) (⟨1539223,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11285_valid endpointValue11286_valid endpointPass11285_4
private theorem n11285_0_0j10 : SpanFeatureComponent (atomOwner ⟨11285,by decide⟩) 139 (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) (⟨1539223,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11285_valid endpointValue11286_valid endpointPass11285_10
theorem atomReplay11285 : Numerics.SpanFeatureBounds (atomOwner ⟨11285,by decide⟩) (atomSpan ⟨11285,by decide⟩) (atomLeft ⟨11285,by decide⟩) (atomRight ⟨11285,by decide⟩) := by
  have hs : atomSpan ⟨11285,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11285,by decide⟩ = (⟨1167516227,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11285,by decide⟩ = (⟨1539223,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11285_0_0j0
  · exact n11285_0_0j1
  · exact n11285_0_0j2
  · exact n11285_0_0j3
  · exact n11285_0_0j4
  · exact n11285_0_0j5
  · exact n11285_0_0j6
  · exact n11285_0_0j7
  · exact n11285_0_0j8
  · exact n11285_0_0j9
  · exact n11285_0_0j10
private theorem n11286_0_0j0 : SpanFeatureComponent (atomOwner ⟨11286,by decide⟩) 139 (⟨1539223,2211840,by decide,by decide⟩ : ℚ) (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11286_0_0v (by simp) n11286_0_0t0
private theorem n11286_0_0j1 : SpanFeatureComponent (atomOwner ⟨11286,by decide⟩) 139 (⟨1539223,2211840,by decide,by decide⟩ : ℚ) (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11286_0_0v (by simp) n11286_0_0t1
private theorem n11286_0_0j2 : SpanFeatureComponent (atomOwner ⟨11286,by decide⟩) 139 (⟨1539223,2211840,by decide,by decide⟩ : ℚ) (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11286_0_0v (by simp) n11286_0_0t2
private theorem n11286_0_0j3 : SpanFeatureComponent (atomOwner ⟨11286,by decide⟩) 139 (⟨1539223,2211840,by decide,by decide⟩ : ℚ) (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11286_0_0v (by simp) n11286_0_0t3
private theorem n11286_0_0j5 : SpanFeatureComponent (atomOwner ⟨11286,by decide⟩) 139 (⟨1539223,2211840,by decide,by decide⟩ : ℚ) (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11286_0_0v (by simp) n11286_0_0t5
private theorem n11286_0_0j6 : SpanFeatureComponent (atomOwner ⟨11286,by decide⟩) 139 (⟨1539223,2211840,by decide,by decide⟩ : ℚ) (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11286_0_0v (fun _ => activeSpan139) n11286_0_0t6
private theorem n11286_0_0j7 : SpanFeatureComponent (atomOwner ⟨11286,by decide⟩) 139 (⟨1539223,2211840,by decide,by decide⟩ : ℚ) (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11286_0_0v (by simp) n11286_0_0t7
private theorem n11286_0_0j8 : SpanFeatureComponent (atomOwner ⟨11286,by decide⟩) 139 (⟨1539223,2211840,by decide,by decide⟩ : ℚ) (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11286_0_0v (by simp) n11286_0_0t8
private theorem n11286_0_0j9 : SpanFeatureComponent (atomOwner ⟨11286,by decide⟩) 139 (⟨1539223,2211840,by decide,by decide⟩ : ℚ) (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11286_0_0v (by simp) n11286_0_0t9
private theorem n11286_0_0j4 : SpanFeatureComponent (atomOwner ⟨11286,by decide⟩) 139 (⟨1539223,2211840,by decide,by decide⟩ : ℚ) (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11286_valid endpointValue11287_valid endpointPass11286_4
private theorem n11286_0_0j10 : SpanFeatureComponent (atomOwner ⟨11286,by decide⟩) 139 (⟨1539223,2211840,by decide,by decide⟩ : ℚ) (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11286_valid endpointValue11287_valid endpointPass11286_10
theorem atomReplay11286 : Numerics.SpanFeatureBounds (atomOwner ⟨11286,by decide⟩) (atomSpan ⟨11286,by decide⟩) (atomLeft ⟨11286,by decide⟩) (atomRight ⟨11286,by decide⟩) := by
  have hs : atomSpan ⟨11286,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11286,by decide⟩ = (⟨1539223,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11286,by decide⟩ = (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11286_0_0j0
  · exact n11286_0_0j1
  · exact n11286_0_0j2
  · exact n11286_0_0j3
  · exact n11286_0_0j4
  · exact n11286_0_0j5
  · exact n11286_0_0j6
  · exact n11286_0_0j7
  · exact n11286_0_0j8
  · exact n11286_0_0j9
  · exact n11286_0_0j10
private theorem n11287_0_0j0 : SpanFeatureComponent (atomOwner ⟨11287,by decide⟩) 139 (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) (⟨145944389,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11287_0_0v (by simp) n11287_0_0t0
private theorem n11287_0_0j1 : SpanFeatureComponent (atomOwner ⟨11287,by decide⟩) 139 (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) (⟨145944389,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11287_0_0v (by simp) n11287_0_0t1
private theorem n11287_0_0j2 : SpanFeatureComponent (atomOwner ⟨11287,by decide⟩) 139 (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) (⟨145944389,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11287_0_0v (by simp) n11287_0_0t2
private theorem n11287_0_0j3 : SpanFeatureComponent (atomOwner ⟨11287,by decide⟩) 139 (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) (⟨145944389,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11287_0_0v (by simp) n11287_0_0t3
private theorem n11287_0_0j5 : SpanFeatureComponent (atomOwner ⟨11287,by decide⟩) 139 (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) (⟨145944389,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11287_0_0v (by simp) n11287_0_0t5
private theorem n11287_0_0j6 : SpanFeatureComponent (atomOwner ⟨11287,by decide⟩) 139 (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) (⟨145944389,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11287_0_0v (fun _ => activeSpan139) n11287_0_0t6
private theorem n11287_0_0j7 : SpanFeatureComponent (atomOwner ⟨11287,by decide⟩) 139 (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) (⟨145944389,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11287_0_0v (by simp) n11287_0_0t7
private theorem n11287_0_0j8 : SpanFeatureComponent (atomOwner ⟨11287,by decide⟩) 139 (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) (⟨145944389,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11287_0_0v (by simp) n11287_0_0t8
private theorem n11287_0_0j9 : SpanFeatureComponent (atomOwner ⟨11287,by decide⟩) 139 (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) (⟨145944389,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11287_0_0v (by simp) n11287_0_0t9
private theorem n11287_0_0j4 : SpanFeatureComponent (atomOwner ⟨11287,by decide⟩) 139 (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) (⟨145944389,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11287_valid endpointValue11288_valid endpointPass11287_4
private theorem n11287_0_0j10 : SpanFeatureComponent (atomOwner ⟨11287,by decide⟩) 139 (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) (⟨145944389,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11287_valid endpointValue11288_valid endpointPass11287_10
theorem atomReplay11287 : Numerics.SpanFeatureBounds (atomOwner ⟨11287,by decide⟩) (atomSpan ⟨11287,by decide⟩) (atomLeft ⟨11287,by decide⟩) (atomRight ⟨11287,by decide⟩) := by
  have hs : atomSpan ⟨11287,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11287,by decide⟩ = (⟨31523637007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11287,by decide⟩ = (⟨145944389,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11287_0_0j0
  · exact n11287_0_0j1
  · exact n11287_0_0j2
  · exact n11287_0_0j3
  · exact n11287_0_0j4
  · exact n11287_0_0j5
  · exact n11287_0_0j6
  · exact n11287_0_0j7
  · exact n11287_0_0j8
  · exact n11287_0_0j9
  · exact n11287_0_0j10
private theorem n11288_0_0j0 : SpanFeatureComponent (atomOwner ⟨11288,by decide⟩) 139 (⟨145944389,209715200,by decide,by decide⟩ : ℚ) (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11288_0_0v (by simp) n11288_0_0t0
private theorem n11288_0_0j1 : SpanFeatureComponent (atomOwner ⟨11288,by decide⟩) 139 (⟨145944389,209715200,by decide,by decide⟩ : ℚ) (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11288_0_0v (by simp) n11288_0_0t1
private theorem n11288_0_0j2 : SpanFeatureComponent (atomOwner ⟨11288,by decide⟩) 139 (⟨145944389,209715200,by decide,by decide⟩ : ℚ) (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11288_0_0v (by simp) n11288_0_0t2
private theorem n11288_0_0j3 : SpanFeatureComponent (atomOwner ⟨11288,by decide⟩) 139 (⟨145944389,209715200,by decide,by decide⟩ : ℚ) (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11288_0_0v (by simp) n11288_0_0t3
private theorem n11288_0_0j5 : SpanFeatureComponent (atomOwner ⟨11288,by decide⟩) 139 (⟨145944389,209715200,by decide,by decide⟩ : ℚ) (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11288_0_0v (by simp) n11288_0_0t5
private theorem n11288_0_0j6 : SpanFeatureComponent (atomOwner ⟨11288,by decide⟩) 139 (⟨145944389,209715200,by decide,by decide⟩ : ℚ) (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11288_0_0v (fun _ => activeSpan139) n11288_0_0t6
private theorem n11288_0_0j7 : SpanFeatureComponent (atomOwner ⟨11288,by decide⟩) 139 (⟨145944389,209715200,by decide,by decide⟩ : ℚ) (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11288_0_0v (by simp) n11288_0_0t7
private theorem n11288_0_0j8 : SpanFeatureComponent (atomOwner ⟨11288,by decide⟩) 139 (⟨145944389,209715200,by decide,by decide⟩ : ℚ) (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11288_0_0v (by simp) n11288_0_0t8
private theorem n11288_0_0j9 : SpanFeatureComponent (atomOwner ⟨11288,by decide⟩) 139 (⟨145944389,209715200,by decide,by decide⟩ : ℚ) (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11288_0_0v (by simp) n11288_0_0t9
private theorem n11288_0_0j4 : SpanFeatureComponent (atomOwner ⟨11288,by decide⟩) 139 (⟨145944389,209715200,by decide,by decide⟩ : ℚ) (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11288_valid endpointValue11289_valid endpointPass11288_4
private theorem n11288_0_0j10 : SpanFeatureComponent (atomOwner ⟨11288,by decide⟩) 139 (⟨145944389,209715200,by decide,by decide⟩ : ℚ) (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11288_valid endpointValue11289_valid endpointPass11288_10
theorem atomReplay11288 : Numerics.SpanFeatureBounds (atomOwner ⟨11288,by decide⟩) (atomSpan ⟨11288,by decide⟩) (atomLeft ⟨11288,by decide⟩) (atomRight ⟨11288,by decide⟩) := by
  have hs : atomSpan ⟨11288,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11288,by decide⟩ = (⟨145944389,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11288,by decide⟩ = (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11288_0_0j0
  · exact n11288_0_0j1
  · exact n11288_0_0j2
  · exact n11288_0_0j3
  · exact n11288_0_0j4
  · exact n11288_0_0j5
  · exact n11288_0_0j6
  · exact n11288_0_0j7
  · exact n11288_0_0j8
  · exact n11288_0_0j9
  · exact n11288_0_0j10
private theorem n11289_0_0j0 : SpanFeatureComponent (atomOwner ⟨11289,by decide⟩) 139 (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) (⟨492573331,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11289_0_0v (by simp) n11289_0_0t0
private theorem n11289_0_0j1 : SpanFeatureComponent (atomOwner ⟨11289,by decide⟩) 139 (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) (⟨492573331,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11289_0_0v (by simp) n11289_0_0t1
private theorem n11289_0_0j2 : SpanFeatureComponent (atomOwner ⟨11289,by decide⟩) 139 (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) (⟨492573331,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11289_0_0v (by simp) n11289_0_0t2
private theorem n11289_0_0j3 : SpanFeatureComponent (atomOwner ⟨11289,by decide⟩) 139 (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) (⟨492573331,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11289_0_0v (by simp) n11289_0_0t3
private theorem n11289_0_0j5 : SpanFeatureComponent (atomOwner ⟨11289,by decide⟩) 139 (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) (⟨492573331,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11289_0_0v (by simp) n11289_0_0t5
private theorem n11289_0_0j6 : SpanFeatureComponent (atomOwner ⟨11289,by decide⟩) 139 (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) (⟨492573331,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11289_0_0v (fun _ => activeSpan139) n11289_0_0t6
private theorem n11289_0_0j7 : SpanFeatureComponent (atomOwner ⟨11289,by decide⟩) 139 (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) (⟨492573331,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11289_0_0v (by simp) n11289_0_0t7
private theorem n11289_0_0j8 : SpanFeatureComponent (atomOwner ⟨11289,by decide⟩) 139 (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) (⟨492573331,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11289_0_0v (by simp) n11289_0_0t8
private theorem n11289_0_0j9 : SpanFeatureComponent (atomOwner ⟨11289,by decide⟩) 139 (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) (⟨492573331,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11289_0_0v (by simp) n11289_0_0t9
private theorem n11289_0_0j4 : SpanFeatureComponent (atomOwner ⟨11289,by decide⟩) 139 (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) (⟨492573331,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11289_valid endpointValue11290_valid endpointPass11289_4
private theorem n11289_0_0j10 : SpanFeatureComponent (atomOwner ⟨11289,by decide⟩) 139 (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) (⟨492573331,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11289_valid endpointValue11290_valid endpointPass11289_10
theorem atomReplay11289 : Numerics.SpanFeatureBounds (atomOwner ⟨11289,by decide⟩) (atomSpan ⟨11289,by decide⟩) (atomLeft ⟨11289,by decide⟩) (atomRight ⟨11289,by decide⟩) := by
  have hs : atomSpan ⟨11289,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11289,by decide⟩ = (⟨6304868017,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11289,by decide⟩ = (⟨492573331,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11289_0_0j0
  · exact n11289_0_0j1
  · exact n11289_0_0j2
  · exact n11289_0_0j3
  · exact n11289_0_0j4
  · exact n11289_0_0j5
  · exact n11289_0_0j6
  · exact n11289_0_0j7
  · exact n11289_0_0j8
  · exact n11289_0_0j9
  · exact n11289_0_0j10
private theorem n11290_0_0j0 : SpanFeatureComponent (atomOwner ⟨11290,by decide⟩) 139 (⟨492573331,707788800,by decide,by decide⟩ : ℚ) (⟨233518869,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11290_0_0v (by simp) n11290_0_0t0
private theorem n11290_0_0j1 : SpanFeatureComponent (atomOwner ⟨11290,by decide⟩) 139 (⟨492573331,707788800,by decide,by decide⟩ : ℚ) (⟨233518869,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11290_0_0v (by simp) n11290_0_0t1
private theorem n11290_0_0j2 : SpanFeatureComponent (atomOwner ⟨11290,by decide⟩) 139 (⟨492573331,707788800,by decide,by decide⟩ : ℚ) (⟨233518869,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11290_0_0v (by simp) n11290_0_0t2
private theorem n11290_0_0j3 : SpanFeatureComponent (atomOwner ⟨11290,by decide⟩) 139 (⟨492573331,707788800,by decide,by decide⟩ : ℚ) (⟨233518869,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11290_0_0v (by simp) n11290_0_0t3
private theorem n11290_0_0j5 : SpanFeatureComponent (atomOwner ⟨11290,by decide⟩) 139 (⟨492573331,707788800,by decide,by decide⟩ : ℚ) (⟨233518869,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11290_0_0v (by simp) n11290_0_0t5
private theorem n11290_0_0j6 : SpanFeatureComponent (atomOwner ⟨11290,by decide⟩) 139 (⟨492573331,707788800,by decide,by decide⟩ : ℚ) (⟨233518869,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11290_0_0v (fun _ => activeSpan139) n11290_0_0t6
private theorem n11290_0_0j7 : SpanFeatureComponent (atomOwner ⟨11290,by decide⟩) 139 (⟨492573331,707788800,by decide,by decide⟩ : ℚ) (⟨233518869,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11290_0_0v (by simp) n11290_0_0t7
private theorem n11290_0_0j8 : SpanFeatureComponent (atomOwner ⟨11290,by decide⟩) 139 (⟨492573331,707788800,by decide,by decide⟩ : ℚ) (⟨233518869,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11290_0_0v (by simp) n11290_0_0t8
private theorem n11290_0_0j9 : SpanFeatureComponent (atomOwner ⟨11290,by decide⟩) 139 (⟨492573331,707788800,by decide,by decide⟩ : ℚ) (⟨233518869,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11290_0_0v (by simp) n11290_0_0t9
private theorem n11290_0_0j4 : SpanFeatureComponent (atomOwner ⟨11290,by decide⟩) 139 (⟨492573331,707788800,by decide,by decide⟩ : ℚ) (⟨233518869,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11290_valid endpointValue11291_valid endpointPass11290_4
private theorem n11290_0_0j10 : SpanFeatureComponent (atomOwner ⟨11290,by decide⟩) 139 (⟨492573331,707788800,by decide,by decide⟩ : ℚ) (⟨233518869,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11290_valid endpointValue11291_valid endpointPass11290_10
theorem atomReplay11290 : Numerics.SpanFeatureBounds (atomOwner ⟨11290,by decide⟩) (atomSpan ⟨11290,by decide⟩) (atomLeft ⟨11290,by decide⟩) (atomRight ⟨11290,by decide⟩) := by
  have hs : atomSpan ⟨11290,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11290,by decide⟩ = (⟨492573331,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11290,by decide⟩ = (⟨233518869,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11290_0_0j0
  · exact n11290_0_0j1
  · exact n11290_0_0j2
  · exact n11290_0_0j3
  · exact n11290_0_0j4
  · exact n11290_0_0j5
  · exact n11290_0_0j6
  · exact n11290_0_0j7
  · exact n11290_0_0j8
  · exact n11290_0_0j9
  · exact n11290_0_0j10
private theorem n11291_0_0j0 : SpanFeatureComponent (atomOwner ⟨11291,by decide⟩) 139 (⟨233518869,335544320,by decide,by decide⟩ : ℚ) (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11291_0_0v (by simp) n11291_0_0t0
private theorem n11291_0_0j1 : SpanFeatureComponent (atomOwner ⟨11291,by decide⟩) 139 (⟨233518869,335544320,by decide,by decide⟩ : ℚ) (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11291_0_0v (by simp) n11291_0_0t1
private theorem n11291_0_0j2 : SpanFeatureComponent (atomOwner ⟨11291,by decide⟩) 139 (⟨233518869,335544320,by decide,by decide⟩ : ℚ) (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11291_0_0v (by simp) n11291_0_0t2
private theorem n11291_0_0j3 : SpanFeatureComponent (atomOwner ⟨11291,by decide⟩) 139 (⟨233518869,335544320,by decide,by decide⟩ : ℚ) (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11291_0_0v (by simp) n11291_0_0t3
private theorem n11291_0_0j5 : SpanFeatureComponent (atomOwner ⟨11291,by decide⟩) 139 (⟨233518869,335544320,by decide,by decide⟩ : ℚ) (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11291_0_0v (by simp) n11291_0_0t5
private theorem n11291_0_0j6 : SpanFeatureComponent (atomOwner ⟨11291,by decide⟩) 139 (⟨233518869,335544320,by decide,by decide⟩ : ℚ) (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11291_0_0v (fun _ => activeSpan139) n11291_0_0t6
private theorem n11291_0_0j7 : SpanFeatureComponent (atomOwner ⟨11291,by decide⟩) 139 (⟨233518869,335544320,by decide,by decide⟩ : ℚ) (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11291_0_0v (by simp) n11291_0_0t7
private theorem n11291_0_0j8 : SpanFeatureComponent (atomOwner ⟨11291,by decide⟩) 139 (⟨233518869,335544320,by decide,by decide⟩ : ℚ) (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11291_0_0v (by simp) n11291_0_0t8
private theorem n11291_0_0j9 : SpanFeatureComponent (atomOwner ⟨11291,by decide⟩) 139 (⟨233518869,335544320,by decide,by decide⟩ : ℚ) (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11291_0_0v (by simp) n11291_0_0t9
private theorem n11291_0_0j4 : SpanFeatureComponent (atomOwner ⟨11291,by decide⟩) 139 (⟨233518869,335544320,by decide,by decide⟩ : ℚ) (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11291_valid endpointValue11292_valid endpointPass11291_4
private theorem n11291_0_0j10 : SpanFeatureComponent (atomOwner ⟨11291,by decide⟩) 139 (⟨233518869,335544320,by decide,by decide⟩ : ℚ) (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11291_valid endpointValue11292_valid endpointPass11291_10
theorem atomReplay11291 : Numerics.SpanFeatureBounds (atomOwner ⟨11291,by decide⟩) (atomSpan ⟨11291,by decide⟩) (atomLeft ⟨11291,by decide⟩) (atomRight ⟨11291,by decide⟩) := by
  have hs : atomSpan ⟨11291,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11291,by decide⟩ = (⟨233518869,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11291,by decide⟩ = (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11291_0_0j0
  · exact n11291_0_0j1
  · exact n11291_0_0j2
  · exact n11291_0_0j3
  · exact n11291_0_0j4
  · exact n11291_0_0j5
  · exact n11291_0_0j6
  · exact n11291_0_0j7
  · exact n11291_0_0j8
  · exact n11291_0_0j9
  · exact n11291_0_0j10
private theorem n11292_0_0j0 : SpanFeatureComponent (atomOwner ⟨11292,by decide⟩) 139 (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11292_0_0v (by simp) n11292_0_0t0
private theorem n11292_0_0j1 : SpanFeatureComponent (atomOwner ⟨11292,by decide⟩) 139 (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11292_0_0v (by simp) n11292_0_0t1
private theorem n11292_0_0j2 : SpanFeatureComponent (atomOwner ⟨11292,by decide⟩) 139 (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11292_0_0v (by simp) n11292_0_0t2
private theorem n11292_0_0j3 : SpanFeatureComponent (atomOwner ⟨11292,by decide⟩) 139 (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11292_0_0v (by simp) n11292_0_0t3
private theorem n11292_0_0j5 : SpanFeatureComponent (atomOwner ⟨11292,by decide⟩) 139 (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11292_0_0v (by simp) n11292_0_0t5
private theorem n11292_0_0j6 : SpanFeatureComponent (atomOwner ⟨11292,by decide⟩) 139 (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11292_0_0v (fun _ => activeSpan139) n11292_0_0t6
private theorem n11292_0_0j7 : SpanFeatureComponent (atomOwner ⟨11292,by decide⟩) 139 (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11292_0_0v (by simp) n11292_0_0t7
private theorem n11292_0_0j8 : SpanFeatureComponent (atomOwner ⟨11292,by decide⟩) 139 (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11292_0_0v (by simp) n11292_0_0t8
private theorem n11292_0_0j9 : SpanFeatureComponent (atomOwner ⟨11292,by decide⟩) 139 (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11292_0_0v (by simp) n11292_0_0t9
private theorem n11292_0_0j4 : SpanFeatureComponent (atomOwner ⟨11292,by decide⟩) 139 (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11292_valid endpointValue11293_valid endpointPass11292_4
private theorem n11292_0_0j10 : SpanFeatureComponent (atomOwner ⟨11292,by decide⟩) 139 (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11292_valid endpointValue11293_valid endpointPass11292_10
theorem atomReplay11292 : Numerics.SpanFeatureBounds (atomOwner ⟨11292,by decide⟩) (atomSpan ⟨11292,by decide⟩) (atomLeft ⟨11292,by decide⟩) (atomRight ⟨11292,by decide⟩) := by
  have hs : atomSpan ⟨11292,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11292,by decide⟩ = (⟨3940675309,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11292,by decide⟩ = (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11292_0_0j0
  · exact n11292_0_0j1
  · exact n11292_0_0j2
  · exact n11292_0_0j3
  · exact n11292_0_0j4
  · exact n11292_0_0j5
  · exact n11292_0_0j6
  · exact n11292_0_0j7
  · exact n11292_0_0j8
  · exact n11292_0_0j9
  · exact n11292_0_0j10
private theorem n11293_0_0j0 : SpanFeatureComponent (atomOwner ⟨11293,by decide⟩) 139 (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) (⟨456107,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11293_0_0v (by simp) n11293_0_0t0
private theorem n11293_0_0j1 : SpanFeatureComponent (atomOwner ⟨11293,by decide⟩) 139 (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) (⟨456107,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11293_0_0v (by simp) n11293_0_0t1
private theorem n11293_0_0j2 : SpanFeatureComponent (atomOwner ⟨11293,by decide⟩) 139 (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) (⟨456107,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11293_0_0v (by simp) n11293_0_0t2
private theorem n11293_0_0j3 : SpanFeatureComponent (atomOwner ⟨11293,by decide⟩) 139 (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) (⟨456107,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11293_0_0v (by simp) n11293_0_0t3
private theorem n11293_0_0j5 : SpanFeatureComponent (atomOwner ⟨11293,by decide⟩) 139 (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) (⟨456107,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11293_0_0v (by simp) n11293_0_0t5
private theorem n11293_0_0j6 : SpanFeatureComponent (atomOwner ⟨11293,by decide⟩) 139 (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) (⟨456107,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11293_0_0v (fun _ => activeSpan139) n11293_0_0t6
private theorem n11293_0_0j7 : SpanFeatureComponent (atomOwner ⟨11293,by decide⟩) 139 (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) (⟨456107,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11293_0_0v (by simp) n11293_0_0t7
private theorem n11293_0_0j8 : SpanFeatureComponent (atomOwner ⟨11293,by decide⟩) 139 (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) (⟨456107,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11293_0_0v (by simp) n11293_0_0t8
private theorem n11293_0_0j9 : SpanFeatureComponent (atomOwner ⟨11293,by decide⟩) 139 (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) (⟨456107,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11293_0_0v (by simp) n11293_0_0t9
private theorem n11293_0_0j4 : SpanFeatureComponent (atomOwner ⟨11293,by decide⟩) 139 (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) (⟨456107,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11293_valid endpointValue11294_valid endpointPass11293_4
private theorem n11293_0_0j10 : SpanFeatureComponent (atomOwner ⟨11293,by decide⟩) 139 (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) (⟨456107,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11293_valid endpointValue11294_valid endpointPass11293_10
theorem atomReplay11293 : Numerics.SpanFeatureBounds (atomOwner ⟨11293,by decide⟩) (atomSpan ⟨11293,by decide⟩) (atomLeft ⟨11293,by decide⟩) (atomRight ⟨11293,by decide⟩) := by
  have hs : atomSpan ⟨11293,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11293,by decide⟩ = (⟨31525758649,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11293,by decide⟩ = (⟨456107,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11293_0_0j0
  · exact n11293_0_0j1
  · exact n11293_0_0j2
  · exact n11293_0_0j3
  · exact n11293_0_0j4
  · exact n11293_0_0j5
  · exact n11293_0_0j6
  · exact n11293_0_0j7
  · exact n11293_0_0j8
  · exact n11293_0_0j9
  · exact n11293_0_0j10
private theorem n11294_0_0j0 : SpanFeatureComponent (atomOwner ⟨11294,by decide⟩) 139 (⟨456107,655360,by decide,by decide⟩ : ℚ) (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11294_0_0v (by simp) n11294_0_0t0
private theorem n11294_0_0j1 : SpanFeatureComponent (atomOwner ⟨11294,by decide⟩) 139 (⟨456107,655360,by decide,by decide⟩ : ℚ) (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11294_0_0v (by simp) n11294_0_0t1
private theorem n11294_0_0j2 : SpanFeatureComponent (atomOwner ⟨11294,by decide⟩) 139 (⟨456107,655360,by decide,by decide⟩ : ℚ) (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11294_0_0v (by simp) n11294_0_0t2
private theorem n11294_0_0j3 : SpanFeatureComponent (atomOwner ⟨11294,by decide⟩) 139 (⟨456107,655360,by decide,by decide⟩ : ℚ) (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11294_0_0v (by simp) n11294_0_0t3
private theorem n11294_0_0j5 : SpanFeatureComponent (atomOwner ⟨11294,by decide⟩) 139 (⟨456107,655360,by decide,by decide⟩ : ℚ) (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11294_0_0v (by simp) n11294_0_0t5
private theorem n11294_0_0j6 : SpanFeatureComponent (atomOwner ⟨11294,by decide⟩) 139 (⟨456107,655360,by decide,by decide⟩ : ℚ) (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11294_0_0v (fun _ => activeSpan139) n11294_0_0t6
private theorem n11294_0_0j7 : SpanFeatureComponent (atomOwner ⟨11294,by decide⟩) 139 (⟨456107,655360,by decide,by decide⟩ : ℚ) (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11294_0_0v (by simp) n11294_0_0t7
private theorem n11294_0_0j8 : SpanFeatureComponent (atomOwner ⟨11294,by decide⟩) 139 (⟨456107,655360,by decide,by decide⟩ : ℚ) (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11294_0_0v (by simp) n11294_0_0t8
private theorem n11294_0_0j9 : SpanFeatureComponent (atomOwner ⟨11294,by decide⟩) 139 (⟨456107,655360,by decide,by decide⟩ : ℚ) (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11294_0_0v (by simp) n11294_0_0t9
private theorem n11294_0_0j4 : SpanFeatureComponent (atomOwner ⟨11294,by decide⟩) 139 (⟨456107,655360,by decide,by decide⟩ : ℚ) (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11294_valid endpointValue11295_valid endpointPass11294_4
private theorem n11294_0_0j10 : SpanFeatureComponent (atomOwner ⟨11294,by decide⟩) 139 (⟨456107,655360,by decide,by decide⟩ : ℚ) (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11294_valid endpointValue11295_valid endpointPass11294_10
theorem atomReplay11294 : Numerics.SpanFeatureBounds (atomOwner ⟨11294,by decide⟩) (atomSpan ⟨11294,by decide⟩) (atomLeft ⟨11294,by decide⟩) (atomRight ⟨11294,by decide⟩) := by
  have hs : atomSpan ⟨11294,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11294,by decide⟩ = (⟨456107,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11294,by decide⟩ = (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11294_0_0j0
  · exact n11294_0_0j1
  · exact n11294_0_0j2
  · exact n11294_0_0j3
  · exact n11294_0_0j4
  · exact n11294_0_0j5
  · exact n11294_0_0j6
  · exact n11294_0_0j7
  · exact n11294_0_0j8
  · exact n11294_0_0j9
  · exact n11294_0_0j10
private theorem n11295_0_0j0 : SpanFeatureComponent (atomOwner ⟨11295,by decide⟩) 139 (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11295_0_0v (by simp) n11295_0_0t0
private theorem n11295_0_0j1 : SpanFeatureComponent (atomOwner ⟨11295,by decide⟩) 139 (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11295_0_0v (by simp) n11295_0_0t1
private theorem n11295_0_0j2 : SpanFeatureComponent (atomOwner ⟨11295,by decide⟩) 139 (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11295_0_0v (by simp) n11295_0_0t2
private theorem n11295_0_0j3 : SpanFeatureComponent (atomOwner ⟨11295,by decide⟩) 139 (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11295_0_0v (by simp) n11295_0_0t3
private theorem n11295_0_0j5 : SpanFeatureComponent (atomOwner ⟨11295,by decide⟩) 139 (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11295_0_0v (by simp) n11295_0_0t5
private theorem n11295_0_0j6 : SpanFeatureComponent (atomOwner ⟨11295,by decide⟩) 139 (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11295_0_0v (fun _ => activeSpan139) n11295_0_0t6
private theorem n11295_0_0j7 : SpanFeatureComponent (atomOwner ⟨11295,by decide⟩) 139 (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11295_0_0v (by simp) n11295_0_0t7
private theorem n11295_0_0j8 : SpanFeatureComponent (atomOwner ⟨11295,by decide⟩) 139 (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11295_0_0v (by simp) n11295_0_0t8
private theorem n11295_0_0j9 : SpanFeatureComponent (atomOwner ⟨11295,by decide⟩) 139 (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11295_0_0v (by simp) n11295_0_0t9
private theorem n11295_0_0j4 : SpanFeatureComponent (atomOwner ⟨11295,by decide⟩) 139 (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11295_valid endpointValue11296_valid endpointPass11295_4
private theorem n11295_0_0j10 : SpanFeatureComponent (atomOwner ⟨11295,by decide⟩) 139 (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11295_valid endpointValue11296_valid endpointPass11295_10
theorem atomReplay11295 : Numerics.SpanFeatureBounds (atomOwner ⟨11295,by decide⟩) (atomSpan ⟨11295,by decide⟩) (atomLeft ⟨11295,by decide⟩) (atomRight ⟨11295,by decide⟩) := by
  have hs : atomSpan ⟨11295,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11295,by decide⟩ = (⟨31526474039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11295,by decide⟩ = (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11295_0_0j0
  · exact n11295_0_0j1
  · exact n11295_0_0j2
  · exact n11295_0_0j3
  · exact n11295_0_0j4
  · exact n11295_0_0j5
  · exact n11295_0_0j6
  · exact n11295_0_0j7
  · exact n11295_0_0j8
  · exact n11295_0_0j9
  · exact n11295_0_0j10

theorem replayPart352 : CoversIndices AtomReplayed 11264 11296 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11264 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11264
  · intro h
    exact atomReplay11265
  · intro h
    exact atomReplay11266
  · intro h
    exact atomReplay11267
  · intro h
    exact atomReplay11268
  · intro h
    exact atomReplay11269
  · intro h
    exact atomReplay11270
  · intro h
    exact atomReplay11271
  · intro h
    exact atomReplay11272
  · intro h
    exact atomReplay11273
  · intro h
    exact atomReplay11274
  · intro h
    exact atomReplay11275
  · intro h
    exact atomReplay11276
  · intro h
    exact atomReplay11277
  · intro h
    exact atomReplay11278
  · intro h
    exact atomReplay11279
  · intro h
    exact atomReplay11280
  · intro h
    exact atomReplay11281
  · intro h
    exact atomReplay11282
  · intro h
    exact atomReplay11283
  · intro h
    exact atomReplay11284
  · intro h
    exact atomReplay11285
  · intro h
    exact atomReplay11286
  · intro h
    exact atomReplay11287
  · intro h
    exact atomReplay11288
  · intro h
    exact atomReplay11289
  · intro h
    exact atomReplay11290
  · intro h
    exact atomReplay11291
  · intro h
    exact atomReplay11292
  · intro h
    exact atomReplay11293
  · intro h
    exact atomReplay11294
  · intro h
    exact atomReplay11295
end Frankl.CertificateFeature
