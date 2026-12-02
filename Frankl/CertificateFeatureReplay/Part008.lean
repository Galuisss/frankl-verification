import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part008
import Frankl.CertificateFeatureReplay.Part006
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n256_0_0j0 : SpanFeatureComponent (atomOwner ⟨256,by decide⟩) 0 (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) (⟨275501,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n256_0_0v (by simp) n256_0_0t0
private theorem n256_0_0j1 : SpanFeatureComponent (atomOwner ⟨256,by decide⟩) 0 (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) (⟨275501,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n256_0_0v (by simp) n256_0_0t1
private theorem n256_0_0j2 : SpanFeatureComponent (atomOwner ⟨256,by decide⟩) 0 (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) (⟨275501,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n256_0_0v (by simp) n256_0_0t2
private theorem n256_0_0j3 : SpanFeatureComponent (atomOwner ⟨256,by decide⟩) 0 (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) (⟨275501,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n256_0_0v (by simp) n256_0_0t3
private theorem n256_0_0j5 : SpanFeatureComponent (atomOwner ⟨256,by decide⟩) 0 (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) (⟨275501,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n256_0_0v (by simp) n256_0_0t5
private theorem n256_0_0j6 : SpanFeatureComponent (atomOwner ⟨256,by decide⟩) 0 (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) (⟨275501,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n256_0_0v (fun _ => activeSpan0) n256_0_0t6
private theorem n256_0_0j7 : SpanFeatureComponent (atomOwner ⟨256,by decide⟩) 0 (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) (⟨275501,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n256_0_0v (by simp) n256_0_0t7
private theorem n256_0_0j8 : SpanFeatureComponent (atomOwner ⟨256,by decide⟩) 0 (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) (⟨275501,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n256_0_0v (by simp) n256_0_0t8
private theorem n256_0_0j9 : SpanFeatureComponent (atomOwner ⟨256,by decide⟩) 0 (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) (⟨275501,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n256_0_0v (by simp) n256_0_0t9
private theorem n256_0_0j4 : SpanFeatureComponent (atomOwner ⟨256,by decide⟩) 0 (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) (⟨275501,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue256_valid endpointValue257_valid endpointPass256_4
private theorem n256_0_0j10 : SpanFeatureComponent (atomOwner ⟨256,by decide⟩) 0 (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) (⟨275501,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue256_valid endpointValue257_valid endpointPass256_10
theorem atomReplay256 : Numerics.SpanFeatureBounds (atomOwner ⟨256,by decide⟩) (atomSpan ⟨256,by decide⟩) (atomLeft ⟨256,by decide⟩) (atomRight ⟨256,by decide⟩) := by
  have hs : atomSpan ⟨256,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨256,by decide⟩ = (⟨11822771,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨256,by decide⟩ = (⟨275501,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n256_0_0j0
  · exact n256_0_0j1
  · exact n256_0_0j2
  · exact n256_0_0j3
  · exact n256_0_0j4
  · exact n256_0_0j5
  · exact n256_0_0j6
  · exact n256_0_0j7
  · exact n256_0_0j8
  · exact n256_0_0j9
  · exact n256_0_0j10
private theorem n257_0_0j0 : SpanFeatureComponent (atomOwner ⟨257,by decide⟩) 0 (⟨275501,209715200,by decide,by decide⟩ : ℚ) (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n257_0_0v (by simp) n257_0_0t0
private theorem n257_0_0j1 : SpanFeatureComponent (atomOwner ⟨257,by decide⟩) 0 (⟨275501,209715200,by decide,by decide⟩ : ℚ) (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n257_0_0v (by simp) n257_0_0t1
private theorem n257_0_0j2 : SpanFeatureComponent (atomOwner ⟨257,by decide⟩) 0 (⟨275501,209715200,by decide,by decide⟩ : ℚ) (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n257_0_0v (by simp) n257_0_0t2
private theorem n257_0_0j3 : SpanFeatureComponent (atomOwner ⟨257,by decide⟩) 0 (⟨275501,209715200,by decide,by decide⟩ : ℚ) (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n257_0_0v (by simp) n257_0_0t3
private theorem n257_0_0j5 : SpanFeatureComponent (atomOwner ⟨257,by decide⟩) 0 (⟨275501,209715200,by decide,by decide⟩ : ℚ) (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n257_0_0v (by simp) n257_0_0t5
private theorem n257_0_0j6 : SpanFeatureComponent (atomOwner ⟨257,by decide⟩) 0 (⟨275501,209715200,by decide,by decide⟩ : ℚ) (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n257_0_0v (fun _ => activeSpan0) n257_0_0t6
private theorem n257_0_0j7 : SpanFeatureComponent (atomOwner ⟨257,by decide⟩) 0 (⟨275501,209715200,by decide,by decide⟩ : ℚ) (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n257_0_0v (by simp) n257_0_0t7
private theorem n257_0_0j8 : SpanFeatureComponent (atomOwner ⟨257,by decide⟩) 0 (⟨275501,209715200,by decide,by decide⟩ : ℚ) (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n257_0_0v (by simp) n257_0_0t8
private theorem n257_0_0j9 : SpanFeatureComponent (atomOwner ⟨257,by decide⟩) 0 (⟨275501,209715200,by decide,by decide⟩ : ℚ) (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n257_0_0v (by simp) n257_0_0t9
private theorem n257_0_0j4 : SpanFeatureComponent (atomOwner ⟨257,by decide⟩) 0 (⟨275501,209715200,by decide,by decide⟩ : ℚ) (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue257_valid endpointValue258_valid endpointPass257_4
private theorem n257_0_0j10 : SpanFeatureComponent (atomOwner ⟨257,by decide⟩) 0 (⟨275501,209715200,by decide,by decide⟩ : ℚ) (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue257_valid endpointValue258_valid endpointPass257_10
theorem atomReplay257 : Numerics.SpanFeatureBounds (atomOwner ⟨257,by decide⟩) (atomSpan ⟨257,by decide⟩) (atomLeft ⟨257,by decide⟩) (atomRight ⟨257,by decide⟩) := by
  have hs : atomSpan ⟨257,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨257,by decide⟩ = (⟨275501,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨257,by decide⟩ = (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n257_0_0j0
  · exact n257_0_0j1
  · exact n257_0_0j2
  · exact n257_0_0j3
  · exact n257_0_0j4
  · exact n257_0_0j5
  · exact n257_0_0j6
  · exact n257_0_0j7
  · exact n257_0_0j8
  · exact n257_0_0j9
  · exact n257_0_0j10
private theorem n258_0_0j0 : SpanFeatureComponent (atomOwner ⟨258,by decide⟩) 0 (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) (⟨37687,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n258_0_0v (by simp) n258_0_0t0
private theorem n258_0_0j1 : SpanFeatureComponent (atomOwner ⟨258,by decide⟩) 0 (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) (⟨37687,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n258_0_0v (by simp) n258_0_0t1
private theorem n258_0_0j2 : SpanFeatureComponent (atomOwner ⟨258,by decide⟩) 0 (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) (⟨37687,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n258_0_0v (by simp) n258_0_0t2
private theorem n258_0_0j3 : SpanFeatureComponent (atomOwner ⟨258,by decide⟩) 0 (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) (⟨37687,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n258_0_0v (by simp) n258_0_0t3
private theorem n258_0_0j5 : SpanFeatureComponent (atomOwner ⟨258,by decide⟩) 0 (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) (⟨37687,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n258_0_0v (by simp) n258_0_0t5
private theorem n258_0_0j6 : SpanFeatureComponent (atomOwner ⟨258,by decide⟩) 0 (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) (⟨37687,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n258_0_0v (fun _ => activeSpan0) n258_0_0t6
private theorem n258_0_0j7 : SpanFeatureComponent (atomOwner ⟨258,by decide⟩) 0 (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) (⟨37687,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n258_0_0v (by simp) n258_0_0t7
private theorem n258_0_0j8 : SpanFeatureComponent (atomOwner ⟨258,by decide⟩) 0 (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) (⟨37687,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n258_0_0v (by simp) n258_0_0t8
private theorem n258_0_0j9 : SpanFeatureComponent (atomOwner ⟨258,by decide⟩) 0 (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) (⟨37687,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n258_0_0v (by simp) n258_0_0t9
private theorem n258_0_0j4 : SpanFeatureComponent (atomOwner ⟨258,by decide⟩) 0 (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) (⟨37687,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue258_valid endpointValue259_valid endpointPass258_4
private theorem n258_0_0j10 : SpanFeatureComponent (atomOwner ⟨258,by decide⟩) 0 (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) (⟨37687,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue258_valid endpointValue259_valid endpointPass258_10
theorem atomReplay258 : Numerics.SpanFeatureBounds (atomOwner ⟨258,by decide⟩) (atomSpan ⟨258,by decide⟩) (atomLeft ⟨258,by decide⟩) (atomRight ⟨258,by decide⟩) := by
  have hs : atomSpan ⟨258,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨258,by decide⟩ = (⟨59903333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨258,by decide⟩ = (⟨37687,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n258_0_0j0
  · exact n258_0_0j1
  · exact n258_0_0j2
  · exact n258_0_0j3
  · exact n258_0_0j4
  · exact n258_0_0j5
  · exact n258_0_0j6
  · exact n258_0_0j7
  · exact n258_0_0j8
  · exact n258_0_0j9
  · exact n258_0_0j10
private theorem n259_0_0j0 : SpanFeatureComponent (atomOwner ⟨259,by decide⟩) 0 (⟨37687,28311552,by decide,by decide⟩ : ℚ) (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n259_0_0v (by simp) n259_0_0t0
private theorem n259_0_0j1 : SpanFeatureComponent (atomOwner ⟨259,by decide⟩) 0 (⟨37687,28311552,by decide,by decide⟩ : ℚ) (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n259_0_0v (by simp) n259_0_0t1
private theorem n259_0_0j2 : SpanFeatureComponent (atomOwner ⟨259,by decide⟩) 0 (⟨37687,28311552,by decide,by decide⟩ : ℚ) (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n259_0_0v (by simp) n259_0_0t2
private theorem n259_0_0j3 : SpanFeatureComponent (atomOwner ⟨259,by decide⟩) 0 (⟨37687,28311552,by decide,by decide⟩ : ℚ) (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n259_0_0v (by simp) n259_0_0t3
private theorem n259_0_0j5 : SpanFeatureComponent (atomOwner ⟨259,by decide⟩) 0 (⟨37687,28311552,by decide,by decide⟩ : ℚ) (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n259_0_0v (by simp) n259_0_0t5
private theorem n259_0_0j6 : SpanFeatureComponent (atomOwner ⟨259,by decide⟩) 0 (⟨37687,28311552,by decide,by decide⟩ : ℚ) (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n259_0_0v (fun _ => activeSpan0) n259_0_0t6
private theorem n259_0_0j7 : SpanFeatureComponent (atomOwner ⟨259,by decide⟩) 0 (⟨37687,28311552,by decide,by decide⟩ : ℚ) (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n259_0_0v (by simp) n259_0_0t7
private theorem n259_0_0j8 : SpanFeatureComponent (atomOwner ⟨259,by decide⟩) 0 (⟨37687,28311552,by decide,by decide⟩ : ℚ) (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n259_0_0v (by simp) n259_0_0t8
private theorem n259_0_0j9 : SpanFeatureComponent (atomOwner ⟨259,by decide⟩) 0 (⟨37687,28311552,by decide,by decide⟩ : ℚ) (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n259_0_0v (by simp) n259_0_0t9
private theorem n259_0_0j4 : SpanFeatureComponent (atomOwner ⟨259,by decide⟩) 0 (⟨37687,28311552,by decide,by decide⟩ : ℚ) (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue259_valid endpointValue260_valid endpointPass259_4
private theorem n259_0_0j10 : SpanFeatureComponent (atomOwner ⟨259,by decide⟩) 0 (⟨37687,28311552,by decide,by decide⟩ : ℚ) (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue259_valid endpointValue260_valid endpointPass259_10
theorem atomReplay259 : Numerics.SpanFeatureBounds (atomOwner ⟨259,by decide⟩) (atomSpan ⟨259,by decide⟩) (atomLeft ⟨259,by decide⟩) (atomRight ⟨259,by decide⟩) := by
  have hs : atomSpan ⟨259,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨259,by decide⟩ = (⟨37687,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨259,by decide⟩ = (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n259_0_0j0
  · exact n259_0_0j1
  · exact n259_0_0j2
  · exact n259_0_0j3
  · exact n259_0_0j4
  · exact n259_0_0j5
  · exact n259_0_0j6
  · exact n259_0_0j7
  · exact n259_0_0j8
  · exact n259_0_0j9
  · exact n259_0_0j10
private theorem n260_0_0j0 : SpanFeatureComponent (atomOwner ⟨260,by decide⟩) 0 (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n260_0_0v (by simp) n260_0_0t0
private theorem n260_0_0j1 : SpanFeatureComponent (atomOwner ⟨260,by decide⟩) 0 (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n260_0_0v (by simp) n260_0_0t1
private theorem n260_0_0j2 : SpanFeatureComponent (atomOwner ⟨260,by decide⟩) 0 (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n260_0_0v (by simp) n260_0_0t2
private theorem n260_0_0j3 : SpanFeatureComponent (atomOwner ⟨260,by decide⟩) 0 (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n260_0_0v (by simp) n260_0_0t3
private theorem n260_0_0j5 : SpanFeatureComponent (atomOwner ⟨260,by decide⟩) 0 (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n260_0_0v (by simp) n260_0_0t5
private theorem n260_0_0j6 : SpanFeatureComponent (atomOwner ⟨260,by decide⟩) 0 (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n260_0_0v (fun _ => activeSpan0) n260_0_0t6
private theorem n260_0_0j7 : SpanFeatureComponent (atomOwner ⟨260,by decide⟩) 0 (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n260_0_0v (by simp) n260_0_0t7
private theorem n260_0_0j8 : SpanFeatureComponent (atomOwner ⟨260,by decide⟩) 0 (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n260_0_0v (by simp) n260_0_0t8
private theorem n260_0_0j9 : SpanFeatureComponent (atomOwner ⟨260,by decide⟩) 0 (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n260_0_0v (by simp) n260_0_0t9
private theorem n260_0_0j4 : SpanFeatureComponent (atomOwner ⟨260,by decide⟩) 0 (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue260_valid endpointValue261_valid endpointPass260_4
private theorem n260_0_0j10 : SpanFeatureComponent (atomOwner ⟨260,by decide⟩) 0 (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue260_valid endpointValue261_valid endpointPass260_10
theorem atomReplay260 : Numerics.SpanFeatureBounds (atomOwner ⟨260,by decide⟩) (atomSpan ⟨260,by decide⟩) (atomLeft ⟨260,by decide⟩) (atomRight ⟨260,by decide⟩) := by
  have hs : atomSpan ⟨260,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨260,by decide⟩ = (⟨2247993,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨260,by decide⟩ = (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n260_0_0j0
  · exact n260_0_0j1
  · exact n260_0_0j2
  · exact n260_0_0j3
  · exact n260_0_0j4
  · exact n260_0_0j5
  · exact n260_0_0j6
  · exact n260_0_0j7
  · exact n260_0_0j8
  · exact n260_0_0j9
  · exact n260_0_0j10
private theorem n261_0_0j0 : SpanFeatureComponent (atomOwner ⟨261,by decide⟩) 0 (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n261_0_0v (by simp) n261_0_0t0
private theorem n261_0_0j1 : SpanFeatureComponent (atomOwner ⟨261,by decide⟩) 0 (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n261_0_0v (by simp) n261_0_0t1
private theorem n261_0_0j2 : SpanFeatureComponent (atomOwner ⟨261,by decide⟩) 0 (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n261_0_0v (by simp) n261_0_0t2
private theorem n261_0_0j3 : SpanFeatureComponent (atomOwner ⟨261,by decide⟩) 0 (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n261_0_0v (by simp) n261_0_0t3
private theorem n261_0_0j5 : SpanFeatureComponent (atomOwner ⟨261,by decide⟩) 0 (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n261_0_0v (by simp) n261_0_0t5
private theorem n261_0_0j6 : SpanFeatureComponent (atomOwner ⟨261,by decide⟩) 0 (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n261_0_0v (fun _ => activeSpan0) n261_0_0t6
private theorem n261_0_0j7 : SpanFeatureComponent (atomOwner ⟨261,by decide⟩) 0 (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n261_0_0v (by simp) n261_0_0t7
private theorem n261_0_0j8 : SpanFeatureComponent (atomOwner ⟨261,by decide⟩) 0 (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n261_0_0v (by simp) n261_0_0t8
private theorem n261_0_0j9 : SpanFeatureComponent (atomOwner ⟨261,by decide⟩) 0 (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n261_0_0v (by simp) n261_0_0t9
private theorem n261_0_0j4 : SpanFeatureComponent (atomOwner ⟨261,by decide⟩) 0 (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue261_valid endpointValue262_valid endpointPass261_4
private theorem n261_0_0j10 : SpanFeatureComponent (atomOwner ⟨261,by decide⟩) 0 (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue261_valid endpointValue262_valid endpointPass261_10
theorem atomReplay261 : Numerics.SpanFeatureBounds (atomOwner ⟨261,by decide⟩) (atomSpan ⟨261,by decide⟩) (atomLeft ⟨261,by decide⟩) (atomRight ⟨261,by decide⟩) := by
  have hs : atomSpan ⟨261,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨261,by decide⟩ = (⟨1527329,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨261,by decide⟩ = (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n261_0_0j0
  · exact n261_0_0j1
  · exact n261_0_0j2
  · exact n261_0_0j3
  · exact n261_0_0j4
  · exact n261_0_0j5
  · exact n261_0_0j6
  · exact n261_0_0j7
  · exact n261_0_0j8
  · exact n261_0_0j9
  · exact n261_0_0j10
private theorem n262_0_0j0 : SpanFeatureComponent (atomOwner ⟨262,by decide⟩) 0 (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) (⟨4477,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n262_0_0v (by simp) n262_0_0t0
private theorem n262_0_0j1 : SpanFeatureComponent (atomOwner ⟨262,by decide⟩) 0 (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) (⟨4477,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n262_0_0v (by simp) n262_0_0t1
private theorem n262_0_0j2 : SpanFeatureComponent (atomOwner ⟨262,by decide⟩) 0 (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) (⟨4477,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n262_0_0v (by simp) n262_0_0t2
private theorem n262_0_0j3 : SpanFeatureComponent (atomOwner ⟨262,by decide⟩) 0 (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) (⟨4477,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n262_0_0v (by simp) n262_0_0t3
private theorem n262_0_0j5 : SpanFeatureComponent (atomOwner ⟨262,by decide⟩) 0 (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) (⟨4477,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n262_0_0v (by simp) n262_0_0t5
private theorem n262_0_0j6 : SpanFeatureComponent (atomOwner ⟨262,by decide⟩) 0 (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) (⟨4477,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n262_0_0v (fun _ => activeSpan0) n262_0_0t6
private theorem n262_0_0j7 : SpanFeatureComponent (atomOwner ⟨262,by decide⟩) 0 (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) (⟨4477,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n262_0_0v (by simp) n262_0_0t7
private theorem n262_0_0j8 : SpanFeatureComponent (atomOwner ⟨262,by decide⟩) 0 (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) (⟨4477,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n262_0_0v (by simp) n262_0_0t8
private theorem n262_0_0j9 : SpanFeatureComponent (atomOwner ⟨262,by decide⟩) 0 (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) (⟨4477,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n262_0_0v (by simp) n262_0_0t9
private theorem n262_0_0j4 : SpanFeatureComponent (atomOwner ⟨262,by decide⟩) 0 (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) (⟨4477,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue262_valid endpointValue263_valid endpointPass262_4
private theorem n262_0_0j10 : SpanFeatureComponent (atomOwner ⟨262,by decide⟩) 0 (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) (⟨4477,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue262_valid endpointValue263_valid endpointPass262_10
theorem atomReplay262 : Numerics.SpanFeatureBounds (atomOwner ⟨262,by decide⟩) (atomSpan ⟨262,by decide⟩) (atomLeft ⟨262,by decide⟩) (atomRight ⟨262,by decide⟩) := by
  have hs : atomSpan ⟨262,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨262,by decide⟩ = (⟨61491241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨262,by decide⟩ = (⟨4477,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n262_0_0j0
  · exact n262_0_0j1
  · exact n262_0_0j2
  · exact n262_0_0j3
  · exact n262_0_0j4
  · exact n262_0_0j5
  · exact n262_0_0j6
  · exact n262_0_0j7
  · exact n262_0_0j8
  · exact n262_0_0j9
  · exact n262_0_0j10
private theorem n263_0_0j0 : SpanFeatureComponent (atomOwner ⟨263,by decide⟩) 0 (⟨4477,3276800,by decide,by decide⟩ : ℚ) (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n263_0_0v (by simp) n263_0_0t0
private theorem n263_0_0j1 : SpanFeatureComponent (atomOwner ⟨263,by decide⟩) 0 (⟨4477,3276800,by decide,by decide⟩ : ℚ) (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n263_0_0v (by simp) n263_0_0t1
private theorem n263_0_0j2 : SpanFeatureComponent (atomOwner ⟨263,by decide⟩) 0 (⟨4477,3276800,by decide,by decide⟩ : ℚ) (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n263_0_0v (by simp) n263_0_0t2
private theorem n263_0_0j3 : SpanFeatureComponent (atomOwner ⟨263,by decide⟩) 0 (⟨4477,3276800,by decide,by decide⟩ : ℚ) (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n263_0_0v (by simp) n263_0_0t3
private theorem n263_0_0j5 : SpanFeatureComponent (atomOwner ⟨263,by decide⟩) 0 (⟨4477,3276800,by decide,by decide⟩ : ℚ) (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n263_0_0v (by simp) n263_0_0t5
private theorem n263_0_0j6 : SpanFeatureComponent (atomOwner ⟨263,by decide⟩) 0 (⟨4477,3276800,by decide,by decide⟩ : ℚ) (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n263_0_0v (fun _ => activeSpan0) n263_0_0t6
private theorem n263_0_0j7 : SpanFeatureComponent (atomOwner ⟨263,by decide⟩) 0 (⟨4477,3276800,by decide,by decide⟩ : ℚ) (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n263_0_0v (by simp) n263_0_0t7
private theorem n263_0_0j8 : SpanFeatureComponent (atomOwner ⟨263,by decide⟩) 0 (⟨4477,3276800,by decide,by decide⟩ : ℚ) (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n263_0_0v (by simp) n263_0_0t8
private theorem n263_0_0j9 : SpanFeatureComponent (atomOwner ⟨263,by decide⟩) 0 (⟨4477,3276800,by decide,by decide⟩ : ℚ) (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n263_0_0v (by simp) n263_0_0t9
private theorem n263_0_0j4 : SpanFeatureComponent (atomOwner ⟨263,by decide⟩) 0 (⟨4477,3276800,by decide,by decide⟩ : ℚ) (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue263_valid endpointValue264_valid endpointPass263_4
private theorem n263_0_0j10 : SpanFeatureComponent (atomOwner ⟨263,by decide⟩) 0 (⟨4477,3276800,by decide,by decide⟩ : ℚ) (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue263_valid endpointValue264_valid endpointPass263_10
theorem atomReplay263 : Numerics.SpanFeatureBounds (atomOwner ⟨263,by decide⟩) (atomSpan ⟨263,by decide⟩) (atomLeft ⟨263,by decide⟩) (atomRight ⟨263,by decide⟩) := by
  have hs : atomSpan ⟨263,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨263,by decide⟩ = (⟨4477,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨263,by decide⟩ = (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n263_0_0j0
  · exact n263_0_0j1
  · exact n263_0_0j2
  · exact n263_0_0j3
  · exact n263_0_0j4
  · exact n263_0_0j5
  · exact n263_0_0j6
  · exact n263_0_0j7
  · exact n263_0_0j8
  · exact n263_0_0j9
  · exact n263_0_0j10
private theorem n264_0_0j0 : SpanFeatureComponent (atomOwner ⟨264,by decide⟩) 0 (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n264_0_0v (by simp) n264_0_0t0
private theorem n264_0_0j1 : SpanFeatureComponent (atomOwner ⟨264,by decide⟩) 0 (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n264_0_0v (by simp) n264_0_0t1
private theorem n264_0_0j2 : SpanFeatureComponent (atomOwner ⟨264,by decide⟩) 0 (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n264_0_0v (by simp) n264_0_0t2
private theorem n264_0_0j3 : SpanFeatureComponent (atomOwner ⟨264,by decide⟩) 0 (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n264_0_0v (by simp) n264_0_0t3
private theorem n264_0_0j5 : SpanFeatureComponent (atomOwner ⟨264,by decide⟩) 0 (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n264_0_0v (by simp) n264_0_0t5
private theorem n264_0_0j6 : SpanFeatureComponent (atomOwner ⟨264,by decide⟩) 0 (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n264_0_0v (fun _ => activeSpan0) n264_0_0t6
private theorem n264_0_0j7 : SpanFeatureComponent (atomOwner ⟨264,by decide⟩) 0 (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n264_0_0v (by simp) n264_0_0t7
private theorem n264_0_0j8 : SpanFeatureComponent (atomOwner ⟨264,by decide⟩) 0 (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n264_0_0v (by simp) n264_0_0t8
private theorem n264_0_0j9 : SpanFeatureComponent (atomOwner ⟨264,by decide⟩) 0 (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n264_0_0v (by simp) n264_0_0t9
private theorem n264_0_0j4 : SpanFeatureComponent (atomOwner ⟨264,by decide⟩) 0 (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue264_valid endpointValue265_valid endpointPass264_4
private theorem n264_0_0j10 : SpanFeatureComponent (atomOwner ⟨264,by decide⟩) 0 (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue264_valid endpointValue265_valid endpointPass264_10
theorem atomReplay264 : Numerics.SpanFeatureBounds (atomOwner ⟨264,by decide⟩) (atomSpan ⟨264,by decide⟩) (atomLeft ⟨264,by decide⟩) (atomRight ⟨264,by decide⟩) := by
  have hs : atomSpan ⟨264,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨264,by decide⟩ = (⟨2491583,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨264,by decide⟩ = (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n264_0_0j0
  · exact n264_0_0j1
  · exact n264_0_0j2
  · exact n264_0_0j3
  · exact n264_0_0j4
  · exact n264_0_0j5
  · exact n264_0_0j6
  · exact n264_0_0j7
  · exact n264_0_0j8
  · exact n264_0_0j9
  · exact n264_0_0j10
private theorem n265_0_0j0 : SpanFeatureComponent (atomOwner ⟨265,by decide⟩) 0 (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) (⟨467339,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n265_0_0v (by simp) n265_0_0t0
private theorem n265_0_0j1 : SpanFeatureComponent (atomOwner ⟨265,by decide⟩) 0 (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) (⟨467339,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n265_0_0v (by simp) n265_0_0t1
private theorem n265_0_0j2 : SpanFeatureComponent (atomOwner ⟨265,by decide⟩) 0 (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) (⟨467339,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n265_0_0v (by simp) n265_0_0t2
private theorem n265_0_0j3 : SpanFeatureComponent (atomOwner ⟨265,by decide⟩) 0 (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) (⟨467339,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n265_0_0v (by simp) n265_0_0t3
private theorem n265_0_0j5 : SpanFeatureComponent (atomOwner ⟨265,by decide⟩) 0 (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) (⟨467339,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n265_0_0v (by simp) n265_0_0t5
private theorem n265_0_0j6 : SpanFeatureComponent (atomOwner ⟨265,by decide⟩) 0 (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) (⟨467339,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n265_0_0v (fun _ => activeSpan0) n265_0_0t6
private theorem n265_0_0j7 : SpanFeatureComponent (atomOwner ⟨265,by decide⟩) 0 (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) (⟨467339,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n265_0_0v (by simp) n265_0_0t7
private theorem n265_0_0j8 : SpanFeatureComponent (atomOwner ⟨265,by decide⟩) 0 (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) (⟨467339,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n265_0_0v (by simp) n265_0_0t8
private theorem n265_0_0j9 : SpanFeatureComponent (atomOwner ⟨265,by decide⟩) 0 (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) (⟨467339,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n265_0_0v (by simp) n265_0_0t9
private theorem n265_0_0j4 : SpanFeatureComponent (atomOwner ⟨265,by decide⟩) 0 (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) (⟨467339,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue265_valid endpointValue266_valid endpointPass265_4
private theorem n265_0_0j10 : SpanFeatureComponent (atomOwner ⟨265,by decide⟩) 0 (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) (⟨467339,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue265_valid endpointValue266_valid endpointPass265_10
theorem atomReplay265 : Numerics.SpanFeatureBounds (atomOwner ⟨265,by decide⟩) (atomSpan ⟨265,by decide⟩) (atomLeft ⟨265,by decide⟩) (atomRight ⟨265,by decide⟩) := by
  have hs : atomSpan ⟨265,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨265,by decide⟩ = (⟨7836227,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨265,by decide⟩ = (⟨467339,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n265_0_0j0
  · exact n265_0_0j1
  · exact n265_0_0j2
  · exact n265_0_0j3
  · exact n265_0_0j4
  · exact n265_0_0j5
  · exact n265_0_0j6
  · exact n265_0_0j7
  · exact n265_0_0j8
  · exact n265_0_0j9
  · exact n265_0_0j10
private theorem n266_0_0j0 : SpanFeatureComponent (atomOwner ⟨266,by decide⟩) 0 (⟨467339,335544320,by decide,by decide⟩ : ℚ) (⟨992069,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n266_0_0v (by simp) n266_0_0t0
private theorem n266_0_0j1 : SpanFeatureComponent (atomOwner ⟨266,by decide⟩) 0 (⟨467339,335544320,by decide,by decide⟩ : ℚ) (⟨992069,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n266_0_0v (by simp) n266_0_0t1
private theorem n266_0_0j2 : SpanFeatureComponent (atomOwner ⟨266,by decide⟩) 0 (⟨467339,335544320,by decide,by decide⟩ : ℚ) (⟨992069,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n266_0_0v (by simp) n266_0_0t2
private theorem n266_0_0j3 : SpanFeatureComponent (atomOwner ⟨266,by decide⟩) 0 (⟨467339,335544320,by decide,by decide⟩ : ℚ) (⟨992069,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n266_0_0v (by simp) n266_0_0t3
private theorem n266_0_0j5 : SpanFeatureComponent (atomOwner ⟨266,by decide⟩) 0 (⟨467339,335544320,by decide,by decide⟩ : ℚ) (⟨992069,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n266_0_0v (by simp) n266_0_0t5
private theorem n266_0_0j6 : SpanFeatureComponent (atomOwner ⟨266,by decide⟩) 0 (⟨467339,335544320,by decide,by decide⟩ : ℚ) (⟨992069,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n266_0_0v (fun _ => activeSpan0) n266_0_0t6
private theorem n266_0_0j7 : SpanFeatureComponent (atomOwner ⟨266,by decide⟩) 0 (⟨467339,335544320,by decide,by decide⟩ : ℚ) (⟨992069,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n266_0_0v (by simp) n266_0_0t7
private theorem n266_0_0j8 : SpanFeatureComponent (atomOwner ⟨266,by decide⟩) 0 (⟨467339,335544320,by decide,by decide⟩ : ℚ) (⟨992069,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n266_0_0v (by simp) n266_0_0t8
private theorem n266_0_0j9 : SpanFeatureComponent (atomOwner ⟨266,by decide⟩) 0 (⟨467339,335544320,by decide,by decide⟩ : ℚ) (⟨992069,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n266_0_0v (by simp) n266_0_0t9
private theorem n266_0_0j4 : SpanFeatureComponent (atomOwner ⟨266,by decide⟩) 0 (⟨467339,335544320,by decide,by decide⟩ : ℚ) (⟨992069,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue266_valid endpointValue267_valid endpointPass266_4
private theorem n266_0_0j10 : SpanFeatureComponent (atomOwner ⟨266,by decide⟩) 0 (⟨467339,335544320,by decide,by decide⟩ : ℚ) (⟨992069,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue266_valid endpointValue267_valid endpointPass266_10
theorem atomReplay266 : Numerics.SpanFeatureBounds (atomOwner ⟨266,by decide⟩) (atomSpan ⟨266,by decide⟩) (atomLeft ⟨266,by decide⟩) (atomRight ⟨266,by decide⟩) := by
  have hs : atomSpan ⟨266,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨266,by decide⟩ = (⟨467339,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨266,by decide⟩ = (⟨992069,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n266_0_0j0
  · exact n266_0_0j1
  · exact n266_0_0j2
  · exact n266_0_0j3
  · exact n266_0_0j4
  · exact n266_0_0j5
  · exact n266_0_0j6
  · exact n266_0_0j7
  · exact n266_0_0j8
  · exact n266_0_0j9
  · exact n266_0_0j10
private theorem n267_0_0j0 : SpanFeatureComponent (atomOwner ⟨267,by decide⟩) 0 (⟨992069,707788800,by decide,by decide⟩ : ℚ) (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n267_0_0v (by simp) n267_0_0t0
private theorem n267_0_0j1 : SpanFeatureComponent (atomOwner ⟨267,by decide⟩) 0 (⟨992069,707788800,by decide,by decide⟩ : ℚ) (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n267_0_0v (by simp) n267_0_0t1
private theorem n267_0_0j2 : SpanFeatureComponent (atomOwner ⟨267,by decide⟩) 0 (⟨992069,707788800,by decide,by decide⟩ : ℚ) (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n267_0_0v (by simp) n267_0_0t2
private theorem n267_0_0j3 : SpanFeatureComponent (atomOwner ⟨267,by decide⟩) 0 (⟨992069,707788800,by decide,by decide⟩ : ℚ) (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n267_0_0v (by simp) n267_0_0t3
private theorem n267_0_0j5 : SpanFeatureComponent (atomOwner ⟨267,by decide⟩) 0 (⟨992069,707788800,by decide,by decide⟩ : ℚ) (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n267_0_0v (by simp) n267_0_0t5
private theorem n267_0_0j6 : SpanFeatureComponent (atomOwner ⟨267,by decide⟩) 0 (⟨992069,707788800,by decide,by decide⟩ : ℚ) (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n267_0_0v (fun _ => activeSpan0) n267_0_0t6
private theorem n267_0_0j7 : SpanFeatureComponent (atomOwner ⟨267,by decide⟩) 0 (⟨992069,707788800,by decide,by decide⟩ : ℚ) (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n267_0_0v (by simp) n267_0_0t7
private theorem n267_0_0j8 : SpanFeatureComponent (atomOwner ⟨267,by decide⟩) 0 (⟨992069,707788800,by decide,by decide⟩ : ℚ) (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n267_0_0v (by simp) n267_0_0t8
private theorem n267_0_0j9 : SpanFeatureComponent (atomOwner ⟨267,by decide⟩) 0 (⟨992069,707788800,by decide,by decide⟩ : ℚ) (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n267_0_0v (by simp) n267_0_0t9
private theorem n267_0_0j4 : SpanFeatureComponent (atomOwner ⟨267,by decide⟩) 0 (⟨992069,707788800,by decide,by decide⟩ : ℚ) (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue267_valid endpointValue268_valid endpointPass267_4
private theorem n267_0_0j10 : SpanFeatureComponent (atomOwner ⟨267,by decide⟩) 0 (⟨992069,707788800,by decide,by decide⟩ : ℚ) (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue267_valid endpointValue268_valid endpointPass267_10
theorem atomReplay267 : Numerics.SpanFeatureBounds (atomOwner ⟨267,by decide⟩) (atomSpan ⟨267,by decide⟩) (atomLeft ⟨267,by decide⟩) (atomRight ⟨267,by decide⟩) := by
  have hs : atomSpan ⟨267,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨267,by decide⟩ = (⟨992069,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨267,by decide⟩ = (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n267_0_0j0
  · exact n267_0_0j1
  · exact n267_0_0j2
  · exact n267_0_0j3
  · exact n267_0_0j4
  · exact n267_0_0j5
  · exact n267_0_0j6
  · exact n267_0_0j7
  · exact n267_0_0j8
  · exact n267_0_0j9
  · exact n267_0_0j10
private theorem n268_0_0j0 : SpanFeatureComponent (atomOwner ⟨268,by decide⟩) 0 (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) (⟨11907,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n268_0_0v (by simp) n268_0_0t0
private theorem n268_0_0j1 : SpanFeatureComponent (atomOwner ⟨268,by decide⟩) 0 (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) (⟨11907,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n268_0_0v (by simp) n268_0_0t1
private theorem n268_0_0j2 : SpanFeatureComponent (atomOwner ⟨268,by decide⟩) 0 (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) (⟨11907,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n268_0_0v (by simp) n268_0_0t2
private theorem n268_0_0j3 : SpanFeatureComponent (atomOwner ⟨268,by decide⟩) 0 (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) (⟨11907,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n268_0_0v (by simp) n268_0_0t3
private theorem n268_0_0j5 : SpanFeatureComponent (atomOwner ⟨268,by decide⟩) 0 (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) (⟨11907,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n268_0_0v (by simp) n268_0_0t5
private theorem n268_0_0j6 : SpanFeatureComponent (atomOwner ⟨268,by decide⟩) 0 (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) (⟨11907,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n268_0_0v (fun _ => activeSpan0) n268_0_0t6
private theorem n268_0_0j7 : SpanFeatureComponent (atomOwner ⟨268,by decide⟩) 0 (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) (⟨11907,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n268_0_0v (by simp) n268_0_0t7
private theorem n268_0_0j8 : SpanFeatureComponent (atomOwner ⟨268,by decide⟩) 0 (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) (⟨11907,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n268_0_0v (by simp) n268_0_0t8
private theorem n268_0_0j9 : SpanFeatureComponent (atomOwner ⟨268,by decide⟩) 0 (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) (⟨11907,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n268_0_0v (by simp) n268_0_0t9
private theorem n268_0_0j4 : SpanFeatureComponent (atomOwner ⟨268,by decide⟩) 0 (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) (⟨11907,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue268_valid endpointValue269_valid endpointPass268_4
private theorem n268_0_0j10 : SpanFeatureComponent (atomOwner ⟨268,by decide⟩) 0 (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) (⟨11907,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue268_valid endpointValue269_valid endpointPass268_10
theorem atomReplay268 : Numerics.SpanFeatureBounds (atomOwner ⟨268,by decide⟩) (atomSpan ⟨268,by decide⟩) (atomLeft ⟨268,by decide⟩) (atomRight ⟨268,by decide⟩) := by
  have hs : atomSpan ⟨268,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨268,by decide⟩ = (⟨63894763,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨268,by decide⟩ = (⟨11907,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n268_0_0j0
  · exact n268_0_0j1
  · exact n268_0_0j2
  · exact n268_0_0j3
  · exact n268_0_0j4
  · exact n268_0_0j5
  · exact n268_0_0j6
  · exact n268_0_0j7
  · exact n268_0_0j8
  · exact n268_0_0j9
  · exact n268_0_0j10
private theorem n269_0_0j0 : SpanFeatureComponent (atomOwner ⟨269,by decide⟩) 0 (⟨11907,8388608,by decide,by decide⟩ : ℚ) (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n269_0_0v (by simp) n269_0_0t0
private theorem n269_0_0j1 : SpanFeatureComponent (atomOwner ⟨269,by decide⟩) 0 (⟨11907,8388608,by decide,by decide⟩ : ℚ) (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n269_0_0v (by simp) n269_0_0t1
private theorem n269_0_0j2 : SpanFeatureComponent (atomOwner ⟨269,by decide⟩) 0 (⟨11907,8388608,by decide,by decide⟩ : ℚ) (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n269_0_0v (by simp) n269_0_0t2
private theorem n269_0_0j3 : SpanFeatureComponent (atomOwner ⟨269,by decide⟩) 0 (⟨11907,8388608,by decide,by decide⟩ : ℚ) (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n269_0_0v (by simp) n269_0_0t3
private theorem n269_0_0j5 : SpanFeatureComponent (atomOwner ⟨269,by decide⟩) 0 (⟨11907,8388608,by decide,by decide⟩ : ℚ) (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n269_0_0v (by simp) n269_0_0t5
private theorem n269_0_0j6 : SpanFeatureComponent (atomOwner ⟨269,by decide⟩) 0 (⟨11907,8388608,by decide,by decide⟩ : ℚ) (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n269_0_0v (fun _ => activeSpan0) n269_0_0t6
private theorem n269_0_0j7 : SpanFeatureComponent (atomOwner ⟨269,by decide⟩) 0 (⟨11907,8388608,by decide,by decide⟩ : ℚ) (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n269_0_0v (by simp) n269_0_0t7
private theorem n269_0_0j8 : SpanFeatureComponent (atomOwner ⟨269,by decide⟩) 0 (⟨11907,8388608,by decide,by decide⟩ : ℚ) (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n269_0_0v (by simp) n269_0_0t8
private theorem n269_0_0j9 : SpanFeatureComponent (atomOwner ⟨269,by decide⟩) 0 (⟨11907,8388608,by decide,by decide⟩ : ℚ) (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n269_0_0v (by simp) n269_0_0t9
private theorem n269_0_0j4 : SpanFeatureComponent (atomOwner ⟨269,by decide⟩) 0 (⟨11907,8388608,by decide,by decide⟩ : ℚ) (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue269_valid endpointValue270_valid endpointPass269_4
private theorem n269_0_0j10 : SpanFeatureComponent (atomOwner ⟨269,by decide⟩) 0 (⟨11907,8388608,by decide,by decide⟩ : ℚ) (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue269_valid endpointValue270_valid endpointPass269_10
theorem atomReplay269 : Numerics.SpanFeatureBounds (atomOwner ⟨269,by decide⟩) (atomSpan ⟨269,by decide⟩) (atomLeft ⟨269,by decide⟩) (atomRight ⟨269,by decide⟩) := by
  have hs : atomSpan ⟨269,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨269,by decide⟩ = (⟨11907,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨269,by decide⟩ = (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n269_0_0j0
  · exact n269_0_0j1
  · exact n269_0_0j2
  · exact n269_0_0j3
  · exact n269_0_0j4
  · exact n269_0_0j5
  · exact n269_0_0j6
  · exact n269_0_0j7
  · exact n269_0_0j8
  · exact n269_0_0j9
  · exact n269_0_0j10
private theorem n270_0_0j0 : SpanFeatureComponent (atomOwner ⟨270,by decide⟩) 0 (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) (⟨3179,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n270_0_0v (by simp) n270_0_0t0
private theorem n270_0_0j1 : SpanFeatureComponent (atomOwner ⟨270,by decide⟩) 0 (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) (⟨3179,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n270_0_0v (by simp) n270_0_0t1
private theorem n270_0_0j2 : SpanFeatureComponent (atomOwner ⟨270,by decide⟩) 0 (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) (⟨3179,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n270_0_0v (by simp) n270_0_0t2
private theorem n270_0_0j3 : SpanFeatureComponent (atomOwner ⟨270,by decide⟩) 0 (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) (⟨3179,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n270_0_0v (by simp) n270_0_0t3
private theorem n270_0_0j5 : SpanFeatureComponent (atomOwner ⟨270,by decide⟩) 0 (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) (⟨3179,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n270_0_0v (by simp) n270_0_0t5
private theorem n270_0_0j6 : SpanFeatureComponent (atomOwner ⟨270,by decide⟩) 0 (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) (⟨3179,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n270_0_0v (fun _ => activeSpan0) n270_0_0t6
private theorem n270_0_0j7 : SpanFeatureComponent (atomOwner ⟨270,by decide⟩) 0 (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) (⟨3179,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n270_0_0v (by simp) n270_0_0t7
private theorem n270_0_0j8 : SpanFeatureComponent (atomOwner ⟨270,by decide⟩) 0 (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) (⟨3179,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n270_0_0v (by simp) n270_0_0t8
private theorem n270_0_0j9 : SpanFeatureComponent (atomOwner ⟨270,by decide⟩) 0 (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) (⟨3179,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n270_0_0v (by simp) n270_0_0t9
private theorem n270_0_0j4 : SpanFeatureComponent (atomOwner ⟨270,by decide⟩) 0 (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) (⟨3179,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue270_valid endpointValue271_valid endpointPass270_4
private theorem n270_0_0j10 : SpanFeatureComponent (atomOwner ⟨270,by decide⟩) 0 (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) (⟨3179,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue270_valid endpointValue271_valid endpointPass270_10
theorem atomReplay270 : Numerics.SpanFeatureBounds (atomOwner ⟨270,by decide⟩) (atomSpan ⟨270,by decide⟩) (atomLeft ⟨270,by decide⟩) (atomRight ⟨270,by decide⟩) := by
  have hs : atomSpan ⟨270,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨270,by decide⟩ = (⟨64701521,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨270,by decide⟩ = (⟨3179,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n270_0_0j0
  · exact n270_0_0j1
  · exact n270_0_0j2
  · exact n270_0_0j3
  · exact n270_0_0j4
  · exact n270_0_0j5
  · exact n270_0_0j6
  · exact n270_0_0j7
  · exact n270_0_0j8
  · exact n270_0_0j9
  · exact n270_0_0j10
private theorem n271_0_0j0 : SpanFeatureComponent (atomOwner ⟨271,by decide⟩) 0 (⟨3179,2211840,by decide,by decide⟩ : ℚ) (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n271_0_0v (by simp) n271_0_0t0
private theorem n271_0_0j1 : SpanFeatureComponent (atomOwner ⟨271,by decide⟩) 0 (⟨3179,2211840,by decide,by decide⟩ : ℚ) (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n271_0_0v (by simp) n271_0_0t1
private theorem n271_0_0j2 : SpanFeatureComponent (atomOwner ⟨271,by decide⟩) 0 (⟨3179,2211840,by decide,by decide⟩ : ℚ) (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n271_0_0v (by simp) n271_0_0t2
private theorem n271_0_0j3 : SpanFeatureComponent (atomOwner ⟨271,by decide⟩) 0 (⟨3179,2211840,by decide,by decide⟩ : ℚ) (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n271_0_0v (by simp) n271_0_0t3
private theorem n271_0_0j5 : SpanFeatureComponent (atomOwner ⟨271,by decide⟩) 0 (⟨3179,2211840,by decide,by decide⟩ : ℚ) (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n271_0_0v (by simp) n271_0_0t5
private theorem n271_0_0j6 : SpanFeatureComponent (atomOwner ⟨271,by decide⟩) 0 (⟨3179,2211840,by decide,by decide⟩ : ℚ) (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n271_0_0v (fun _ => activeSpan0) n271_0_0t6
private theorem n271_0_0j7 : SpanFeatureComponent (atomOwner ⟨271,by decide⟩) 0 (⟨3179,2211840,by decide,by decide⟩ : ℚ) (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n271_0_0v (by simp) n271_0_0t7
private theorem n271_0_0j8 : SpanFeatureComponent (atomOwner ⟨271,by decide⟩) 0 (⟨3179,2211840,by decide,by decide⟩ : ℚ) (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n271_0_0v (by simp) n271_0_0t8
private theorem n271_0_0j9 : SpanFeatureComponent (atomOwner ⟨271,by decide⟩) 0 (⟨3179,2211840,by decide,by decide⟩ : ℚ) (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n271_0_0v (by simp) n271_0_0t9
private theorem n271_0_0j4 : SpanFeatureComponent (atomOwner ⟨271,by decide⟩) 0 (⟨3179,2211840,by decide,by decide⟩ : ℚ) (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue271_valid endpointValue272_valid endpointPass271_4
private theorem n271_0_0j10 : SpanFeatureComponent (atomOwner ⟨271,by decide⟩) 0 (⟨3179,2211840,by decide,by decide⟩ : ℚ) (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue271_valid endpointValue272_valid endpointPass271_10
theorem atomReplay271 : Numerics.SpanFeatureBounds (atomOwner ⟨271,by decide⟩) (atomSpan ⟨271,by decide⟩) (atomLeft ⟨271,by decide⟩) (atomRight ⟨271,by decide⟩) := by
  have hs : atomSpan ⟨271,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨271,by decide⟩ = (⟨3179,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨271,by decide⟩ = (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n271_0_0j0
  · exact n271_0_0j1
  · exact n271_0_0j2
  · exact n271_0_0j3
  · exact n271_0_0j4
  · exact n271_0_0j5
  · exact n271_0_0j6
  · exact n271_0_0j7
  · exact n271_0_0j8
  · exact n271_0_0j9
  · exact n271_0_0j10
private theorem n272_0_0j0 : SpanFeatureComponent (atomOwner ⟨272,by decide⟩) 0 (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n272_0_0v (by simp) n272_0_0t0
private theorem n272_0_0j1 : SpanFeatureComponent (atomOwner ⟨272,by decide⟩) 0 (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n272_0_0v (by simp) n272_0_0t1
private theorem n272_0_0j2 : SpanFeatureComponent (atomOwner ⟨272,by decide⟩) 0 (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n272_0_0v (by simp) n272_0_0t2
private theorem n272_0_0j3 : SpanFeatureComponent (atomOwner ⟨272,by decide⟩) 0 (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n272_0_0v (by simp) n272_0_0t3
private theorem n272_0_0j5 : SpanFeatureComponent (atomOwner ⟨272,by decide⟩) 0 (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n272_0_0v (by simp) n272_0_0t5
private theorem n272_0_0j6 : SpanFeatureComponent (atomOwner ⟨272,by decide⟩) 0 (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n272_0_0v (fun _ => activeSpan0) n272_0_0t6
private theorem n272_0_0j7 : SpanFeatureComponent (atomOwner ⟨272,by decide⟩) 0 (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n272_0_0v (by simp) n272_0_0t7
private theorem n272_0_0j8 : SpanFeatureComponent (atomOwner ⟨272,by decide⟩) 0 (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n272_0_0v (by simp) n272_0_0t8
private theorem n272_0_0j9 : SpanFeatureComponent (atomOwner ⟨272,by decide⟩) 0 (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n272_0_0v (by simp) n272_0_0t9
private theorem n272_0_0j4 : SpanFeatureComponent (atomOwner ⟨272,by decide⟩) 0 (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue272_valid endpointValue273_valid endpointPass272_4
private theorem n272_0_0j10 : SpanFeatureComponent (atomOwner ⟨272,by decide⟩) 0 (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue272_valid endpointValue273_valid endpointPass272_10
theorem atomReplay272 : Numerics.SpanFeatureBounds (atomOwner ⟨272,by decide⟩) (atomSpan ⟨272,by decide⟩) (atomLeft ⟨272,by decide⟩) (atomRight ⟨272,by decide⟩) := by
  have hs : atomSpan ⟨272,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨272,by decide⟩ = (⟨2426333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨272,by decide⟩ = (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n272_0_0j0
  · exact n272_0_0j1
  · exact n272_0_0j2
  · exact n272_0_0j3
  · exact n272_0_0j4
  · exact n272_0_0j5
  · exact n272_0_0j6
  · exact n272_0_0j7
  · exact n272_0_0j8
  · exact n272_0_0j9
  · exact n272_0_0j10
private theorem n273_0_0j0 : SpanFeatureComponent (atomOwner ⟨273,by decide⟩) 0 (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n273_0_0v (by simp) n273_0_0t0
private theorem n273_0_0j1 : SpanFeatureComponent (atomOwner ⟨273,by decide⟩) 0 (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n273_0_0v (by simp) n273_0_0t1
private theorem n273_0_0j2 : SpanFeatureComponent (atomOwner ⟨273,by decide⟩) 0 (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n273_0_0v (by simp) n273_0_0t2
private theorem n273_0_0j3 : SpanFeatureComponent (atomOwner ⟨273,by decide⟩) 0 (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n273_0_0v (by simp) n273_0_0t3
private theorem n273_0_0j5 : SpanFeatureComponent (atomOwner ⟨273,by decide⟩) 0 (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n273_0_0v (by simp) n273_0_0t5
private theorem n273_0_0j6 : SpanFeatureComponent (atomOwner ⟨273,by decide⟩) 0 (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n273_0_0v (fun _ => activeSpan0) n273_0_0t6
private theorem n273_0_0j7 : SpanFeatureComponent (atomOwner ⟨273,by decide⟩) 0 (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n273_0_0v (by simp) n273_0_0t7
private theorem n273_0_0j8 : SpanFeatureComponent (atomOwner ⟨273,by decide⟩) 0 (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n273_0_0v (by simp) n273_0_0t8
private theorem n273_0_0j9 : SpanFeatureComponent (atomOwner ⟨273,by decide⟩) 0 (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n273_0_0v (by simp) n273_0_0t9
private theorem n273_0_0j4 : SpanFeatureComponent (atomOwner ⟨273,by decide⟩) 0 (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue273_valid endpointValue274_valid endpointPass273_4
private theorem n273_0_0j10 : SpanFeatureComponent (atomOwner ⟨273,by decide⟩) 0 (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue273_valid endpointValue274_valid endpointPass273_10
theorem atomReplay273 : Numerics.SpanFeatureBounds (atomOwner ⟨273,by decide⟩) (atomSpan ⟨273,by decide⟩) (atomLeft ⟨273,by decide⟩) (atomRight ⟨273,by decide⟩) := by
  have hs : atomSpan ⟨273,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨273,by decide⟩ = (⟨8239591,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨273,by decide⟩ = (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n273_0_0j0
  · exact n273_0_0j1
  · exact n273_0_0j2
  · exact n273_0_0j3
  · exact n273_0_0j4
  · exact n273_0_0j5
  · exact n273_0_0j6
  · exact n273_0_0j7
  · exact n273_0_0j8
  · exact n273_0_0j9
  · exact n273_0_0j10
private theorem n274_0_0j0 : SpanFeatureComponent (atomOwner ⟨274,by decide⟩) 0 (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) (⟨38617,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n274_0_0v (by simp) n274_0_0t0
private theorem n274_0_0j1 : SpanFeatureComponent (atomOwner ⟨274,by decide⟩) 0 (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) (⟨38617,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n274_0_0v (by simp) n274_0_0t1
private theorem n274_0_0j2 : SpanFeatureComponent (atomOwner ⟨274,by decide⟩) 0 (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) (⟨38617,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n274_0_0v (by simp) n274_0_0t2
private theorem n274_0_0j3 : SpanFeatureComponent (atomOwner ⟨274,by decide⟩) 0 (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) (⟨38617,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n274_0_0v (by simp) n274_0_0t3
private theorem n274_0_0j5 : SpanFeatureComponent (atomOwner ⟨274,by decide⟩) 0 (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) (⟨38617,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n274_0_0v (by simp) n274_0_0t5
private theorem n274_0_0j6 : SpanFeatureComponent (atomOwner ⟨274,by decide⟩) 0 (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) (⟨38617,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n274_0_0v (fun _ => activeSpan0) n274_0_0t6
private theorem n274_0_0j7 : SpanFeatureComponent (atomOwner ⟨274,by decide⟩) 0 (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) (⟨38617,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n274_0_0v (by simp) n274_0_0t7
private theorem n274_0_0j8 : SpanFeatureComponent (atomOwner ⟨274,by decide⟩) 0 (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) (⟨38617,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n274_0_0v (by simp) n274_0_0t8
private theorem n274_0_0j9 : SpanFeatureComponent (atomOwner ⟨274,by decide⟩) 0 (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) (⟨38617,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n274_0_0v (by simp) n274_0_0t9
private theorem n274_0_0j4 : SpanFeatureComponent (atomOwner ⟨274,by decide⟩) 0 (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) (⟨38617,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue274_valid endpointValue275_valid endpointPass274_4
private theorem n274_0_0j10 : SpanFeatureComponent (atomOwner ⟨274,by decide⟩) 0 (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) (⟨38617,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue274_valid endpointValue275_valid endpointPass274_10
theorem atomReplay274 : Numerics.SpanFeatureBounds (atomOwner ⟨274,by decide⟩) (atomSpan ⟨274,by decide⟩) (atomLeft ⟨274,by decide⟩) (atomRight ⟨274,by decide⟩) := by
  have hs : atomSpan ⟨274,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨274,by decide⟩ = (⟨2652925,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨274,by decide⟩ = (⟨38617,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n274_0_0j0
  · exact n274_0_0j1
  · exact n274_0_0j2
  · exact n274_0_0j3
  · exact n274_0_0j4
  · exact n274_0_0j5
  · exact n274_0_0j6
  · exact n274_0_0j7
  · exact n274_0_0j8
  · exact n274_0_0j9
  · exact n274_0_0j10
private theorem n275_0_0j0 : SpanFeatureComponent (atomOwner ⟨275,by decide⟩) 0 (⟨38617,26214400,by decide,by decide⟩ : ℚ) (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n275_0_0v (by simp) n275_0_0t0
private theorem n275_0_0j1 : SpanFeatureComponent (atomOwner ⟨275,by decide⟩) 0 (⟨38617,26214400,by decide,by decide⟩ : ℚ) (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n275_0_0v (by simp) n275_0_0t1
private theorem n275_0_0j2 : SpanFeatureComponent (atomOwner ⟨275,by decide⟩) 0 (⟨38617,26214400,by decide,by decide⟩ : ℚ) (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n275_0_0v (by simp) n275_0_0t2
private theorem n275_0_0j3 : SpanFeatureComponent (atomOwner ⟨275,by decide⟩) 0 (⟨38617,26214400,by decide,by decide⟩ : ℚ) (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n275_0_0v (by simp) n275_0_0t3
private theorem n275_0_0j5 : SpanFeatureComponent (atomOwner ⟨275,by decide⟩) 0 (⟨38617,26214400,by decide,by decide⟩ : ℚ) (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n275_0_0v (by simp) n275_0_0t5
private theorem n275_0_0j6 : SpanFeatureComponent (atomOwner ⟨275,by decide⟩) 0 (⟨38617,26214400,by decide,by decide⟩ : ℚ) (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n275_0_0v (fun _ => activeSpan0) n275_0_0t6
private theorem n275_0_0j7 : SpanFeatureComponent (atomOwner ⟨275,by decide⟩) 0 (⟨38617,26214400,by decide,by decide⟩ : ℚ) (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n275_0_0v (by simp) n275_0_0t7
private theorem n275_0_0j8 : SpanFeatureComponent (atomOwner ⟨275,by decide⟩) 0 (⟨38617,26214400,by decide,by decide⟩ : ℚ) (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n275_0_0v (by simp) n275_0_0t8
private theorem n275_0_0j9 : SpanFeatureComponent (atomOwner ⟨275,by decide⟩) 0 (⟨38617,26214400,by decide,by decide⟩ : ℚ) (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n275_0_0v (by simp) n275_0_0t9
private theorem n275_0_0j4 : SpanFeatureComponent (atomOwner ⟨275,by decide⟩) 0 (⟨38617,26214400,by decide,by decide⟩ : ℚ) (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue275_valid endpointValue276_valid endpointPass275_4
private theorem n275_0_0j10 : SpanFeatureComponent (atomOwner ⟨275,by decide⟩) 0 (⟨38617,26214400,by decide,by decide⟩ : ℚ) (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue275_valid endpointValue276_valid endpointPass275_10
theorem atomReplay275 : Numerics.SpanFeatureBounds (atomOwner ⟨275,by decide⟩) (atomSpan ⟨275,by decide⟩) (atomLeft ⟨275,by decide⟩) (atomRight ⟨275,by decide⟩) := by
  have hs : atomSpan ⟨275,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨275,by decide⟩ = (⟨38617,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨275,by decide⟩ = (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n275_0_0j0
  · exact n275_0_0j1
  · exact n275_0_0j2
  · exact n275_0_0j3
  · exact n275_0_0j4
  · exact n275_0_0j5
  · exact n275_0_0j6
  · exact n275_0_0j7
  · exact n275_0_0j8
  · exact n275_0_0j9
  · exact n275_0_0j10
private theorem n276_0_0j0 : SpanFeatureComponent (atomOwner ⟨276,by decide⟩) 0 (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n276_0_0v (by simp) n276_0_0t0
private theorem n276_0_0j1 : SpanFeatureComponent (atomOwner ⟨276,by decide⟩) 0 (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n276_0_0v (by simp) n276_0_0t1
private theorem n276_0_0j2 : SpanFeatureComponent (atomOwner ⟨276,by decide⟩) 0 (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n276_0_0v (by simp) n276_0_0t2
private theorem n276_0_0j3 : SpanFeatureComponent (atomOwner ⟨276,by decide⟩) 0 (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n276_0_0v (by simp) n276_0_0t3
private theorem n276_0_0j5 : SpanFeatureComponent (atomOwner ⟨276,by decide⟩) 0 (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n276_0_0v (by simp) n276_0_0t5
private theorem n276_0_0j6 : SpanFeatureComponent (atomOwner ⟨276,by decide⟩) 0 (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n276_0_0v (fun _ => activeSpan0) n276_0_0t6
private theorem n276_0_0j7 : SpanFeatureComponent (atomOwner ⟨276,by decide⟩) 0 (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n276_0_0v (by simp) n276_0_0t7
private theorem n276_0_0j8 : SpanFeatureComponent (atomOwner ⟨276,by decide⟩) 0 (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n276_0_0v (by simp) n276_0_0t8
private theorem n276_0_0j9 : SpanFeatureComponent (atomOwner ⟨276,by decide⟩) 0 (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n276_0_0v (by simp) n276_0_0t9
private theorem n276_0_0j4 : SpanFeatureComponent (atomOwner ⟨276,by decide⟩) 0 (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue276_valid endpointValue277_valid endpointPass276_4
private theorem n276_0_0j10 : SpanFeatureComponent (atomOwner ⟨276,by decide⟩) 0 (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue276_valid endpointValue277_valid endpointPass276_10
theorem atomReplay276 : Numerics.SpanFeatureBounds (atomOwner ⟨276,by decide⟩) (atomSpan ⟨276,by decide⟩) (atomLeft ⟨276,by decide⟩) (atomRight ⟨276,by decide⟩) := by
  have hs : atomSpan ⟨276,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨276,by decide⟩ = (⟨2685515,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨276,by decide⟩ = (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n276_0_0j0
  · exact n276_0_0j1
  · exact n276_0_0j2
  · exact n276_0_0j3
  · exact n276_0_0j4
  · exact n276_0_0j5
  · exact n276_0_0j6
  · exact n276_0_0j7
  · exact n276_0_0j8
  · exact n276_0_0j9
  · exact n276_0_0j10
private theorem n277_0_0j0 : SpanFeatureComponent (atomOwner ⟨277,by decide⟩) 0 (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n277_0_0v (by simp) n277_0_0t0
private theorem n277_0_0j1 : SpanFeatureComponent (atomOwner ⟨277,by decide⟩) 0 (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n277_0_0v (by simp) n277_0_0t1
private theorem n277_0_0j2 : SpanFeatureComponent (atomOwner ⟨277,by decide⟩) 0 (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n277_0_0v (by simp) n277_0_0t2
private theorem n277_0_0j3 : SpanFeatureComponent (atomOwner ⟨277,by decide⟩) 0 (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n277_0_0v (by simp) n277_0_0t3
private theorem n277_0_0j5 : SpanFeatureComponent (atomOwner ⟨277,by decide⟩) 0 (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n277_0_0v (by simp) n277_0_0t5
private theorem n277_0_0j6 : SpanFeatureComponent (atomOwner ⟨277,by decide⟩) 0 (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n277_0_0v (fun _ => activeSpan0) n277_0_0t6
private theorem n277_0_0j7 : SpanFeatureComponent (atomOwner ⟨277,by decide⟩) 0 (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n277_0_0v (by simp) n277_0_0t7
private theorem n277_0_0j8 : SpanFeatureComponent (atomOwner ⟨277,by decide⟩) 0 (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n277_0_0v (by simp) n277_0_0t8
private theorem n277_0_0j9 : SpanFeatureComponent (atomOwner ⟨277,by decide⟩) 0 (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n277_0_0v (by simp) n277_0_0t9
private theorem n277_0_0j4 : SpanFeatureComponent (atomOwner ⟨277,by decide⟩) 0 (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue277_valid endpointValue278_valid endpointPass277_4
private theorem n277_0_0j10 : SpanFeatureComponent (atomOwner ⟨277,by decide⟩) 0 (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue277_valid endpointValue278_valid endpointPass277_10
theorem atomReplay277 : Numerics.SpanFeatureBounds (atomOwner ⟨277,by decide⟩) (atomSpan ⟨277,by decide⟩) (atomLeft ⟨277,by decide⟩) (atomRight ⟨277,by decide⟩) := by
  have hs : atomSpan ⟨277,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨277,by decide⟩ = (⟨8443277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨277,by decide⟩ = (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n277_0_0j0
  · exact n277_0_0j1
  · exact n277_0_0j2
  · exact n277_0_0j3
  · exact n277_0_0j4
  · exact n277_0_0j5
  · exact n277_0_0j6
  · exact n277_0_0j7
  · exact n277_0_0j8
  · exact n277_0_0j9
  · exact n277_0_0j10
private theorem n278_0_0j0 : SpanFeatureComponent (atomOwner ⟨278,by decide⟩) 0 (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) (⟨5341,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n278_0_0v (by simp) n278_0_0t0
private theorem n278_0_0j1 : SpanFeatureComponent (atomOwner ⟨278,by decide⟩) 0 (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) (⟨5341,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n278_0_0v (by simp) n278_0_0t1
private theorem n278_0_0j2 : SpanFeatureComponent (atomOwner ⟨278,by decide⟩) 0 (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) (⟨5341,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n278_0_0v (by simp) n278_0_0t2
private theorem n278_0_0j3 : SpanFeatureComponent (atomOwner ⟨278,by decide⟩) 0 (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) (⟨5341,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n278_0_0v (by simp) n278_0_0t3
private theorem n278_0_0j5 : SpanFeatureComponent (atomOwner ⟨278,by decide⟩) 0 (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) (⟨5341,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n278_0_0v (by simp) n278_0_0t5
private theorem n278_0_0j6 : SpanFeatureComponent (atomOwner ⟨278,by decide⟩) 0 (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) (⟨5341,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n278_0_0v (fun _ => activeSpan0) n278_0_0t6
private theorem n278_0_0j7 : SpanFeatureComponent (atomOwner ⟨278,by decide⟩) 0 (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) (⟨5341,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n278_0_0v (by simp) n278_0_0t7
private theorem n278_0_0j8 : SpanFeatureComponent (atomOwner ⟨278,by decide⟩) 0 (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) (⟨5341,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n278_0_0v (by simp) n278_0_0t8
private theorem n278_0_0j9 : SpanFeatureComponent (atomOwner ⟨278,by decide⟩) 0 (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) (⟨5341,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n278_0_0v (by simp) n278_0_0t9
private theorem n278_0_0j4 : SpanFeatureComponent (atomOwner ⟨278,by decide⟩) 0 (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) (⟨5341,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue278_valid endpointValue279_valid endpointPass278_4
private theorem n278_0_0j10 : SpanFeatureComponent (atomOwner ⟨278,by decide⟩) 0 (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) (⟨5341,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue278_valid endpointValue279_valid endpointPass278_10
theorem atomReplay278 : Numerics.SpanFeatureBounds (atomOwner ⟨278,by decide⟩) (atomSpan ⟨278,by decide⟩) (atomLeft ⟨278,by decide⟩) (atomRight ⟨278,by decide⟩) := by
  have hs : atomSpan ⟨278,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨278,by decide⟩ = (⟨2516859,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨278,by decide⟩ = (⟨5341,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n278_0_0j0
  · exact n278_0_0j1
  · exact n278_0_0j2
  · exact n278_0_0j3
  · exact n278_0_0j4
  · exact n278_0_0j5
  · exact n278_0_0j6
  · exact n278_0_0j7
  · exact n278_0_0j8
  · exact n278_0_0j9
  · exact n278_0_0j10
private theorem n279_0_0j0 : SpanFeatureComponent (atomOwner ⟨279,by decide⟩) 0 (⟨5341,3538944,by decide,by decide⟩ : ℚ) (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n279_0_0v (by simp) n279_0_0t0
private theorem n279_0_0j1 : SpanFeatureComponent (atomOwner ⟨279,by decide⟩) 0 (⟨5341,3538944,by decide,by decide⟩ : ℚ) (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n279_0_0v (by simp) n279_0_0t1
private theorem n279_0_0j2 : SpanFeatureComponent (atomOwner ⟨279,by decide⟩) 0 (⟨5341,3538944,by decide,by decide⟩ : ℚ) (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n279_0_0v (by simp) n279_0_0t2
private theorem n279_0_0j3 : SpanFeatureComponent (atomOwner ⟨279,by decide⟩) 0 (⟨5341,3538944,by decide,by decide⟩ : ℚ) (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n279_0_0v (by simp) n279_0_0t3
private theorem n279_0_0j5 : SpanFeatureComponent (atomOwner ⟨279,by decide⟩) 0 (⟨5341,3538944,by decide,by decide⟩ : ℚ) (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n279_0_0v (by simp) n279_0_0t5
private theorem n279_0_0j6 : SpanFeatureComponent (atomOwner ⟨279,by decide⟩) 0 (⟨5341,3538944,by decide,by decide⟩ : ℚ) (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n279_0_0v (fun _ => activeSpan0) n279_0_0t6
private theorem n279_0_0j7 : SpanFeatureComponent (atomOwner ⟨279,by decide⟩) 0 (⟨5341,3538944,by decide,by decide⟩ : ℚ) (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n279_0_0v (by simp) n279_0_0t7
private theorem n279_0_0j8 : SpanFeatureComponent (atomOwner ⟨279,by decide⟩) 0 (⟨5341,3538944,by decide,by decide⟩ : ℚ) (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n279_0_0v (by simp) n279_0_0t8
private theorem n279_0_0j9 : SpanFeatureComponent (atomOwner ⟨279,by decide⟩) 0 (⟨5341,3538944,by decide,by decide⟩ : ℚ) (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n279_0_0v (by simp) n279_0_0t9
private theorem n279_0_0j4 : SpanFeatureComponent (atomOwner ⟨279,by decide⟩) 0 (⟨5341,3538944,by decide,by decide⟩ : ℚ) (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue279_valid endpointValue280_valid endpointPass279_4
private theorem n279_0_0j10 : SpanFeatureComponent (atomOwner ⟨279,by decide⟩) 0 (⟨5341,3538944,by decide,by decide⟩ : ℚ) (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue279_valid endpointValue280_valid endpointPass279_10
theorem atomReplay279 : Numerics.SpanFeatureBounds (atomOwner ⟨279,by decide⟩) (atomSpan ⟨279,by decide⟩) (atomLeft ⟨279,by decide⟩) (atomRight ⟨279,by decide⟩) := by
  have hs : atomSpan ⟨279,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨279,by decide⟩ = (⟨5341,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨279,by decide⟩ = (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n279_0_0j0
  · exact n279_0_0j1
  · exact n279_0_0j2
  · exact n279_0_0j3
  · exact n279_0_0j4
  · exact n279_0_0j5
  · exact n279_0_0j6
  · exact n279_0_0j7
  · exact n279_0_0j8
  · exact n279_0_0j9
  · exact n279_0_0j10
private theorem n280_0_0j0 : SpanFeatureComponent (atomOwner ⟨280,by decide⟩) 0 (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) (⟨64061,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n280_0_0v (by simp) n280_0_0t0
private theorem n280_0_0j1 : SpanFeatureComponent (atomOwner ⟨280,by decide⟩) 0 (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) (⟨64061,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n280_0_0v (by simp) n280_0_0t1
private theorem n280_0_0j2 : SpanFeatureComponent (atomOwner ⟨280,by decide⟩) 0 (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) (⟨64061,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n280_0_0v (by simp) n280_0_0t2
private theorem n280_0_0j3 : SpanFeatureComponent (atomOwner ⟨280,by decide⟩) 0 (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) (⟨64061,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n280_0_0v (by simp) n280_0_0t3
private theorem n280_0_0j5 : SpanFeatureComponent (atomOwner ⟨280,by decide⟩) 0 (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) (⟨64061,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n280_0_0v (by simp) n280_0_0t5
private theorem n280_0_0j6 : SpanFeatureComponent (atomOwner ⟨280,by decide⟩) 0 (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) (⟨64061,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n280_0_0v (fun _ => activeSpan0) n280_0_0t6
private theorem n280_0_0j7 : SpanFeatureComponent (atomOwner ⟨280,by decide⟩) 0 (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) (⟨64061,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n280_0_0v (by simp) n280_0_0t7
private theorem n280_0_0j8 : SpanFeatureComponent (atomOwner ⟨280,by decide⟩) 0 (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) (⟨64061,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n280_0_0v (by simp) n280_0_0t8
private theorem n280_0_0j9 : SpanFeatureComponent (atomOwner ⟨280,by decide⟩) 0 (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) (⟨64061,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n280_0_0v (by simp) n280_0_0t9
private theorem n280_0_0j4 : SpanFeatureComponent (atomOwner ⟨280,by decide⟩) 0 (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) (⟨64061,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue280_valid endpointValue281_valid endpointPass280_4
private theorem n280_0_0j10 : SpanFeatureComponent (atomOwner ⟨280,by decide⟩) 0 (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) (⟨64061,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue280_valid endpointValue281_valid endpointPass280_10
theorem atomReplay280 : Numerics.SpanFeatureBounds (atomOwner ⟨280,by decide⟩) (atomSpan ⟨280,by decide⟩) (atomLeft ⟨280,by decide⟩) (atomRight ⟨280,by decide⟩) := by
  have hs : atomSpan ⟨280,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨280,by decide⟩ = (⟨68775031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨280,by decide⟩ = (⟨64061,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n280_0_0j0
  · exact n280_0_0j1
  · exact n280_0_0j2
  · exact n280_0_0j3
  · exact n280_0_0j4
  · exact n280_0_0j5
  · exact n280_0_0j6
  · exact n280_0_0j7
  · exact n280_0_0j8
  · exact n280_0_0j9
  · exact n280_0_0j10
private theorem n281_0_0j0 : SpanFeatureComponent (atomOwner ⟨281,by decide⟩) 0 (⟨64061,41943040,by decide,by decide⟩ : ℚ) (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n281_0_0v (by simp) n281_0_0t0
private theorem n281_0_0j1 : SpanFeatureComponent (atomOwner ⟨281,by decide⟩) 0 (⟨64061,41943040,by decide,by decide⟩ : ℚ) (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n281_0_0v (by simp) n281_0_0t1
private theorem n281_0_0j2 : SpanFeatureComponent (atomOwner ⟨281,by decide⟩) 0 (⟨64061,41943040,by decide,by decide⟩ : ℚ) (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n281_0_0v (by simp) n281_0_0t2
private theorem n281_0_0j3 : SpanFeatureComponent (atomOwner ⟨281,by decide⟩) 0 (⟨64061,41943040,by decide,by decide⟩ : ℚ) (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n281_0_0v (by simp) n281_0_0t3
private theorem n281_0_0j5 : SpanFeatureComponent (atomOwner ⟨281,by decide⟩) 0 (⟨64061,41943040,by decide,by decide⟩ : ℚ) (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n281_0_0v (by simp) n281_0_0t5
private theorem n281_0_0j6 : SpanFeatureComponent (atomOwner ⟨281,by decide⟩) 0 (⟨64061,41943040,by decide,by decide⟩ : ℚ) (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n281_0_0v (fun _ => activeSpan0) n281_0_0t6
private theorem n281_0_0j7 : SpanFeatureComponent (atomOwner ⟨281,by decide⟩) 0 (⟨64061,41943040,by decide,by decide⟩ : ℚ) (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n281_0_0v (by simp) n281_0_0t7
private theorem n281_0_0j8 : SpanFeatureComponent (atomOwner ⟨281,by decide⟩) 0 (⟨64061,41943040,by decide,by decide⟩ : ℚ) (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n281_0_0v (by simp) n281_0_0t8
private theorem n281_0_0j9 : SpanFeatureComponent (atomOwner ⟨281,by decide⟩) 0 (⟨64061,41943040,by decide,by decide⟩ : ℚ) (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n281_0_0v (by simp) n281_0_0t9
private theorem n281_0_0j4 : SpanFeatureComponent (atomOwner ⟨281,by decide⟩) 0 (⟨64061,41943040,by decide,by decide⟩ : ℚ) (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue281_valid endpointValue282_valid endpointPass281_4
private theorem n281_0_0j10 : SpanFeatureComponent (atomOwner ⟨281,by decide⟩) 0 (⟨64061,41943040,by decide,by decide⟩ : ℚ) (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue281_valid endpointValue282_valid endpointPass281_10
theorem atomReplay281 : Numerics.SpanFeatureBounds (atomOwner ⟨281,by decide⟩) (atomSpan ⟨281,by decide⟩) (atomLeft ⟨281,by decide⟩) (atomRight ⟨281,by decide⟩) := by
  have hs : atomSpan ⟨281,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨281,by decide⟩ = (⟨64061,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨281,by decide⟩ = (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n281_0_0j0
  · exact n281_0_0j1
  · exact n281_0_0j2
  · exact n281_0_0j3
  · exact n281_0_0j4
  · exact n281_0_0j5
  · exact n281_0_0j6
  · exact n281_0_0j7
  · exact n281_0_0j8
  · exact n281_0_0j9
  · exact n281_0_0j10
private theorem n282_0_0j0 : SpanFeatureComponent (atomOwner ⟨282,by decide⟩) 0 (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) (⟨1093897,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n282_0_0v (by simp) n282_0_0t0
private theorem n282_0_0j1 : SpanFeatureComponent (atomOwner ⟨282,by decide⟩) 0 (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) (⟨1093897,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n282_0_0v (by simp) n282_0_0t1
private theorem n282_0_0j2 : SpanFeatureComponent (atomOwner ⟨282,by decide⟩) 0 (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) (⟨1093897,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n282_0_0v (by simp) n282_0_0t2
private theorem n282_0_0j3 : SpanFeatureComponent (atomOwner ⟨282,by decide⟩) 0 (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) (⟨1093897,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n282_0_0v (by simp) n282_0_0t3
private theorem n282_0_0j5 : SpanFeatureComponent (atomOwner ⟨282,by decide⟩) 0 (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) (⟨1093897,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n282_0_0v (by simp) n282_0_0t5
private theorem n282_0_0j6 : SpanFeatureComponent (atomOwner ⟨282,by decide⟩) 0 (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) (⟨1093897,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n282_0_0v (fun _ => activeSpan0) n282_0_0t6
private theorem n282_0_0j7 : SpanFeatureComponent (atomOwner ⟨282,by decide⟩) 0 (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) (⟨1093897,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n282_0_0v (by simp) n282_0_0t7
private theorem n282_0_0j8 : SpanFeatureComponent (atomOwner ⟨282,by decide⟩) 0 (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) (⟨1093897,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n282_0_0v (by simp) n282_0_0t8
private theorem n282_0_0j9 : SpanFeatureComponent (atomOwner ⟨282,by decide⟩) 0 (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) (⟨1093897,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n282_0_0v (by simp) n282_0_0t9
private theorem n282_0_0j4 : SpanFeatureComponent (atomOwner ⟨282,by decide⟩) 0 (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) (⟨1093897,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue282_valid endpointValue283_valid endpointPass282_4
private theorem n282_0_0j10 : SpanFeatureComponent (atomOwner ⟨282,by decide⟩) 0 (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) (⟨1093897,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue282_valid endpointValue283_valid endpointPass282_10
theorem atomReplay282 : Numerics.SpanFeatureBounds (atomOwner ⟨282,by decide⟩) (atomSpan ⟨282,by decide⟩) (atomLeft ⟨282,by decide⟩) (atomRight ⟨282,by decide⟩) := by
  have hs : atomSpan ⟨282,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨282,by decide⟩ = (⟨69597341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨282,by decide⟩ = (⟨1093897,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n282_0_0j0
  · exact n282_0_0j1
  · exact n282_0_0j2
  · exact n282_0_0j3
  · exact n282_0_0j4
  · exact n282_0_0j5
  · exact n282_0_0j6
  · exact n282_0_0j7
  · exact n282_0_0j8
  · exact n282_0_0j9
  · exact n282_0_0j10
private theorem n283_0_0j0 : SpanFeatureComponent (atomOwner ⟨283,by decide⟩) 0 (⟨1093897,707788800,by decide,by decide⟩ : ℚ) (⟨104329,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n283_0_0v (by simp) n283_0_0t0
private theorem n283_0_0j1 : SpanFeatureComponent (atomOwner ⟨283,by decide⟩) 0 (⟨1093897,707788800,by decide,by decide⟩ : ℚ) (⟨104329,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n283_0_0v (by simp) n283_0_0t1
private theorem n283_0_0j2 : SpanFeatureComponent (atomOwner ⟨283,by decide⟩) 0 (⟨1093897,707788800,by decide,by decide⟩ : ℚ) (⟨104329,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n283_0_0v (by simp) n283_0_0t2
private theorem n283_0_0j3 : SpanFeatureComponent (atomOwner ⟨283,by decide⟩) 0 (⟨1093897,707788800,by decide,by decide⟩ : ℚ) (⟨104329,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n283_0_0v (by simp) n283_0_0t3
private theorem n283_0_0j5 : SpanFeatureComponent (atomOwner ⟨283,by decide⟩) 0 (⟨1093897,707788800,by decide,by decide⟩ : ℚ) (⟨104329,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n283_0_0v (by simp) n283_0_0t5
private theorem n283_0_0j6 : SpanFeatureComponent (atomOwner ⟨283,by decide⟩) 0 (⟨1093897,707788800,by decide,by decide⟩ : ℚ) (⟨104329,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n283_0_0v (fun _ => activeSpan0) n283_0_0t6
private theorem n283_0_0j7 : SpanFeatureComponent (atomOwner ⟨283,by decide⟩) 0 (⟨1093897,707788800,by decide,by decide⟩ : ℚ) (⟨104329,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n283_0_0v (by simp) n283_0_0t7
private theorem n283_0_0j8 : SpanFeatureComponent (atomOwner ⟨283,by decide⟩) 0 (⟨1093897,707788800,by decide,by decide⟩ : ℚ) (⟨104329,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n283_0_0v (by simp) n283_0_0t8
private theorem n283_0_0j9 : SpanFeatureComponent (atomOwner ⟨283,by decide⟩) 0 (⟨1093897,707788800,by decide,by decide⟩ : ℚ) (⟨104329,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n283_0_0v (by simp) n283_0_0t9
private theorem n283_0_0j4 : SpanFeatureComponent (atomOwner ⟨283,by decide⟩) 0 (⟨1093897,707788800,by decide,by decide⟩ : ℚ) (⟨104329,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue283_valid endpointValue284_valid endpointPass283_4
private theorem n283_0_0j10 : SpanFeatureComponent (atomOwner ⟨283,by decide⟩) 0 (⟨1093897,707788800,by decide,by decide⟩ : ℚ) (⟨104329,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue283_valid endpointValue284_valid endpointPass283_10
theorem atomReplay283 : Numerics.SpanFeatureBounds (atomOwner ⟨283,by decide⟩) (atomSpan ⟨283,by decide⟩) (atomLeft ⟨283,by decide⟩) (atomRight ⟨283,by decide⟩) := by
  have hs : atomSpan ⟨283,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨283,by decide⟩ = (⟨1093897,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨283,by decide⟩ = (⟨104329,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n283_0_0j0
  · exact n283_0_0j1
  · exact n283_0_0j2
  · exact n283_0_0j3
  · exact n283_0_0j4
  · exact n283_0_0j5
  · exact n283_0_0j6
  · exact n283_0_0j7
  · exact n283_0_0j8
  · exact n283_0_0j9
  · exact n283_0_0j10
private theorem n284_0_0j0 : SpanFeatureComponent (atomOwner ⟨284,by decide⟩) 0 (⟨104329,67108864,by decide,by decide⟩ : ℚ) (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n284_0_0v (by simp) n284_0_0t0
private theorem n284_0_0j1 : SpanFeatureComponent (atomOwner ⟨284,by decide⟩) 0 (⟨104329,67108864,by decide,by decide⟩ : ℚ) (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n284_0_0v (by simp) n284_0_0t1
private theorem n284_0_0j2 : SpanFeatureComponent (atomOwner ⟨284,by decide⟩) 0 (⟨104329,67108864,by decide,by decide⟩ : ℚ) (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n284_0_0v (by simp) n284_0_0t2
private theorem n284_0_0j3 : SpanFeatureComponent (atomOwner ⟨284,by decide⟩) 0 (⟨104329,67108864,by decide,by decide⟩ : ℚ) (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n284_0_0v (by simp) n284_0_0t3
private theorem n284_0_0j5 : SpanFeatureComponent (atomOwner ⟨284,by decide⟩) 0 (⟨104329,67108864,by decide,by decide⟩ : ℚ) (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n284_0_0v (by simp) n284_0_0t5
private theorem n284_0_0j6 : SpanFeatureComponent (atomOwner ⟨284,by decide⟩) 0 (⟨104329,67108864,by decide,by decide⟩ : ℚ) (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n284_0_0v (fun _ => activeSpan0) n284_0_0t6
private theorem n284_0_0j7 : SpanFeatureComponent (atomOwner ⟨284,by decide⟩) 0 (⟨104329,67108864,by decide,by decide⟩ : ℚ) (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n284_0_0v (by simp) n284_0_0t7
private theorem n284_0_0j8 : SpanFeatureComponent (atomOwner ⟨284,by decide⟩) 0 (⟨104329,67108864,by decide,by decide⟩ : ℚ) (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n284_0_0v (by simp) n284_0_0t8
private theorem n284_0_0j9 : SpanFeatureComponent (atomOwner ⟨284,by decide⟩) 0 (⟨104329,67108864,by decide,by decide⟩ : ℚ) (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n284_0_0v (by simp) n284_0_0t9
private theorem n284_0_0j4 : SpanFeatureComponent (atomOwner ⟨284,by decide⟩) 0 (⟨104329,67108864,by decide,by decide⟩ : ℚ) (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue284_valid endpointValue285_valid endpointPass284_4
private theorem n284_0_0j10 : SpanFeatureComponent (atomOwner ⟨284,by decide⟩) 0 (⟨104329,67108864,by decide,by decide⟩ : ℚ) (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue284_valid endpointValue285_valid endpointPass284_10
theorem atomReplay284 : Numerics.SpanFeatureBounds (atomOwner ⟨284,by decide⟩) (atomSpan ⟨284,by decide⟩) (atomLeft ⟨284,by decide⟩) (atomRight ⟨284,by decide⟩) := by
  have hs : atomSpan ⟨284,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨284,by decide⟩ = (⟨104329,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨284,by decide⟩ = (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n284_0_0j0
  · exact n284_0_0j1
  · exact n284_0_0j2
  · exact n284_0_0j3
  · exact n284_0_0j4
  · exact n284_0_0j5
  · exact n284_0_0j6
  · exact n284_0_0j7
  · exact n284_0_0j8
  · exact n284_0_0j9
  · exact n284_0_0j10
private theorem n285_0_0j0 : SpanFeatureComponent (atomOwner ⟨285,by decide⟩) 0 (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n285_0_0v (by simp) n285_0_0t0
private theorem n285_0_0j1 : SpanFeatureComponent (atomOwner ⟨285,by decide⟩) 0 (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n285_0_0v (by simp) n285_0_0t1
private theorem n285_0_0j2 : SpanFeatureComponent (atomOwner ⟨285,by decide⟩) 0 (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n285_0_0v (by simp) n285_0_0t2
private theorem n285_0_0j3 : SpanFeatureComponent (atomOwner ⟨285,by decide⟩) 0 (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n285_0_0v (by simp) n285_0_0t3
private theorem n285_0_0j5 : SpanFeatureComponent (atomOwner ⟨285,by decide⟩) 0 (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n285_0_0v (by simp) n285_0_0t5
private theorem n285_0_0j6 : SpanFeatureComponent (atomOwner ⟨285,by decide⟩) 0 (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n285_0_0v (fun _ => activeSpan0) n285_0_0t6
private theorem n285_0_0j7 : SpanFeatureComponent (atomOwner ⟨285,by decide⟩) 0 (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n285_0_0v (by simp) n285_0_0t7
private theorem n285_0_0j8 : SpanFeatureComponent (atomOwner ⟨285,by decide⟩) 0 (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n285_0_0v (by simp) n285_0_0t8
private theorem n285_0_0j9 : SpanFeatureComponent (atomOwner ⟨285,by decide⟩) 0 (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n285_0_0v (by simp) n285_0_0t9
private theorem n285_0_0j4 : SpanFeatureComponent (atomOwner ⟨285,by decide⟩) 0 (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue285_valid endpointValue286_valid endpointPass285_4
private theorem n285_0_0j10 : SpanFeatureComponent (atomOwner ⟨285,by decide⟩) 0 (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue285_valid endpointValue286_valid endpointPass285_10
theorem atomReplay285 : Numerics.SpanFeatureBounds (atomOwner ⟨285,by decide⟩) (atomSpan ⟨285,by decide⟩) (atomLeft ⟨285,by decide⟩) (atomRight ⟨285,by decide⟩) := by
  have hs : atomSpan ⟨285,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨285,by decide⟩ = (⟨8854417,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨285,by decide⟩ = (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n285_0_0j0
  · exact n285_0_0j1
  · exact n285_0_0j2
  · exact n285_0_0j3
  · exact n285_0_0j4
  · exact n285_0_0j5
  · exact n285_0_0j6
  · exact n285_0_0j7
  · exact n285_0_0j8
  · exact n285_0_0j9
  · exact n285_0_0j10
private theorem n286_0_0j0 : SpanFeatureComponent (atomOwner ⟨286,by decide⟩) 0 (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) (⟨81,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n286_0_0v (by simp) n286_0_0t0
private theorem n286_0_0j1 : SpanFeatureComponent (atomOwner ⟨286,by decide⟩) 0 (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) (⟨81,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n286_0_0v (by simp) n286_0_0t1
private theorem n286_0_0j2 : SpanFeatureComponent (atomOwner ⟨286,by decide⟩) 0 (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) (⟨81,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n286_0_0v (by simp) n286_0_0t2
private theorem n286_0_0j3 : SpanFeatureComponent (atomOwner ⟨286,by decide⟩) 0 (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) (⟨81,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n286_0_0v (by simp) n286_0_0t3
private theorem n286_0_0j5 : SpanFeatureComponent (atomOwner ⟨286,by decide⟩) 0 (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) (⟨81,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n286_0_0v (by simp) n286_0_0t5
private theorem n286_0_0j6 : SpanFeatureComponent (atomOwner ⟨286,by decide⟩) 0 (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) (⟨81,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n286_0_0v (fun _ => activeSpan0) n286_0_0t6
private theorem n286_0_0j7 : SpanFeatureComponent (atomOwner ⟨286,by decide⟩) 0 (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) (⟨81,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n286_0_0v (by simp) n286_0_0t7
private theorem n286_0_0j8 : SpanFeatureComponent (atomOwner ⟨286,by decide⟩) 0 (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) (⟨81,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n286_0_0v (by simp) n286_0_0t8
private theorem n286_0_0j9 : SpanFeatureComponent (atomOwner ⟨286,by decide⟩) 0 (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) (⟨81,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n286_0_0v (by simp) n286_0_0t9
private theorem n286_0_0j4 : SpanFeatureComponent (atomOwner ⟨286,by decide⟩) 0 (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) (⟨81,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue286_valid endpointValue287_valid endpointPass286_4
private theorem n286_0_0j10 : SpanFeatureComponent (atomOwner ⟨286,by decide⟩) 0 (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) (⟨81,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue286_valid endpointValue287_valid endpointPass286_10
theorem atomReplay286 : Numerics.SpanFeatureBounds (atomOwner ⟨286,by decide⟩) (atomSpan ⟨286,by decide⟩) (atomLeft ⟨286,by decide⟩) (atomRight ⟨286,by decide⟩) := by
  have hs : atomSpan ⟨286,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨286,by decide⟩ = (⟨14249837,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨286,by decide⟩ = (⟨81,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n286_0_0j0
  · exact n286_0_0j1
  · exact n286_0_0j2
  · exact n286_0_0j3
  · exact n286_0_0j4
  · exact n286_0_0j5
  · exact n286_0_0j6
  · exact n286_0_0j7
  · exact n286_0_0j8
  · exact n286_0_0j9
  · exact n286_0_0j10
private theorem n287_0_0j0 : SpanFeatureComponent (atomOwner ⟨287,by decide⟩) 0 (⟨81,51200,by decide,by decide⟩ : ℚ) (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n287_0_0v (by simp) n287_0_0t0
private theorem n287_0_0j1 : SpanFeatureComponent (atomOwner ⟨287,by decide⟩) 0 (⟨81,51200,by decide,by decide⟩ : ℚ) (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n287_0_0v (by simp) n287_0_0t1
private theorem n287_0_0j2 : SpanFeatureComponent (atomOwner ⟨287,by decide⟩) 0 (⟨81,51200,by decide,by decide⟩ : ℚ) (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n287_0_0v (by simp) n287_0_0t2
private theorem n287_0_0j3 : SpanFeatureComponent (atomOwner ⟨287,by decide⟩) 0 (⟨81,51200,by decide,by decide⟩ : ℚ) (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n287_0_0v (by simp) n287_0_0t3
private theorem n287_0_0j5 : SpanFeatureComponent (atomOwner ⟨287,by decide⟩) 0 (⟨81,51200,by decide,by decide⟩ : ℚ) (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n287_0_0v (by simp) n287_0_0t5
private theorem n287_0_0j6 : SpanFeatureComponent (atomOwner ⟨287,by decide⟩) 0 (⟨81,51200,by decide,by decide⟩ : ℚ) (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n287_0_0v (fun _ => activeSpan0) n287_0_0t6
private theorem n287_0_0j7 : SpanFeatureComponent (atomOwner ⟨287,by decide⟩) 0 (⟨81,51200,by decide,by decide⟩ : ℚ) (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n287_0_0v (by simp) n287_0_0t7
private theorem n287_0_0j8 : SpanFeatureComponent (atomOwner ⟨287,by decide⟩) 0 (⟨81,51200,by decide,by decide⟩ : ℚ) (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n287_0_0v (by simp) n287_0_0t8
private theorem n287_0_0j9 : SpanFeatureComponent (atomOwner ⟨287,by decide⟩) 0 (⟨81,51200,by decide,by decide⟩ : ℚ) (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n287_0_0v (by simp) n287_0_0t9
private theorem n287_0_0j4 : SpanFeatureComponent (atomOwner ⟨287,by decide⟩) 0 (⟨81,51200,by decide,by decide⟩ : ℚ) (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue287_valid endpointValue288_valid endpointPass287_4
private theorem n287_0_0j10 : SpanFeatureComponent (atomOwner ⟨287,by decide⟩) 0 (⟨81,51200,by decide,by decide⟩ : ℚ) (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue287_valid endpointValue288_valid endpointPass287_10
theorem atomReplay287 : Numerics.SpanFeatureBounds (atomOwner ⟨287,by decide⟩) (atomSpan ⟨287,by decide⟩) (atomLeft ⟨287,by decide⟩) (atomRight ⟨287,by decide⟩) := by
  have hs : atomSpan ⟨287,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨287,by decide⟩ = (⟨81,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨287,by decide⟩ = (⟨72078623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n287_0_0j0
  · exact n287_0_0j1
  · exact n287_0_0j2
  · exact n287_0_0j3
  · exact n287_0_0j4
  · exact n287_0_0j5
  · exact n287_0_0j6
  · exact n287_0_0j7
  · exact n287_0_0j8
  · exact n287_0_0j9
  · exact n287_0_0j10

theorem replayPart8 : CoversIndices AtomReplayed 256 288 := by
  refine coversIndices_of_fin (P := AtomReplayed) 256 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay256
  · intro h
    exact atomReplay257
  · intro h
    exact atomReplay258
  · intro h
    exact atomReplay259
  · intro h
    exact atomReplay260
  · intro h
    exact atomReplay261
  · intro h
    exact atomReplay262
  · intro h
    exact atomReplay263
  · intro h
    exact atomReplay264
  · intro h
    exact atomReplay265
  · intro h
    exact atomReplay266
  · intro h
    exact atomReplay267
  · intro h
    exact atomReplay268
  · intro h
    exact atomReplay269
  · intro h
    exact atomReplay270
  · intro h
    exact atomReplay271
  · intro h
    exact atomReplay272
  · intro h
    exact atomReplay273
  · intro h
    exact atomReplay274
  · intro h
    exact atomReplay275
  · intro h
    exact atomReplay276
  · intro h
    exact atomReplay277
  · intro h
    exact atomReplay278
  · intro h
    exact atomReplay279
  · intro h
    exact atomReplay280
  · intro h
    exact atomReplay281
  · intro h
    exact atomReplay282
  · intro h
    exact atomReplay283
  · intro h
    exact atomReplay284
  · intro h
    exact atomReplay285
  · intro h
    exact atomReplay286
  · intro h
    exact atomReplay287
end Frankl.CertificateFeature
