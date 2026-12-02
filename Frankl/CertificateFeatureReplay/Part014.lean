import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part014
import Frankl.CertificateFeatureReplay.Part012
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n448_0_0j0 : SpanFeatureComponent (atomOwner ⟨448,by decide⟩) 0 (⟨819013,226492416,by decide,by decide⟩ : ℚ) (⟨11907,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n448_0_0v (by simp) n448_0_0t0
private theorem n448_0_0j1 : SpanFeatureComponent (atomOwner ⟨448,by decide⟩) 0 (⟨819013,226492416,by decide,by decide⟩ : ℚ) (⟨11907,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n448_0_0v (by simp) n448_0_0t1
private theorem n448_0_0j2 : SpanFeatureComponent (atomOwner ⟨448,by decide⟩) 0 (⟨819013,226492416,by decide,by decide⟩ : ℚ) (⟨11907,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n448_0_0v (by simp) n448_0_0t2
private theorem n448_0_0j3 : SpanFeatureComponent (atomOwner ⟨448,by decide⟩) 0 (⟨819013,226492416,by decide,by decide⟩ : ℚ) (⟨11907,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n448_0_0v (by simp) n448_0_0t3
private theorem n448_0_0j5 : SpanFeatureComponent (atomOwner ⟨448,by decide⟩) 0 (⟨819013,226492416,by decide,by decide⟩ : ℚ) (⟨11907,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n448_0_0v (by simp) n448_0_0t5
private theorem n448_0_0j6 : SpanFeatureComponent (atomOwner ⟨448,by decide⟩) 0 (⟨819013,226492416,by decide,by decide⟩ : ℚ) (⟨11907,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n448_0_0v (fun _ => activeSpan0) n448_0_0t6
private theorem n448_0_0j7 : SpanFeatureComponent (atomOwner ⟨448,by decide⟩) 0 (⟨819013,226492416,by decide,by decide⟩ : ℚ) (⟨11907,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n448_0_0v (by simp) n448_0_0t7
private theorem n448_0_0j8 : SpanFeatureComponent (atomOwner ⟨448,by decide⟩) 0 (⟨819013,226492416,by decide,by decide⟩ : ℚ) (⟨11907,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n448_0_0v (by simp) n448_0_0t8
private theorem n448_0_0j9 : SpanFeatureComponent (atomOwner ⟨448,by decide⟩) 0 (⟨819013,226492416,by decide,by decide⟩ : ℚ) (⟨11907,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n448_0_0v (by simp) n448_0_0t9
private theorem n448_0_0j4 : SpanFeatureComponent (atomOwner ⟨448,by decide⟩) 0 (⟨819013,226492416,by decide,by decide⟩ : ℚ) (⟨11907,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue448_valid endpointValue449_valid endpointPass448_4
private theorem n448_0_0j10 : SpanFeatureComponent (atomOwner ⟨448,by decide⟩) 0 (⟨819013,226492416,by decide,by decide⟩ : ℚ) (⟨11907,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue448_valid endpointValue449_valid endpointPass448_10
theorem atomReplay448 : Numerics.SpanFeatureBounds (atomOwner ⟨448,by decide⟩) (atomSpan ⟨448,by decide⟩) (atomLeft ⟨448,by decide⟩) (atomRight ⟨448,by decide⟩) := by
  have hs : atomSpan ⟨448,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨448,by decide⟩ = (⟨819013,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨448,by decide⟩ = (⟨11907,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n448_0_0j0
  · exact n448_0_0j1
  · exact n448_0_0j2
  · exact n448_0_0j3
  · exact n448_0_0j4
  · exact n448_0_0j5
  · exact n448_0_0j6
  · exact n448_0_0j7
  · exact n448_0_0j8
  · exact n448_0_0j9
  · exact n448_0_0j10
private theorem n449_0_0j0 : SpanFeatureComponent (atomOwner ⟨449,by decide⟩) 0 (⟨11907,3276800,by decide,by decide⟩ : ℚ) (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n449_0_0v (by simp) n449_0_0t0
private theorem n449_0_0j1 : SpanFeatureComponent (atomOwner ⟨449,by decide⟩) 0 (⟨11907,3276800,by decide,by decide⟩ : ℚ) (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n449_0_0v (by simp) n449_0_0t1
private theorem n449_0_0j2 : SpanFeatureComponent (atomOwner ⟨449,by decide⟩) 0 (⟨11907,3276800,by decide,by decide⟩ : ℚ) (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n449_0_0v (by simp) n449_0_0t2
private theorem n449_0_0j3 : SpanFeatureComponent (atomOwner ⟨449,by decide⟩) 0 (⟨11907,3276800,by decide,by decide⟩ : ℚ) (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n449_0_0v (by simp) n449_0_0t3
private theorem n449_0_0j5 : SpanFeatureComponent (atomOwner ⟨449,by decide⟩) 0 (⟨11907,3276800,by decide,by decide⟩ : ℚ) (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n449_0_0v (by simp) n449_0_0t5
private theorem n449_0_0j6 : SpanFeatureComponent (atomOwner ⟨449,by decide⟩) 0 (⟨11907,3276800,by decide,by decide⟩ : ℚ) (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n449_0_0v (fun _ => activeSpan0) n449_0_0t6
private theorem n449_0_0j7 : SpanFeatureComponent (atomOwner ⟨449,by decide⟩) 0 (⟨11907,3276800,by decide,by decide⟩ : ℚ) (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n449_0_0v (by simp) n449_0_0t7
private theorem n449_0_0j8 : SpanFeatureComponent (atomOwner ⟨449,by decide⟩) 0 (⟨11907,3276800,by decide,by decide⟩ : ℚ) (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n449_0_0v (by simp) n449_0_0t8
private theorem n449_0_0j9 : SpanFeatureComponent (atomOwner ⟨449,by decide⟩) 0 (⟨11907,3276800,by decide,by decide⟩ : ℚ) (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n449_0_0v (by simp) n449_0_0t9
private theorem n449_0_0j4 : SpanFeatureComponent (atomOwner ⟨449,by decide⟩) 0 (⟨11907,3276800,by decide,by decide⟩ : ℚ) (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue449_valid endpointValue450_valid endpointPass449_4
private theorem n449_0_0j10 : SpanFeatureComponent (atomOwner ⟨449,by decide⟩) 0 (⟨11907,3276800,by decide,by decide⟩ : ℚ) (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue449_valid endpointValue450_valid endpointPass449_10
theorem atomReplay449 : Numerics.SpanFeatureBounds (atomOwner ⟨449,by decide⟩) (atomSpan ⟨449,by decide⟩) (atomLeft ⟨449,by decide⟩) (atomRight ⟨449,by decide⟩) := by
  have hs : atomSpan ⟨449,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨449,by decide⟩ = (⟨11907,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨449,by decide⟩ = (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n449_0_0j0
  · exact n449_0_0j1
  · exact n449_0_0j2
  · exact n449_0_0j3
  · exact n449_0_0j4
  · exact n449_0_0j5
  · exact n449_0_0j6
  · exact n449_0_0j7
  · exact n449_0_0j8
  · exact n449_0_0j9
  · exact n449_0_0j10
private theorem n450_0_0j0 : SpanFeatureComponent (atomOwner ⟨450,by decide⟩) 0 (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) (⟨2596769,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n450_0_0v (by simp) n450_0_0t0
private theorem n450_0_0j1 : SpanFeatureComponent (atomOwner ⟨450,by decide⟩) 0 (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) (⟨2596769,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n450_0_0v (by simp) n450_0_0t1
private theorem n450_0_0j2 : SpanFeatureComponent (atomOwner ⟨450,by decide⟩) 0 (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) (⟨2596769,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n450_0_0v (by simp) n450_0_0t2
private theorem n450_0_0j3 : SpanFeatureComponent (atomOwner ⟨450,by decide⟩) 0 (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) (⟨2596769,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n450_0_0v (by simp) n450_0_0t3
private theorem n450_0_0j5 : SpanFeatureComponent (atomOwner ⟨450,by decide⟩) 0 (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) (⟨2596769,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n450_0_0v (by simp) n450_0_0t5
private theorem n450_0_0j6 : SpanFeatureComponent (atomOwner ⟨450,by decide⟩) 0 (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) (⟨2596769,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n450_0_0v (fun _ => activeSpan0) n450_0_0t6
private theorem n450_0_0j7 : SpanFeatureComponent (atomOwner ⟨450,by decide⟩) 0 (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) (⟨2596769,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n450_0_0v (by simp) n450_0_0t7
private theorem n450_0_0j8 : SpanFeatureComponent (atomOwner ⟨450,by decide⟩) 0 (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) (⟨2596769,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n450_0_0v (by simp) n450_0_0t8
private theorem n450_0_0j9 : SpanFeatureComponent (atomOwner ⟨450,by decide⟩) 0 (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) (⟨2596769,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n450_0_0v (by simp) n450_0_0t9
private theorem n450_0_0j4 : SpanFeatureComponent (atomOwner ⟨450,by decide⟩) 0 (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) (⟨2596769,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue450_valid endpointValue451_valid endpointPass450_4
private theorem n450_0_0j10 : SpanFeatureComponent (atomOwner ⟨450,by decide⟩) 0 (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) (⟨2596769,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue450_valid endpointValue451_valid endpointPass450_10
theorem atomReplay450 : Numerics.SpanFeatureBounds (atomOwner ⟨450,by decide⟩) (atomSpan ⟨450,by decide⟩) (atomLeft ⟨450,by decide⟩) (atomRight ⟨450,by decide⟩) := by
  have hs : atomSpan ⟨450,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨450,by decide⟩ = (⟨20674907,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨450,by decide⟩ = (⟨2596769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n450_0_0j0
  · exact n450_0_0j1
  · exact n450_0_0j2
  · exact n450_0_0j3
  · exact n450_0_0j4
  · exact n450_0_0j5
  · exact n450_0_0j6
  · exact n450_0_0j7
  · exact n450_0_0j8
  · exact n450_0_0j9
  · exact n450_0_0j10
private theorem n451_0_0j0 : SpanFeatureComponent (atomOwner ⟨451,by decide⟩) 0 (⟨2596769,707788800,by decide,by decide⟩ : ℚ) (⟨30923,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n451_0_0v (by simp) n451_0_0t0
private theorem n451_0_0j1 : SpanFeatureComponent (atomOwner ⟨451,by decide⟩) 0 (⟨2596769,707788800,by decide,by decide⟩ : ℚ) (⟨30923,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n451_0_0v (by simp) n451_0_0t1
private theorem n451_0_0j2 : SpanFeatureComponent (atomOwner ⟨451,by decide⟩) 0 (⟨2596769,707788800,by decide,by decide⟩ : ℚ) (⟨30923,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n451_0_0v (by simp) n451_0_0t2
private theorem n451_0_0j3 : SpanFeatureComponent (atomOwner ⟨451,by decide⟩) 0 (⟨2596769,707788800,by decide,by decide⟩ : ℚ) (⟨30923,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n451_0_0v (by simp) n451_0_0t3
private theorem n451_0_0j5 : SpanFeatureComponent (atomOwner ⟨451,by decide⟩) 0 (⟨2596769,707788800,by decide,by decide⟩ : ℚ) (⟨30923,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n451_0_0v (by simp) n451_0_0t5
private theorem n451_0_0j6 : SpanFeatureComponent (atomOwner ⟨451,by decide⟩) 0 (⟨2596769,707788800,by decide,by decide⟩ : ℚ) (⟨30923,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n451_0_0v (fun _ => activeSpan0) n451_0_0t6
private theorem n451_0_0j7 : SpanFeatureComponent (atomOwner ⟨451,by decide⟩) 0 (⟨2596769,707788800,by decide,by decide⟩ : ℚ) (⟨30923,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n451_0_0v (by simp) n451_0_0t7
private theorem n451_0_0j8 : SpanFeatureComponent (atomOwner ⟨451,by decide⟩) 0 (⟨2596769,707788800,by decide,by decide⟩ : ℚ) (⟨30923,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n451_0_0v (by simp) n451_0_0t8
private theorem n451_0_0j9 : SpanFeatureComponent (atomOwner ⟨451,by decide⟩) 0 (⟨2596769,707788800,by decide,by decide⟩ : ℚ) (⟨30923,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n451_0_0v (by simp) n451_0_0t9
private theorem n451_0_0j4 : SpanFeatureComponent (atomOwner ⟨451,by decide⟩) 0 (⟨2596769,707788800,by decide,by decide⟩ : ℚ) (⟨30923,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue451_valid endpointValue452_valid endpointPass451_4
private theorem n451_0_0j10 : SpanFeatureComponent (atomOwner ⟨451,by decide⟩) 0 (⟨2596769,707788800,by decide,by decide⟩ : ℚ) (⟨30923,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue451_valid endpointValue452_valid endpointPass451_10
theorem atomReplay451 : Numerics.SpanFeatureBounds (atomOwner ⟨451,by decide⟩) (atomSpan ⟨451,by decide⟩) (atomLeft ⟨451,by decide⟩) (atomRight ⟨451,by decide⟩) := by
  have hs : atomSpan ⟨451,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨451,by decide⟩ = (⟨2596769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨451,by decide⟩ = (⟨30923,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n451_0_0j0
  · exact n451_0_0j1
  · exact n451_0_0j2
  · exact n451_0_0j3
  · exact n451_0_0j4
  · exact n451_0_0j5
  · exact n451_0_0j6
  · exact n451_0_0j7
  · exact n451_0_0j8
  · exact n451_0_0j9
  · exact n451_0_0j10
private theorem n452_0_0j0 : SpanFeatureComponent (atomOwner ⟨452,by decide⟩) 0 (⟨30923,8388608,by decide,by decide⟩ : ℚ) (⟨1,270,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n452_0_0v (by simp) n452_0_0t0
private theorem n452_0_0j1 : SpanFeatureComponent (atomOwner ⟨452,by decide⟩) 0 (⟨30923,8388608,by decide,by decide⟩ : ℚ) (⟨1,270,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n452_0_0v (by simp) n452_0_0t1
private theorem n452_0_0j2 : SpanFeatureComponent (atomOwner ⟨452,by decide⟩) 0 (⟨30923,8388608,by decide,by decide⟩ : ℚ) (⟨1,270,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n452_0_0v (by simp) n452_0_0t2
private theorem n452_0_0j3 : SpanFeatureComponent (atomOwner ⟨452,by decide⟩) 0 (⟨30923,8388608,by decide,by decide⟩ : ℚ) (⟨1,270,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n452_0_0v (by simp) n452_0_0t3
private theorem n452_0_0j5 : SpanFeatureComponent (atomOwner ⟨452,by decide⟩) 0 (⟨30923,8388608,by decide,by decide⟩ : ℚ) (⟨1,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n452_0_0v (by simp) n452_0_0t5
private theorem n452_0_0j6 : SpanFeatureComponent (atomOwner ⟨452,by decide⟩) 0 (⟨30923,8388608,by decide,by decide⟩ : ℚ) (⟨1,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n452_0_0v (fun _ => activeSpan0) n452_0_0t6
private theorem n452_0_0j7 : SpanFeatureComponent (atomOwner ⟨452,by decide⟩) 0 (⟨30923,8388608,by decide,by decide⟩ : ℚ) (⟨1,270,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n452_0_0v (by simp) n452_0_0t7
private theorem n452_0_0j8 : SpanFeatureComponent (atomOwner ⟨452,by decide⟩) 0 (⟨30923,8388608,by decide,by decide⟩ : ℚ) (⟨1,270,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n452_0_0v (by simp) n452_0_0t8
private theorem n452_0_0j9 : SpanFeatureComponent (atomOwner ⟨452,by decide⟩) 0 (⟨30923,8388608,by decide,by decide⟩ : ℚ) (⟨1,270,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n452_0_0v (by simp) n452_0_0t9
private theorem n452_0_0j4 : SpanFeatureComponent (atomOwner ⟨452,by decide⟩) 0 (⟨30923,8388608,by decide,by decide⟩ : ℚ) (⟨1,270,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue452_valid endpointValue453_valid endpointPass452_4
private theorem n452_0_0j10 : SpanFeatureComponent (atomOwner ⟨452,by decide⟩) 0 (⟨30923,8388608,by decide,by decide⟩ : ℚ) (⟨1,270,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue452_valid endpointValue453_valid endpointPass452_10
theorem atomReplay452 : Numerics.SpanFeatureBounds (atomOwner ⟨452,by decide⟩) (atomSpan ⟨452,by decide⟩) (atomLeft ⟨452,by decide⟩) (atomRight ⟨452,by decide⟩) := by
  have hs : atomSpan ⟨452,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨452,by decide⟩ = (⟨30923,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨452,by decide⟩ = (⟨1,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n452_0_0j0
  · exact n452_0_0j1
  · exact n452_0_0j2
  · exact n452_0_0j3
  · exact n452_0_0j4
  · exact n452_0_0j5
  · exact n452_0_0j6
  · exact n452_0_0j7
  · exact n452_0_0j8
  · exact n452_0_0j9
  · exact n452_0_0j10
private theorem n453_0_0j0 : SpanFeatureComponent (atomOwner ⟨453,by decide⟩) 0 (⟨1,270,by decide,by decide⟩ : ℚ) (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n453_0_0v (by simp) n453_0_0t0
private theorem n453_0_0j1 : SpanFeatureComponent (atomOwner ⟨453,by decide⟩) 0 (⟨1,270,by decide,by decide⟩ : ℚ) (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n453_0_0v (by simp) n453_0_0t1
private theorem n453_0_0j2 : SpanFeatureComponent (atomOwner ⟨453,by decide⟩) 0 (⟨1,270,by decide,by decide⟩ : ℚ) (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n453_0_0v (by simp) n453_0_0t2
private theorem n453_0_0j3 : SpanFeatureComponent (atomOwner ⟨453,by decide⟩) 0 (⟨1,270,by decide,by decide⟩ : ℚ) (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n453_0_0v (by simp) n453_0_0t3
private theorem n453_0_0j5 : SpanFeatureComponent (atomOwner ⟨453,by decide⟩) 0 (⟨1,270,by decide,by decide⟩ : ℚ) (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n453_0_0v (by simp) n453_0_0t5
private theorem n453_0_0j6 : SpanFeatureComponent (atomOwner ⟨453,by decide⟩) 0 (⟨1,270,by decide,by decide⟩ : ℚ) (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n453_0_0v (fun _ => activeSpan0) n453_0_0t6
private theorem n453_0_0j7 : SpanFeatureComponent (atomOwner ⟨453,by decide⟩) 0 (⟨1,270,by decide,by decide⟩ : ℚ) (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n453_0_0v (by simp) n453_0_0t7
private theorem n453_0_0j8 : SpanFeatureComponent (atomOwner ⟨453,by decide⟩) 0 (⟨1,270,by decide,by decide⟩ : ℚ) (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n453_0_0v (by simp) n453_0_0t8
private theorem n453_0_0j9 : SpanFeatureComponent (atomOwner ⟨453,by decide⟩) 0 (⟨1,270,by decide,by decide⟩ : ℚ) (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n453_0_0v (by simp) n453_0_0t9
private theorem n453_0_0j4 : SpanFeatureComponent (atomOwner ⟨453,by decide⟩) 0 (⟨1,270,by decide,by decide⟩ : ℚ) (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue453_valid endpointValue454_valid endpointPass453_4
private theorem n453_0_0j10 : SpanFeatureComponent (atomOwner ⟨453,by decide⟩) 0 (⟨1,270,by decide,by decide⟩ : ℚ) (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue453_valid endpointValue454_valid endpointPass453_10
theorem atomReplay453 : Numerics.SpanFeatureBounds (atomOwner ⟨453,by decide⟩) (atomSpan ⟨453,by decide⟩) (atomLeft ⟨453,by decide⟩) (atomRight ⟨453,by decide⟩) := by
  have hs : atomSpan ⟨453,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨453,by decide⟩ = (⟨1,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨453,by decide⟩ = (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n453_0_0j0
  · exact n453_0_0j1
  · exact n453_0_0j2
  · exact n453_0_0j3
  · exact n453_0_0j4
  · exact n453_0_0j5
  · exact n453_0_0j6
  · exact n453_0_0j7
  · exact n453_0_0j8
  · exact n453_0_0j9
  · exact n453_0_0j10
private theorem n454_0_0j0 : SpanFeatureComponent (atomOwner ⟨454,by decide⟩) 0 (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) (⟨97997,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n454_0_0v (by simp) n454_0_0t0
private theorem n454_0_0j1 : SpanFeatureComponent (atomOwner ⟨454,by decide⟩) 0 (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) (⟨97997,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n454_0_0v (by simp) n454_0_0t1
private theorem n454_0_0j2 : SpanFeatureComponent (atomOwner ⟨454,by decide⟩) 0 (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) (⟨97997,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n454_0_0v (by simp) n454_0_0t2
private theorem n454_0_0j3 : SpanFeatureComponent (atomOwner ⟨454,by decide⟩) 0 (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) (⟨97997,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n454_0_0v (by simp) n454_0_0t3
private theorem n454_0_0j5 : SpanFeatureComponent (atomOwner ⟨454,by decide⟩) 0 (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) (⟨97997,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n454_0_0v (by simp) n454_0_0t5
private theorem n454_0_0j6 : SpanFeatureComponent (atomOwner ⟨454,by decide⟩) 0 (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) (⟨97997,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n454_0_0v (fun _ => activeSpan0) n454_0_0t6
private theorem n454_0_0j7 : SpanFeatureComponent (atomOwner ⟨454,by decide⟩) 0 (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) (⟨97997,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n454_0_0v (by simp) n454_0_0t7
private theorem n454_0_0j8 : SpanFeatureComponent (atomOwner ⟨454,by decide⟩) 0 (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) (⟨97997,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n454_0_0v (by simp) n454_0_0t8
private theorem n454_0_0j9 : SpanFeatureComponent (atomOwner ⟨454,by decide⟩) 0 (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) (⟨97997,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n454_0_0v (by simp) n454_0_0t9
private theorem n454_0_0j4 : SpanFeatureComponent (atomOwner ⟨454,by decide⟩) 0 (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) (⟨97997,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue454_valid endpointValue455_valid endpointPass454_4
private theorem n454_0_0j10 : SpanFeatureComponent (atomOwner ⟨454,by decide⟩) 0 (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) (⟨97997,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue454_valid endpointValue455_valid endpointPass454_10
theorem atomReplay454 : Numerics.SpanFeatureBounds (atomOwner ⟨454,by decide⟩) (atomSpan ⟨454,by decide⟩) (atomLeft ⟨454,by decide⟩) (atomRight ⟨454,by decide⟩) := by
  have hs : atomSpan ⟨454,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨454,by decide⟩ = (⟨21069631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨454,by decide⟩ = (⟨97997,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n454_0_0j0
  · exact n454_0_0j1
  · exact n454_0_0j2
  · exact n454_0_0j3
  · exact n454_0_0j4
  · exact n454_0_0j5
  · exact n454_0_0j6
  · exact n454_0_0j7
  · exact n454_0_0j8
  · exact n454_0_0j9
  · exact n454_0_0j10
private theorem n455_0_0j0 : SpanFeatureComponent (atomOwner ⟨455,by decide⟩) 0 (⟨97997,26214400,by decide,by decide⟩ : ℚ) (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n455_0_0v (by simp) n455_0_0t0
private theorem n455_0_0j1 : SpanFeatureComponent (atomOwner ⟨455,by decide⟩) 0 (⟨97997,26214400,by decide,by decide⟩ : ℚ) (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n455_0_0v (by simp) n455_0_0t1
private theorem n455_0_0j2 : SpanFeatureComponent (atomOwner ⟨455,by decide⟩) 0 (⟨97997,26214400,by decide,by decide⟩ : ℚ) (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n455_0_0v (by simp) n455_0_0t2
private theorem n455_0_0j3 : SpanFeatureComponent (atomOwner ⟨455,by decide⟩) 0 (⟨97997,26214400,by decide,by decide⟩ : ℚ) (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n455_0_0v (by simp) n455_0_0t3
private theorem n455_0_0j5 : SpanFeatureComponent (atomOwner ⟨455,by decide⟩) 0 (⟨97997,26214400,by decide,by decide⟩ : ℚ) (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n455_0_0v (by simp) n455_0_0t5
private theorem n455_0_0j6 : SpanFeatureComponent (atomOwner ⟨455,by decide⟩) 0 (⟨97997,26214400,by decide,by decide⟩ : ℚ) (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n455_0_0v (fun _ => activeSpan0) n455_0_0t6
private theorem n455_0_0j7 : SpanFeatureComponent (atomOwner ⟨455,by decide⟩) 0 (⟨97997,26214400,by decide,by decide⟩ : ℚ) (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n455_0_0v (by simp) n455_0_0t7
private theorem n455_0_0j8 : SpanFeatureComponent (atomOwner ⟨455,by decide⟩) 0 (⟨97997,26214400,by decide,by decide⟩ : ℚ) (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n455_0_0v (by simp) n455_0_0t8
private theorem n455_0_0j9 : SpanFeatureComponent (atomOwner ⟨455,by decide⟩) 0 (⟨97997,26214400,by decide,by decide⟩ : ℚ) (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n455_0_0v (by simp) n455_0_0t9
private theorem n455_0_0j4 : SpanFeatureComponent (atomOwner ⟨455,by decide⟩) 0 (⟨97997,26214400,by decide,by decide⟩ : ℚ) (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue455_valid endpointValue456_valid endpointPass455_4
private theorem n455_0_0j10 : SpanFeatureComponent (atomOwner ⟨455,by decide⟩) 0 (⟨97997,26214400,by decide,by decide⟩ : ℚ) (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue455_valid endpointValue456_valid endpointPass455_10
theorem atomReplay455 : Numerics.SpanFeatureBounds (atomOwner ⟨455,by decide⟩) (atomSpan ⟨455,by decide⟩) (atomLeft ⟨455,by decide⟩) (atomRight ⟨455,by decide⟩) := by
  have hs : atomSpan ⟨455,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨455,by decide⟩ = (⟨97997,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨455,by decide⟩ = (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n455_0_0j0
  · exact n455_0_0j1
  · exact n455_0_0j2
  · exact n455_0_0j3
  · exact n455_0_0j4
  · exact n455_0_0j5
  · exact n455_0_0j6
  · exact n455_0_0j7
  · exact n455_0_0j8
  · exact n455_0_0j9
  · exact n455_0_0j10
private theorem n456_0_0j0 : SpanFeatureComponent (atomOwner ⟨456,by decide⟩) 0 (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) (⟨13351,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n456_0_0v (by simp) n456_0_0t0
private theorem n456_0_0j1 : SpanFeatureComponent (atomOwner ⟨456,by decide⟩) 0 (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) (⟨13351,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n456_0_0v (by simp) n456_0_0t1
private theorem n456_0_0j2 : SpanFeatureComponent (atomOwner ⟨456,by decide⟩) 0 (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) (⟨13351,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n456_0_0v (by simp) n456_0_0t2
private theorem n456_0_0j3 : SpanFeatureComponent (atomOwner ⟨456,by decide⟩) 0 (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) (⟨13351,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n456_0_0v (by simp) n456_0_0t3
private theorem n456_0_0j5 : SpanFeatureComponent (atomOwner ⟨456,by decide⟩) 0 (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) (⟨13351,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n456_0_0v (by simp) n456_0_0t5
private theorem n456_0_0j6 : SpanFeatureComponent (atomOwner ⟨456,by decide⟩) 0 (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) (⟨13351,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n456_0_0v (fun _ => activeSpan0) n456_0_0t6
private theorem n456_0_0j7 : SpanFeatureComponent (atomOwner ⟨456,by decide⟩) 0 (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) (⟨13351,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n456_0_0v (by simp) n456_0_0t7
private theorem n456_0_0j8 : SpanFeatureComponent (atomOwner ⟨456,by decide⟩) 0 (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) (⟨13351,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n456_0_0v (by simp) n456_0_0t8
private theorem n456_0_0j9 : SpanFeatureComponent (atomOwner ⟨456,by decide⟩) 0 (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) (⟨13351,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n456_0_0v (by simp) n456_0_0t9
private theorem n456_0_0j4 : SpanFeatureComponent (atomOwner ⟨456,by decide⟩) 0 (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) (⟨13351,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue456_valid endpointValue457_valid endpointPass456_4
private theorem n456_0_0j10 : SpanFeatureComponent (atomOwner ⟨456,by decide⟩) 0 (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) (⟨13351,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue456_valid endpointValue457_valid endpointPass456_10
theorem atomReplay456 : Numerics.SpanFeatureBounds (atomOwner ⟨456,by decide⟩) (atomSpan ⟨456,by decide⟩) (atomLeft ⟨456,by decide⟩) (atomRight ⟨456,by decide⟩) := by
  have hs : atomSpan ⟨456,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨456,by decide⟩ = (⟨21264677,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨456,by decide⟩ = (⟨13351,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n456_0_0j0
  · exact n456_0_0j1
  · exact n456_0_0j2
  · exact n456_0_0j3
  · exact n456_0_0j4
  · exact n456_0_0j5
  · exact n456_0_0j6
  · exact n456_0_0j7
  · exact n456_0_0j8
  · exact n456_0_0j9
  · exact n456_0_0j10
private theorem n457_0_0j0 : SpanFeatureComponent (atomOwner ⟨457,by decide⟩) 0 (⟨13351,3538944,by decide,by decide⟩ : ℚ) (⟨158949,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n457_0_0v (by simp) n457_0_0t0
private theorem n457_0_0j1 : SpanFeatureComponent (atomOwner ⟨457,by decide⟩) 0 (⟨13351,3538944,by decide,by decide⟩ : ℚ) (⟨158949,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n457_0_0v (by simp) n457_0_0t1
private theorem n457_0_0j2 : SpanFeatureComponent (atomOwner ⟨457,by decide⟩) 0 (⟨13351,3538944,by decide,by decide⟩ : ℚ) (⟨158949,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n457_0_0v (by simp) n457_0_0t2
private theorem n457_0_0j3 : SpanFeatureComponent (atomOwner ⟨457,by decide⟩) 0 (⟨13351,3538944,by decide,by decide⟩ : ℚ) (⟨158949,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n457_0_0v (by simp) n457_0_0t3
private theorem n457_0_0j5 : SpanFeatureComponent (atomOwner ⟨457,by decide⟩) 0 (⟨13351,3538944,by decide,by decide⟩ : ℚ) (⟨158949,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n457_0_0v (by simp) n457_0_0t5
private theorem n457_0_0j6 : SpanFeatureComponent (atomOwner ⟨457,by decide⟩) 0 (⟨13351,3538944,by decide,by decide⟩ : ℚ) (⟨158949,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n457_0_0v (fun _ => activeSpan0) n457_0_0t6
private theorem n457_0_0j7 : SpanFeatureComponent (atomOwner ⟨457,by decide⟩) 0 (⟨13351,3538944,by decide,by decide⟩ : ℚ) (⟨158949,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n457_0_0v (by simp) n457_0_0t7
private theorem n457_0_0j8 : SpanFeatureComponent (atomOwner ⟨457,by decide⟩) 0 (⟨13351,3538944,by decide,by decide⟩ : ℚ) (⟨158949,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n457_0_0v (by simp) n457_0_0t8
private theorem n457_0_0j9 : SpanFeatureComponent (atomOwner ⟨457,by decide⟩) 0 (⟨13351,3538944,by decide,by decide⟩ : ℚ) (⟨158949,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n457_0_0v (by simp) n457_0_0t9
private theorem n457_0_0j4 : SpanFeatureComponent (atomOwner ⟨457,by decide⟩) 0 (⟨13351,3538944,by decide,by decide⟩ : ℚ) (⟨158949,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue457_valid endpointValue458_valid endpointPass457_4
private theorem n457_0_0j10 : SpanFeatureComponent (atomOwner ⟨457,by decide⟩) 0 (⟨13351,3538944,by decide,by decide⟩ : ℚ) (⟨158949,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue457_valid endpointValue458_valid endpointPass457_10
theorem atomReplay457 : Numerics.SpanFeatureBounds (atomOwner ⟨457,by decide⟩) (atomSpan ⟨457,by decide⟩) (atomLeft ⟨457,by decide⟩) (atomRight ⟨457,by decide⟩) := by
  have hs : atomSpan ⟨457,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨457,by decide⟩ = (⟨13351,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨457,by decide⟩ = (⟨158949,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n457_0_0j0
  · exact n457_0_0j1
  · exact n457_0_0j2
  · exact n457_0_0j3
  · exact n457_0_0j4
  · exact n457_0_0j5
  · exact n457_0_0j6
  · exact n457_0_0j7
  · exact n457_0_0j8
  · exact n457_0_0j9
  · exact n457_0_0j10
private theorem n458_0_0j0 : SpanFeatureComponent (atomOwner ⟨458,by decide⟩) 0 (⟨158949,41943040,by decide,by decide⟩ : ℚ) (⟨2694277,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n458_0_0v (by simp) n458_0_0t0
private theorem n458_0_0j1 : SpanFeatureComponent (atomOwner ⟨458,by decide⟩) 0 (⟨158949,41943040,by decide,by decide⟩ : ℚ) (⟨2694277,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n458_0_0v (by simp) n458_0_0t1
private theorem n458_0_0j2 : SpanFeatureComponent (atomOwner ⟨458,by decide⟩) 0 (⟨158949,41943040,by decide,by decide⟩ : ℚ) (⟨2694277,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n458_0_0v (by simp) n458_0_0t2
private theorem n458_0_0j3 : SpanFeatureComponent (atomOwner ⟨458,by decide⟩) 0 (⟨158949,41943040,by decide,by decide⟩ : ℚ) (⟨2694277,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n458_0_0v (by simp) n458_0_0t3
private theorem n458_0_0j5 : SpanFeatureComponent (atomOwner ⟨458,by decide⟩) 0 (⟨158949,41943040,by decide,by decide⟩ : ℚ) (⟨2694277,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n458_0_0v (by simp) n458_0_0t5
private theorem n458_0_0j6 : SpanFeatureComponent (atomOwner ⟨458,by decide⟩) 0 (⟨158949,41943040,by decide,by decide⟩ : ℚ) (⟨2694277,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n458_0_0v (fun _ => activeSpan0) n458_0_0t6
private theorem n458_0_0j7 : SpanFeatureComponent (atomOwner ⟨458,by decide⟩) 0 (⟨158949,41943040,by decide,by decide⟩ : ℚ) (⟨2694277,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n458_0_0v (by simp) n458_0_0t7
private theorem n458_0_0j8 : SpanFeatureComponent (atomOwner ⟨458,by decide⟩) 0 (⟨158949,41943040,by decide,by decide⟩ : ℚ) (⟨2694277,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n458_0_0v (by simp) n458_0_0t8
private theorem n458_0_0j9 : SpanFeatureComponent (atomOwner ⟨458,by decide⟩) 0 (⟨158949,41943040,by decide,by decide⟩ : ℚ) (⟨2694277,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n458_0_0v (by simp) n458_0_0t9
private theorem n458_0_0j4 : SpanFeatureComponent (atomOwner ⟨458,by decide⟩) 0 (⟨158949,41943040,by decide,by decide⟩ : ℚ) (⟨2694277,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue458_valid endpointValue459_valid endpointPass458_4
private theorem n458_0_0j10 : SpanFeatureComponent (atomOwner ⟨458,by decide⟩) 0 (⟨158949,41943040,by decide,by decide⟩ : ℚ) (⟨2694277,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue458_valid endpointValue459_valid endpointPass458_10
theorem atomReplay458 : Numerics.SpanFeatureBounds (atomOwner ⟨458,by decide⟩) (atomSpan ⟨458,by decide⟩) (atomLeft ⟨458,by decide⟩) (atomRight ⟨458,by decide⟩) := by
  have hs : atomSpan ⟨458,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨458,by decide⟩ = (⟨158949,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨458,by decide⟩ = (⟨2694277,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n458_0_0j0
  · exact n458_0_0j1
  · exact n458_0_0j2
  · exact n458_0_0j3
  · exact n458_0_0j4
  · exact n458_0_0j5
  · exact n458_0_0j6
  · exact n458_0_0j7
  · exact n458_0_0j8
  · exact n458_0_0j9
  · exact n458_0_0j10
private theorem n459_0_0j0 : SpanFeatureComponent (atomOwner ⟨459,by decide⟩) 0 (⟨2694277,707788800,by decide,by decide⟩ : ℚ) (⟨1573,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n459_0_0v (by simp) n459_0_0t0
private theorem n459_0_0j1 : SpanFeatureComponent (atomOwner ⟨459,by decide⟩) 0 (⟨2694277,707788800,by decide,by decide⟩ : ℚ) (⟨1573,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n459_0_0v (by simp) n459_0_0t1
private theorem n459_0_0j2 : SpanFeatureComponent (atomOwner ⟨459,by decide⟩) 0 (⟨2694277,707788800,by decide,by decide⟩ : ℚ) (⟨1573,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n459_0_0v (by simp) n459_0_0t2
private theorem n459_0_0j3 : SpanFeatureComponent (atomOwner ⟨459,by decide⟩) 0 (⟨2694277,707788800,by decide,by decide⟩ : ℚ) (⟨1573,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n459_0_0v (by simp) n459_0_0t3
private theorem n459_0_0j5 : SpanFeatureComponent (atomOwner ⟨459,by decide⟩) 0 (⟨2694277,707788800,by decide,by decide⟩ : ℚ) (⟨1573,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n459_0_0v (by simp) n459_0_0t5
private theorem n459_0_0j6 : SpanFeatureComponent (atomOwner ⟨459,by decide⟩) 0 (⟨2694277,707788800,by decide,by decide⟩ : ℚ) (⟨1573,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n459_0_0v (fun _ => activeSpan0) n459_0_0t6
private theorem n459_0_0j7 : SpanFeatureComponent (atomOwner ⟨459,by decide⟩) 0 (⟨2694277,707788800,by decide,by decide⟩ : ℚ) (⟨1573,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n459_0_0v (by simp) n459_0_0t7
private theorem n459_0_0j8 : SpanFeatureComponent (atomOwner ⟨459,by decide⟩) 0 (⟨2694277,707788800,by decide,by decide⟩ : ℚ) (⟨1573,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n459_0_0v (by simp) n459_0_0t8
private theorem n459_0_0j9 : SpanFeatureComponent (atomOwner ⟨459,by decide⟩) 0 (⟨2694277,707788800,by decide,by decide⟩ : ℚ) (⟨1573,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n459_0_0v (by simp) n459_0_0t9
private theorem n459_0_0j4 : SpanFeatureComponent (atomOwner ⟨459,by decide⟩) 0 (⟨2694277,707788800,by decide,by decide⟩ : ℚ) (⟨1573,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue459_valid endpointValue460_valid endpointPass459_4
private theorem n459_0_0j10 : SpanFeatureComponent (atomOwner ⟨459,by decide⟩) 0 (⟨2694277,707788800,by decide,by decide⟩ : ℚ) (⟨1573,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue459_valid endpointValue460_valid endpointPass459_10
theorem atomReplay459 : Numerics.SpanFeatureBounds (atomOwner ⟨459,by decide⟩) (atomSpan ⟨459,by decide⟩) (atomLeft ⟨459,by decide⟩) (atomRight ⟨459,by decide⟩) := by
  have hs : atomSpan ⟨459,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨459,by decide⟩ = (⟨2694277,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨459,by decide⟩ = (⟨1573,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n459_0_0j0
  · exact n459_0_0j1
  · exact n459_0_0j2
  · exact n459_0_0j3
  · exact n459_0_0j4
  · exact n459_0_0j5
  · exact n459_0_0j6
  · exact n459_0_0j7
  · exact n459_0_0j8
  · exact n459_0_0j9
  · exact n459_0_0j10
private theorem n460_0_0j0 : SpanFeatureComponent (atomOwner ⟨460,by decide⟩) 0 (⟨1573,409600,by decide,by decide⟩ : ℚ) (⟨548359,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n460_0_0v (by simp) n460_0_0t0
private theorem n460_0_0j1 : SpanFeatureComponent (atomOwner ⟨460,by decide⟩) 0 (⟨1573,409600,by decide,by decide⟩ : ℚ) (⟨548359,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n460_0_0v (by simp) n460_0_0t1
private theorem n460_0_0j2 : SpanFeatureComponent (atomOwner ⟨460,by decide⟩) 0 (⟨1573,409600,by decide,by decide⟩ : ℚ) (⟨548359,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n460_0_0v (by simp) n460_0_0t2
private theorem n460_0_0j3 : SpanFeatureComponent (atomOwner ⟨460,by decide⟩) 0 (⟨1573,409600,by decide,by decide⟩ : ℚ) (⟨548359,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n460_0_0v (by simp) n460_0_0t3
private theorem n460_0_0j5 : SpanFeatureComponent (atomOwner ⟨460,by decide⟩) 0 (⟨1573,409600,by decide,by decide⟩ : ℚ) (⟨548359,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n460_0_0v (by simp) n460_0_0t5
private theorem n460_0_0j6 : SpanFeatureComponent (atomOwner ⟨460,by decide⟩) 0 (⟨1573,409600,by decide,by decide⟩ : ℚ) (⟨548359,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n460_0_0v (fun _ => activeSpan0) n460_0_0t6
private theorem n460_0_0j7 : SpanFeatureComponent (atomOwner ⟨460,by decide⟩) 0 (⟨1573,409600,by decide,by decide⟩ : ℚ) (⟨548359,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n460_0_0v (by simp) n460_0_0t7
private theorem n460_0_0j8 : SpanFeatureComponent (atomOwner ⟨460,by decide⟩) 0 (⟨1573,409600,by decide,by decide⟩ : ℚ) (⟨548359,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n460_0_0v (by simp) n460_0_0t8
private theorem n460_0_0j9 : SpanFeatureComponent (atomOwner ⟨460,by decide⟩) 0 (⟨1573,409600,by decide,by decide⟩ : ℚ) (⟨548359,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n460_0_0v (by simp) n460_0_0t9
private theorem n460_0_0j4 : SpanFeatureComponent (atomOwner ⟨460,by decide⟩) 0 (⟨1573,409600,by decide,by decide⟩ : ℚ) (⟨548359,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue460_valid endpointValue461_valid endpointPass460_4
private theorem n460_0_0j10 : SpanFeatureComponent (atomOwner ⟨460,by decide⟩) 0 (⟨1573,409600,by decide,by decide⟩ : ℚ) (⟨548359,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue460_valid endpointValue461_valid endpointPass460_10
theorem atomReplay460 : Numerics.SpanFeatureBounds (atomOwner ⟨460,by decide⟩) (atomSpan ⟨460,by decide⟩) (atomLeft ⟨460,by decide⟩) (atomRight ⟨460,by decide⟩) := by
  have hs : atomSpan ⟨460,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨460,by decide⟩ = (⟨1573,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨460,by decide⟩ = (⟨548359,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n460_0_0j0
  · exact n460_0_0j1
  · exact n460_0_0j2
  · exact n460_0_0j3
  · exact n460_0_0j4
  · exact n460_0_0j5
  · exact n460_0_0j6
  · exact n460_0_0j7
  · exact n460_0_0j8
  · exact n460_0_0j9
  · exact n460_0_0j10
private theorem n461_0_0j0 : SpanFeatureComponent (atomOwner ⟨461,by decide⟩) 0 (⟨548359,141557760,by decide,by decide⟩ : ℚ) (⟨345653,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n461_0_0v (by simp) n461_0_0t0
private theorem n461_0_0j1 : SpanFeatureComponent (atomOwner ⟨461,by decide⟩) 0 (⟨548359,141557760,by decide,by decide⟩ : ℚ) (⟨345653,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n461_0_0v (by simp) n461_0_0t1
private theorem n461_0_0j2 : SpanFeatureComponent (atomOwner ⟨461,by decide⟩) 0 (⟨548359,141557760,by decide,by decide⟩ : ℚ) (⟨345653,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n461_0_0v (by simp) n461_0_0t2
private theorem n461_0_0j3 : SpanFeatureComponent (atomOwner ⟨461,by decide⟩) 0 (⟨548359,141557760,by decide,by decide⟩ : ℚ) (⟨345653,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n461_0_0v (by simp) n461_0_0t3
private theorem n461_0_0j5 : SpanFeatureComponent (atomOwner ⟨461,by decide⟩) 0 (⟨548359,141557760,by decide,by decide⟩ : ℚ) (⟨345653,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n461_0_0v (by simp) n461_0_0t5
private theorem n461_0_0j6 : SpanFeatureComponent (atomOwner ⟨461,by decide⟩) 0 (⟨548359,141557760,by decide,by decide⟩ : ℚ) (⟨345653,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n461_0_0v (fun _ => activeSpan0) n461_0_0t6
private theorem n461_0_0j7 : SpanFeatureComponent (atomOwner ⟨461,by decide⟩) 0 (⟨548359,141557760,by decide,by decide⟩ : ℚ) (⟨345653,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n461_0_0v (by simp) n461_0_0t7
private theorem n461_0_0j8 : SpanFeatureComponent (atomOwner ⟨461,by decide⟩) 0 (⟨548359,141557760,by decide,by decide⟩ : ℚ) (⟨345653,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n461_0_0v (by simp) n461_0_0t8
private theorem n461_0_0j9 : SpanFeatureComponent (atomOwner ⟨461,by decide⟩) 0 (⟨548359,141557760,by decide,by decide⟩ : ℚ) (⟨345653,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n461_0_0v (by simp) n461_0_0t9
private theorem n461_0_0j4 : SpanFeatureComponent (atomOwner ⟨461,by decide⟩) 0 (⟨548359,141557760,by decide,by decide⟩ : ℚ) (⟨345653,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue461_valid endpointValue462_valid endpointPass461_4
private theorem n461_0_0j10 : SpanFeatureComponent (atomOwner ⟨461,by decide⟩) 0 (⟨548359,141557760,by decide,by decide⟩ : ℚ) (⟨345653,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue461_valid endpointValue462_valid endpointPass461_10
theorem atomReplay461 : Numerics.SpanFeatureBounds (atomOwner ⟨461,by decide⟩) (atomSpan ⟨461,by decide⟩) (atomLeft ⟨461,by decide⟩) (atomRight ⟨461,by decide⟩) := by
  have hs : atomSpan ⟨461,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨461,by decide⟩ = (⟨548359,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨461,by decide⟩ = (⟨345653,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n461_0_0j0
  · exact n461_0_0j1
  · exact n461_0_0j2
  · exact n461_0_0j3
  · exact n461_0_0j4
  · exact n461_0_0j5
  · exact n461_0_0j6
  · exact n461_0_0j7
  · exact n461_0_0j8
  · exact n461_0_0j9
  · exact n461_0_0j10
private theorem n462_0_0j0 : SpanFeatureComponent (atomOwner ⟨462,by decide⟩) 0 (⟨345653,88473600,by decide,by decide⟩ : ℚ) (⟨4131,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n462_0_0v (by simp) n462_0_0t0
private theorem n462_0_0j1 : SpanFeatureComponent (atomOwner ⟨462,by decide⟩) 0 (⟨345653,88473600,by decide,by decide⟩ : ℚ) (⟨4131,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n462_0_0v (by simp) n462_0_0t1
private theorem n462_0_0j2 : SpanFeatureComponent (atomOwner ⟨462,by decide⟩) 0 (⟨345653,88473600,by decide,by decide⟩ : ℚ) (⟨4131,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n462_0_0v (by simp) n462_0_0t2
private theorem n462_0_0j3 : SpanFeatureComponent (atomOwner ⟨462,by decide⟩) 0 (⟨345653,88473600,by decide,by decide⟩ : ℚ) (⟨4131,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n462_0_0v (by simp) n462_0_0t3
private theorem n462_0_0j5 : SpanFeatureComponent (atomOwner ⟨462,by decide⟩) 0 (⟨345653,88473600,by decide,by decide⟩ : ℚ) (⟨4131,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n462_0_0v (by simp) n462_0_0t5
private theorem n462_0_0j6 : SpanFeatureComponent (atomOwner ⟨462,by decide⟩) 0 (⟨345653,88473600,by decide,by decide⟩ : ℚ) (⟨4131,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n462_0_0v (fun _ => activeSpan0) n462_0_0t6
private theorem n462_0_0j7 : SpanFeatureComponent (atomOwner ⟨462,by decide⟩) 0 (⟨345653,88473600,by decide,by decide⟩ : ℚ) (⟨4131,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n462_0_0v (by simp) n462_0_0t7
private theorem n462_0_0j8 : SpanFeatureComponent (atomOwner ⟨462,by decide⟩) 0 (⟨345653,88473600,by decide,by decide⟩ : ℚ) (⟨4131,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n462_0_0v (by simp) n462_0_0t8
private theorem n462_0_0j9 : SpanFeatureComponent (atomOwner ⟨462,by decide⟩) 0 (⟨345653,88473600,by decide,by decide⟩ : ℚ) (⟨4131,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n462_0_0v (by simp) n462_0_0t9
private theorem n462_0_0j4 : SpanFeatureComponent (atomOwner ⟨462,by decide⟩) 0 (⟨345653,88473600,by decide,by decide⟩ : ℚ) (⟨4131,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue462_valid endpointValue463_valid endpointPass462_4
private theorem n462_0_0j10 : SpanFeatureComponent (atomOwner ⟨462,by decide⟩) 0 (⟨345653,88473600,by decide,by decide⟩ : ℚ) (⟨4131,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue462_valid endpointValue463_valid endpointPass462_10
theorem atomReplay462 : Numerics.SpanFeatureBounds (atomOwner ⟨462,by decide⟩) (atomSpan ⟨462,by decide⟩) (atomLeft ⟨462,by decide⟩) (atomRight ⟨462,by decide⟩) := by
  have hs : atomSpan ⟨462,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨462,by decide⟩ = (⟨345653,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨462,by decide⟩ = (⟨4131,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n462_0_0j0
  · exact n462_0_0j1
  · exact n462_0_0j2
  · exact n462_0_0j3
  · exact n462_0_0j4
  · exact n462_0_0j5
  · exact n462_0_0j6
  · exact n462_0_0j7
  · exact n462_0_0j8
  · exact n462_0_0j9
  · exact n462_0_0j10
private theorem n463_0_0j0 : SpanFeatureComponent (atomOwner ⟨463,by decide⟩) 0 (⟨4131,1048576,by decide,by decide⟩ : ℚ) (⟨5491,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n463_0_0v (by simp) n463_0_0t0
private theorem n463_0_0j1 : SpanFeatureComponent (atomOwner ⟨463,by decide⟩) 0 (⟨4131,1048576,by decide,by decide⟩ : ℚ) (⟨5491,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n463_0_0v (by simp) n463_0_0t1
private theorem n463_0_0j2 : SpanFeatureComponent (atomOwner ⟨463,by decide⟩) 0 (⟨4131,1048576,by decide,by decide⟩ : ℚ) (⟨5491,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n463_0_0v (by simp) n463_0_0t2
private theorem n463_0_0j3 : SpanFeatureComponent (atomOwner ⟨463,by decide⟩) 0 (⟨4131,1048576,by decide,by decide⟩ : ℚ) (⟨5491,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n463_0_0v (by simp) n463_0_0t3
private theorem n463_0_0j5 : SpanFeatureComponent (atomOwner ⟨463,by decide⟩) 0 (⟨4131,1048576,by decide,by decide⟩ : ℚ) (⟨5491,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n463_0_0v (by simp) n463_0_0t5
private theorem n463_0_0j6 : SpanFeatureComponent (atomOwner ⟨463,by decide⟩) 0 (⟨4131,1048576,by decide,by decide⟩ : ℚ) (⟨5491,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n463_0_0v (fun _ => activeSpan0) n463_0_0t6
private theorem n463_0_0j7 : SpanFeatureComponent (atomOwner ⟨463,by decide⟩) 0 (⟨4131,1048576,by decide,by decide⟩ : ℚ) (⟨5491,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n463_0_0v (by simp) n463_0_0t7
private theorem n463_0_0j8 : SpanFeatureComponent (atomOwner ⟨463,by decide⟩) 0 (⟨4131,1048576,by decide,by decide⟩ : ℚ) (⟨5491,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n463_0_0v (by simp) n463_0_0t8
private theorem n463_0_0j9 : SpanFeatureComponent (atomOwner ⟨463,by decide⟩) 0 (⟨4131,1048576,by decide,by decide⟩ : ℚ) (⟨5491,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n463_0_0v (by simp) n463_0_0t9
private theorem n463_0_0j4 : SpanFeatureComponent (atomOwner ⟨463,by decide⟩) 0 (⟨4131,1048576,by decide,by decide⟩ : ℚ) (⟨5491,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue463_valid endpointValue464_valid endpointPass463_4
private theorem n463_0_0j10 : SpanFeatureComponent (atomOwner ⟨463,by decide⟩) 0 (⟨4131,1048576,by decide,by decide⟩ : ℚ) (⟨5491,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue463_valid endpointValue464_valid endpointPass463_10
theorem atomReplay463 : Numerics.SpanFeatureBounds (atomOwner ⟨463,by decide⟩) (atomSpan ⟨463,by decide⟩) (atomLeft ⟨463,by decide⟩) (atomRight ⟨463,by decide⟩) := by
  have hs : atomSpan ⟨463,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨463,by decide⟩ = (⟨4131,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨463,by decide⟩ = (⟨5491,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n463_0_0j0
  · exact n463_0_0j1
  · exact n463_0_0j2
  · exact n463_0_0j3
  · exact n463_0_0j4
  · exact n463_0_0j5
  · exact n463_0_0j6
  · exact n463_0_0j7
  · exact n463_0_0j8
  · exact n463_0_0j9
  · exact n463_0_0j10
private theorem n464_0_0j0 : SpanFeatureComponent (atomOwner ⟨464,by decide⟩) 0 (⟨5491,1382400,by decide,by decide⟩ : ℚ) (⟨2834119,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n464_0_0v (by simp) n464_0_0t0
private theorem n464_0_0j1 : SpanFeatureComponent (atomOwner ⟨464,by decide⟩) 0 (⟨5491,1382400,by decide,by decide⟩ : ℚ) (⟨2834119,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n464_0_0v (by simp) n464_0_0t1
private theorem n464_0_0j2 : SpanFeatureComponent (atomOwner ⟨464,by decide⟩) 0 (⟨5491,1382400,by decide,by decide⟩ : ℚ) (⟨2834119,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n464_0_0v (by simp) n464_0_0t2
private theorem n464_0_0j3 : SpanFeatureComponent (atomOwner ⟨464,by decide⟩) 0 (⟨5491,1382400,by decide,by decide⟩ : ℚ) (⟨2834119,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n464_0_0v (by simp) n464_0_0t3
private theorem n464_0_0j5 : SpanFeatureComponent (atomOwner ⟨464,by decide⟩) 0 (⟨5491,1382400,by decide,by decide⟩ : ℚ) (⟨2834119,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n464_0_0v (by simp) n464_0_0t5
private theorem n464_0_0j6 : SpanFeatureComponent (atomOwner ⟨464,by decide⟩) 0 (⟨5491,1382400,by decide,by decide⟩ : ℚ) (⟨2834119,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n464_0_0v (fun _ => activeSpan0) n464_0_0t6
private theorem n464_0_0j7 : SpanFeatureComponent (atomOwner ⟨464,by decide⟩) 0 (⟨5491,1382400,by decide,by decide⟩ : ℚ) (⟨2834119,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n464_0_0v (by simp) n464_0_0t7
private theorem n464_0_0j8 : SpanFeatureComponent (atomOwner ⟨464,by decide⟩) 0 (⟨5491,1382400,by decide,by decide⟩ : ℚ) (⟨2834119,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n464_0_0v (by simp) n464_0_0t8
private theorem n464_0_0j9 : SpanFeatureComponent (atomOwner ⟨464,by decide⟩) 0 (⟨5491,1382400,by decide,by decide⟩ : ℚ) (⟨2834119,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n464_0_0v (by simp) n464_0_0t9
private theorem n464_0_0j4 : SpanFeatureComponent (atomOwner ⟨464,by decide⟩) 0 (⟨5491,1382400,by decide,by decide⟩ : ℚ) (⟨2834119,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue464_valid endpointValue465_valid endpointPass464_4
private theorem n464_0_0j10 : SpanFeatureComponent (atomOwner ⟨464,by decide⟩) 0 (⟨5491,1382400,by decide,by decide⟩ : ℚ) (⟨2834119,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue464_valid endpointValue465_valid endpointPass464_10
theorem atomReplay464 : Numerics.SpanFeatureBounds (atomOwner ⟨464,by decide⟩) (atomSpan ⟨464,by decide⟩) (atomLeft ⟨464,by decide⟩) (atomRight ⟨464,by decide⟩) := by
  have hs : atomSpan ⟨464,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨464,by decide⟩ = (⟨5491,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨464,by decide⟩ = (⟨2834119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n464_0_0j0
  · exact n464_0_0j1
  · exact n464_0_0j2
  · exact n464_0_0j3
  · exact n464_0_0j4
  · exact n464_0_0j5
  · exact n464_0_0j6
  · exact n464_0_0j7
  · exact n464_0_0j8
  · exact n464_0_0j9
  · exact n464_0_0j10
private theorem n465_0_0j0 : SpanFeatureComponent (atomOwner ⟨465,by decide⟩) 0 (⟨2834119,707788800,by decide,by decide⟩ : ℚ) (⟨529,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n465_0_0v (by simp) n465_0_0t0
private theorem n465_0_0j1 : SpanFeatureComponent (atomOwner ⟨465,by decide⟩) 0 (⟨2834119,707788800,by decide,by decide⟩ : ℚ) (⟨529,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n465_0_0v (by simp) n465_0_0t1
private theorem n465_0_0j2 : SpanFeatureComponent (atomOwner ⟨465,by decide⟩) 0 (⟨2834119,707788800,by decide,by decide⟩ : ℚ) (⟨529,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n465_0_0v (by simp) n465_0_0t2
private theorem n465_0_0j3 : SpanFeatureComponent (atomOwner ⟨465,by decide⟩) 0 (⟨2834119,707788800,by decide,by decide⟩ : ℚ) (⟨529,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n465_0_0v (by simp) n465_0_0t3
private theorem n465_0_0j5 : SpanFeatureComponent (atomOwner ⟨465,by decide⟩) 0 (⟨2834119,707788800,by decide,by decide⟩ : ℚ) (⟨529,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n465_0_0v (by simp) n465_0_0t5
private theorem n465_0_0j6 : SpanFeatureComponent (atomOwner ⟨465,by decide⟩) 0 (⟨2834119,707788800,by decide,by decide⟩ : ℚ) (⟨529,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n465_0_0v (fun _ => activeSpan0) n465_0_0t6
private theorem n465_0_0j7 : SpanFeatureComponent (atomOwner ⟨465,by decide⟩) 0 (⟨2834119,707788800,by decide,by decide⟩ : ℚ) (⟨529,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n465_0_0v (by simp) n465_0_0t7
private theorem n465_0_0j8 : SpanFeatureComponent (atomOwner ⟨465,by decide⟩) 0 (⟨2834119,707788800,by decide,by decide⟩ : ℚ) (⟨529,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n465_0_0v (by simp) n465_0_0t8
private theorem n465_0_0j9 : SpanFeatureComponent (atomOwner ⟨465,by decide⟩) 0 (⟨2834119,707788800,by decide,by decide⟩ : ℚ) (⟨529,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n465_0_0v (by simp) n465_0_0t9
private theorem n465_0_0j4 : SpanFeatureComponent (atomOwner ⟨465,by decide⟩) 0 (⟨2834119,707788800,by decide,by decide⟩ : ℚ) (⟨529,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue465_valid endpointValue466_valid endpointPass465_4
private theorem n465_0_0j10 : SpanFeatureComponent (atomOwner ⟨465,by decide⟩) 0 (⟨2834119,707788800,by decide,by decide⟩ : ℚ) (⟨529,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue465_valid endpointValue466_valid endpointPass465_10
theorem atomReplay465 : Numerics.SpanFeatureBounds (atomOwner ⟨465,by decide⟩) (atomSpan ⟨465,by decide⟩) (atomLeft ⟨465,by decide⟩) (atomRight ⟨465,by decide⟩) := by
  have hs : atomSpan ⟨465,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨465,by decide⟩ = (⟨2834119,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨465,by decide⟩ = (⟨529,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n465_0_0j0
  · exact n465_0_0j1
  · exact n465_0_0j2
  · exact n465_0_0j3
  · exact n465_0_0j4
  · exact n465_0_0j5
  · exact n465_0_0j6
  · exact n465_0_0j7
  · exact n465_0_0j8
  · exact n465_0_0j9
  · exact n465_0_0j10
private theorem n466_0_0j0 : SpanFeatureComponent (atomOwner ⟨466,by decide⟩) 0 (⟨529,131072,by decide,by decide⟩ : ℚ) (⟨2878829,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n466_0_0v (by simp) n466_0_0t0
private theorem n466_0_0j1 : SpanFeatureComponent (atomOwner ⟨466,by decide⟩) 0 (⟨529,131072,by decide,by decide⟩ : ℚ) (⟨2878829,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n466_0_0v (by simp) n466_0_0t1
private theorem n466_0_0j2 : SpanFeatureComponent (atomOwner ⟨466,by decide⟩) 0 (⟨529,131072,by decide,by decide⟩ : ℚ) (⟨2878829,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n466_0_0v (by simp) n466_0_0t2
private theorem n466_0_0j3 : SpanFeatureComponent (atomOwner ⟨466,by decide⟩) 0 (⟨529,131072,by decide,by decide⟩ : ℚ) (⟨2878829,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n466_0_0v (by simp) n466_0_0t3
private theorem n466_0_0j5 : SpanFeatureComponent (atomOwner ⟨466,by decide⟩) 0 (⟨529,131072,by decide,by decide⟩ : ℚ) (⟨2878829,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n466_0_0v (by simp) n466_0_0t5
private theorem n466_0_0j6 : SpanFeatureComponent (atomOwner ⟨466,by decide⟩) 0 (⟨529,131072,by decide,by decide⟩ : ℚ) (⟨2878829,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n466_0_0v (fun _ => activeSpan0) n466_0_0t6
private theorem n466_0_0j7 : SpanFeatureComponent (atomOwner ⟨466,by decide⟩) 0 (⟨529,131072,by decide,by decide⟩ : ℚ) (⟨2878829,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n466_0_0v (by simp) n466_0_0t7
private theorem n466_0_0j8 : SpanFeatureComponent (atomOwner ⟨466,by decide⟩) 0 (⟨529,131072,by decide,by decide⟩ : ℚ) (⟨2878829,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n466_0_0v (by simp) n466_0_0t8
private theorem n466_0_0j9 : SpanFeatureComponent (atomOwner ⟨466,by decide⟩) 0 (⟨529,131072,by decide,by decide⟩ : ℚ) (⟨2878829,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n466_0_0v (by simp) n466_0_0t9
private theorem n466_0_0j4 : SpanFeatureComponent (atomOwner ⟨466,by decide⟩) 0 (⟨529,131072,by decide,by decide⟩ : ℚ) (⟨2878829,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue466_valid endpointValue467_valid endpointPass466_4
private theorem n466_0_0j10 : SpanFeatureComponent (atomOwner ⟨466,by decide⟩) 0 (⟨529,131072,by decide,by decide⟩ : ℚ) (⟨2878829,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue466_valid endpointValue467_valid endpointPass466_10
theorem atomReplay466 : Numerics.SpanFeatureBounds (atomOwner ⟨466,by decide⟩) (atomSpan ⟨466,by decide⟩) (atomLeft ⟨466,by decide⟩) (atomRight ⟨466,by decide⟩) := by
  have hs : atomSpan ⟨466,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨466,by decide⟩ = (⟨529,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨466,by decide⟩ = (⟨2878829,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n466_0_0j0
  · exact n466_0_0j1
  · exact n466_0_0j2
  · exact n466_0_0j3
  · exact n466_0_0j4
  · exact n466_0_0j5
  · exact n466_0_0j6
  · exact n466_0_0j7
  · exact n466_0_0j8
  · exact n466_0_0j9
  · exact n466_0_0j10
private theorem n467_0_0j0 : SpanFeatureComponent (atomOwner ⟨467,by decide⟩) 0 (⟨2878829,707788800,by decide,by decide⟩ : ℚ) (⟨1813,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n467_0_0v (by simp) n467_0_0t0
private theorem n467_0_0j1 : SpanFeatureComponent (atomOwner ⟨467,by decide⟩) 0 (⟨2878829,707788800,by decide,by decide⟩ : ℚ) (⟨1813,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n467_0_0v (by simp) n467_0_0t1
private theorem n467_0_0j2 : SpanFeatureComponent (atomOwner ⟨467,by decide⟩) 0 (⟨2878829,707788800,by decide,by decide⟩ : ℚ) (⟨1813,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n467_0_0v (by simp) n467_0_0t2
private theorem n467_0_0j3 : SpanFeatureComponent (atomOwner ⟨467,by decide⟩) 0 (⟨2878829,707788800,by decide,by decide⟩ : ℚ) (⟨1813,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n467_0_0v (by simp) n467_0_0t3
private theorem n467_0_0j5 : SpanFeatureComponent (atomOwner ⟨467,by decide⟩) 0 (⟨2878829,707788800,by decide,by decide⟩ : ℚ) (⟨1813,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n467_0_0v (by simp) n467_0_0t5
private theorem n467_0_0j6 : SpanFeatureComponent (atomOwner ⟨467,by decide⟩) 0 (⟨2878829,707788800,by decide,by decide⟩ : ℚ) (⟨1813,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n467_0_0v (fun _ => activeSpan0) n467_0_0t6
private theorem n467_0_0j7 : SpanFeatureComponent (atomOwner ⟨467,by decide⟩) 0 (⟨2878829,707788800,by decide,by decide⟩ : ℚ) (⟨1813,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n467_0_0v (by simp) n467_0_0t7
private theorem n467_0_0j8 : SpanFeatureComponent (atomOwner ⟨467,by decide⟩) 0 (⟨2878829,707788800,by decide,by decide⟩ : ℚ) (⟨1813,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n467_0_0v (by simp) n467_0_0t8
private theorem n467_0_0j9 : SpanFeatureComponent (atomOwner ⟨467,by decide⟩) 0 (⟨2878829,707788800,by decide,by decide⟩ : ℚ) (⟨1813,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n467_0_0v (by simp) n467_0_0t9
private theorem n467_0_0j4 : SpanFeatureComponent (atomOwner ⟨467,by decide⟩) 0 (⟨2878829,707788800,by decide,by decide⟩ : ℚ) (⟨1813,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue467_valid endpointValue468_valid endpointPass467_4
private theorem n467_0_0j10 : SpanFeatureComponent (atomOwner ⟨467,by decide⟩) 0 (⟨2878829,707788800,by decide,by decide⟩ : ℚ) (⟨1813,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue467_valid endpointValue468_valid endpointPass467_10
theorem atomReplay467 : Numerics.SpanFeatureBounds (atomOwner ⟨467,by decide⟩) (atomSpan ⟨467,by decide⟩) (atomLeft ⟨467,by decide⟩) (atomRight ⟨467,by decide⟩) := by
  have hs : atomSpan ⟨467,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨467,by decide⟩ = (⟨2878829,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨467,by decide⟩ = (⟨1813,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n467_0_0j0
  · exact n467_0_0j1
  · exact n467_0_0j2
  · exact n467_0_0j3
  · exact n467_0_0j4
  · exact n467_0_0j5
  · exact n467_0_0j6
  · exact n467_0_0j7
  · exact n467_0_0j8
  · exact n467_0_0j9
  · exact n467_0_0j10
private theorem n468_0_0j0 : SpanFeatureComponent (atomOwner ⟨468,by decide⟩) 0 (⟨1813,442368,by decide,by decide⟩ : ℚ) (⟨108241,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n468_0_0v (by simp) n468_0_0t0
private theorem n468_0_0j1 : SpanFeatureComponent (atomOwner ⟨468,by decide⟩) 0 (⟨1813,442368,by decide,by decide⟩ : ℚ) (⟨108241,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n468_0_0v (by simp) n468_0_0t1
private theorem n468_0_0j2 : SpanFeatureComponent (atomOwner ⟨468,by decide⟩) 0 (⟨1813,442368,by decide,by decide⟩ : ℚ) (⟨108241,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n468_0_0v (by simp) n468_0_0t2
private theorem n468_0_0j3 : SpanFeatureComponent (atomOwner ⟨468,by decide⟩) 0 (⟨1813,442368,by decide,by decide⟩ : ℚ) (⟨108241,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n468_0_0v (by simp) n468_0_0t3
private theorem n468_0_0j5 : SpanFeatureComponent (atomOwner ⟨468,by decide⟩) 0 (⟨1813,442368,by decide,by decide⟩ : ℚ) (⟨108241,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n468_0_0v (by simp) n468_0_0t5
private theorem n468_0_0j6 : SpanFeatureComponent (atomOwner ⟨468,by decide⟩) 0 (⟨1813,442368,by decide,by decide⟩ : ℚ) (⟨108241,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n468_0_0v (fun _ => activeSpan0) n468_0_0t6
private theorem n468_0_0j7 : SpanFeatureComponent (atomOwner ⟨468,by decide⟩) 0 (⟨1813,442368,by decide,by decide⟩ : ℚ) (⟨108241,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n468_0_0v (by simp) n468_0_0t7
private theorem n468_0_0j8 : SpanFeatureComponent (atomOwner ⟨468,by decide⟩) 0 (⟨1813,442368,by decide,by decide⟩ : ℚ) (⟨108241,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n468_0_0v (by simp) n468_0_0t8
private theorem n468_0_0j9 : SpanFeatureComponent (atomOwner ⟨468,by decide⟩) 0 (⟨1813,442368,by decide,by decide⟩ : ℚ) (⟨108241,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n468_0_0v (by simp) n468_0_0t9
private theorem n468_0_0j4 : SpanFeatureComponent (atomOwner ⟨468,by decide⟩) 0 (⟨1813,442368,by decide,by decide⟩ : ℚ) (⟨108241,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue468_valid endpointValue469_valid endpointPass468_4
private theorem n468_0_0j10 : SpanFeatureComponent (atomOwner ⟨468,by decide⟩) 0 (⟨1813,442368,by decide,by decide⟩ : ℚ) (⟨108241,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue468_valid endpointValue469_valid endpointPass468_10
theorem atomReplay468 : Numerics.SpanFeatureBounds (atomOwner ⟨468,by decide⟩) (atomSpan ⟨468,by decide⟩) (atomLeft ⟨468,by decide⟩) (atomRight ⟨468,by decide⟩) := by
  have hs : atomSpan ⟨468,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨468,by decide⟩ = (⟨1813,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨468,by decide⟩ = (⟨108241,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n468_0_0j0
  · exact n468_0_0j1
  · exact n468_0_0j2
  · exact n468_0_0j3
  · exact n468_0_0j4
  · exact n468_0_0j5
  · exact n468_0_0j6
  · exact n468_0_0j7
  · exact n468_0_0j8
  · exact n468_0_0j9
  · exact n468_0_0j10
private theorem n469_0_0j0 : SpanFeatureComponent (atomOwner ⟨469,by decide⟩) 0 (⟨108241,26214400,by decide,by decide⟩ : ℚ) (⟨367993,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n469_0_0v (by simp) n469_0_0t0
private theorem n469_0_0j1 : SpanFeatureComponent (atomOwner ⟨469,by decide⟩) 0 (⟨108241,26214400,by decide,by decide⟩ : ℚ) (⟨367993,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n469_0_0v (by simp) n469_0_0t1
private theorem n469_0_0j2 : SpanFeatureComponent (atomOwner ⟨469,by decide⟩) 0 (⟨108241,26214400,by decide,by decide⟩ : ℚ) (⟨367993,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n469_0_0v (by simp) n469_0_0t2
private theorem n469_0_0j3 : SpanFeatureComponent (atomOwner ⟨469,by decide⟩) 0 (⟨108241,26214400,by decide,by decide⟩ : ℚ) (⟨367993,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n469_0_0v (by simp) n469_0_0t3
private theorem n469_0_0j5 : SpanFeatureComponent (atomOwner ⟨469,by decide⟩) 0 (⟨108241,26214400,by decide,by decide⟩ : ℚ) (⟨367993,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n469_0_0v (by simp) n469_0_0t5
private theorem n469_0_0j6 : SpanFeatureComponent (atomOwner ⟨469,by decide⟩) 0 (⟨108241,26214400,by decide,by decide⟩ : ℚ) (⟨367993,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n469_0_0v (fun _ => activeSpan0) n469_0_0t6
private theorem n469_0_0j7 : SpanFeatureComponent (atomOwner ⟨469,by decide⟩) 0 (⟨108241,26214400,by decide,by decide⟩ : ℚ) (⟨367993,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n469_0_0v (by simp) n469_0_0t7
private theorem n469_0_0j8 : SpanFeatureComponent (atomOwner ⟨469,by decide⟩) 0 (⟨108241,26214400,by decide,by decide⟩ : ℚ) (⟨367993,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n469_0_0v (by simp) n469_0_0t8
private theorem n469_0_0j9 : SpanFeatureComponent (atomOwner ⟨469,by decide⟩) 0 (⟨108241,26214400,by decide,by decide⟩ : ℚ) (⟨367993,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n469_0_0v (by simp) n469_0_0t9
private theorem n469_0_0j4 : SpanFeatureComponent (atomOwner ⟨469,by decide⟩) 0 (⟨108241,26214400,by decide,by decide⟩ : ℚ) (⟨367993,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue469_valid endpointValue470_valid endpointPass469_4
private theorem n469_0_0j10 : SpanFeatureComponent (atomOwner ⟨469,by decide⟩) 0 (⟨108241,26214400,by decide,by decide⟩ : ℚ) (⟨367993,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue469_valid endpointValue470_valid endpointPass469_10
theorem atomReplay469 : Numerics.SpanFeatureBounds (atomOwner ⟨469,by decide⟩) (atomSpan ⟨469,by decide⟩) (atomLeft ⟨469,by decide⟩) (atomRight ⟨469,by decide⟩) := by
  have hs : atomSpan ⟨469,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨469,by decide⟩ = (⟨108241,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨469,by decide⟩ = (⟨367993,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n469_0_0j0
  · exact n469_0_0j1
  · exact n469_0_0j2
  · exact n469_0_0j3
  · exact n469_0_0j4
  · exact n469_0_0j5
  · exact n469_0_0j6
  · exact n469_0_0j7
  · exact n469_0_0j8
  · exact n469_0_0j9
  · exact n469_0_0j10
private theorem n470_0_0j0 : SpanFeatureComponent (atomOwner ⟨470,by decide⟩) 0 (⟨367993,88473600,by decide,by decide⟩ : ℚ) (⟨593021,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n470_0_0v (by simp) n470_0_0t0
private theorem n470_0_0j1 : SpanFeatureComponent (atomOwner ⟨470,by decide⟩) 0 (⟨367993,88473600,by decide,by decide⟩ : ℚ) (⟨593021,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n470_0_0v (by simp) n470_0_0t1
private theorem n470_0_0j2 : SpanFeatureComponent (atomOwner ⟨470,by decide⟩) 0 (⟨367993,88473600,by decide,by decide⟩ : ℚ) (⟨593021,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n470_0_0v (by simp) n470_0_0t2
private theorem n470_0_0j3 : SpanFeatureComponent (atomOwner ⟨470,by decide⟩) 0 (⟨367993,88473600,by decide,by decide⟩ : ℚ) (⟨593021,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n470_0_0v (by simp) n470_0_0t3
private theorem n470_0_0j5 : SpanFeatureComponent (atomOwner ⟨470,by decide⟩) 0 (⟨367993,88473600,by decide,by decide⟩ : ℚ) (⟨593021,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n470_0_0v (by simp) n470_0_0t5
private theorem n470_0_0j6 : SpanFeatureComponent (atomOwner ⟨470,by decide⟩) 0 (⟨367993,88473600,by decide,by decide⟩ : ℚ) (⟨593021,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n470_0_0v (fun _ => activeSpan0) n470_0_0t6
private theorem n470_0_0j7 : SpanFeatureComponent (atomOwner ⟨470,by decide⟩) 0 (⟨367993,88473600,by decide,by decide⟩ : ℚ) (⟨593021,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n470_0_0v (by simp) n470_0_0t7
private theorem n470_0_0j8 : SpanFeatureComponent (atomOwner ⟨470,by decide⟩) 0 (⟨367993,88473600,by decide,by decide⟩ : ℚ) (⟨593021,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n470_0_0v (by simp) n470_0_0t8
private theorem n470_0_0j9 : SpanFeatureComponent (atomOwner ⟨470,by decide⟩) 0 (⟨367993,88473600,by decide,by decide⟩ : ℚ) (⟨593021,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n470_0_0v (by simp) n470_0_0t9
private theorem n470_0_0j4 : SpanFeatureComponent (atomOwner ⟨470,by decide⟩) 0 (⟨367993,88473600,by decide,by decide⟩ : ℚ) (⟨593021,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue470_valid endpointValue471_valid endpointPass470_4
private theorem n470_0_0j10 : SpanFeatureComponent (atomOwner ⟨470,by decide⟩) 0 (⟨367993,88473600,by decide,by decide⟩ : ℚ) (⟨593021,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue470_valid endpointValue471_valid endpointPass470_10
theorem atomReplay470 : Numerics.SpanFeatureBounds (atomOwner ⟨470,by decide⟩) (atomSpan ⟨470,by decide⟩) (atomLeft ⟨470,by decide⟩) (atomRight ⟨470,by decide⟩) := by
  have hs : atomSpan ⟨470,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨470,by decide⟩ = (⟨367993,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨470,by decide⟩ = (⟨593021,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n470_0_0j0
  · exact n470_0_0j1
  · exact n470_0_0j2
  · exact n470_0_0j3
  · exact n470_0_0j4
  · exact n470_0_0j5
  · exact n470_0_0j6
  · exact n470_0_0j7
  · exact n470_0_0j8
  · exact n470_0_0j9
  · exact n470_0_0j10
private theorem n471_0_0j0 : SpanFeatureComponent (atomOwner ⟨471,by decide⟩) 0 (⟨593021,141557760,by decide,by decide⟩ : ℚ) (⟨27,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n471_0_0v (by simp) n471_0_0t0
private theorem n471_0_0j1 : SpanFeatureComponent (atomOwner ⟨471,by decide⟩) 0 (⟨593021,141557760,by decide,by decide⟩ : ℚ) (⟨27,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n471_0_0v (by simp) n471_0_0t1
private theorem n471_0_0j2 : SpanFeatureComponent (atomOwner ⟨471,by decide⟩) 0 (⟨593021,141557760,by decide,by decide⟩ : ℚ) (⟨27,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n471_0_0v (by simp) n471_0_0t2
private theorem n471_0_0j3 : SpanFeatureComponent (atomOwner ⟨471,by decide⟩) 0 (⟨593021,141557760,by decide,by decide⟩ : ℚ) (⟨27,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n471_0_0v (by simp) n471_0_0t3
private theorem n471_0_0j5 : SpanFeatureComponent (atomOwner ⟨471,by decide⟩) 0 (⟨593021,141557760,by decide,by decide⟩ : ℚ) (⟨27,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n471_0_0v (by simp) n471_0_0t5
private theorem n471_0_0j6 : SpanFeatureComponent (atomOwner ⟨471,by decide⟩) 0 (⟨593021,141557760,by decide,by decide⟩ : ℚ) (⟨27,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n471_0_0v (fun _ => activeSpan0) n471_0_0t6
private theorem n471_0_0j7 : SpanFeatureComponent (atomOwner ⟨471,by decide⟩) 0 (⟨593021,141557760,by decide,by decide⟩ : ℚ) (⟨27,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n471_0_0v (by simp) n471_0_0t7
private theorem n471_0_0j8 : SpanFeatureComponent (atomOwner ⟨471,by decide⟩) 0 (⟨593021,141557760,by decide,by decide⟩ : ℚ) (⟨27,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n471_0_0v (by simp) n471_0_0t8
private theorem n471_0_0j9 : SpanFeatureComponent (atomOwner ⟨471,by decide⟩) 0 (⟨593021,141557760,by decide,by decide⟩ : ℚ) (⟨27,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n471_0_0v (by simp) n471_0_0t9
private theorem n471_0_0j4 : SpanFeatureComponent (atomOwner ⟨471,by decide⟩) 0 (⟨593021,141557760,by decide,by decide⟩ : ℚ) (⟨27,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue471_valid endpointValue472_valid endpointPass471_4
private theorem n471_0_0j10 : SpanFeatureComponent (atomOwner ⟨471,by decide⟩) 0 (⟨593021,141557760,by decide,by decide⟩ : ℚ) (⟨27,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue471_valid endpointValue472_valid endpointPass471_10
theorem atomReplay471 : Numerics.SpanFeatureBounds (atomOwner ⟨471,by decide⟩) (atomSpan ⟨471,by decide⟩) (atomLeft ⟨471,by decide⟩) (atomRight ⟨471,by decide⟩) := by
  have hs : atomSpan ⟨471,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨471,by decide⟩ = (⟨593021,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨471,by decide⟩ = (⟨27,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n471_0_0j0
  · exact n471_0_0j1
  · exact n471_0_0j2
  · exact n471_0_0j3
  · exact n471_0_0j4
  · exact n471_0_0j5
  · exact n471_0_0j6
  · exact n471_0_0j7
  · exact n471_0_0j8
  · exact n471_0_0j9
  · exact n471_0_0j10
private theorem n472_0_0j0 : SpanFeatureComponent (atomOwner ⟨472,by decide⟩) 0 (⟨27,6400,by decide,by decide⟩ : ℚ) (⟨120263,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n472_0_0v (by simp) n472_0_0t0
private theorem n472_0_0j1 : SpanFeatureComponent (atomOwner ⟨472,by decide⟩) 0 (⟨27,6400,by decide,by decide⟩ : ℚ) (⟨120263,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n472_0_0v (by simp) n472_0_0t1
private theorem n472_0_0j2 : SpanFeatureComponent (atomOwner ⟨472,by decide⟩) 0 (⟨27,6400,by decide,by decide⟩ : ℚ) (⟨120263,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n472_0_0v (by simp) n472_0_0t2
private theorem n472_0_0j3 : SpanFeatureComponent (atomOwner ⟨472,by decide⟩) 0 (⟨27,6400,by decide,by decide⟩ : ℚ) (⟨120263,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n472_0_0v (by simp) n472_0_0t3
private theorem n472_0_0j5 : SpanFeatureComponent (atomOwner ⟨472,by decide⟩) 0 (⟨27,6400,by decide,by decide⟩ : ℚ) (⟨120263,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n472_0_0v (by simp) n472_0_0t5
private theorem n472_0_0j6 : SpanFeatureComponent (atomOwner ⟨472,by decide⟩) 0 (⟨27,6400,by decide,by decide⟩ : ℚ) (⟨120263,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n472_0_0v (fun _ => activeSpan0) n472_0_0t6
private theorem n472_0_0j7 : SpanFeatureComponent (atomOwner ⟨472,by decide⟩) 0 (⟨27,6400,by decide,by decide⟩ : ℚ) (⟨120263,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n472_0_0v (by simp) n472_0_0t7
private theorem n472_0_0j8 : SpanFeatureComponent (atomOwner ⟨472,by decide⟩) 0 (⟨27,6400,by decide,by decide⟩ : ℚ) (⟨120263,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n472_0_0v (by simp) n472_0_0t8
private theorem n472_0_0j9 : SpanFeatureComponent (atomOwner ⟨472,by decide⟩) 0 (⟨27,6400,by decide,by decide⟩ : ℚ) (⟨120263,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n472_0_0v (by simp) n472_0_0t9
private theorem n472_0_0j4 : SpanFeatureComponent (atomOwner ⟨472,by decide⟩) 0 (⟨27,6400,by decide,by decide⟩ : ℚ) (⟨120263,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue472_valid endpointValue473_valid endpointPass472_4
private theorem n472_0_0j10 : SpanFeatureComponent (atomOwner ⟨472,by decide⟩) 0 (⟨27,6400,by decide,by decide⟩ : ℚ) (⟨120263,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue472_valid endpointValue473_valid endpointPass472_10
theorem atomReplay472 : Numerics.SpanFeatureBounds (atomOwner ⟨472,by decide⟩) (atomSpan ⟨472,by decide⟩) (atomLeft ⟨472,by decide⟩) (atomRight ⟨472,by decide⟩) := by
  have hs : atomSpan ⟨472,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨472,by decide⟩ = (⟨27,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨472,by decide⟩ = (⟨120263,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n472_0_0j0
  · exact n472_0_0j1
  · exact n472_0_0j2
  · exact n472_0_0j3
  · exact n472_0_0j4
  · exact n472_0_0j5
  · exact n472_0_0j6
  · exact n472_0_0j7
  · exact n472_0_0j8
  · exact n472_0_0j9
  · exact n472_0_0j10
private theorem n473_0_0j0 : SpanFeatureComponent (atomOwner ⟨473,by decide⟩) 0 (⟨120263,28311552,by decide,by decide⟩ : ℚ) (⟨378359,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n473_0_0v (by simp) n473_0_0t0
private theorem n473_0_0j1 : SpanFeatureComponent (atomOwner ⟨473,by decide⟩) 0 (⟨120263,28311552,by decide,by decide⟩ : ℚ) (⟨378359,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n473_0_0v (by simp) n473_0_0t1
private theorem n473_0_0j2 : SpanFeatureComponent (atomOwner ⟨473,by decide⟩) 0 (⟨120263,28311552,by decide,by decide⟩ : ℚ) (⟨378359,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n473_0_0v (by simp) n473_0_0t2
private theorem n473_0_0j3 : SpanFeatureComponent (atomOwner ⟨473,by decide⟩) 0 (⟨120263,28311552,by decide,by decide⟩ : ℚ) (⟨378359,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n473_0_0v (by simp) n473_0_0t3
private theorem n473_0_0j5 : SpanFeatureComponent (atomOwner ⟨473,by decide⟩) 0 (⟨120263,28311552,by decide,by decide⟩ : ℚ) (⟨378359,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n473_0_0v (by simp) n473_0_0t5
private theorem n473_0_0j6 : SpanFeatureComponent (atomOwner ⟨473,by decide⟩) 0 (⟨120263,28311552,by decide,by decide⟩ : ℚ) (⟨378359,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n473_0_0v (fun _ => activeSpan0) n473_0_0t6
private theorem n473_0_0j7 : SpanFeatureComponent (atomOwner ⟨473,by decide⟩) 0 (⟨120263,28311552,by decide,by decide⟩ : ℚ) (⟨378359,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n473_0_0v (by simp) n473_0_0t7
private theorem n473_0_0j8 : SpanFeatureComponent (atomOwner ⟨473,by decide⟩) 0 (⟨120263,28311552,by decide,by decide⟩ : ℚ) (⟨378359,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n473_0_0v (by simp) n473_0_0t8
private theorem n473_0_0j9 : SpanFeatureComponent (atomOwner ⟨473,by decide⟩) 0 (⟨120263,28311552,by decide,by decide⟩ : ℚ) (⟨378359,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n473_0_0v (by simp) n473_0_0t9
private theorem n473_0_0j4 : SpanFeatureComponent (atomOwner ⟨473,by decide⟩) 0 (⟨120263,28311552,by decide,by decide⟩ : ℚ) (⟨378359,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue473_valid endpointValue474_valid endpointPass473_4
private theorem n473_0_0j10 : SpanFeatureComponent (atomOwner ⟨473,by decide⟩) 0 (⟨120263,28311552,by decide,by decide⟩ : ℚ) (⟨378359,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue473_valid endpointValue474_valid endpointPass473_10
theorem atomReplay473 : Numerics.SpanFeatureBounds (atomOwner ⟨473,by decide⟩) (atomSpan ⟨473,by decide⟩) (atomLeft ⟨473,by decide⟩) (atomRight ⟨473,by decide⟩) := by
  have hs : atomSpan ⟨473,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨473,by decide⟩ = (⟨120263,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨473,by decide⟩ = (⟨378359,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n473_0_0j0
  · exact n473_0_0j1
  · exact n473_0_0j2
  · exact n473_0_0j3
  · exact n473_0_0j4
  · exact n473_0_0j5
  · exact n473_0_0j6
  · exact n473_0_0j7
  · exact n473_0_0j8
  · exact n473_0_0j9
  · exact n473_0_0j10
private theorem n474_0_0j0 : SpanFeatureComponent (atomOwner ⟨474,by decide⟩) 0 (⟨378359,88473600,by decide,by decide⟩ : ℚ) (⟨112847,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n474_0_0v (by simp) n474_0_0t0
private theorem n474_0_0j1 : SpanFeatureComponent (atomOwner ⟨474,by decide⟩) 0 (⟨378359,88473600,by decide,by decide⟩ : ℚ) (⟨112847,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n474_0_0v (by simp) n474_0_0t1
private theorem n474_0_0j2 : SpanFeatureComponent (atomOwner ⟨474,by decide⟩) 0 (⟨378359,88473600,by decide,by decide⟩ : ℚ) (⟨112847,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n474_0_0v (by simp) n474_0_0t2
private theorem n474_0_0j3 : SpanFeatureComponent (atomOwner ⟨474,by decide⟩) 0 (⟨378359,88473600,by decide,by decide⟩ : ℚ) (⟨112847,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n474_0_0v (by simp) n474_0_0t3
private theorem n474_0_0j5 : SpanFeatureComponent (atomOwner ⟨474,by decide⟩) 0 (⟨378359,88473600,by decide,by decide⟩ : ℚ) (⟨112847,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n474_0_0v (by simp) n474_0_0t5
private theorem n474_0_0j6 : SpanFeatureComponent (atomOwner ⟨474,by decide⟩) 0 (⟨378359,88473600,by decide,by decide⟩ : ℚ) (⟨112847,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n474_0_0v (fun _ => activeSpan0) n474_0_0t6
private theorem n474_0_0j7 : SpanFeatureComponent (atomOwner ⟨474,by decide⟩) 0 (⟨378359,88473600,by decide,by decide⟩ : ℚ) (⟨112847,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n474_0_0v (by simp) n474_0_0t7
private theorem n474_0_0j8 : SpanFeatureComponent (atomOwner ⟨474,by decide⟩) 0 (⟨378359,88473600,by decide,by decide⟩ : ℚ) (⟨112847,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n474_0_0v (by simp) n474_0_0t8
private theorem n474_0_0j9 : SpanFeatureComponent (atomOwner ⟨474,by decide⟩) 0 (⟨378359,88473600,by decide,by decide⟩ : ℚ) (⟨112847,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n474_0_0v (by simp) n474_0_0t9
private theorem n474_0_0j4 : SpanFeatureComponent (atomOwner ⟨474,by decide⟩) 0 (⟨378359,88473600,by decide,by decide⟩ : ℚ) (⟨112847,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue474_valid endpointValue475_valid endpointPass474_4
private theorem n474_0_0j10 : SpanFeatureComponent (atomOwner ⟨474,by decide⟩) 0 (⟨378359,88473600,by decide,by decide⟩ : ℚ) (⟨112847,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue474_valid endpointValue475_valid endpointPass474_10
theorem atomReplay474 : Numerics.SpanFeatureBounds (atomOwner ⟨474,by decide⟩) (atomSpan ⟨474,by decide⟩) (atomLeft ⟨474,by decide⟩) (atomRight ⟨474,by decide⟩) := by
  have hs : atomSpan ⟨474,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨474,by decide⟩ = (⟨378359,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨474,by decide⟩ = (⟨112847,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n474_0_0j0
  · exact n474_0_0j1
  · exact n474_0_0j2
  · exact n474_0_0j3
  · exact n474_0_0j4
  · exact n474_0_0j5
  · exact n474_0_0j6
  · exact n474_0_0j7
  · exact n474_0_0j8
  · exact n474_0_0j9
  · exact n474_0_0j10
private theorem n475_0_0j0 : SpanFeatureComponent (atomOwner ⟨475,by decide⟩) 0 (⟨112847,26214400,by decide,by decide⟩ : ℚ) (⟨9583,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n475_0_0v (by simp) n475_0_0t0
private theorem n475_0_0j1 : SpanFeatureComponent (atomOwner ⟨475,by decide⟩) 0 (⟨112847,26214400,by decide,by decide⟩ : ℚ) (⟨9583,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n475_0_0v (by simp) n475_0_0t1
private theorem n475_0_0j2 : SpanFeatureComponent (atomOwner ⟨475,by decide⟩) 0 (⟨112847,26214400,by decide,by decide⟩ : ℚ) (⟨9583,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n475_0_0v (by simp) n475_0_0t2
private theorem n475_0_0j3 : SpanFeatureComponent (atomOwner ⟨475,by decide⟩) 0 (⟨112847,26214400,by decide,by decide⟩ : ℚ) (⟨9583,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n475_0_0v (by simp) n475_0_0t3
private theorem n475_0_0j5 : SpanFeatureComponent (atomOwner ⟨475,by decide⟩) 0 (⟨112847,26214400,by decide,by decide⟩ : ℚ) (⟨9583,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n475_0_0v (by simp) n475_0_0t5
private theorem n475_0_0j6 : SpanFeatureComponent (atomOwner ⟨475,by decide⟩) 0 (⟨112847,26214400,by decide,by decide⟩ : ℚ) (⟨9583,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n475_0_0v (fun _ => activeSpan0) n475_0_0t6
private theorem n475_0_0j7 : SpanFeatureComponent (atomOwner ⟨475,by decide⟩) 0 (⟨112847,26214400,by decide,by decide⟩ : ℚ) (⟨9583,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n475_0_0v (by simp) n475_0_0t7
private theorem n475_0_0j8 : SpanFeatureComponent (atomOwner ⟨475,by decide⟩) 0 (⟨112847,26214400,by decide,by decide⟩ : ℚ) (⟨9583,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n475_0_0v (by simp) n475_0_0t8
private theorem n475_0_0j9 : SpanFeatureComponent (atomOwner ⟨475,by decide⟩) 0 (⟨112847,26214400,by decide,by decide⟩ : ℚ) (⟨9583,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n475_0_0v (by simp) n475_0_0t9
private theorem n475_0_0j4 : SpanFeatureComponent (atomOwner ⟨475,by decide⟩) 0 (⟨112847,26214400,by decide,by decide⟩ : ℚ) (⟨9583,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue475_valid endpointValue476_valid endpointPass475_4
private theorem n475_0_0j10 : SpanFeatureComponent (atomOwner ⟨475,by decide⟩) 0 (⟨112847,26214400,by decide,by decide⟩ : ℚ) (⟨9583,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue475_valid endpointValue476_valid endpointPass475_10
theorem atomReplay475 : Numerics.SpanFeatureBounds (atomOwner ⟨475,by decide⟩) (atomSpan ⟨475,by decide⟩) (atomLeft ⟨475,by decide⟩) (atomRight ⟨475,by decide⟩) := by
  have hs : atomSpan ⟨475,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨475,by decide⟩ = (⟨112847,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨475,by decide⟩ = (⟨9583,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n475_0_0j0
  · exact n475_0_0j1
  · exact n475_0_0j2
  · exact n475_0_0j3
  · exact n475_0_0j4
  · exact n475_0_0j5
  · exact n475_0_0j6
  · exact n475_0_0j7
  · exact n475_0_0j8
  · exact n475_0_0j9
  · exact n475_0_0j10
private theorem n476_0_0j0 : SpanFeatureComponent (atomOwner ⟨476,by decide⟩) 0 (⟨9583,2211840,by decide,by decide⟩ : ℚ) (⟨3085939,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n476_0_0v (by simp) n476_0_0t0
private theorem n476_0_0j1 : SpanFeatureComponent (atomOwner ⟨476,by decide⟩) 0 (⟨9583,2211840,by decide,by decide⟩ : ℚ) (⟨3085939,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n476_0_0v (by simp) n476_0_0t1
private theorem n476_0_0j2 : SpanFeatureComponent (atomOwner ⟨476,by decide⟩) 0 (⟨9583,2211840,by decide,by decide⟩ : ℚ) (⟨3085939,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n476_0_0v (by simp) n476_0_0t2
private theorem n476_0_0j3 : SpanFeatureComponent (atomOwner ⟨476,by decide⟩) 0 (⟨9583,2211840,by decide,by decide⟩ : ℚ) (⟨3085939,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n476_0_0v (by simp) n476_0_0t3
private theorem n476_0_0j5 : SpanFeatureComponent (atomOwner ⟨476,by decide⟩) 0 (⟨9583,2211840,by decide,by decide⟩ : ℚ) (⟨3085939,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n476_0_0v (by simp) n476_0_0t5
private theorem n476_0_0j6 : SpanFeatureComponent (atomOwner ⟨476,by decide⟩) 0 (⟨9583,2211840,by decide,by decide⟩ : ℚ) (⟨3085939,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n476_0_0v (fun _ => activeSpan0) n476_0_0t6
private theorem n476_0_0j7 : SpanFeatureComponent (atomOwner ⟨476,by decide⟩) 0 (⟨9583,2211840,by decide,by decide⟩ : ℚ) (⟨3085939,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n476_0_0v (by simp) n476_0_0t7
private theorem n476_0_0j8 : SpanFeatureComponent (atomOwner ⟨476,by decide⟩) 0 (⟨9583,2211840,by decide,by decide⟩ : ℚ) (⟨3085939,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n476_0_0v (by simp) n476_0_0t8
private theorem n476_0_0j9 : SpanFeatureComponent (atomOwner ⟨476,by decide⟩) 0 (⟨9583,2211840,by decide,by decide⟩ : ℚ) (⟨3085939,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n476_0_0v (by simp) n476_0_0t9
private theorem n476_0_0j4 : SpanFeatureComponent (atomOwner ⟨476,by decide⟩) 0 (⟨9583,2211840,by decide,by decide⟩ : ℚ) (⟨3085939,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue476_valid endpointValue477_valid endpointPass476_4
private theorem n476_0_0j10 : SpanFeatureComponent (atomOwner ⟨476,by decide⟩) 0 (⟨9583,2211840,by decide,by decide⟩ : ℚ) (⟨3085939,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue476_valid endpointValue477_valid endpointPass476_10
theorem atomReplay476 : Numerics.SpanFeatureBounds (atomOwner ⟨476,by decide⟩) (atomSpan ⟨476,by decide⟩) (atomLeft ⟨476,by decide⟩) (atomRight ⟨476,by decide⟩) := by
  have hs : atomSpan ⟨476,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨476,by decide⟩ = (⟨9583,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨476,by decide⟩ = (⟨3085939,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n476_0_0j0
  · exact n476_0_0j1
  · exact n476_0_0j2
  · exact n476_0_0j3
  · exact n476_0_0j4
  · exact n476_0_0j5
  · exact n476_0_0j6
  · exact n476_0_0j7
  · exact n476_0_0j8
  · exact n476_0_0j9
  · exact n476_0_0j10
private theorem n477_0_0j0 : SpanFeatureComponent (atomOwner ⟨477,by decide⟩) 0 (⟨3085939,707788800,by decide,by decide⟩ : ℚ) (⟨575,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n477_0_0v (by simp) n477_0_0t0
private theorem n477_0_0j1 : SpanFeatureComponent (atomOwner ⟨477,by decide⟩) 0 (⟨3085939,707788800,by decide,by decide⟩ : ℚ) (⟨575,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n477_0_0v (by simp) n477_0_0t1
private theorem n477_0_0j2 : SpanFeatureComponent (atomOwner ⟨477,by decide⟩) 0 (⟨3085939,707788800,by decide,by decide⟩ : ℚ) (⟨575,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n477_0_0v (by simp) n477_0_0t2
private theorem n477_0_0j3 : SpanFeatureComponent (atomOwner ⟨477,by decide⟩) 0 (⟨3085939,707788800,by decide,by decide⟩ : ℚ) (⟨575,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n477_0_0v (by simp) n477_0_0t3
private theorem n477_0_0j5 : SpanFeatureComponent (atomOwner ⟨477,by decide⟩) 0 (⟨3085939,707788800,by decide,by decide⟩ : ℚ) (⟨575,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n477_0_0v (by simp) n477_0_0t5
private theorem n477_0_0j6 : SpanFeatureComponent (atomOwner ⟨477,by decide⟩) 0 (⟨3085939,707788800,by decide,by decide⟩ : ℚ) (⟨575,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n477_0_0v (fun _ => activeSpan0) n477_0_0t6
private theorem n477_0_0j7 : SpanFeatureComponent (atomOwner ⟨477,by decide⟩) 0 (⟨3085939,707788800,by decide,by decide⟩ : ℚ) (⟨575,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n477_0_0v (by simp) n477_0_0t7
private theorem n477_0_0j8 : SpanFeatureComponent (atomOwner ⟨477,by decide⟩) 0 (⟨3085939,707788800,by decide,by decide⟩ : ℚ) (⟨575,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n477_0_0v (by simp) n477_0_0t8
private theorem n477_0_0j9 : SpanFeatureComponent (atomOwner ⟨477,by decide⟩) 0 (⟨3085939,707788800,by decide,by decide⟩ : ℚ) (⟨575,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n477_0_0v (by simp) n477_0_0t9
private theorem n477_0_0j4 : SpanFeatureComponent (atomOwner ⟨477,by decide⟩) 0 (⟨3085939,707788800,by decide,by decide⟩ : ℚ) (⟨575,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue477_valid endpointValue478_valid endpointPass477_4
private theorem n477_0_0j10 : SpanFeatureComponent (atomOwner ⟨477,by decide⟩) 0 (⟨3085939,707788800,by decide,by decide⟩ : ℚ) (⟨575,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue477_valid endpointValue478_valid endpointPass477_10
theorem atomReplay477 : Numerics.SpanFeatureBounds (atomOwner ⟨477,by decide⟩) (atomSpan ⟨477,by decide⟩) (atomLeft ⟨477,by decide⟩) (atomRight ⟨477,by decide⟩) := by
  have hs : atomSpan ⟨477,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨477,by decide⟩ = (⟨3085939,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨477,by decide⟩ = (⟨575,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n477_0_0j0
  · exact n477_0_0j1
  · exact n477_0_0j2
  · exact n477_0_0j3
  · exact n477_0_0j4
  · exact n477_0_0j5
  · exact n477_0_0j6
  · exact n477_0_0j7
  · exact n477_0_0j8
  · exact n477_0_0j9
  · exact n477_0_0j10
private theorem n478_0_0j0 : SpanFeatureComponent (atomOwner ⟨478,by decide⟩) 0 (⟨575,131072,by decide,by decide⟩ : ℚ) (⟨3123737,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n478_0_0v (by simp) n478_0_0t0
private theorem n478_0_0j1 : SpanFeatureComponent (atomOwner ⟨478,by decide⟩) 0 (⟨575,131072,by decide,by decide⟩ : ℚ) (⟨3123737,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n478_0_0v (by simp) n478_0_0t1
private theorem n478_0_0j2 : SpanFeatureComponent (atomOwner ⟨478,by decide⟩) 0 (⟨575,131072,by decide,by decide⟩ : ℚ) (⟨3123737,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n478_0_0v (by simp) n478_0_0t2
private theorem n478_0_0j3 : SpanFeatureComponent (atomOwner ⟨478,by decide⟩) 0 (⟨575,131072,by decide,by decide⟩ : ℚ) (⟨3123737,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n478_0_0v (by simp) n478_0_0t3
private theorem n478_0_0j5 : SpanFeatureComponent (atomOwner ⟨478,by decide⟩) 0 (⟨575,131072,by decide,by decide⟩ : ℚ) (⟨3123737,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n478_0_0v (by simp) n478_0_0t5
private theorem n478_0_0j6 : SpanFeatureComponent (atomOwner ⟨478,by decide⟩) 0 (⟨575,131072,by decide,by decide⟩ : ℚ) (⟨3123737,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n478_0_0v (fun _ => activeSpan0) n478_0_0t6
private theorem n478_0_0j7 : SpanFeatureComponent (atomOwner ⟨478,by decide⟩) 0 (⟨575,131072,by decide,by decide⟩ : ℚ) (⟨3123737,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n478_0_0v (by simp) n478_0_0t7
private theorem n478_0_0j8 : SpanFeatureComponent (atomOwner ⟨478,by decide⟩) 0 (⟨575,131072,by decide,by decide⟩ : ℚ) (⟨3123737,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n478_0_0v (by simp) n478_0_0t8
private theorem n478_0_0j9 : SpanFeatureComponent (atomOwner ⟨478,by decide⟩) 0 (⟨575,131072,by decide,by decide⟩ : ℚ) (⟨3123737,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n478_0_0v (by simp) n478_0_0t9
private theorem n478_0_0j4 : SpanFeatureComponent (atomOwner ⟨478,by decide⟩) 0 (⟨575,131072,by decide,by decide⟩ : ℚ) (⟨3123737,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue478_valid endpointValue479_valid endpointPass478_4
private theorem n478_0_0j10 : SpanFeatureComponent (atomOwner ⟨478,by decide⟩) 0 (⟨575,131072,by decide,by decide⟩ : ℚ) (⟨3123737,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue478_valid endpointValue479_valid endpointPass478_10
theorem atomReplay478 : Numerics.SpanFeatureBounds (atomOwner ⟨478,by decide⟩) (atomSpan ⟨478,by decide⟩) (atomLeft ⟨478,by decide⟩) (atomRight ⟨478,by decide⟩) := by
  have hs : atomSpan ⟨478,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨478,by decide⟩ = (⟨575,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨478,by decide⟩ = (⟨3123737,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n478_0_0j0
  · exact n478_0_0j1
  · exact n478_0_0j2
  · exact n478_0_0j3
  · exact n478_0_0j4
  · exact n478_0_0j5
  · exact n478_0_0j6
  · exact n478_0_0j7
  · exact n478_0_0j8
  · exact n478_0_0j9
  · exact n478_0_0j10
private theorem n479_0_0j0 : SpanFeatureComponent (atomOwner ⟨479,by decide⟩) 0 (⟨3123737,707788800,by decide,by decide⟩ : ℚ) (⟨6137,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n479_0_0v (by simp) n479_0_0t0
private theorem n479_0_0j1 : SpanFeatureComponent (atomOwner ⟨479,by decide⟩) 0 (⟨3123737,707788800,by decide,by decide⟩ : ℚ) (⟨6137,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n479_0_0v (by simp) n479_0_0t1
private theorem n479_0_0j2 : SpanFeatureComponent (atomOwner ⟨479,by decide⟩) 0 (⟨3123737,707788800,by decide,by decide⟩ : ℚ) (⟨6137,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n479_0_0v (by simp) n479_0_0t2
private theorem n479_0_0j3 : SpanFeatureComponent (atomOwner ⟨479,by decide⟩) 0 (⟨3123737,707788800,by decide,by decide⟩ : ℚ) (⟨6137,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n479_0_0v (by simp) n479_0_0t3
private theorem n479_0_0j5 : SpanFeatureComponent (atomOwner ⟨479,by decide⟩) 0 (⟨3123737,707788800,by decide,by decide⟩ : ℚ) (⟨6137,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n479_0_0v (by simp) n479_0_0t5
private theorem n479_0_0j6 : SpanFeatureComponent (atomOwner ⟨479,by decide⟩) 0 (⟨3123737,707788800,by decide,by decide⟩ : ℚ) (⟨6137,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n479_0_0v (fun _ => activeSpan0) n479_0_0t6
private theorem n479_0_0j7 : SpanFeatureComponent (atomOwner ⟨479,by decide⟩) 0 (⟨3123737,707788800,by decide,by decide⟩ : ℚ) (⟨6137,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n479_0_0v (by simp) n479_0_0t7
private theorem n479_0_0j8 : SpanFeatureComponent (atomOwner ⟨479,by decide⟩) 0 (⟨3123737,707788800,by decide,by decide⟩ : ℚ) (⟨6137,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n479_0_0v (by simp) n479_0_0t8
private theorem n479_0_0j9 : SpanFeatureComponent (atomOwner ⟨479,by decide⟩) 0 (⟨3123737,707788800,by decide,by decide⟩ : ℚ) (⟨6137,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n479_0_0v (by simp) n479_0_0t9
private theorem n479_0_0j4 : SpanFeatureComponent (atomOwner ⟨479,by decide⟩) 0 (⟨3123737,707788800,by decide,by decide⟩ : ℚ) (⟨6137,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue479_valid endpointValue480_valid endpointPass479_4
private theorem n479_0_0j10 : SpanFeatureComponent (atomOwner ⟨479,by decide⟩) 0 (⟨3123737,707788800,by decide,by decide⟩ : ℚ) (⟨6137,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue479_valid endpointValue480_valid endpointPass479_10
theorem atomReplay479 : Numerics.SpanFeatureBounds (atomOwner ⟨479,by decide⟩) (atomSpan ⟨479,by decide⟩) (atomLeft ⟨479,by decide⟩) (atomRight ⟨479,by decide⟩) := by
  have hs : atomSpan ⟨479,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨479,by decide⟩ = (⟨3123737,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨479,by decide⟩ = (⟨6137,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n479_0_0j0
  · exact n479_0_0j1
  · exact n479_0_0j2
  · exact n479_0_0j3
  · exact n479_0_0j4
  · exact n479_0_0j5
  · exact n479_0_0j6
  · exact n479_0_0j7
  · exact n479_0_0j8
  · exact n479_0_0j9
  · exact n479_0_0j10

theorem replayPart14 : CoversIndices AtomReplayed 448 480 := by
  refine coversIndices_of_fin (P := AtomReplayed) 448 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay448
  · intro h
    exact atomReplay449
  · intro h
    exact atomReplay450
  · intro h
    exact atomReplay451
  · intro h
    exact atomReplay452
  · intro h
    exact atomReplay453
  · intro h
    exact atomReplay454
  · intro h
    exact atomReplay455
  · intro h
    exact atomReplay456
  · intro h
    exact atomReplay457
  · intro h
    exact atomReplay458
  · intro h
    exact atomReplay459
  · intro h
    exact atomReplay460
  · intro h
    exact atomReplay461
  · intro h
    exact atomReplay462
  · intro h
    exact atomReplay463
  · intro h
    exact atomReplay464
  · intro h
    exact atomReplay465
  · intro h
    exact atomReplay466
  · intro h
    exact atomReplay467
  · intro h
    exact atomReplay468
  · intro h
    exact atomReplay469
  · intro h
    exact atomReplay470
  · intro h
    exact atomReplay471
  · intro h
    exact atomReplay472
  · intro h
    exact atomReplay473
  · intro h
    exact atomReplay474
  · intro h
    exact atomReplay475
  · intro h
    exact atomReplay476
  · intro h
    exact atomReplay477
  · intro h
    exact atomReplay478
  · intro h
    exact atomReplay479
end Frankl.CertificateFeature
